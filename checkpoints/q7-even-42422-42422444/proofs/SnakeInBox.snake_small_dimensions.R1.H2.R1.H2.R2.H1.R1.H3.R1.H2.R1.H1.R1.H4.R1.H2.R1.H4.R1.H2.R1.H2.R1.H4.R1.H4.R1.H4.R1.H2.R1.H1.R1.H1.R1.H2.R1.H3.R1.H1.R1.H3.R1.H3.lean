import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit333356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit333356
namespace Cert333356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert333356
namespace Q7.Orbit333356
open Cert333356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s24861 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 91268122722342) (lf 90117) (lf 90117)) (node (lf 12282388647) (lf 8781397861293667696666) (lf 12282388647) (lf 12282388647)) (node (lf 1826911) (lf 134148203888714) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 1753270) (lf 141303216980076) (lf 1753270) (lf 1753270)) (node (lf 8523341879) (lf 9224119724561060380708) (lf 8523341879) (lf 8523341879)) (lf 68726792233005) (lf 3482023)) (node (node (lf 12080971941) (lf 76970780573708) (lf 12080971941) (lf 12080971941)) (node (lf 58829979607051) (lf 1071947978161815590) (lf 58829979607051) (lf 58829979607051)) (lf 66528440393833) (lf 139650191573046)) (node (node (lf 131404458745999) (lf 801718804500856846) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544308438262711230546) (lf 1071954575231909938) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3285391) (lf 9371909873022863589454))) (node (node (node (lf 1812062219) (lf 1157562554328760358) (lf 1812062219) (lf 1812062219)) (node (lf 12416639145) (lf 1044919782925172762) (lf 12416639145) (lf 12416639145)) (node (lf 729121) (lf 1126034055449444426) (lf 729121) (lf 729121)) (lf 3293515)) (node (node (lf 102265185861787) (lf 6051225687487578062860) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564861) (lf 1107975676206022692) (lf 1564861) (lf 1564861)) (lf 13503584176538449985582) (lf 3506553)) (node (node (lf 97318121824421) (lf 76973062373388) (lf 97318121824421) (lf 97318121824421)) (node (lf 14765654221) (lf 1098969576328740902) (lf 14765654221) (lf 14765654221)) (lf 68727731871803) (lf 119861129461846)) (node (node (lf 11879653521) (lf 78070292201486) (lf 11879653521) (lf 11879653521)) (node (lf 5973385289) (lf 130849266286660) (lf 5973385289) (lf 5973385289)) (lf 3490065) (lf 76971317141516))) (node (node (node (lf 1171471) (lf 8657649734) (lf 1171471) (lf 1171471)) (node (lf 138001394393267) (lf 1071941381092098074) (lf 138001394393267) (lf 138001394393267)) (node (lf 9445732885817342951584) (lf 9076897090125446414440) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473751)) (node (node (lf 1302559) (lf 9002749775282748817420) (lf 1302559) (lf 1302559)) (node (lf 46734143692805) (lf 1044925280483426340) (lf 46734143692805) (lf 46734143692805)) (lf 9445818464106941382832) (lf 13690830883)) (node (node (lf 12550791341) (lf 8559982882616152113166) (lf 12550791341) (lf 12550791341)) (node (lf 131405666967695) (lf 97861233049650) (lf 131405666967695) (lf 131405666967695)) (lf 139105067245789) (lf 7896026214343152943150)) (node (node (lf 64324987412517) (lf 1071934784022396942) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626341195859) (lf 134148204101700) (lf 67626341195859) (lf 67626341195859)) (lf 3195173) (lf 801725399423000602))) (node (node (node (lf 10035389090458612408334) (lf 134148203823137) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 4094074909) (lf 1098962979259252762) (lf 4094074909) (lf 4094074909)) (lf 136355079848104) (lf 3342691)) (node (node (lf 1319071) (lf 801717704452358156) (lf 1319071) (lf 1319071)) (node (lf 57730333745223) (lf 9224471005331995918372) (lf 57730333745223) (lf 57730333745223)) (lf 69827109511255) (lf 837761893560287267)) (node (node (lf 1433647) (lf 9076536752677232869390) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 97862038405170) (lf 14027432137) (lf 14027432137)) (lf 9445881518900173848766) (lf 7896134307331279798330)) (node (node (lf 16443220149) (lf 738675005982015514) (lf 16443220149) (lf 16443220149)) (node (lf 6241869909) (lf 130849266352198) (lf 6241869909) (lf 6241869909)) (lf 3277107) (lf 1125984577425514522)))) (node (node (node (node (lf 2483134469) (lf 91268122755110) (lf 2483134469) (lf 2483134469)) (node (lf 16577454263) (lf 801725400631099418) (lf 16577454263) (lf 16577454263)) (node (lf 8523604047) (lf 1071984262045827146) (lf 8523604047) (lf 8523604047)) (lf 3342661)) (node (node (lf 1269787) (lf 5682236762817187397644) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 801730899128762404) (lf 12819325103) (lf 12819325103)) (lf 13429788191944845393964) (lf 3277173)) (node (node (lf 1324083581899038754) (lf 1071933684510670860) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 12175328519691929477130) (lf 91264431734822) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 136905775554777) (lf 112163608428616)) (node (node (lf 7583703087) (lf 9002812826777043746830) (lf 7583703087) (lf 7583703087)) (node (lf 48934106587207) (lf 9224480020227832070194) (lf 48934106587207) (lf 48934106587207)) (lf 3350935) (lf 9371927887421373104206))) (node (node (node (lf 42334217674763) (lf 97861501337633) (lf 42334217674763) (lf 42334217674763)) (node (lf 16711622825) (lf 1107970178647883802) (lf 16711622825) (lf 16711622825)) (node (lf 1827025) (lf 130849266565202) (lf 1827025) (lf 1827025)) (lf 3539277)) (node (node (lf 119859250970779) (lf 693631313932140556) (lf 119859250970779) (lf 119859250970779)) (node (lf 2105535) (lf 90167201808420) (lf 2105535) (lf 2105535)) (lf 131957436039342) (lf 3244411)) (node (node (lf 128104984289447) (lf 9076842996352382992396) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695823) (lf 1071947978161930278) (lf 1695823) (lf 1695823)) (lf 13946306041455445884986) (lf 139652607492186)) (node (node (lf 32439284441139) (lf 1098956382189174798) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901657) (lf 127550328815684) (lf 8120901657) (lf 8120901657)) (lf 3244315) (lf 1157522970298957838))) (node (node (node (lf 43433863667727) (lf 8657715270) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819325107) (lf 1044919782925287450) (lf 12819325107) (lf 12819325107)) (node (lf 66528037642281) (lf 1126035154961088620) (lf 66528037642281) (lf 66528037642281)) (lf 3375457)) (node (node (lf 10671579279) (lf 747674508521160716) (lf 10671579279) (lf 10671579279)) (node (lf 1459212463588810756) (lf 1125990074984054820) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 66528305913909) (lf 11543085080)) (node (node (lf 1523884) (lf 9076491716680959082510) (lf 1523884) (lf 1523884)) (node (lf 130855844044942) (lf 97863783186482) (lf 130855844044942) (lf 130855844044942)) (lf 1153060609204125884) (lf 9150548926545760272430)) (node (node (lf 12416622771) (lf 1044913186124136462) (lf 12416622771) (lf 12416622771)) (node (lf 67626072694859) (lf 1126030756914511940) (lf 67626072694859) (lf 67626072694859)) (lf 3326245) (lf 88521021407258))) (node (node (node (lf 11879456909) (lf 141302814277714) (lf 11879456909) (lf 11879456909)) (node (lf 12685107357) (lf 9076897047244492931098) (lf 12685107357) (lf 12685107357)) (lf 7315742795) (lf 3342697)) (node (node (lf 319523) (lf 8781451896792614846476) (lf 319523) (lf 319523)) (node (lf 15638077641) (lf 801731998103519270) (lf 15638077641) (lf 15638077641)) (lf 1684415537923154006) (lf 927836086473162787)) (node (node (lf 11879702695) (lf 747675608167006222) (lf 11879702695) (lf 11879702695)) (node (lf 16174948497) (lf 1098976173398507570) (lf 16174948497) (lf 16174948497)) (lf 1056881) (lf 8043744288718243676218)) (node (node (lf 31339772796967) (lf 738675008532152346) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820749) (lf 127550597431366) (lf 6241820749) (lf 6241820749)) (lf 3424567) (lf 801730896981164065)))) (node (node (node (node (lf 1376400) (lf 91268122820646) (lf 1376400) (lf 1376400)) (node (lf 3825655861) (lf 8560090975604278968346) (lf 3825655861) (lf 3825655861)) (node (lf 14967070927) (lf 130849266565194) (lf 14967070927) (lf 14967070927)) (lf 3260743)) (node (node (lf 50031738740763) (lf 639588117464072204) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292319) (lf 9224173767756588924964) (lf 12819292319) (lf 12819292319)) (lf 69826572574799) (lf 3277175)) (node (node (lf 100067236446375) (lf 76971317477388) (lf 100067236446375) (lf 100067236446375)) (node (lf 59928551710789) (lf 1071947978161831974) (lf 59928551710789) (lf 59928551710789)) (lf 136905641238713) (lf 963883575726948387)) (node (node (lf 7583703057) (lf 78070292185102) (lf 7583703057) (lf 7583703057)) (node (lf 12618104422856315822162) (lf 7248330820) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3547567) (lf 9371927891819419615318))) (node (node (node (lf 81000834017453136196747268) (lf 1157555958064201778) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 67624059232307) (lf 1044919782925189146) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810641) (lf 1099009158747635794) (lf 1810641) (lf 1810641)) (lf 3227987)) (node (node (lf 10478164998020239958028) (lf 6125057699778824273932) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1515697) (lf 1125990074983956516) (lf 1515697) (lf 1515697)) (lf 111225898279995991998988336) (lf 3416479)) (node (node (lf 11879653541) (lf 9076870017950147264524) (lf 11879653541) (lf 11879653541)) (node (lf 44535523106831) (lf 8781695105466144456742) (lf 44535523106831) (lf 44535523106831)) (lf 139654890217690) (lf 7527109330774125920272)) (node (node (lf 102816619602099) (lf 1044913185855455246) (lf 102816619602099) (lf 102816619602099)) (node (lf 14564368585) (lf 135247849734212) (lf 14564368585) (lf 14564368585)) (lf 3391773) (lf 141296774201358))) (node (node (node (lf 96217938927759) (lf 17247862854) (lf 96217938927759) (lf 96217938927759)) (node (lf 16845856947) (lf 1107970178647998490) (lf 16845856947) (lf 16845856947)) (lf 1621361844068098088) (lf 3490145)) (node (node (lf 12819095695) (lf 8560036924712169029644) (lf 12819095695) (lf 12819095695)) (node (lf 179225630408775) (lf 1071946878650515492) (lf 179225630408775) (lf 179225630408775)) (lf 1675407238955171892) (lf 14630469656)) (node (node (lf 59926403915789) (lf 738668408778031118) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465225) (lf 97861501501490) (lf 5436465225) (lf 5436465225)) (lf 115457138711704186097745982) (lf 8855364996966898057270)) (node (node (lf 12148170917) (lf 1107963581578444814) (lf 12148170917) (lf 12148170917)) (node (lf 104576584825608357357895706) (lf 127550328750150) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3309863) (lf 141297579606042))) (node (node (node (lf 1736860) (lf 141303216980050) (lf 1736860) (lf 1736860)) (node (lf 16980091061) (lf 747687702660694052) (lf 16980091061) (lf 16980091061)) (lf 62129722712141) (lf 3309933)) (node (node (lf 29139809902597) (lf 76970780557324) (lf 29139809902597) (lf 29139809902597)) (node (lf 58829174317131) (lf 8781451911086266007590) (lf 58829174317131) (lf 58829174317131)) (lf 140204310192311) (lf 927837185984806947)) (node (node (lf 131403519221903) (lf 747675610717143054) (lf 131403519221903) (lf 131403519221903)) (node (lf 185823505580115) (lf 97863783301170) (lf 185823505580115) (lf 185823505580115)) (lf 2105585) (lf 8855419042361449857082)) (node (node (lf 11437260579666835947558) (lf 9224110711864247484442) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14832853197) (lf 137447141638214) (lf 14832853197) (lf 14832853197)) (lf 3350935) (lf 90168611078180)))) (node (node (node (node (lf 13423149200) (lf 91268123033638) (lf 13423149200) (lf 13423149200)) (node (lf 3825541145) (lf 9224173762259030786074) (lf 3825541145) (lf 3825541145)) (node (lf 17114587351) (lf 1099009158747635786) (lf 17114587351) (lf 17114587351)) (lf 3162443)) (node (node (lf 10404369013426501148682) (lf 8559928838321111941132) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325151) (lf 1044925280483311652) (lf 17114325151) (lf 17114325151)) (lf 69826438094895) (lf 3408249)) (node (node (lf 1384489) (lf 1098955282677579788) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 91264968638502) (lf 44535388872717) (lf 44535388872717)) (lf 2056315) (lf 1080977167783411747)) (node (node (lf 16174686383) (lf 1071934784022282254) (lf 16174686383) (lf 16174686383)) (node (lf 135254830153943) (lf 137447141326916) (lf 135254830153943) (lf 135254830153943)) (lf 3211535) (lf 9372063002007264231514))) (node (node (node (lf 94568470151309) (lf 4966613025) (lf 94568470151309) (lf 94568470151309)) (node (lf 11585104751533025091634) (lf 1125984577425817626) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 2105561) (lf 1071984262045859944) (lf 2105561) (lf 2105561)) (lf 3391829)) (node (node (lf 121506572230797) (lf 738667310205927436) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105521) (lf 1071946878650236964) (lf 2105521) (lf 2105521)) (lf 132507192074417) (lf 3383707)) (node (node (lf 15637749925) (lf 693632412504244238) (lf 15637749925) (lf 15637749925)) (node (lf 61028197556239) (lf 1125991174495895590) (lf 61028197556239) (lf 61028197556239)) (lf 139654822838458) (lf 9298140884738121613342)) (node (node (lf 12483723443) (lf 1107963581578166286) (lf 12483723443) (lf 12483723443)) (node (lf 51133398278171) (lf 1099005860212703300) (lf 51133398278171) (lf 51133398278171)) (lf 3408159) (lf 1157560353694859278))) (node (node (node (lf 113261375783055) (lf 17247649866) (lf 113261375783055) (lf 113261375783055)) (node (lf 1548349) (lf 9003056027753991962650) (lf 1548349) (lf 1548349)) (lf 136904835670185) (lf 3195235)) (node (node (lf 270367) (lf 9076545758776975998988) (lf 270367) (lf 270367)) (node (lf 44535120453701) (lf 9003083054849314373668) (lf 44535120453701) (lf 44535120453701)) (lf 136355885252788) (lf 131951865233436)) (node (node (lf 12684992677) (lf 8560027918612425900046) (lf 12684992677) (lf 12684992677)) (node (lf 7583965201) (lf 1071954575231598642) (lf 7583965201) (lf 7583965201)) (lf 140204578824383) (lf 9298140897932261146678)) (node (node (lf 134702591025317) (lf 9224470993237368012814) (lf 134702591025317) (lf 134702591025317)) (node (lf 122060556427418) (lf 135247849668678) (lf 122060556427418) (lf 122060556427418)) (lf 3522861) (lf 1098962979258638362))) (node (node (node (lf 14429905055) (lf 1157555961688080488) (lf 14429905055) (lf 14429905055)) (node (lf 4228341815) (lf 747687705345048612) (lf 4228341815) (lf 4228341815)) (lf 59930564993069) (lf 3285391)) (node (node (lf 10773132750418740527108) (lf 1071933684510654476) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829040082955) (lf 91264163282982) (lf 58829040082955) (lf 58829040082955)) (lf 136356019486902) (lf 136351522422836)) (node (node (lf 12819226767) (lf 9224119712466432475150) (lf 12819226767) (lf 12819226767)) (node (lf 64327403610195) (lf 1044932977333436466) (lf 64327403610195) (lf 64327403610195)) (lf 3219847) (lf 8043744299713359953998)) (node (node (lf 12416639143) (lf 747682205505208346) (lf 12416639143) (lf 12416639143)) (node (lf 16980353237) (lf 1126035154961088582) (lf 16980353237) (lf 16980353237)) (lf 3506497) (lf 1157522971909570598))))) (node (node (node (node (node (lf 286725) (lf 141298384814118) (lf 286725) (lf 286725)) (node (lf 135801968418983) (lf 9002758790178584969242) (lf 135801968418983) (lf 135801968418983)) (node (lf 6376087639) (lf 135247849734218) (lf 6376087639) (lf 6376087639)) (lf 3227973)) (node (node (lf 14362787998) (lf 1157560360137310318) (lf 14362787998) (lf 14362787998)) (node (lf 8523341871) (lf 801730898189238308) (lf 8523341871) (lf 8523341871)) (lf 13429788193594314408012) (lf 3506545)) (node (node (lf 12081004709) (lf 76971317444620) (lf 12081004709) (lf 12081004709)) (node (lf 12175328519692063703115) (lf 1098969576328691750) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 113643749955258445950812216) (lf 112162668904506)) (node (node (lf 8781505959783715618958) (lf 8560090969007209201678) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308438262711230532) (lf 1098976173398786098) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3293443) (lf 8855419053356566134862))) (node (node (node (lf 5033287691) (lf 97867339972658) (lf 5033287691) (lf 5033287691)) (node (lf 16711622839) (lf 84669643653146) (lf 16711622839) (lf 16711622839)) (node (lf 106390194915959185433296928) (lf 1126035154961088586) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3342667)) (node (node (lf 119857371906203) (lf 6125012663782550487052) (lf 119857371906203) (lf 119857371906203)) (node (lf 1564857) (lf 1125990074983940132) (lf 1564857) (lf 1564857)) (lf 140203907735727) (lf 3539321)) (node (node (lf 101716168335525) (lf 1125976880844521484) (lf 101716168335525) (lf 101716168335525)) (node (lf 120960239378572) (lf 1107976775717699622) (lf 120960239378572) (lf 120960239378572)) (lf 69827243630683) (lf 131956025983066)) (node (node (lf 16174686377) (lf 78070829072398) (lf 16174686377) (lf 16174686377)) (node (lf 8120901717) (lf 134148203823172) (lf 8120901717) (lf 8120901717)) (lf 3408153) (lf 76974471659532))) (node (node (node (lf 25840603766799) (lf 17247584326) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107355) (lf 1098962979258974234) (lf 12685107355) (lf 12685107355)) (node (lf 876579) (lf 1108016358136594540) (lf 876579) (lf 876579)) (lf 3391835)) (node (node (lf 34636696870927) (lf 9076536751577721241612) (lf 34636696870927) (lf 34636696870927)) (node (lf 46734412128261) (lf 90167201906724) (lf 46734412128261) (lf 46734412128261)) (lf 1153054011328954544) (lf 14630469667)) (node (node (lf 12483674284) (lf 693632415188598798) (lf 12483674284) (lf 12483674284)) (node (lf 131406606491791) (lf 97861501485106) (lf 131406606491791) (lf 131406606491791)) (lf 139105067245757) (lf 9150404811357684154414)) (node (node (lf 11363716799950966136882) (lf 1098956382189273102) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 52232909905947) (lf 135247849947204) (lf 52232909905947) (lf 52232909905947)) (lf 3227941) (lf 801725404724740122))) (node (node (node (lf 9731956877) (lf 135250735710282) (lf 9731956877) (lf 9731956877)) (node (lf 8389107741) (lf 1107970178648211482) (lf 8389107741) (lf 8389107741)) (lf 1117024664621220008) (lf 3178857)) (node (node (lf 1319069) (lf 801717704989229068) (lf 1319069) (lf 1319069)) (node (lf 12101460473106039095364) (lf 9224480012531250675748) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 69827109511223) (lf 927833887449874467)) (node (node (lf 26941189316623) (lf 9224110705267177717774) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174948557) (lf 1044932977064755250) (lf 16174948557) (lf 16174948557)) (lf 1056895) (lf 8043708259921224646714)) (node (node (lf 16443154597) (lf 738675006250450970) (lf 16443154597) (lf 16443154597)) (node (lf 6241869901) (lf 134148203888710) (lf 6241869901) (lf 6241869901)) (lf 3309875) (lf 1125988427864424474)))) (node (node (node (node (lf 4630618117) (lf 141298384846886) (lf 4630618117) (lf 4630618117)) (node (lf 16577388711) (lf 801725400765317146) (lf 16577388711) (lf 16577388711)) (node (lf 6375989279) (lf 1099005860212703306) (lf 6375989279) (lf 6375989279)) (lf 3162439)) (node (node (lf 32437673631771) (lf 6051171644292049518604) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 801730900873592868) (lf 12819325087) (lf 12819325087)) (lf 1957999) (lf 3309941)) (node (node (lf 1324087979945549858) (lf 1098955282677547020) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 12175328519692063694858) (lf 91264968605734) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 136905775554745) (lf 116561655005256)) (node (node (lf 7583703085) (lf 9076599803072016171022) (lf 7583703085) (lf 7583703085)) (node (lf 65426915254343) (lf 4966629444) (lf 65426915254343) (lf 65426915254343)) (lf 3449251) (lf 9372062995410194464846))) (node (node (node (lf 42333143965709) (lf 97867340005426) (lf 42333143965709) (lf 42333143965709)) (node (lf 1116994424628740264) (lf 1125984577425801242) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 2105567) (lf 134148204101714) (lf 2105567) (lf 2105567)) (lf 3457359)) (node (node (lf 1286173) (lf 8559982881516640485388) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 1071946878650204196) (lf 1548473) (lf 1548473)) (lf 139654017433774) (lf 3277179)) (node (node (lf 12416524455) (lf 1071933684510982156) (lf 12416524455) (lf 12416524455)) (node (lf 44535523139655) (lf 1107976775717765158) (lf 44535523139655) (lf 44535523139655)) (lf 13946297033705294348346) (lf 139654083887216)) (node (node (lf 1378131176279400482) (lf 1107963581578133518) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14564384981) (lf 7248429124) (lf 14564384981) (lf 14564384981)) (lf 3277083) (lf 78069889245198))) (node (node (node (lf 9961593097067841052682) (lf 17247649862) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12819325083) (lf 84669643767834) (lf 12819325083) (lf 12819325083)) (lf 62129453998121) (lf 3408225)) (node (node (lf 12819095707) (lf 747674508655378444) (lf 12819095707) (lf 12819095707)) (node (lf 1459212463857246212) (lf 1044925280752042020) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1675407239156768852) (lf 12080021528)) (node (node (lf 1523886) (lf 9224065669270903930894) (lf 1523886) (lf 1523886)) (node (lf 1071978771065200782) (lf 1071954575231582258) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 2089087) (lf 9371909855430677545006)) (node (node (lf 134702591025331) (lf 9076842997451894620174) (lf 134702591025331) (lf 134702591025331)) (node (lf 50033349713947) (lf 1126034055449444420) (lf 50033349713947) (lf 50033349713947)) (lf 3162407) (lf 84671052988442))) (node (node (node (lf 14026940557) (lf 17247862866) (lf 14026940557) (lf 14026940557)) (node (lf 16980091067) (lf 9224470999834437779482) (lf 16980091067) (lf 16980091067)) (lf 8255299691) (lf 3178861)) (node (node (lf 417827) (lf 9076599801972504543244) (lf 417827) (lf 417827)) (node (lf 15638143177) (lf 801731998640390182) (lf 15638143177) (lf 15638143177)) (lf 1684412239320891446) (lf 119858310889516)) (node (node (lf 11879702671) (lf 747675608435441678) (lf 11879702671) (lf 11879702671)) (node (lf 50033618231379) (lf 1107983372787466290) (lf 50033618231379) (lf 50033618231379)) (lf 2105599) (lf 9150548933142830039098)) (node (node (lf 65424767508519) (lf 8781388854094412939290) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369941) (lf 130849266565190) (lf 8389369941) (lf 8389369941)) (lf 3391803) (lf 801730904430362660)))) (node (node (node (node (lf 1638544) (lf 141298384912422) (lf 1638544) (lf 1638544)) (node (lf 3825639465) (lf 801725403315453978) (lf 3825639465) (lf 3825639465)) (node (lf 17114587355) (lf 134148204101706) (lf 17114587355) (lf 17114587355)) (lf 3293511)) (node (node (lf 10404368998033204142090) (lf 639588117598289932) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 17114325175) (lf 90164651655204) (lf 17114325175) (lf 17114325175)) (lf 69826572574767) (lf 3309943)) (node (node (lf 11678318759) (lf 1044912086343827468) (lf 11678318759) (lf 11678318759)) (node (lf 42336231399437) (lf 1098969576328708134) (lf 42336231399437) (lf 42336231399437)) (lf 136905641107641) (lf 117661569302606)) (node (node (lf 11879702701) (lf 78070829056014) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856315822150) (lf 130849266253892) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3178765) (lf 9298276023513268551766))) (node (node (node (lf 95118293082253) (lf 1157560356110778418) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638576115739) (lf 84669643669530) (lf 34638576115739) (lf 34638576115739)) (node (lf 2105565) (lf 1108016358136594514) (lf 2105565) (lf 2105565)) (lf 3277139)) (node (node (lf 10537361549) (lf 6567779557548658819084) (lf 10537361549) (lf 10537361549)) (node (lf 1515681) (lf 90165457010724) (lf 1515681) (lf 1515681)) (lf 111225898279995991730552880) (lf 3441021)) (node (node (lf 128104984289445) (lf 6051225688587089690638) (lf 128104984289445) (lf 128104984289445)) (node (lf 52232104534087) (lf 1071947978162143270) (lf 52232104534087) (lf 52232104534087)) (lf 139654890217658) (lf 9298077826646756917264)) (node (node (lf 102266796671155) (lf 78072573935630) (lf 102266796671155) (lf 102266796671155)) (node (lf 16711885013) (lf 137447141425220) (lf 16711885013) (lf 16711885013)) (lf 3440925) (lf 141296774234126))) (node (node (node (lf 113811198828687) (lf 141303216980038) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001260109979) (lf 1125984577425915930) (lf 138001260109979) (lf 138001260109979)) (lf 1621357445551554600) (lf 3514795)) (node (node (lf 14966579343) (lf 747674511205515276) (lf 14966579343) (lf 14966579343)) (node (lf 179226167279687) (lf 1098968476817391652) (lf 179226167279687) (lf 179226167279687)) (lf 139104664330421) (lf 86871887822876)) (node (node (lf 11068532865974057410572) (lf 738668408912248846) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5436448841) (lf 97862038372402) (lf 5436448841) (lf 5436448841)) (lf 115457138711701987074490430) (lf 9150512902146787754038)) (node (node (lf 134702322573477) (lf 1125977980356362254) (lf 134702322573477) (lf 134702322573477)) (node (lf 138003542139035) (lf 7248363590) (lf 138003542139035) (lf 138003542139035)) (lf 3326247) (lf 1044923634571608090))) (node (node (node (lf 14228553884) (lf 141303753916498) (lf 14228553884) (lf 14228553884)) (node (lf 12684992669) (lf 747687702794911780) (lf 12684992669) (lf 12684992669)) (lf 62129722712109) (lf 3342701)) (node (node (lf 10773132750418941878306) (lf 76971317428236) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 43435877294091) (lf 9002812839971183280166) (lf 43435877294091) (lf 43435877294091)) (lf 139654621749462) (lf 113261375242286)) (node (node (lf 12819226791) (lf 8781397854696597929998) (lf 12819226791) (lf 12819226791)) (node (lf 185823505596499) (lf 1071954575231696946) (lf 185823505596499) (lf 185823505596499)) (lf 3162371) (lf 9150566947541339553850)) (node (node (lf 101717107957927) (lf 6567788572444494970906) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353243) (lf 1099009158747635782) (lf 16980353243) (lf 16980353243)) (lf 3375425) (lf 90164919828513)))) (node (node (node (node (lf 1006739467) (lf 1157555957258895398) (lf 1006739467) (lf 1006739467)) (node (lf 8120639529) (lf 84667093516314) (lf 8120639529) (lf 8120639529)) (node (lf 14967038111) (lf 1108016358136594506) (lf 14967038111) (lf 14967038111)) (lf 3195211)) (node (node (lf 102815008792731) (lf 639588120148426764) (lf 102815008792731) (lf 102815008792731)) (node (lf 9371806279240076607646) (lf 90167201792036) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 13503584177088541573198) (lf 3424633)) (node (node (lf 26940786663461) (lf 1107962482066538508) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551661581) (lf 1044926379994988582) (lf 59928551661581) (lf 59928551661581)) (lf 69827377979483) (lf 138552290541646)) (node (node (lf 11879686313) (lf 1098956382189158414) (lf 11879686313) (lf 11879686313)) (node (lf 5973401685) (lf 5503533124) (lf 5973401685) (lf 5973401685)) (lf 3244303) (lf 88521021857818))) (node (node (node (lf 112160656195725) (lf 8657649732) (lf 112160656195725) (lf 112160656195725)) (node (lf 11585104751533025091610) (lf 84667898871834) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1777825) (lf 1099005860212736104) (lf 1777825) (lf 1777825)) (lf 3424597)) (node (node (lf 12684861581) (lf 8560027917512914272268) (lf 12684861581) (lf 12684861581)) (node (lf 9445588753034933305504) (lf 1098968476817113124) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1153054011731804368) (lf 3506559)) (node (node (lf 15637815465) (lf 693632412638461966) (lf 15637815465) (lf 15637815465)) (node (lf 52232104501263) (lf 9003083055948826001446) (lf 52232104501263) (lf 52232104501263)) (lf 2072701) (lf 7896134297435675148328)) (node (node (lf 12483739827) (lf 1125977980356083726) (lf 12483739827) (lf 12483739827)) (node (lf 67626206978123) (lf 1108013059601662020) (lf 67626206978123) (lf 67626206978123)) (lf 3490079) (lf 1157562552718147598))) (node (node (node (lf 927837191354318991) (lf 127550328750113) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094124085) (lf 9076843004048964386842) (lf 4094124085) (lf 4094124085)) (lf 136355549880520) (lf 3228003)) (node (node (lf 270365) (lf 9224119711366920847372) (lf 270365) (lf 270365)) (node (lf 48933166964805) (lf 9076870031144286797860) (lf 48933166964805) (lf 48933166964805)) (lf 138554908508340) (lf 102265185058846)) (node (node (lf 11611185293) (lf 738668411462385678) (lf 11611185293) (lf 11611185293)) (node (lf 14027448521) (lf 1098976173398474802) (lf 14027448521) (lf 14027448521)) (lf 140204310388927) (lf 8043699252721969889338)) (node (node (lf 16443187381) (lf 6125057707475405668378) (lf 16443187381) (lf 16443187381)) (node (lf 1126021967399051418) (lf 137447141359686) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3359023) (lf 1098966830100152346))) (node (node (node (lf 1491102) (lf 1157560359734657128) (lf 1491102) (lf 1491102)) (node (lf 4228341791) (lf 8781397866791225835556) (lf 4228341791) (lf 4228341791)) (lf 68727060930637) (lf 3309935)) (node (node (lf 99517413531813) (lf 1098955282677530636) (lf 99517413531813) (lf 99517413531813)) (node (lf 58829979639883) (lf 91264431718438) (lf 58829979639883) (lf 58829979639883)) (lf 1144050661371592886) (lf 112162400469046)) (node (node (lf 16040583343) (lf 801718803561332750) (lf 16040583343) (lf 16040583343)) (node (lf 51132995625029) (lf 8781695112063214223410) (lf 51132995625029) (lf 51132995625029)) (lf 3227907) (lf 8855401038958056620110)) (node (node (lf 135802102669479) (lf 747682206042079258) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 127550328815690) (lf 14832803997) (lf 14832803997)) (lf 3522881) (lf 91264028819489))))) (node (node (node (node (node (lf 286731) (lf 91264431472673) (lf 286731) (lf 286731)) (node (lf 16577388723) (lf 9076545766473557393434) (lf 16577388723) (lf 16577388723)) (node (lf 6376087631) (lf 137447141425226) (lf 6376087631) (lf 6376087631)) (lf 3260741)) (node (node (lf 1261056277933719577) (lf 1157562559160598638) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8523341855) (lf 801730898323456036) (lf 8523341855) (lf 8523341855)) (lf 13429788193594314407980) (lf 3539313)) (node (node (lf 1368103) (lf 1044912086343794700) (lf 1368103) (lf 1368103)) (node (lf 12175256455500821782538) (lf 1107976775717650470) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 113643749955257345633878072) (lf 927843783054671907)) (node (node (lf 3288719405) (lf 801718806245687310) (lf 3288719405) (lf 3288719405)) (node (lf 134155184308437) (lf 1107983372787744818) (lf 134155184308437) (lf 134155184308437)) (lf 3318163) (lf 9150566958536455831630))) (node (node (node (lf 5033385995) (lf 97865192489010) (lf 5033385995) (lf 5033385995)) (node (lf 12416622761) (lf 1071941381092048922) (lf 12416622761) (lf 12416622761)) (node (lf 1827037) (lf 127550597431378) (lf 1827037) (lf 1827037)) (lf 3391821)) (node (node (lf 981886983952629915) (lf 693631312992616460) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564849) (lf 90164920107044) (lf 1564849) (lf 1564849)) (lf 139654084813006) (lf 3187075)) (node (node (lf 11342766245) (lf 1044912086612508684) (lf 11342766245) (lf 11342766245)) (node (lf 13960323212) (lf 1125991174495617062) (lf 13960323212) (lf 13960323212)) (lf 69827243499579) (lf 136354072559706)) (node (node (lf 16174686353) (lf 78072573902862) (lf 16174686353) (lf 16174686353)) (node (lf 8120901705) (lf 135247849668676) (lf 8120901705) (lf 8120901705)) (lf 3424537) (lf 725164211931660302))) (node (node (node (lf 43432789811215) (lf 5503500321) (lf 43432789811215) (lf 43432789811215)) (node (lf 16845873339) (lf 1107970178647932954) (lf 16845873339) (lf 16845873339)) (node (lf 23757406242) (lf 1126030756914511980) (lf 23757406242) (lf 23757406242)) (lf 3539291)) (node (node (lf 10551960982613844549658) (lf 9224110704167666089996) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1459212463857270853) (lf 1071946878650302500) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 2007157) (lf 927820693310300176)) (node (node (lf 12483674284) (lf 8781343811501069385742) (lf 12483674284) (lf 12483674284)) (node (lf 130856783577295) (lf 97862038356018) (lf 130856783577295) (lf 130856783577295)) (lf 9445872513900345000124) (lf 7896134300734210031662)) (node (node (lf 11363716799950966136868) (lf 1107963581578231822) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 67626341195851) (lf 137447141638212) (lf 67626341195851) (lf 67626341195851)) (lf 3260709) (lf 88521021358106))) (node (node (node (lf 11879456911) (lf 141303753916490) (lf 11879456911) (lf 11879456911)) (node (lf 12685107381) (lf 1125984577426128922) (lf 12685107381) (lf 12685107381)) (lf 7449976939) (lf 3211625)) (node (node (lf 1319057) (lf 8560090967907697573900) (lf 1319057) (lf 1319057)) (node (lf 12101532535098593321030) (lf 801731997700866086) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 66528440148023) (lf 119858042454056)) (node (node (lf 61026049777679) (lf 6567788565847425204238) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948553) (lf 97863783235634) (lf 16174948553) (lf 16174948553)) (lf 1056893) (lf 9298086856935755857978)) (node (node (lf 9002857885867424759972) (lf 738675006787321882) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389369947) (lf 135247849734214) (lf 8389369947) (lf 8389369947)) (lf 3326259) (lf 1125984577896005658)))) (node (node (node (node (lf 4630814725) (lf 91264968343585) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651925158) (lf 801725401033752602) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523603999) (lf 1108013059601662026) (lf 8523603999) (lf 8523603999)) (lf 3211591)) (node (node (lf 50029859676187) (lf 6124958620587021942796) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325179) (lf 8781451909986754379812) (lf 17114325179) (lf 17114325179)) (lf 69826572574827) (lf 3211639)) (node (node (lf 1324087980348203042) (lf 1107962482066505740) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1679437) (lf 1044926379994955814) (lf 1679437) (lf 1679437)) (lf 136905775456441) (lf 119860189937736)) (node (node (lf 3288670225) (lf 9224173755661961019406) (lf 3288670225) (lf 3288670225)) (node (lf 52232641470535) (lf 5503500356) (lf 52232641470535) (lf 52232641470535)) (lf 3482023) (lf 9150566962934502342742))) (node (node (node (lf 81000833945388945089052676) (lf 141299190153266) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1531963) (lf 84667361968154) (lf 1531963) (lf 1531963)) (node (lf 1826977) (lf 135247849947218) (lf 1826977) (lf 1826977)) (lf 3162451)) (node (node (lf 10478164998020239958042) (lf 9002704739286475030540) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548449) (lf 1098968476817080356) (lf 1548449) (lf 1548449)) (lf 1974385) (lf 3309947)) (node (node (lf 128105521160359) (lf 1107962482066817036) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028331806795) (lf 1125991174495682598) (lf 61028331806795) (lf 61028331806795)) (lf 13946306040904549089338) (lf 139654889193596)) (node (node (lf 1378133375302656034) (lf 1125977980356050958) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14564384969) (lf 130849266352196) (lf 14564384969) (lf 14564384969)) (lf 3293467) (lf 78073983172622))) (node (node (node (lf 9961593105863934074890) (lf 141302814277702) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16845889723) (lf 1071941381092163610) (lf 16845889723) (lf 16845889723)) (lf 66527500509225) (lf 3440993)) (node (node (lf 14966579355) (lf 747674508923813900) (lf 14966579355) (lf 14966579355)) (node (lf 47834058006599) (lf 8781695104366632828964) (lf 47834058006599) (lf 47834058006599)) (lf 1675407239156768820) (lf 102258473984024)) (node (node (lf 1417261) (lf 6125057700878335901710) (lf 1417261) (lf 1417261)) (node (lf 130856783569038) (lf 1107983372787417138) (lf 130856783569038) (lf 130856783569038)) (lf 69827243729007) (lf 9372062977818008420398)) (node (node (lf 12685058227) (lf 1071934784022609934) (lf 12685058227) (lf 12685058227)) (node (lf 67626072694811) (lf 1126035154961088580) (lf 67626072694811) (lf 67626072694811)) (lf 3211559) (lf 141297579540506))) (node (node (node (lf 7674638256168252850316) (lf 130849266352161) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058221) (lf 9224480007033692536858) (lf 12685058221) (lf 12685058221)) (lf 7449960523) (lf 3195245)) (node (node (lf 1351717) (lf 9224173754562449391628) (lf 1351717) (lf 1351717)) (node (lf 127557846040777) (lf 8560090982201348735014) (lf 127557846040777) (lf 127557846040777)) (lf 1684415537855774774) (lf 136350985551916)) (node (node (lf 16040468655) (lf 747675608972312590) (lf 16040468655) (lf 16040468655)) (node (lf 1522266157846528083) (lf 1125997771565383730) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2105597) (lf 9298122885732774887482)) (node (node (lf 34638307680295) (lf 9002749782979330211866) (lf 34638307680295) (lf 34638307680295)) (node (lf 8389369885) (lf 134148204101702) (lf 8389369885) (lf 8389369885)) (lf 3440955) (lf 801730902282879012)))) (node (node (node (node (lf 13423149200) (lf 1157552658723962918) (lf 13423149200) (lf 13423149200)) (node (lf 3825639449) (lf 8781451904489196240922) (lf 3825639449) (lf 3825639449)) (node (lf 14967070879) (lf 135247849947210) (lf 14967070879) (lf 14967070879)) (lf 3342663)) (node (node (lf 10404369013426501156891) (lf 639588117866725388) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12819226783) (lf 90164920090660) (lf 12819226783) (lf 12819226783)) (lf 62129856700463) (lf 3342711)) (node (node (lf 12215189671) (lf 76973062307852) (lf 12215189671) (lf 12215189671)) (node (lf 59929625469003) (lf 1107976775717666854) (lf 59929625469003) (lf 59929625469003)) (lf 9445854497302812229816) (lf 981897974504865827)) (node (node (lf 11879702697) (lf 1044913185855406094) (lf 11879702697) (lf 11879702697)) (node (lf 16577667287) (lf 134148203790404) (lf 16577667287) (lf 16577667287)) (lf 3244301) (lf 9372062999808240975958))) (node (node (node (lf 112710479126669) (lf 1157562555134066738) (lf 112710479126669) (lf 112710479126669)) (node (lf 67623924949019) (lf 1098962979258941466) (lf 67623924949019) (lf 67623924949019)) (node (lf 1810593) (lf 1126030756914511954) (lf 1810593) (lf 1810593)) (lf 3293523)) (node (node (lf 12684861595) (lf 738667309400621068) (lf 12684861595) (lf 12684861595)) (node (lf 2105529) (lf 1044925280483360804) (lf 2105529) (lf 2105529)) (lf 111225898279994892218925104) (lf 3506557)) (node (node (lf 12416524453) (lf 6125012664882062114830) (lf 12416524453) (lf 12416524453)) (node (lf 61028197556295) (lf 1098969576329019430) (lf 61028197556295) (lf 61028197556295)) (lf 1144052860663316666) (lf 1135019264605519896)) (node (node (lf 102266796671155) (lf 1071934784022331406) (lf 102266796671155) (lf 102266796671155)) (node (lf 16711885001) (lf 127550597431364) (lf 16711885001) (lf 16711885001)) (lf 3490077) (lf 1157555955648282638))) (node (node (node (lf 95668115996815) (lf 141303753916486) (lf 95668115996815) (lf 95668115996815)) (node (lf 16845856923) (lf 1044919783193903130) (lf 16845856923) (lf 16845856923)) (lf 1621361843598065704) (lf 3539297)) (node (node (lf 8191210140627843104910) (lf 8781397853597086302220) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179226167328839) (lf 1107975676206350372) (lf 179226167328839) (lf 179226167328839)) (lf 138555110105300) (lf 102265050841116)) (node (node (lf 11879686309) (lf 738668409180684302) (lf 11879686309) (lf 11879686309)) (node (lf 7583965261) (lf 1044932977064722482) (lf 7583965261) (lf 7583965261)) (lf 140204578889967) (lf 9298122883533751631926)) (node (node (lf 16443154611) (lf 9224443971639603740686) (lf 16443154611) (lf 16443154611)) (node (lf 138003676356763) (lf 130849266286662) (lf 138003676356763) (lf 138003676356763)) (lf 3522857) (lf 88521021685786))) (node (node (node (lf 1736884) (lf 141304022384722) (lf 1736884) (lf 1736884)) (node (lf 16980091053) (lf 747687703063347236) (lf 16980091053) (lf 16980091053)) (lf 68726792478797) (lf 3211631)) (node (node (lf 10773096719422698307588) (lf 1044912086343778316) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 58829979623499) (lf 9076599816266155704358) (lf 58829979623499) (lf 58829979623499)) (lf 139654621749430) (lf 112162266251316)) (node (node (lf 11745419407) (lf 9002758783581515202574) (lf 11745419407) (lf 11745419407)) (node (lf 1744981) (lf 1107983372787531826) (lf 1744981) (lf 1744981)) (lf 3187075) (lf 9371927876426256826426)) (node (node (lf 12416639155) (lf 747682205102555162) (lf 12416639155) (lf 12416639155)) (node (lf 14832853149) (lf 1126030756914511942) (lf 14832853149) (lf 14832853149)) (lf 3408193) (lf 90165456699425)))) (node (node (node (node (lf 1812045835) (lf 1157559255793827878) (lf 1812045835) (lf 1812045835)) (node (lf 8120639513) (lf 84667361951770) (lf 8120639513) (lf 8120639513)) (node (lf 14966972575) (lf 1126030756914511946) (lf 14966972575) (lf 14966972575)) (lf 3244363)) (node (node (lf 120407194837147) (lf 9002650696090946486284) (lf 120407194837147) (lf 120407194837147)) (node (lf 401441) (lf 1071946878650187812) (lf 401441) (lf 401441)) (lf 13503521126143666798638) (lf 3449251)) (node (node (lf 57727112241189) (lf 1125976880844455948) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 91266713468966) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69827377979451) (lf 1144027563506122787)) (node (node (lf 11879686289) (lf 1107963581578117134) (lf 11879686289) (lf 11879686289)) (node (lf 5973401673) (lf 127550328750148) (lf 5973401673) (lf 5973401673)) (lf 3293455) (lf 725164211797442572))) (node (node (node (lf 112161729937549) (lf 8657928260) (lf 112161729937549) (lf 112161729937549)) (node (lf 11585104751532957909018) (lf 1044919782925221914) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2105553) (lf 1108013059601694824) (lf 2105553) (lf 2105553)) (lf 3359063)) (node (node (lf 14832345229) (lf 738667311950757900) (lf 14832345229) (lf 14832345229)) (node (lf 46734412161093) (lf 1107975676206071844) (lf 46734412161093) (lf 46734412161093)) (lf 1153054011731804336) (lf 9663963152)) (node (node (lf 15637881001) (lf 693632412906897422) (lf 15637881001) (lf 15637881001)) (node (lf 61028197523471) (lf 9076870032243798425638) (lf 61028197523471) (lf 61028197523471)) (lf 68727732084845) (lf 9371909852132142661672)) (node (node (lf 1482805) (lf 1044913185855520782) (lf 1482805) (lf 1482805)) (node (lf 51133398212635) (lf 1126027458379579460) (lf 51133398212635) (lf 51133398212635)) (lf 3522847) (lf 738678859909857306))) (node (node (node (lf 113261375897743) (lf 130849266286625) (lf 113261375897743) (lf 113261375897743)) (node (lf 4094124061) (lf 9224416956638909235226) (lf 4094124061) (lf 4094124061)) (lf 136355549880488) (lf 3260771)) (node (node (lf 270361) (lf 801717704049704972) (lf 270361) (lf 270361)) (node (lf 57729259987013) (lf 9224443983734231646244) (lf 57729259987013) (lf 57729259987013)) (lf 1135043461982617780) (lf 927828389891694622)) (node (node (lf 12684992653) (lf 8781388847497343172622) (lf 12684992653) (lf 12684992653)) (node (lf 16174948559) (lf 1107983372787433522) (lf 16174948559) (lf 16174948559)) (lf 9445881521099733975230) (lf 9298077849736501100602)) (node (node (lf 12685058213) (lf 6567779565245240213530) (lf 12685058213) (lf 12685058213)) (node (lf 137453719216282) (lf 127550328815686) (lf 137453719216282) (lf 137453719216282)) (lf 3162419) (lf 1098962980131733530))) (node (node (node (lf 1753246) (lf 1157562558757945448) (lf 1753246) (lf 1753246)) (node (lf 8523341883) (lf 9002758795676143108132) (lf 8523341883) (lf 8523341883)) (lf 68727060930605) (lf 3342703)) (node (node (lf 98967590600869) (lf 1107962482066489356) (lf 98967590600869) (lf 98967590600869)) (node (lf 50033081278475) (lf 91264968589350) (lf 50033081278475) (lf 50033081278475)) (lf 139654554370230) (lf 927841584031383587)) (node (node (lf 16040452239) (lf 801718803695550478) (lf 16040452239) (lf 16040452239)) (node (lf 64327672045651) (lf 9003056040948131495986) (lf 64327672045651) (lf 64327672045651)) (lf 3252619) (lf 9150548944137946316878)) (node (node (lf 16577405111) (lf 8560036932408750424090) (lf 16577405111) (lf 16577405111)) (node (lf 14832738461) (lf 7248429130) (lf 14832738461) (lf 14832738461)) (lf 3547567) (lf 91268122705958))))) (node (node (node (node (node (lf 141839281766404) (lf 91270270238758) (lf 141839281766404) (lf 141839281766404)) (node (lf 12819292327) (lf 9224119719063502241818) (lf 12819292327) (lf 12819292327)) (node (lf 6376054863) (lf 127550597431370) (lf 6376054863) (lf 6376054863)) (lf 3293509)) (node (node (lf 1261056277933719577) (lf 1157562559697469558) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12819325111) (lf 801730898591891492) (lf 12819325111) (lf 12819325111)) (lf 13429734148749316948012) (lf 3178869)) (node (node (lf 30239724216359) (lf 76973062275084) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328513094859710474) (lf 1125991174495567910) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 136905775554793) (lf 119859250413626)) (node (node (lf 3288719401) (lf 8781451897892126474254) (lf 3288719401) (lf 3288719401)) (node (lf 1761367) (lf 1125997771565662258) (lf 1761367) (lf 1761367)) (lf 3326211) (lf 9298140911126400680014))) (node (node (node (lf 1155085) (lf 141299190120498) (lf 1155085) (lf 1155085)) (node (lf 16711622837) (lf 1098962979258925082) (lf 16711622837) (lf 16711622837)) (node (lf 1827033) (lf 1071984262045827154) (lf 1827033) (lf 1827033)) (lf 3457357)) (node (node (lf 119859250954395) (lf 693631313126834188) (lf 119859250954395) (lf 119859250954395)) (node (lf 1564833) (lf 90165456977956) (lf 1564833) (lf 1564833)) (lf 139654084812974) (lf 3219847)) (node (node (lf 11879653543) (lf 8781695091172493295628) (lf 11879653543) (lf 11879653543)) (node (lf 14765629580) (lf 91266713534502) (lf 14765629580) (lf 14765629580)) (lf 13946306041455445885018) (lf 138553095848026)) (node (node (lf 1466419) (lf 1071934784022298638) (lf 1466419) (lf 1466419)) (node (lf 5973286937) (lf 137447141359684) (lf 5973286937) (lf 5973286937)) (lf 3490073) (lf 801729253887852558))) (node (node (node (lf 43433863553039) (lf 10805198918) (lf 43433863553039) (lf 43433863553039)) (node (lf 138001394393243) (lf 1125984577425850394) (lf 138001394393243) (lf 138001394393243)) (node (lf 1908841) (lf 1126034055449444460) (lf 1908841) (lf 1908841)) (lf 3318163)) (node (node (lf 10551960982613844549646) (lf 6567788564747913576460) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1459208065542299652) (lf 1107975676206137380) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 68727597867061) (lf 11274616856)) (node (node (lf 1425580) (lf 9002704740385986658318) (lf 1425580) (lf 1425580)) (node (lf 122059751022734) (lf 1044932977064706098) (lf 122059751022734) (lf 122059751022734)) (lf 1153060609606779068) (lf 8043708253324154880046)) (node (node (lf 101716973740197) (lf 1125977980356149262) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232909840411) (lf 1099009158747635780) (lf 52232909840411) (lf 52232909840411)) (lf 3309861) (lf 84667361665050))) (node (node (node (lf 14026940559) (lf 141304022384714) (lf 14026940559) (lf 14026940559)) (node (lf 12685107373) (lf 9224443978236673507354) (lf 12685107373) (lf 12685107373)) (lf 8255283307) (lf 3309929)) (node (node (lf 303139) (lf 801717706734059532) (lf 303139) (lf 303139)) (node (lf 12101532535098593321028) (lf 801731997835083814) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 69826975031351) (lf 136350717116456)) (node (node (lf 11142328850567662002190) (lf 747675608032788494) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 14027399313) (lf 1071954575231631410) (lf 14027399313) (lf 14027399313)) (lf 1056889) (lf 9371873833230728282170)) (node (node (lf 1499191) (lf 8560027925209495666714) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 137447141425222) (lf 6241869853) (lf 6241869853)) (lf 3424565) (lf 1157562553523453978)))) (node (node (node (node (lf 13490266257) (lf 91270270304294) (lf 13490266257) (lf 13490266257)) (node (lf 1515577) (lf 801725401570623514) (lf 1515577) (lf 1515577)) (node (lf 14967070935) (lf 1126027458379579466) (lf 14967070935) (lf 14967070935)) (lf 3227975)) (node (node (lf 50031738724379) (lf 6567680478356856487948) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292335) (lf 9076599815166644076580) (lf 12819292335) (lf 12819292335)) (lf 62129856929871) (lf 3252619)) (node (node (lf 100617059377319) (lf 1125976880844423180) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162635) (lf 91266713436198) (lf 59928820162635) (lf 59928820162635)) (lf 136905775325369) (lf 119860458373196)) (node (node (lf 7583703081) (lf 78070023749646) (lf 7583703081) (lf 7583703081)) (node (lf 65426781003847) (lf 127550328717380) (lf 65426781003847) (lf 65426781003847)) (lf 3514795) (lf 9298140915524447191126))) (node (node (node (lf 81000834017446539126980612) (lf 141299190218802) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33539064487963) (lf 84667898839066) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810649) (lf 137447141638226) (lf 1810649) (lf 1810649)) (lf 3195219)) (node (node (lf 85837127663781805736280076) (lf 9076491715581447454732) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105533) (lf 1107975676206039076) (lf 2105533) (lf 2105533)) (lf 62129856946281) (lf 3391869)) (node (node (lf 15637749927) (lf 1125976880844734476) (lf 15637749927) (lf 15637749927)) (node (lf 44535523139599) (lf 1044926380263669798) (lf 44535523139599) (lf 44535523139599)) (lf 140204578660539) (lf 7526974222785304559632)) (node (node (lf 1378133375436873762) (lf 78070829105166) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16711885015) (lf 134148203888708) (lf 16711885015) (lf 16711885015)) (lf 3326235) (lf 78073983189006))) (node (node (node (lf 9961593105864873598986) (lf 8657928262) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12550824091) (lf 1098962979259039770) (lf 12550824091) (lf 12550824091)) (lf 1621361844068098120) (lf 3473761)) (node (node (lf 122606218076303) (lf 747674509460684812) (lf 122606218076303) (lf 122606218076303)) (node (lf 1468220762757857351) (lf 9224416962136467374116) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1675405039931916340) (lf 13690830872)) (node (node (lf 26941055082509) (lf 6567779558648170446862) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465229) (lf 1125997771565334578) (lf 5436465229) (lf 5436465229)) (lf 69826975227999) (lf 7896134305132256542774)) (node (node (lf 134702859460787) (lf 1098956382189486094) (lf 134702859460787) (lf 134702859460787)) (node (lf 67626072629275) (lf 5503533126) (lf 67626072629275) (lf 67626072629275)) (lf 3227943) (lf 88521021472794))) (node (node (node (lf 1474716) (lf 130850541650002) (lf 1474716) (lf 1474716)) (node (lf 12685058205) (lf 6567788577942053109796) (lf 12685058205) (lf 12685058205)) (lf 8255266891) (lf 3244397)) (node (node (lf 29140078370853) (lf 76970512121868) (lf 29140078370853) (lf 29140078370853)) (node (lf 50033081294923) (lf 801732000385220646) (lf 50033081294923) (lf 50033081294923)) (lf 136905775308983) (lf 112161863598126)) (node (node (lf 131403519221927) (lf 8560036925811680657422) (lf 131403519221927) (lf 131403519221927)) (node (lf 185823237144659) (lf 1044932977064820786) (lf 185823237144659) (lf 185823237144659)) (lf 2105593) (lf 9371909862027747311674)) (node (node (lf 65424633258023) (lf 9076536759274302636058) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832853205) (lf 135247849947206) (lf 14832853205) (lf 14832853205)) (lf 3506491) (lf 90164517175329)))) (node (node (node (node (lf 1638568) (lf 91266713174049) (lf 1638568) (lf 1638568)) (node (lf 8120639541) (lf 9076599809669085937690) (lf 8120639541) (lf 8120639541)) (node (lf 14967038159) (lf 137447141638218) (lf 14967038159) (lf 14967038159)) (lf 3457353)) (node (node (lf 10404369013426366930954) (lf 639588118403596300) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 17114325167) (lf 90165456961572) (lf 17114325167) (lf 17114325167)) (lf 69826438324303) (lf 3375481)) (node (node (lf 12215238823) (lf 1071933684510703628) (lf 12215238823) (lf 12215238823)) (node (lf 59928551710733) (lf 1125991174495584294) (lf 59928551710733) (lf 59928551710733)) (lf 9445854496202495295672) (lf 119860592590926)) (node (node (lf 11879702673) (lf 78072573886478) (lf 11879702673) (lf 11879702673)) (node (lf 16577716439) (lf 135247849635908) (lf 16577716439) (lf 16577716439)) (lf 3326221) (lf 9298239996915272777818))) (node (node (node (lf 112711552966797) (lf 4698177569) (lf 112711552966797) (lf 112711552966797)) (node (lf 11584834534455804051482) (lf 1107970178647900186) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1777873) (lf 1108019656671526994) (lf 1777873) (lf 1777873)) (lf 3342675)) (node (node (lf 14832345243) (lf 738667309669056524) (lf 14832345243) (lf 14832345243)) (node (lf 1450145) (lf 90167201841188) (lf 1450145) (lf 1450145)) (lf 132507192074449) (lf 3359103)) (node (node (lf 128105521160357) (lf 6567734522651896659982) (lf 128105521160357) (lf 128105521160357)) (node (lf 43435743043599) (lf 1107976775717978150) (lf 43435743043599) (lf 43435743043599)) (lf 138555311210682) (lf 9298077833243826683932)) (node (node (lf 12215287987) (lf 1098956382189207566) (lf 12215287987) (lf 12215287987)) (node (lf 1794139) (lf 1071984262045827140) (lf 1794139) (lf 1794139)) (lf 3359007) (lf 1107963582316724238))) (node (node (node (lf 113260302041231) (lf 141304022384710) (lf 113260302041231) (lf 113260302041231)) (node (lf 9224227824150620029082) (lf 8781695098869074690074) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 136905372803273) (lf 3162467)) (node (node (lf 1318945) (lf 9002758782482003574796) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 1125990074984267812) (lf 1646665) (lf 1646665)) (lf 138555110105268) (lf 119857237147676)) (node (node (lf 11879686285) (lf 738668409717555214) (lf 11879686285) (lf 11879686285)) (node (lf 7583965257) (lf 97863783202866) (lf 7583965257) (lf 7583965257)) (lf 140204578889919) (lf 9150566945342316298294)) (node (node (lf 12416622757) (lf 9076897040647423164430) (lf 12416622757) (lf 12416622757)) (node (lf 137453853442267) (lf 134148203823174) (lf 137453853442267) (lf 137453853442267)) (lf 3440941) (lf 1157555956453589018))) (node (node (node (lf 14228553884) (lf 141302814310504) (lf 14228553884) (lf 14228553884)) (node (lf 16980091037) (lf 747687703600218148) (lf 16980091037) (lf 16980091037)) (lf 68726792478765) (lf 3244399)) (node (node (lf 10773132748219717271556) (lf 76973062258700) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 50032947060747) (lf 9224173768856100552742) (lf 50032947060747) (lf 50032947060747)) (lf 1144050661371592886) (lf 119858847760436)) (node (node (lf 16040452263) (lf 9076545759876487626766) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369477) (lf 1125997771565449266) (lf 48933972369477) (lf 48933972369477)) (lf 3195139) (lf 9371927886321861476428)) (node (node (lf 135802102669491) (lf 747682205236772890) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832804045) (lf 1108019656671526982) (lf 14832804045) (lf 14832804045)) (lf 3440961) (lf 801732003941990438)))) (node (node (node (node (lf 5033271307) (lf 1157560355305472038) (lf 5033271307) (lf 5033271307)) (node (lf 12416639157) (lf 84667898822682) (lf 12416639157) (lf 12416639157)) (node (lf 17114587295) (lf 1108019656671526986) (lf 17114587295) (lf 17114587295)) (lf 3260747)) (node (node (lf 120409073901723) (lf 9076437672385918910476) (lf 120409073901723) (lf 120409073901723)) (node (lf 96718788214909369626001440) (lf 1098968476817063972) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 13503584177088541343790) (lf 3473785)) (node (node (lf 10920940896786848227364) (lf 1044912086343893004) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 100344827939109294114897932) (lf 1071947978161864742) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68727732002907) (lf 139651802185806)) (node (node (lf 16174686381) (lf 1125977980356034574) (lf 16174686381) (lf 16174686381)) (node (lf 8120901719) (lf 7248363588) (lf 8120901719) (lf 8120901719)) (lf 3326223) (lf 801729253753634828))) (node (node (node (lf 112161730035853) (lf 4966629409) (lf 112161730035853) (lf 112161730035853)) (node (lf 12685107379) (lf 84669643702298) (lf 12685107379) (lf 12685107379)) (node (lf 1712289) (lf 1126027458379612264) (lf 1712289) (lf 1712289)) (lf 3424599)) (node (node (lf 8117414157133615939724) (lf 8781388846397831544844) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 42336097181701) (lf 1125990074983989284) (lf 42336097181701) (lf 42336097181701)) (lf 1153054011731607728) (lf 10469269532)) (node (node (lf 8560118009301034123428) (lf 693632413443768334) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100949364644900102929465358) (lf 9224443984833743274022) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 114852675792889672658288700) (lf 7896134299634698403884)) (node (node (lf 33538661834789) (lf 78072574001166) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232909905995) (lf 130849266565188) (lf 52232909905995) (lf 52232909905995)) (lf 3178789) (lf 747686059164614682))) (node (node (node (lf 1187857) (lf 141303216980042) (lf 1187857) (lf 1187857)) (node (lf 4094074925) (lf 1071941381092376602) (lf 4094074925) (lf 4094074925)) (lf 131957033337000) (lf 3309923)) (node (node (lf 270353) (lf 801717704183922700) (lf 270353) (lf 270353)) (node (lf 57729796874311) (lf 9076897052742051069988) (lf 57729796874311) (lf 57729796874311)) (lf 2023543) (lf 119857371365406)) (node (node (lf 846773498580074636) (lf 9002749776382260445198) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448465) (lf 1125997771565350962) (lf 14027448465) (lf 14027448465)) (lf 9445881521099197104318) (lf 9371864826031473524794)) (node (node (lf 134702859460773) (lf 738675005847797786) (lf 134702859460773) (lf 134702859460773)) (node (lf 137453853434010) (lf 7248429126) (lf 137453853434010) (lf 137453853434010)) (lf 3195187) (lf 1157560354500165658))) (node (node (node (lf 14362787998) (lf 130850541650028) (lf 14362787998) (lf 14362787998)) (node (lf 4228309039) (lf 9076545771971115532324) (lf 4228309039) (lf 4228309039)) (lf 62129722466349) (lf 3457393)) (node (node (lf 11544101029) (lf 1125976880844406796) (lf 11544101029) (lf 11544101029)) (node (lf 58829174300683) (lf 91266713419814) (lf 58829174300683) (lf 58829174300683)) (lf 2039929) (lf 119858981978166)) (node (node (lf 131403384938639) (lf 801718803963985934) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158341) (lf 9076843017243103920178) (lf 64327135158341) (lf 64327135158341)) (lf 3260675) (lf 9298122896727891165262)) (node (node (lf 12819292339) (lf 747682207786909722) (lf 12819292339) (lf 12819292339)) (node (lf 16980353181) (lf 130849266352202) (lf 16980353181) (lf 16980353181)) (lf 3178821) (lf 91264163037217))))))
set_option maxRecDepth 524288 in
private def p24861 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ba67ec6a70c1a0b422dfc44519fa16fa681c0e71a0d1d5e2a6881b106221c442f80e903de1d5a3ccc24f0f2f052c3b281828eb31d6468187d08eb30f341e487cc89cb15bc2b5854d09ca1e623abc7010ade15b41e487590eae14742708c948ee315c42b6863b0f2e14743b84d2985aa1274693860e999f12bc4284779998e31323b7c56d0ad61dfc3c0851b0ef11db66678c4c8ed315b42b587690d661dbc28d876c9a3f347c3074d278d1e19da692c3cb0ef11d1e2b8856b11062194439833507921d1a634cc69198a219a634c88710ea1f9c4338c55879632e23c7cc510c011d1e62a87468ed315b42b5878f0ed115f6296857d0d5122060758c7a8cbb21c4440837308ce19723b9c0e90ae215bc3eb8871046a0f341b987710ee618bc2248c68821b03a4086475585520ad4106856d110a206c441883110e203a40f7838f0e021d5428e8d238a363252690c2a9056a0834429885710aa200c33f88269a3f1a3c33b84a08b07111400385830cbd345e68b84f68e8b15c468f47438ae215ac3a187449a3f15e43a887009a3b05842bc474f8e9e138c3be4d1b89c6325266cc52d19b20dca33fc54d0cfd346606480828e7b15bc2b5863b0f2a112439e4d1783ce31ea68ac60d0ecd344e16a80070c1a1a9c2bb4d118cba0dca64bcc9702151d2e2a684a08e8315bc2b587408e871e04249877a8e831d0c3a584e309c21d023a5c56b0ade1d0c38084e50e95343e064805c9a1b186c25086758d4e19d266ac1ef105d1e3e3c7851d0f211e1e33084448ecf0e1c16a46b38a4a14843594765819202a23b1c4990f1214743c344998ada15ac3b187670a361d9224ac499092a18ea25ac0e919a9063e2b4818f089612d23a6c19d00d91d26637867a8e871d0c3a687488e5b09dc2a344b38ad212ca2a2c36700d9134e26983f90a89169615e8353063d168e21185a5018d021610e83a90846168c042472b8ba6042a341c1750295047e10d811e8b431a0c32985a08d6715b42b5872c8b4f037410e83a9010a169c28245bd8d6a16d632985b48b2316442de463b8ad615c4395458b8d66162c31d41b18362095a31dc63b0701080e2b7856b040613d2684c15b01fd021e06e80868bef17dc14f458f81ba1a842c78d088b4f1a8432985a69a17082c27a45b78b1e037468445a5816219222d1c5a50d3a1932058c6b90b6d021e04385a301611a36353868c8aff15fc00341ab81d206aa684c5a70109341e1658cff01ed31f60ba811298bb317422241c581b607123bbc1e3020519fe0f787008caf195c22245b1888a31f418345a38b621ac42d1458d8b1a19fa3afc75f0a421dda30bc6810c2d17562c885d48e0315ac3804d0598c2182a681c3cf10b134060c8835909691abe35886ae99ff171c303c6470c0d17fe22285ff19fb1a9432b4cfb855e0aa4651825699f3094c0dd4cef80460c1a662c857066a221234dc3730c67001c31986790afd043664b810c8ba7174c66282d28bef1a6c2fb4ced99de02c21c1c42319da0e0a67bc0e304d20a1c15d44c38ae20d942614cf58ae2130a2fac5f5053d33ce257849c99e3164432a469b8b161a6a677c4230b621ac4325403781c60ff401b80be99db192c31cc6b10c7119462c7865108451ade35c86b699d72b241e58abe8b531a3c2d445b3850e052a0e2c0b1038a16cc2f3c69d0bcd33a60eb81230201339e0e881b899cb07440374ce3866e2e322ccc5990d4e186a670c61d0c611ab632386ac99bf013c2cd860e99bb173c2cdc68f0b35336e2aa84fc8aa709440a544098ac610242a94581800202642d585810c3e0c2a66cc63119af1a3c354463d82b600e231ac6b90c79161631a84d10b0a1a2a335c6a50cd515d62ba866b0905335664b810899a719642224cd1879a32e2667ccbd05a1184e323861298ef31dc185457b8af6001a666cc850b95332e06080989993001c2c1c5850b0516262c485d2998f174c16a8cc58b121852661c6a70b3133061ba807699670cdc659457981d215e40864cbf81d215c42b7845b08ba0b5c08c82d1021232f630986470ba132ee060808299730e3c65bc2d506e632d630686a70c5d32ce2348c708c3b1a3c30e4ca38ada15ac651853099630074657c2cb195b17fc2ba85738ae6001a655c15b020532a600680f8991703a464545c98b121722653c2510a653296630862c98bf001c62f80f8994710cc21583d88ea312642498750992303a46484ca183de327e1c78c94993b191c31a465d8cba111264dc44506e2197632e8c998cf218ca64bc4450b9a1a9c32c4c9586e606bc649c6350c8e178a648c1650219323e08e810a991b03a40f78c7b888a31ec0d745798b9a15e42ef81ae835706ac2ef85790b9a042a645c1ef035d322632e8444990f1774642c6a50b7d320e6408c7b088932060e081ac8b271a942c94c7f88d231aa63ecc530c3931ee32e85e18cf2178263cc30918ef001c30e868f0af531d603180588e9b139c3a6478b89ca1e2a639c56f0ada074c26b4c7198ce0c2a637c6470c4131b6188830898d7319c1844c698af217340844c678afa1872632cc5b0c35318e30c8c618d4a17fa62fc5bf0d4a15ca62ec65918b71a9c3064c598fae217c1e588708afb15f462bc65b088931563c484930f05314e347865a98a31a9c2e64c4f804a0cd41854c4d81d20432625c0eb0355) (q (ReplayFast.packedGroup 6 0x1d1c23e84fb0a6213d4279822d076e079c1c3820b0ff2204c3b1c0eb192911f623e82b90eaf15bc2b58d0a8e9f0f2465b472184161d1223ec43308560f5c21e8d49068a138c40d88211026202c1e483350e2d112619e8cb885731d3c27182b90e4210f46a4842b068a15b42b587630c76112423e874384aa14ca23ec2b91a92138c390874f0eae1d8c31d847d106621cc43287b90fbe1cee075846d00460f2c638447d857210f46a4842b068a138c390874f0eae1d8c31d84490ad615b421983d90a6a08b421c839909c2079c23e838f105e2164075846d18f511f62b8856f0efa1d0c3bd810f02821cec23e8876889310e421583990ae215bc443887d10f613843be87430ef61124087873a8ec710f46a4842b068a15b42b584330e7e0f642988761887a10ac1a28867198a1d8a3abc2b90ea6221c3a784e30e4210f46a4842b068a10e41cc87570c7621ec699876309c2043c12787608ec710ac21983d908720e64433887510f634943f34757887210ac1cc843d1a920d140ba855310ce21ec6628d328e9f138c15c87211a9222146a488830ea615b42b58d2d10e21d3c3da8d2b196e0edc6a08c588e9f10f46a4842b068a05d43a2873f0296079c62c822d193d1c8621e8d4908560d1421c82b50552206c40f880b10420cd43a9820d07321386270856f0ad61d3a356c52d0d5a188231dcd2b066a1eca15cc721057210e421583990a32138c6a4843d08660d141eb873d0eae21a43b1854d071e18ec257886a8ec710cc215851907ae219419a871a8eaf10f46a4842b068a146415782a90ede1da4695833504ae1ecc39fc1751a1d1cf6219842b0a320f5c21c83990e7e202c19a876e8e430ae421c842b0732352441888831a4603ac43885190ade15ac219842b07ae217c3b483c9045a1e3468d879085731c8439e82b88ea308040dd474582ea045a39ec43908560e64100808087b710cc215851907ae15ac3b78769066a093c43287590a9a1e4215cc43908560e6427182b9056a205440f873f0a9a0f6c39e8501027e31cc40e4721887210ac1cc8d491a461c821edc5190ade15b42b5843308561e4c3ca851d0a361dac3c6824f07b51c866a488710a3210cc21583d70e3f217c1e487208e031c0444285710ade10f4215834510ce1d446628d348cbb09540a5457d88d615342be457988d611bc42f44e38af2138c42b8ca304aa13ea271c579087a35242158345020a10cc27184fb10ea0f5c433888508da1acc43e87e70796331432e46b385720aa43cb465d8ae215bc2b587890f0a1e0c2248493096913ee2b6856b0a65138e2bc84e30eae03a46a4856f0ad608b467d825510ce221441a8cc508da13ea2bcc5791086212c1e48d49109a10cc215851907ae15c466787228af31d5c271865d0af21836219842b0a320f5c21e8d49068a12646958335105a1ecc3b28433085614641eb856b0eb21f343b8823509221dd224cc4990d661d122bcc42b087a35241a2856f0ad608b43068495066a20b42bc81e709e9183628c82af0552095c116846b01d215bc2b584450cb21a9c3068d3705aa05840b283871a1e345c3d4471b8ada15ac38b871b0a361c7a32ec4e30eae352443c8d4910e2217c1e48831086610ac28c83d7087a0d1432e87451a561ed40a581610eca15bc2b587d70ee608d4698465d9a9221c442f83c9106210cc215851907ae10f41a280e90ade15ac15782a9045a095c38b8d2b0f6a343c0b0857903ce350c32e475789c61d1e2b7856b0f151d162b6856b0ec51d064298855109a215c667854d0c75138e6a48105087a10e417687470e8a1d0421c843d05da04143a384e302951d0608282a9056a083421c842b07320ae43a0474599461d123a3cd49086610ac15c82a90ea60f5c3cc8745886610ac1eb856b0e8a214c42a88570a9a1d643944745886610ac1eb843d068a10e41cc8c690eb21c3438b82cd0e411d0668c818289c7352467d8255045a041421c842b073234843aa82a9056a083421e834509c620d444381ef0e89138e219842b07ae04143aa82a9056a08343a387570e821c0424a8cd509c535262b8856b087a10ac25284a702fa0d1a69ec0eb1a79345662d85de89f731ec22281e70cb213ec3538d149a8f093c6a2c2050375350e1c384fa9a630e1c6984d378ade15ac30685cd05aa34dc6264d4184aa14d266ac38f19a934fe1c380809a7b07040794ca783ce0e1c3bc459f8be2167a2cec6470b391e2e10284f48ea715b42b58ca689c315bc2b584e10f161c02270c4e109ce1d4a69dc3870105333e66788529a6b34d43bc4d37870e079c27b4d3589c21d4a654c5df19151e0616a84eb0c221a4633c86908eff039c65446ab8cf21aaa3b0c5710ade15b42b587610ef61e043be877f0e76112428e887c8e9f1d3c3c04d239a5a220a271c56f0ada15ac3c087110efa1dfc3a18883106221c444284e31a4534ce3a18d37110934c627b81e70af121ee42b8d31110d1cfe69a881e88fb15c42b6877b0efe11f439f4869909a21ec1c788689a5734cc69588529a73093c0dd4d378ada15ac219842b0f021dfc3b7851d07b6093c3b04d3590060e3c4094877889221da699c339067a210a698c38f10e934be215843d00820d2c442885310be34b419b876e9a5b214c1c788709a570cdc42f4c9f906203ac44188531062327c4384d0781d6) (ReplayFast.packedGroup 6 0xb1c41acd0505a120ce05f826f00e920c61fd8269017d20be0cc84be905b0a5406a482785ae117a410c4ff09d5207e19a8306903b0e3c16a481b9a2a312a40ac1e70229204e0f7810a90170d7467a4803865212aa3e8c26d03260aea3c8c5390a660fcc3c847cf8fa21f3c15d47f98a0211523f3c37f09a11f7e0f78c4a8faf0c5c18888dc8f9b0c5c18888c88f77067c25f47b9837a04023b7c1ef021604643b781008f6b04640f3810a8f670e3c16947b18c3a0c223d4c1d3036d1e6609b81d983b204023cbc375076e0dc23cac30708fe12723c9c31105951e46138854887170b6c1c582d28f1b0584626432f865e17e23c5c2e70c2e18823c4c36507620bb23c2c66b0cad1e0e31b867e8efb02cc038477b995a0b1a3bac3370ee7184c16a4771825a07e408a476f837a312a3b5cce106e11da630982d28ec3152c27647598a7612123abc4af08a504a60b7812902251d5605180e301721102358c3cb0d611d4e183874f98c60b1a3a6cc5d0e970cd416a47478652343a3a1cc65061518ae31586208e833174169473d862216c22fac5eb0be91cb663183068e570704625444d89d6113408544e985ba0b4a140c4eb09d2158c14086798cf21542332c66508891ca619b830718ca0b52391c3750e3f0b4c38dccb506dd1c4e0f180748e03178c62546bb8192015235cc5390a6e15642a182ba83bb0774081466f83aa19ba359c54b09551ac61858ce10ca91aa60bf81128d4f09d42a446a586de324c625469d98961a3e64380f88d13180c32684888d0f002407a46818d1a13aa33fc37f06dd19e632886ba890714ec25684828cef02cc01f466f84a606e2332cc9d06dd198e67083088cc30dbc65282ca8cbf0c5c183465b8bca188a32cc1bd01f119561e583728ca70cdc16a458d8b1a1882323c4ed06e617f62a583b70a7117ee1db85fa81bb036c676408581ba02120e2c261038917c60748ca08b4f159c2d345a587d21692282c5670a0902be06d80ae815b036c05645518ac61542281c5670a0503d607380f481f3039c07c40f781ce03da079c0e701e514fe2b2853e896315a425845d98bfa17622ddc6530b75001e2f880068bcb17c42f245af8be216ba2cbc5f10b2d16b632385ac8c571a0431546278d02189a31fc69d0c7d17a634e85e88c871ac432146258d6218922f5c6b10bd5193e33c86888b5719e42d5464d8d1e19ba2cac68f0b29192e35386648c931a94343463b8d4a198a222c65f0889108e32a84228c43193c211460d8c9a108a2fcc64b0845161e3248422853f17e414f40078b0e001a2bbc577000d031606c80c480c3037c030456d81d632020d6c0eb0359042e074810a821303a408440c781b2031a0c7c357031d134e2b684d28ae315b4396456f81ca1d322a2c0e50a8915ae2b48d0080db039403640bf81c602fa260c571098112fe2b884be897b15c425e44bb8ae212ea2a4c56d0a91145e2b785168ac315ac2b045158ade145206ac0e101a9157e2b5855e8abb15ac2ae45478ada151a01bc273006d17ee29d85368be70a7c2118cf10bf5176e05980a68b9b17cc14f4579853e17f42fd44e58192015a271c063007913860748c8e8933018c02a4495871e1d3a1a6c44518a619da1a4c34d08520d22248c025087b0c4463f4439804632ca219c46b0e9510ae1c38d1886971ae42ed41af885606bc2b6856b08660d2c3a183d887b7316c2e0434b835e15b42b58530835f06bc42b884b1a9210f4219842b068a210c1eb83c91a92214c42b85710ad61c6c39484910e450ad6074872a835f0ad43ab81ae855f082c154c12f022906be0d78d4905520d2c44288210f7618ec157434b9a920aa4219842b07ae10f41a282b5069618ec38d42af82ca32fa154c43d1a9210ac1a282b50e8e06bc15782a907b620844338cc5197e05840a58d0f04ad0f6e15a8747087a35242158345035e15c42b782af05520d2c30682570192015c22d800f08b90d2e2bc881b10e2217c07483c906960e1c688434b8ade15ac27942b5856a10ac21e8d49069610e41cc83db0c76125443d8712892b35241ed863b086610ac1eb843d06961c6a1edc43308560f5c21c8399110634bc3da42b59a9210f421582af05520d1415a87450d06080439f8256856b10cc21583d7087a35241a2843907320ad415483db0eaa083424a8821106a221c0f78700892b0aa415a820d0e7a125419a88650cfe20b224ac43908560e6424c8d1919f50f6e219842b07ae352427083db0ec2093c3b243db886610ac1eb843d1a920d1421c83990e7a0f6c23580e9088a196435385cd09c61acc24c8759092a0cd462684e510c9138e32d868f0d52197c323862108d608b412787590a5a15344328c4f0fbd1386219842b07ae10e41cc8d49110a21c4691871e857308b4101c14d029106be27182b9100615bc2b58d0b0cc20ae40d787b1085610f46a4834b0406209c21c8855073203ac429856d0ad6210c695846d0046138422281e70cbe31ec323822d0c4214d41db830a8cc30ae40d787b11a92212c101882701d6214c42b846b088a197c323862110a611ac4218d2b07921da20d7c4e30572200c3a281e70406209c0758d4910a61a0c11681af0bca17c4330844508ca2142101c2b91a92138c401875304061d023b4c023061513ee0ba805c88fb093c0a542b98572138c2b7856d0ad6))) (q (ReplayFast.packedGroup 6 0x13c6021815b028e010c07580e902b6001401586dd15e20ce44b2817909e11b760ad817b09e11b160ad86e089e305240ad8d0909e21b1408146af8d5e14fa221c3c906e1001637180e901d62b9446383130dba001422183070c32164c16b804300062b9c16e8aed027203fc0a6802f00be0052371c04302b600ac370cd0909e2040c0a481470fa21b1613286c48dbb001400184430ea51b3612a85368d8b065415d460f8206089407f45eb83ae16e22ddc0050006110c01784870b2e19ca2dcc135020113c60ad8d09044a040a273c41b01a9130602181dd82b20772193c125064d05fe0bf81168943182c31d8756864f03fc1368100864b05640a4409f864e10c419240438086027c03d411182560442249cd1708a910061e485ec8087039c075802b01d229bc02181750802044c0c782870d05100607580e701d207e4537429f82ea139c341404381d6039c0748a6f0056081c0fc804302ee10ca12cc38f0d61010e07380eb150a253c546833d01d229bc1058a8f00860d2420042398296099c0a3423782d2067c0a340c582ee051a061c243016b02d4050404381ce03ac542894f01d229bc0028443070e08e416a860f0b36349c021816102d205cc0bb810f009e01345468d290942064420682850186039c07589dd0fda1fa40748a6f005603140fc85b90b760aec2f58259048608dc14f86e104321b32021c0e701d62a141c3823905aa184434884f101d229bc0158043094e052c0a3828704ce067c69a404381ce03ac542838704720b54308869109e20d2407580e7129e027c0748a6f0dba1bc438e80430d8a12ac54684930e320da40d284c10beb04bc08944f1870e079c07380eb0a9613c42768a8e8473039c0758a85129e0cdc54340c381ce03ac0748a6f040e07e406182388867063c089423981ce03ac0748a6f022600ac0c740c381ce03ac0748a6f04162a3c0fc8207070e2a144a781e70fda1fa40158005088605840b48177021e0aec5468259067a0b5469487810c1e166c693804f009a10cc0618191152209141a487050dc608e410d85f48dd30ce418545ed861617a667083728b3309140a445358c06187467744e78226051c14381f18442348a0c7cd2d0295027e07580e7031e2a140f8809f01d6039c0748a6f041601e454784018e220e3c54441f181ce03ac01580e914de348468a8a8d129e0ce4543409f81ce03ac01580e914de348468a8a8d129e03040f883b7013e05845438005088609e619c823d86161664027409f813e052a0f8c401013e039c075802b01d229bc6908d15151a253c5438339031e1c1438a86fd029609e407380eb005603a45378d211a2a2a344a78a870672027c0608005088605840b48173105a013c044859d0cf612842a58525152208f429a85ed029209d42f482bb041e07c20c7c0e701d600ac0748a6f1a4234541a4409f81ce03ac54380eb01ce0a2c690818f0802035412a8a91013e00ac0748a6f1a2a2a344a7833915120f241a487148803039c075802b01d229bc6908d15151a253c20e841b083e2a1c19c871d0e221bf427384fd151d063e07380eb005603a45378d211a2a2a344a780c10fda1fa400284431a66058408781411a6e100420e841b082a2a1c5428339009e1b8c37487150e22166c661859d0c1e186c33d82d119de1e5424e839d06aa0f8c2c6818e9a6f05a4145882d048634d60fc82ba9a67051c14580e701d600ac0748d3314dd34560bb8d150516051c08b8d33822607e46914d3182e6050a697c15d0291348607580e701d229bc34180e701d603a45378d2102560a2c07380eb005603a45378d2102ea34b60a38d238336099c15d4d2181d6039c0748c7d14dd33962d981108d8305540a346bf81ca1afa015c02b1a411afe09280108d7b03940708d2a805710ec071843500561af4691806f03aa0e1235ec0e501c603ac35e863d0f3d1af60718ce486473494165402b804e0394071843f086a1af435f832300561b02695c17500a9349665283709a4703ac07387ea9a43038c0384d1b85ba114c1688d178c26199a68ac177029512ee1b284ba9a2315542794d0b88de0f3c1854c73801a31ca680c3ad010133f605d806e8fa3051c1448148835f06bc3e846b9835e1ae23aac1af0ea933de0d78cf6888306bc22042bb835e0aea167c38f059d33ee273837299e308b40a54ced8036332266cc00d059233fc07b4cd582320402667c14d028d32d665a82ca998b334c32587568aa31adc2a84cbf80c6004a35ac255029116d635a80ad8b6a02b265ac0e70bfd325e0748c96996719ac30c4cad990a03da651c3cb06e13286012830a98cf319c1814c9f801a0b1a1a6c34d0865325600682d70591323e1bf82c89903322463dc5e1189531ce1648cff10a931a60b0814698c702cc03b4c5d849e02a262cc54d19b1314e642877e989f11a42d84887824a005a3c2c785091122160f7877891070034165487d823a042243dc12501fd214e42981ac90f316243344877801a1d3a3dcc1190f7121d6073800d10bd21ce38d82d490e333fc07c486b8c260b42434c119029a2152296c6ab0a59219e0b2810890cb0084664485f8bfe0b22357c6af0bf12166075844490af0f241b94855801a03d2246c48d0889214e649837090a31704628810a909b0c1c67e861a9097049408945b78b6e0a7a421c00b05ba) (q (ReplayFast.packedGroup 6 0x199242fc46d08ca26ca0ccc19903050c0e18883028fd307043ef47e3859234143d947db906a0b223eac2c90fa7341416947cf829a31a2156c2dd05591f2627f8d108f8b32142ee856c8dfb336c36f86fd1a211ef61e5802518f10bde17b83708f1f093c0dc476b8ed60c223afc78f0591181623483110ae113463d284d108ef0b2c30486050b92193c23b80f889a311e423a80f90ebe13423d2c00d01ce32243c385710c9e1724268848101f11e766bf878685eb0bd417c86328f37003423c847501f21f9c3afc64f0b891d7616e885e8eb70c444c2473d8e7a11bc23389b28e7b26ec23489d28e730f242378c9a8e6f047416e8cd88e6b162444087339aba3132398c9c708ce26fa397c1e709f11ca60a487d104ad1c6e18688828e23143427a46df82ba166236dc32902c212aa36ac637110d1b4e0ab816d028d18ce31983708d8311b463b40eb81d6320235cc4651ac5022e2b4808a8d3703ac34d463f88da35f231ec0231a5917be0738c828b9f119466245bf88d21cf22dbc3511b0916360758d828b0b04943f44571801a32d212cc02504b115ae01187288a9b006435c40858ace021228ec17319c913ee0b486c0853f0fb46a5417f853e05fa1f3c0e11a290f7e0128d0a87bb05dc25542b7853235d2159c3ff0ae10ab61bf81238f660e3c38d4121822a045c09181210e210a9e13a827b87f2151a12ec2dd193d063611f8d7281af0f7c21283dc815b349c2e740a58416045a046c205036d022e1ac858d0ad501ce0e0858506dd016e2a684ec808f07540dc4045827203fa00cc2030476038407180a501161f543e48469011a016c07280190f7a18f43ce801f00e6035c3f185370a761224336867118a231bc1848307008a1cbc39883e704f602b2022c32901c2011402387a509f6355a06bc0e101c60294045823b011a1f2415982ad056e0a9c38783c90f9d02b612e80ac80e704640728010803308ec07080e3014a022c3ea87c908d2023402d879b01ca035c1568435003215243ed85370fc614f4244875d0e6e1ccc39a86710ce609ec12e86070b921f1464f8855074e063200cc0e101c6029404587c50116038407180a500e614dc3f1823b0faa1f24234808d003216dc244875f0a3614743ad45b781c2038c052808b0faa1f24234808d00e6006424384ad0a6e00ac21682a70abe15742df85b68bd3141c22d45b790aa046421f87d3023a1efc290c177022510fe283845c8033003407286710ce6181c2e482c710aa0b5c08c801880e7038407180a501161f543e48469011a14ec24486710ce6181c2e487c5001a1e4c03980f8847710d421f8320843317a418440ad847602b42f7409188ce3532047c38f1109016e07080e3014a022c046820300b502363e487d506221f1202dc0e101c60294045805b0faa1f24234853b00561e1202dc53701c2038c052808b0fc6016c07080e3014a022c3f18435055a151c15982b7054e1ce43e783c90f91011e0b080e501c20ca4023405b8db6038429086de808f016c02387a481170234070808b0122023c07186d2811b038436d80e30116023436a408b8e0e038431f808b0dbd063610c818d0b6d18fe07186d68c1b183431f8390816302c406346ad88da009411a83cf1a1615343564d8d9afe18541684d8b8326057a6c4c23f02911d0616e87409b0f0024006831e9b0b0e7420384229b0700840034d8182fa052a6bfc0e9000d1ac601286b09afb0ce40b2823c88ef11dc2684c77867231da6bdc623061535e61278ce69aef093c0a44d75883e15726b9c17902d60aea6b8c1b9043e06ea6b7c0f91adb0ae40d641f1850e040c0f881009ad7009419a874b18ca342a6b4c2c705e20b426b3c4650cad359603180109ac7315c6938cf29ac317946af468782a21a1a22cc45905d912962aa84a49abf31346838d5d82c233c262cc46b18b1356e00086e29ab30b5c08c84609aaf04243df4d5585ae004a666cccd01e9354e0de806e9aa30004347c68f0359353e28384d698cf11bc6334d4d8a7a1e126a5c2630a7d352628384609a87053407c407386ea06f40394d41844a087c08a4d3783a2040269ac3cd06e534ce008801706ce15ba696c3371a2534a600b8011075a0d9c2204d21867a0b74168481f88da207a68bc19503321172259c19106b212ca674c4d509b209c411282ba99c3105c1a38437073132ce217843105d932961d68398885310a421382ec910f0f341b8483186de329416444d384e2134a333c6070ccd1c560c982ba81fb081c08b404381660282002c005008603f40158ce90e291fb60ad81488fd300442a288868e0b1c143cac79506720cf45a8479596ce0cdc5ac47538532107c06a471d86ea01d2260c3071966121a07ec00500561c740b48173028203f426082ba81fb010c002812303ae03f238ec043000a33a40a380050056010c0ac815505760a1c08b471980ea20c403747158292052c0ac81550e2305cc15d4705930e25f419a897e800b03ac074800515d11bf611182ba8de30b7416346e386fe0c8a2d9c28f0b651b760cc8cf489e30c4c163400589e203ac07486e3000a05f436e8af08dc703ac074800512ca0cdc57346e187922bda2ddc41b105913c60a380eb01d213c44638aef062e05343708af1000a0ca4573833712ca016402f85bb095a12a2370c0eb01d2001436ec33515cd) (ReplayFast.packedGroup 6 0x190c34c4dbf804637d2681c00b1b7d022e06f808a8c7f008c31f45858562161235ec00d1a0505fe35e817e9cd7018c00a4e6984aa176a732c0a9052a060a434c0c10151138e43484e28357040c0d580fe99eb05b415d423782ee39942aa84a706ba08dc67a46dd823a21421b1c4a509560d8c36e47bb86ca1eea733c021136939962aa83dc9cc70534116814280070f2c23780028e5f0e1c3974e618a0e344272fc46517a539760f18e5b827204026b0c1ef1ac138c671888269cb30e3c28e4e4588da391266ac2dd02451dbe2c4876e90f70e3c66a482798b631441688827021120c61bf871e825b1af40ba868318fa051c126812d1a4514760068830864f0c9c35f812510f6055428e4d619ac2185217bc44505ee160a001c0030002326c1618c6a845704f41154cd599260dbc317863718a2179466a87de892f125c2764e5785ba047415a4cd5837a06a466a4c93871e324c6454e55875613e2692c3c91a49147628e82ba9a4b34943c94e53871e0dba4eac9d508da26ea728c2bd059a0c12727c02507961a6a726c465167d37160058dc49c97141c26a479b88ce1e6a724c5e10d5606b4701852a9c570f2c0128c9b1c5631aa723c3cd07962f6a3e7c5890f9d39161c783350d61390e19a84949c8304bc63e4e3f879a2f6a71ecc51190a1f3a71dcabf08d62ae271cc0230036238271bc243029138d608c8d4899430f2c65044dd89ba0522413c119104d06ae0de811903551cce3998c8a9c67088410645618532158270dc46b1c3538c6256849c9c5f07bc6484e2d8626234a715c2c30b0538a659c846b1665389e0128021135d3116713846f08da3112713cc1708d63042712ca430046251a6b7c1c11ade37421c9c6350725388e1bf8c9a8d83008c3604e2187962c92428c85101e917de2fb85029c3f366c2a98e1d829a058466647cf823a1f3a2afc4190abd30762328c1c90c731340d480f88b8706f42e146c590c61b126dec00b1b79386e644869100b5386629d84da8d8b1b1448d4e17803e228a425c6bf10953856011801f1119384e28384d89c23056c3bb4cb1801632c2707c50709e51cd607487349c1b0f3c18442a789b20a9c26b4e0b857635cc125814290970c9c425812510f604540808193051e350415d4cd599aa042a704cd41035d381e40386c51199358e362815b1ac536ce0748db29c0714ec7014e0590421362701c1bd09b538060a681428c070f2c01284690622180a639c4e3029a31ca66cc1f919b1112e18d8151089516660ac85989bff192c2294dfd801622e26fdcd97185d30d62328c3499e711946794df3801a37ca056c465015932b608c8cac9bf311b43c3472d8e5a327a6eec4691bb937de19c8be085ef00043038c9d05ee0b2a301c603059537d6236833918e137ce07385829be311b422241fb82d207ea24fc54b093d0d36235834c9bdf007444a41fb82e607ea6f6c5d1021537ae18d801b195d37a613a85328a8315041ec4d1d80c600ea248c3cb092113760a3822d1a39121607784ff090a14ec26e4c7988d237a2636c40f07b112f601283cb08d231b225dc02518f1069625e84bb034a068c00a4de98622198a6bdc025066e360c6bd45178446145a6f3c555100502b625780ac85fb0bf41b94de5828e129c405c4ab033e202a6f1c24d02952f1e0be8bc69bc315a42b384509bbf0bec1b946a9825e1aa26eec465163d376e2328c189bb311945d04dd786fe19926eac9571ba722e463a817d1589198e01283cb0cc637461bf8ca29b9f188c40f4dcd801a002c45b4d618b1235826e5c02111511d9e19487669b930c6c0a880309b8f155429c4ccd823a333443e4cb1863632c26e2c01d000d15160088545002d370e2e885e31abd37060cf8cf4990f321c0d64dbf86361bc26dec01d199136ee2f181ac99bf337c16847358e6a1e1a6dcc22d110136de23285829b6b07043c645ff8bfe1bc26d9c0210b05170e29d85c29b6304742e385d10f9f03d43e7887c9adf18b431b8c851add36be03180389b5b15542534dab8232204a6d4c1ef0569369e1ca8d109b4b17246b7c5e51add11de1bf81c108ed368e1bf85709b4308b46c04d9f844a04fa250c4a105a101ce1bf80728897111462b86570c0e19346428c9f090e112c42a4d9d846a119c2f74d9b84a20522319c3cb004a18ca6ccc42508620d1241ac2dd106a0972056c49d015a21f26cbc46708d630a26cac17d028d1ec60be8c748c071ec43014d9385ba3214630863b10aa097423f84529b2305dc08b4d8f82ae05222ddc0810b7601ea6c2c23f04da05226bec1e504de01c26bac2270a2d1d36236874c9ac7038c0728038812f02ac04b4d5d990a08b46abc20301f11e9613281488f3714f429545c381f2122432685c289a30034268478d98961a742ef814d18a21e340a34477801a1e943cd84769927324c1b74d4d851e06ba438c8711105352e30a82d29a5b02ec0ae80389a4f04bc03582e90029345614382ba9a1707e403d4d058512045a0fdc2bb03f63362672c5550a6133660958114998b24f44a2833512751ab619a86ac996b038c0374c7b801a171607b8c7b0b89320e14b855e817b02f41c24c818aaa13d263cc3cb0611120663c80f680e70704006836f00e618b46428c6101f212044414c79823220546254c77825e005a42fc85f136a11a44e64c69871e)))) (q (q (ReplayFast.packedGroup 6 0xca4689440188de1002062c14d01891fae2e487868a631524298479f999236c232fc01f08d2197a2e9c251037510ee2348c448477047407940e580420f342c740e3870e352a00cc43b1c460062070c5d3189900ee42381088033006407280e301c21e7c11d803a8f4f0ce435fc46d194103860708019196a1fdc03e838701ca34ac3d3882b003e208c19b86bf0fd600246894cb580320384411807b00fa079c1c38e2a908f31442bb480f993232223dfcc5b19a51c0600680f68b1f38cc1b9443599921c02216c04d19ba042218ec31d01ed087610e858f0a05028e236833510990066051843b01c201ec105842d086a0f6400c822d01c201f41c3807b03ce211c4078e2b0f7e1d8a21dc43b085a03841cc807c908f038c0388847196a0dd40de80e100f601f40f383870d4938ce0038636901f038403d807d03ce082c1c3880f108e38ae07280110026046416b82b49a97001c6a54e2381c2388a63fc31718fd388e102807a900f0b4400386148f7f201c40783cb0f7d388619b82d0814710b407080e3086a028c050825507ad0c7666485c6800b001418e4ced800a33b221ec005087931a60028c688e9b00143a64dd7800a375a17bc00505ed37160028dc49c37001470d4dbd800a36f23cec0050f391ce600287389bf300147154491800a1242658c005196137c60028df89bdb00147114dbf800a36fa6dbc0051b6d37ae0028dea9b5300146f84d7b800a35ea225c005089517fe00285fe98bf001462f4865800a21926c1c0051b051ef600287bc8c6700143194741800a1d02048c00501210bd600282f48f0b00143c24583800a160a31ec0050c791b0600286c09937001464d4d67800a359a35cc0050d7131c60028c70989f001462745cf800a173a332c0050cc90d36002834c98d70014635457d800a15f2246c005091916c600285b08b7f00142df4577800a15da2b9c0050ae515ee002857a8aff00142bf4787800a1e1a644c0051911195e002865698af001462b4445800a1112669c00519a533260028cc8800f00140034d13800a344a21cc005087131fe0028c7e8d1f06f4347477b800a1dea657c005195d319e0028c669b37363408b829505751f5616e87d49b1b04540ca81169aeb0ebc6ba4d89875a0bb26b8c96b12e60cd44b44d4d87560fe42204d31852202020e1c2110352070a120c2410371346e68a8a2d1c7e2f3a68acd1517ce0f3c5174d1587960f2451c464385de0f8c2b7c5f90c860f42218c2cd05c902fe0ca8010806709cc019856f086202fa2b7c0330add00d601a8e828c530ffc2a445d98796024a23fc15b028504c60aa813101fd0d56125814a863b33b46f641d383a639fa17cc2911c65062e13982bb0336067400840e7823a039c00682dd106a346c23f82d10fb6182c62d83e9190a03dc12f8d8d0052062c17c8cd283170d540c5831d0c5217640a9447f906a11fc68d4cf5843e34522a9c21f1b3635342a9444d8d1a314462d838f03de11343d941f783ee07240db4ceb836e06e41108cf68e2b082c08a429380de01d41fd80be836b0e3c6d44121927e26bc1e789c681d305ec67a402b805602d605a83cb079a2e9a05acbb3079e2e6a015ca2b143e0f2450e4005824203a405a83b7000a094429c802b19d634c40da829302921c540a54d3181d23a1c67580e9016a0edc00282510a7200ac14b8e9e99cf09446734ceb81d20014596c2511ae1048600280e9016a0edc1288d890a6d03a605a80e701d204840e3c1c713e227941e489e2838f33ac1e783cd1565048605a83b7000a00ac62e8121038e34c41488b2d035e35da596c47d0009071e00281c90243001412780b5076e029c62e802b03660a4423e8149032609cc74840e9800a35e459680e90242071a6c2cb1d15f60c6c4664b2d800a35e45964d31800a02d41db8c5d049e00ac0d9847d02920a540d74b2d800a00ac596815502b20aec1248d31051e07447464d319d260012596c0051d1e03a4002802b09f60aec1248d3081d302d4074882d905a2cb44fd83cf163120b641683cd079227e2416ce21140d1b0e0e8808c83e7081427e416d844a06da05ac6c3000a02d4128824f01ad04860028249047e00ac27d82bb03e6001411f802b024102d6361814b105a3a6c6c2817b02da00ac74e82bb016a146406b4d858296361474c80051d2e3a240c14e979d2e052a74dc14b1d36039c0748e99000a00ac54081bb03720a3c10f8e9f835e366a6c4c2751b11071e00281c703e63a3274dc0051d3e06cc147814902aa3a6a74fc1d1000936160a5882d1d3e00140158d851d4235ca6c2cd8500093a860fa807a9d3f06e4002482d829620b4002802b1d3e35c46b94e9f800a36140dc482d82960a543618415000a00ac41681491d3a06bc3c74e9d9ae2001274dc00500560c9415d81c703ea06ca74cc75100093a5e0c981489d2b0674019815e8427096c1094e938492052a748c1f505753a3e11f83249d1b06cc0024e8b87fe02fa744c28f03753a1e2a980049d0b093c0534e8387fa02fa109c2130b993a0612482510ab939fe0f881b88ebb0034073875c9cfb007c18983088a27144c040807d0522083273dc3c908de149a73cc1190b8939de0508415014d39d61c384fc9ce7058423e4e7183263992737c1d518c539b60a68d769a6f04e469b4df583c6040234cc50507a2) (q (ReplayFast.packedGroup 6 0x8c4444d759aea13d279cc46f0f0d39661bf8e589e6f11bc6f94f3580463322799c023066e201a2e2c1bd0b893cc610580808d1311a475083110d113cbe1c78445193a34d2796c33709293cae06c80db01253ca6060807a9e4f0dac1824c8783ce32ea259cc870efd0b162348311088a181c1624289851212ca792c2251d693c8e74d8112965b09240fb82ba8483090459682ba9e430adc05080a907ea104a78fc1ef1b851cce0f787329bb7376c60943cf9e3e2ddc1e78b609e3f0f2c1e68b6c8ec31d846f84e67804a399a314c2770c5139e60f38e789e3b11a46504cf388d22efa3a4c74919e53c6e2348b909e3311a44cb47cf8b921f3a78bc3870cc93c5623487869a5b018c6964f1387923bf2788c3110f260b1c1ba8f0f85ae120a786c31b00361dea785c4b908b93c260a586df1ab53c1e10580829e0b076c03a4ee3854a3b8a746c37f1d19102e1cd840a9d9b0fcc2a44e83804a3a0a3a1c46d0e8521de23488769d7b00947664eb380463af2396c01f0e5909e601182789a1b0ce46864e0d88de3aca37ec6d30df90a7e131829e8bb300942ec4d89804a3832181c46906050a160eb8074818f0a140634871801a0b221adc35b1b11168611085a08ac3107c2b044d5801a21c2138c50709aa09c4709441989f2106427a428f852a0a3c03d4f03882e10642554efd901e0dca206c35d0955031e20680c68343068415d489b80ae0d0c77e462b83de395a205c3e108150f6e1ed80f48b6b26cc4cb83131135161e203858688630e74218433f867e0f8c315429f853e0fb42da4f0186ea199242cccc910b1161e1ce82cd06a20e4e1c985869dff0f542204efd868211022dbc5790b6d14fe0f082ba87d70fac29f4efb867a11ac3df82d48907392c24185e88ed31da42224cb5801632d23a1c3350e861d2a77cc0e902953bde0e581cf057515d62328d67095e15d23b5c3110ed506ce12781b28eaf0b743ab4ef5803e0c4c2d84ea785560574691419f833e10fa682c0b3007133062c98c6100620b2c0558cc08e0f0a1c68246ff8dee1c1c0d486fe8b7b08a4081813e8b4b0d4c1f48ea68aa30fa41d086210c4e169213ec46d067231c2109c56304fa154410940af8b7a02ba779c01f18d53bc60b286b89ddf0b746a5455f89f213d4146855e9b1b363408b8d411d6909060e682409ddb02cc0374877862221dc1844eeb8a0e13e41ca8397088137ae0058dea8ee720ac19e87728bb3036c06c85d89d2711bc7494ee988de0cdc7494d9b80ea07840ed8d9b00f53b9e0ea808c86d3141c2f484f506d20a6422082bb03c23b4a772c1d5036d206e1bf87388f030e3c3c082d510e6132440d4ee39d6a0a540504ea585ba3a9275ec3111d793b86188884c9dbf0b743d94edd8586326a76dcd0f0ece346276cc3390d7134362368d0d0dd3008c23686e884f311b413c4d3b818234ea67ac26519e914561da85149daf065476ac2b1054a063a769c5071c260fe426b4ed187da021a72ac3b31ca91cb6189872c8f37119c64486ab0f353a7e12881b91d3e06ea767c33908da0c4c6774e9f843e3a7c0a54ecd88de0f3c6354ecb83fe09240d94ec983ba0404081819b05750d8e2aa83629d8f03a432e4ec58c1e3b0e07481469c3b1ad470e865c81fb03f4103829500f50d9e00b801106ce0bb26becd7d00e9348e0a481470496090c6914ec184aa36026fdc469062217fa6d4c33510d636a26cbc3350b7d30d66cb8c351bf51c0608e87009d7f2a9c0e08be29d7b0cdc6274d2382d20aea419c83300e11f4e16e87d31a05338e671899299f333e42a9878e8363099414381b0815f0fb413180ae8f530eb422045a1850e348a259c26b0575104e20983d680c312cc2d08060883b107420b807c803300643d44ebb8016007c657445b88be116c0ca822905753ae61338eb7849a0aea753c3a1057a0e0a2d1c02318e1162e20a80d487470e8c753440b86d6100c30643598816168a030c35900c114fe2c5853e9d6b099414482ba9d670f246354eb1837a1c72757c7bf0f65014e06880c900a6052c11c82568a5b14b4644442d867a05942164ead96760704578425b819201ea0e1c25b03853aae20d83989d53106c03d4ea78992085c2814ea58f7e0b42751ccd318b61e7417982d099ff003407c8cff059134c669880d49d4300343c9433f869e0bbc19f45bd8b7a0a7a321cb4906262d920c8c405069e190a030c19100c1072669c878f049e11f40e48e9f82920a3c0d74e9d819201f274dc12702560aea74cc2ab044a0a4a74bc3ab07313a4e1e48c709d2316fc5614e8f80de01c40de83750d493a3619b88729c170b74162440180460cdc2004cc7998e04220e9c35b06ca129200cc01903a5382600c8e0881d300640744d4d803235322a9c0190aa533d600c8cf4886700642194d9b8032366a0c5c019031535ce00c8e0a83f700640fd46fd80321bf20c6c019031933a600c8ce89a5300646944d5b803235ca0f8c01903e1063e00c818e9a47006469141af803206ba220c01908810aee00c82ba8ed7356c1bf876a8ec3008c003421988de0f2410c425399f2094c0f387610a7115ae1c7856a9d130b2c743cc610cad3a0e23683cb18d539fe2368c709c7f11a41844e338aaa12aa715c33719dd388e19a83de99bb0f241844cb585ba1dea415c4650889208e23384448fef) (ReplayFast.packedGroup 6 0x174c01b8a1b144628241c7846903de03ac6698c89192e03c462d8c990f3a0bf416a41159466045451a4037801a00dc02c8469142607bc1564059871e334c644868d1932147c1c78cd318b60b54194874b0ca63abc16d82d90f861f0449b8a15067e05f402c8375028e08e474a8070806f28cc5058469062218140f780eb191a1bec1ba81bd045a01dc01b8148867f334c644857118b632643a582d506da0ccc19f454f818a27841c789e908d2334c644868d1932174c4ee851f83de36e4323451d946228d450581c10e0109de50f80c504ee174c268c0c5145e292c5078469062207bc32b86fb192e1114630809f023231bc64f8e2b05ae39ac49f427793d211a42e989dd048307bc6698c51189a05846788c8c8437288c092c469192d047e08e8c96822b11a41888da2818b0314425811e818b045408f820b023e031410d4115948a04544f18a1d145a049451d81e7048228f408c8277141a33547588c7a899f06f403a42778402047a092c125023d090608f812f024b09dc062cf590189045650e89e3023e28ec08a8125148628b472c82dd025e28f2092ca3b143a047c0928a3d145a33541ba8d9a824b0aa408f4115822a047a062ca1d023e090406281250e29090651d8a450482290c1bf8c891932394c5164241947629140628a2d071e39743a08a3c8437364452040c593c628740628a1d147e0904516821b147a0f966c986568437047c097821a87a3156c27a4241823e046438a421b8e2a047a0c8c1bd1c2503164f18a45147e03145218a2d14760dfc63440c5948a064410d8a410fd6047c0628854843728ec08f8d670c7628b41c787570ee628f4720893c8323047c08c8277147600343e387cb048232242228c990d22184c516838f043628f43ae82dd0bfe0ddc167819106e5086e51d838f098a047c22382a903ce394c1b984ed09d60ddc1bd854f04361a6213bc5211481090651d811f048228f4516838f0eba386c1ba81e71b35090608f8a3b0552079c70d838f1459061e0e88ecb1d91047e4fc824104ee28ec50e87c70f96047c51e818707a2283451682dd07ca290c41883870712020410481fd099e06f476444cf86fe0b740758c4b0bbe178c2ee8c5b0c0e327432482d11c160dc43f3851f03210f966fa811902160ad464b85d10b960e1c7ab86130c76291c168845508a613fc2478d1114810f463618276830f047c51e8a3b03ce02041c38a2d05ba1c7c41883750e26290a08fc0ed1476111c69b8e5b027228340de81e3145a290c1bf84d101d6312c3528f570bbe178c2ee838d18a23274324810b189a0dc43f384cf030e0f941e8811f0baa1912268ca3b03ce020400b838705ae20c213bca1d13c628b413b8a43001a14746da820509a114760f382771486003451d84d1141a07040408387106219fc16b862d195a005a268ca3b04ee290c1bf84d1036d11e616b801684ef3b9c506800d08f21e340de8277147a047438e875e84ef28ec7738a0d001a11e43c681bd1a9e068c037820903fa09dc74582bb00d204ec0084479947600340f38081070e068c51e87d509d20dd4305836980ea32140de8700834702041c3807b03460b5c174851d1dd60dd472583ff00e1068e040841b072a17a400b8013034604f41b44241943a27e451d8a45048228343338a2d08f2290c39bc37f10f511e65228a3b13f209043338a2d141a078c23c466793c628740068a4513f2090450681ef147628b42e2c78d037a11e638e838f1ca61c7c31782d718a236ac00b42ad80f60204755841b085e0eac694807502321712120ca45143a28ec23c8a43048234dc51e82ad1459090623c8a43148a28744fc8a3b13c600341208a3d023a199c16e8a2c8ccf323c33387f88483287451d8479148629144fc8a2d1cb20b5c0e681e7002e07fc08c813b04823d6c64b41cd802e06dc03d813d0276073415d828b037511e623c801913c511e67b68a1d13f23da451e811d0e6e00340858c9710a2174430384788e6f079c0db81bd0e6e28b27b4ca4513f23da47b6c3751ed7075403a4f699dca079c5168a3b071e0dbc3178f678d1a13ac7b2c4ff1ab111e623c88829ec70c6c7444f6186ea21d223cc479147d356662d8d589ebf111466986131ab331441698d59021536d66da8a0c88c70ba425b846289a306f42684f5d83ce3b927adcf57148d3d662328a3e908f211c6484f5788ce28fa268c4d1147d347e3a583351a3d3d56089882f087d1c2e3a0846913d10ece41883870766344427983b50e153d4e16e8f408767155468883b309e536366c681b69bbf377c222475f82160b743af412780d2049c0084f3b88de0f2477947a9881e1ea2036c0130efa01b2289c3351de9033e0678056875f0ebc28485128bef3cec57d45678ace07040df85f69ea3252419b8a448a2f06f466044f389e6145c27e4e8b84ee3a2a7a7cd3100f909ee135827a8b2308d40d640c78b22031a176c36105d93d360c7814704720a940af4f4b812e01da7a4cd8b02953d1e23485829e8b207c632874a90d720ac19e886a9bfb00346fe4f439d0e0b1a7a0c00b1e19018603084868b87384c2e18e4a8d5f0c4424440db81b60fb43574f3f8a86135a79ec2490575194e1c78652988b11942348916983b10ec622846718393cee58383c915f91d3e188874f06053ad60b58179035e3ad40a44889804a))) (q (q (ReplayFast.packedGroup 6 0x6d4530468994ca1474535454f818a27c40e3846f0a9e27a233cc0231dd1153e21e8c57088a000432686070a9d024650f80c5012203de4f28a49149600346fd8a2e812303140b88059006e2794525800d0622024450784450cae181c642866b193e3c4416b8a4f03820ab407b4091945e294c5258059012117a6769854681230c4400684450cae181c637866b193e38ac78882d7127e293c048814d02a222a473580630292051c09d8f2519d600e21b2cd7f1b9d080e6a282050abd05c601b80c5040605c41b28a2308d217a4510811d1d3e28246448657192e12d42f08c8503ce058434388a50dbe052c0a3822d049a055c040856d05760e1c5138f011e0917a62348e9f1412286c64486570bc232142f48a27038217bc395822d03ce355c00488a50dbe052c6c7828f057616ec09e8d648bd3334c33a8c5b0cf2152c2aa8a25066a126c16884ad05ae17a233cc5071c1e13d450d838703ce3d7a333c12519a50d9601b820302e2031400683650cce19e41b4c4690c0a195c1ba83688cf328cc16e8da91e66297c4a1855502fa19b60a3880b1b59199e0068a5508d20c442c186570046007c63089411156147c163464599a638f432b460b85ba003430582f10fb518ae16e8da88c171d7425f45d58c5a29621b2c037040605c40628365001a031432284690a3a3a7c26143658a0e00341b28e9f0a0e00345198a1305ee0dd47098271037a076c2a98a5f0aaa03a427a8dad029612e467a455388da1d3439780ea89c7081427c44c3818a00346f982f7003e38941ba88ad00c635f409e801086c7138c7354171818a277c2a989e713d211a418885d50002002c45089e105ba3acc42680a312660ca44f58c7502e20d8c25284c30e1117564f485c3862211a42ff89e08aa703144f089e908d20c4462b84450c3a19343038e2b1266153c000800b0b7e207c45083290f6227aa2a7c4690a3a153a265c4ff0995153e78889ec8a3b11a41bf83e59d0e1e4a101c0c50406287c1f289e483e702341028d7503e512fe3f5851c8407031425f8a1f13ca293c52584691d3e283c0e087870bde172411682030efd12fe01b80c50a0e287c4f2800d14960d9628d814d028e058468b854f18a20424626811903ce10fc23084f506ca155425f454f88d218043368f108a370c44234800d0b860dd434484d50a7606f46a7450583ce356217ec64d0c0e3c42092c6751c6104561ba8c9a806f031401b8115145228ac2378125191232642688a1a824b287c08ac037018a049408a89ef05fa28da10dc2dd04350bf65368a63036b11bc2228c6f1912326432b8c6107920c441818c9f059a215a08ac037024a031408a8a07056e27da08ac2fd006e04940628115036a0adc2378a310cae321438081bd03d701d41ba8738836b297451c811d05ba0e3c72c81b5056a29ac7ae8a18822b03140f5846f07923ce42f282b7022a282c64d8eb10fbd04561e4846f19120adc35581151466011c0ea8605045a0dd470c852a856f11bc15b44d1871e215a0f5c0c5147201641c787e50fc2111c6698eaf18b61a3416d82d905aa1d2c1998a650c0a0dfc1bd82810ca213fc3508d5903d6141217ec037024a03144f8846f13c20ade1c78f1284ef11bc6f64125824a294210dcea30bfd04964fd8037018a04940f389e514a611bc2228c6f0cae3184669868d1e721624517810b0232292c1888e2b193e24fc16b8e6b11523bd47798151059a1e1428d84ec80bb0adc02e4125806e031409289e51492294c08e8f390b921624380821b1026283a10dc1bd036d07361888e2a824b00dc06289e514a611bc32b8c6114960c4464f82d7039a134202cc46f08d2299201bc0c5006e079c02c81251442277c4fa811d0435049602c8037018a09dc4f78a0514b604740f3812514c509de2a98059006e031413b800d03ce153c17e89fd067f27fc6fd89f685fb0bf408e812514660e3c19f42fd94aa11a417e8a3087cb2924525811d08d20f9451742838626007c65a4059806e079c06285d500b228a44fa8a2308d2334c3468a1b071e20847af405983ce031402c89ef001a298c1418a6906fe1e4c30485e50a9e1cac50b4283862211a450281e70a9e285c0758c970c0a06f407783750cce136a02cc1e70a320314305800d0c5601641418a0306fe1e4c30485e50a9e1cac4f94283862211a43028cd30cae0dfc1bb837b18b631443468c610fb21f7464f8a35071e313416c82d50e9613b419982830cf10166188846903ce153c02c89f713e60e3c2b58881126a1d341168d8114010166188846900b218145058375191a03ac11681bd0292136c0a686678a761e12322c62d14c118ae315860a8c5b0dfc17b462b801a079c4ff8a330a9e1714509460b818a27a423489db19a631440f389e11d5e042c2eec2d70559175650f855393f600dc0f380c513ca292c2348311088a325c303811908f2327a2a7c2510aa606e201bc0c5006e281451489ef001a298c23483110cae11143ce8c611e6a007c1638949115e147e16b8cbe85ef0bdc17a8caf06020c8a01bc0c5006e27d44fb89db13f60e3c2e989f30e9a28044ff846906221814039856b06ea280c49a8f0500f601c40be8d810516062c0a3433f94aa18ac50942fd871e334c64487410d1a326428f8a10855b046400b427793be279c4f0838f0e1500de13b80c50a9e) (ReplayFast.packedGroup 6 0xe1c2f982b917da12f45ca45f38be612f45c98e61172d17ce5f58e6117dd16de5a085b3897a2d5a28bc0211992178c2e88bd30dbe3a7c5a882b91b6e2f5c5ea86d30e662f642aa85070b6613d2218c3290cbd09fe13f80070c461e9c6648db118710cbe3c881b8809301245c687e5065e23c47a388f6865f001c311832e84ff0c5c13f432f97162e441e583171c7d0ab62368582839711b40e5427f88d21ef212fc5170ae506de7008c5e823707bc717881319161f7c276811b0425053e2368df280931f940038623055a01244818bcf1cfa11a45ef40498fca001c3118049120212f448340498fca15fc2d58f2b000e188c64c8cc90ba2171c1978313097a3aec3bd830506ee0dec1a88ddf080e10c40db831d10aa042412f814f0092042c3d7827f042216da024cf2b000a09fc10880490be602640d488248863101c1a8811d0862185c4278620865f1f944d08cc90b8e1a1a156c7e5000e188c3f5890313462f3c18983c7077a32bc3bd82d707423a7c5a9832f1d7e0ab418e432f908a2124262838117be18e4197865e8fd71f9466485c707962684480868797a61a1c2ee8f0c8fcb00940108dee8fc3002c77747dd8016160a2d9c5b303fa0aea27bc4ff09ed1f6607580f1192d1f560f787808edb0cf40b2876d19be079c79447cb829605240c9818305423d223e4c1e71b851f1e4a8800b11151f16550800b11851f0e3e484548f830dd41b58f4a857333242f181c1057215b23d8c33d1de11e361bf8e528a2f145c62f4115876e04523bac00d001223d20dbc00d036d1d9e37e85b319b51d5e23287868ea31f1407c47459b6e2e42397c46508951c7e08e81b799920c742e881bd0216079c0db4715803a1bc2385ce9f16a51c1e01088468de3332478f46c398a6195a35ec0210f3d1aa60d7814a867f0e3c19f46998c2a1d2a344c38f0c790ae615c8c5e8d030e3c2c745a18eea111207bc0f7006e1c842b5c20b0b760292267c0090b0504a600386150ae6318416e8d690b0503de01b80f7099e15ac0948a29018a288c23484450c26194c49c84c38e8a05d463e86830b42051a094c0c5025200dc2618a6d079211bc006868114c637ec7208a5a8d0303144a48f51004606c2261c00d071e0adc3a6863d14ce05fc4a54129801a00dc062812914c637ec52d812d129207ce0118f46825300341c781f3001a130c1c784450c263274305865318d2375c1b98375076e0b3c094894102fe295a094c681025a25140948946859f0b742ff82ef059d04a60068129090206f426c84db0a22150c2a68707057507ce23481f302fe18f44a14681926e1aa450a460b871e1d322b5c4cf01ee00dc06289df13de15ac15b89f08ad727a423483110ad624cc3418175049a091479144cf93c2133c50d45e786263bca267c00d006e03142618a0b146611a43028375099e12022ebc1770be917561e48dbe8aa7002c28e40f7806e031407b8a1f13ca00342a98a49145e0b747998721127d170e0e084808aa7154c0628a530e4224fc0118f368aa70034062812d127e008c5178a4b08d20c440b88e2a8a9f0cd441a42f185ba00346f9880705e21dea271c4b7068d0cfe3df874a81ef031419f80f7143d130e1008d8d0ea1120664487870bc2172424044bf83ce2202250ce791b210cfe01b80c5067e294450f8a2f14a611bc2228c6f14960c44715893f02fe04bc2fa8c7d02c233141a68944831f03f40c743d18d02334a19fc037018a287c5178a4b067e0cdc19a893f02fe293219fc12d127e008c2df42778da60aea048c3351d2500de04889db006e27d4006833f018900de04889fd006e276c4fa80c5001a27ec13b800d018a27fc234865718c20da63358f1084ef280c28e89fe8407314462d8555021604240f3816119b61d9c25541f388da11a452f41cb82ca12d20e1c335094106c618581718c3a15ea0a9ccc91b7502460628171012206c40e581530386277c5158a09144e11bc1e841c3818a080c00685d5038611bc32b8787097e31846bf8ea505e61bc20e1c11d143229ac51c837f0382182c35e4153812205c40d880c502a6277c5158a2108de334c6448c511932215c1c384e103ce02020a9c037012205c40d880c503e609dc23783c90cae32246428c9909860474380836910aa215c1c3825f023a11bc2228c6f1cfa334c62884c510fa325c0c281e702a613f42eb854b0bce070c29644c3946206d452a4277818a29741b48a6483e703140e389e713d210f400085c2839706c40b88091006e03140e589df005628ac510846f191232646698c5109c2215c0f3838709fa152c296822d0375072e01b81b1012205c406281cb04061b0c23783c91a8a07cc116854b0a59080e06289f1038e09dc4f641cb9dce00da0d8c171012200dc06281b113be00ac515846f039628241018a2707a3070422280eb193a079c69f88568407080c51541cb9456072c5138d45045a1e6c51141cf870e138a0d8c171012200dc062854f039e06c436180c5079211bc6f684c2836306c4101c46f088a315c64e8cd70e72215c1ba83871c96383c29d854b1cf506c6283800d143228e417b837504e2384c0de81db0aa6299c074814b03620f4412b41cf8a9e0034062805903961a241e48ded0d31072e283808d1a8a080c0e781cb049203a415d8ed51e151b0e006868885f70bec6894699946a)) (q (ReplayFast.packedGroup 6 0xb9e216805f1aaa1db20cccb8d1736338c0cc8555175611a41738e0f0522058425384ab1e06138a173cbaf078e08b42f742918a0e383c65384f4811700340f7808b175506665cd8ce3171a04145d6834902ca1db437982d7051e066422d4085806a01240068e9f1689012601a8049010a0cdc1e58cb7070e022403e8081052234c420e858b0e2d02160428009001a23c436f847305ce2e9419883b707862e7408e82030c5e0dcc1c3838b19b50f0e19883b70aaa003400488f10dbe0f0c22b8ba28787141c1c584f486631554006800911e21b4c36f8dc719ca08b412686fd05760e1c1988b9d023a080c2ef862f0ada0dbc5d183b986ea3c12198c50d027a13d423181e719ea137403a81411e063532173c00d001223c436986df107220ec1c781ef01e2394c1b98375076e0f0c1dc847517461fa43c083790bbe0cc462d868d0c420b4c27586170a020b9a23acf051d6e1532239c08906922e8419e8165011e2e941c585bb0de502160068e9f16860f2c5a184391691012604280491d3e00d42398474893b03a4246cde3057511d61e5800d171e2d0408e811b172e155478d800118e21b6c25a40f18c6e17943178c51102603c43ef447387960024006800111de2d0436f811b172e2e440db8b9508af0f1c1168096878f15546e3831d9d9a14ca04bc1c1000215b442985e306ea16b404b8070836f11a42aa83cb0a0e383c27a838703ce0dcc2f687630c620ca4116864d094a052429984ad029a1d6208dc00d03de2e44045c4690fb102160268034809300d4006804d00922e4a026c00d171501261e587a702ca0ce4236861b18de343433a848d093900d601a8e27009235fc4d78f15137d012608d8049006a021471385770c7a31441c381b7009a155466d81e7189a0584336404d9e6618f41ce8577198635fc33e8623066e1af478a8c2702ca11b4374849d009a0f1c1de808a836f021431e83871c4e15dc62881b70aaa336c70781e7189a05846d684ab096e0d1c212841119ca08e42a441cd88d23c420dbcf33066e18f41c38d7f0c12188c26f8089036e079c383886f10da2eb461482d90606102c3c941b789fa1d4c041411b8236012401a80851c4e15dc628857f0bc235fc31181b7185a02c45d841b7836e3c546f98baa836f11a43998b70823700d4713857718a206da058c46903990216713808517f604740588c030aee33243d7820308e902c60428bfb1c4e04742bb871f18a2204c5b040859c4e3a7c5b0857f0aee1784628873318060ae4600849f17fe115c71a8202806b012401a8085004a15dc23980b10f3a11b423489cd02362722058c0250afe16ac2ec8cc90ba2171c6bf863707961a044e587b7023a1c7c270887d063a03d44c581e903da06140df81a90caa173404c838d016111ce04280251afe18dc239850508da11a432a89cd070e265c2aa8dd11c1e273a282c0250f3911ce042802507961a047a389d084ff11b43ce4085810a26c408e827f1372387c4bf879f0fca1b7c3e7838b0cd21e1c4d984651cce155410184f50b8213fc07a847308a109fe1c78e9f12fe07bc72b8990810b02144dc8e9f12fe26cc4c88477136e09fc3f286df03460e2e0f381fd04121374140c157057509fe4c88477136e141c2bb8db7136a344414081a2810b3a7c4bf81ef0b8900d6024802110ca360c2bf85770c2a188c2d585d3006a021431e83370ca63ccc1e587a70bb219cc1c68f1d060a0bd415e838b04fe080c08e8bb484ff0d4c010827f10fe1542265cb4b02362d1a1c5cdb11879021643280210aee02143d7838b08ea080c08c811d09960ae460544cb89963444284836689970e541b344759b6230221c5cb6316ce046e08e8202810b219428c8085023636c4606411b804215dc226885b023502166d88b62806b0124010857f0b56360c3118447006a18f419b8f3307961764339838d07123c7418282f506a60af41f4883d0f1500d62e980211b0618dc43285770a3200d4042838b0f5e11d41018119002e115e16b88071a960ca41c384a508ae344223acc11183211dc5d0438b8d162d945b48b4306fe19fc6f9882b195e0e1c5b3847509963442042cd830c6e00843c680850572307a042c8650bc61fa4430811a806b00842bb80350a0e127c04285551a2213d4140c3870a09021643285e316ce2e840d181e703fa082462584dd0316354a01ac8650bc6174404485190f5e19ec01a808503ce357a042c07b010216ec3a98ce1095500d63d780211b0618dc30a88650d2602244148b6b16860e3c34082d31ca60b641c583c307720b5c1ba82bd05020214038807500261b3c13780348cf7306c5b3885d0235127e432867b004215dc19e81650e0e344c41381e7070e12b424f84fc8f1b2dac5b4878d16851ebe010857719860cf40b287071a26013c343c1e71a75046e43286930bc61744010838f0d020f0c08d45d390ca174401081b784a2174c0dc81e7037a31340b081b68ce70f2c6bd45f386a61542092c33d02ca0492024c049134601242f986bd17b917ce7138e9f179e2f7c5a984690b1a0ae479a86090ce62f8c2e885e30e662f947888b8c8b6f00942c14049809226844d28491131d145e0de87c08093012428b8021000e188c66485b70d7a2fa425e8b8e8b6f36c45e845178042001c3118cc90bc6174428b83cb0f4e3a7c2db87330d36) (ReplayFast.packedGroup 6 0x36041668907013e057c189870f097214bc253414f804a053c3a28b92829f00940038623097a053c5f54107822a03dc01a85050602045407b8035020e05f46c08147047208b40a6854d003a35440e083fe8a9b140462f410782fa36040a38239045a05340838d510a0306f41668292820f051c0a68cc90b8e17442f188550e66341c2a881e7020e009c280809f06361bba180c11501ee00d418085058a0a0074284c2cd11e1141666482b90b8e17442f18ba30e662e9428382cd0a0a15240d64505837a3cfc1494301822a03dc01a8505003a0c042a6847707ff0b3448c430181ee00d408a83ff0a0a0074284822d029215341668c450602246c7a4850704da3cfa284c54d0aa217842848c888aa3322c68381e7059a068c48d454d859a2452282ccc90ae637cc2e385d10bc61ccc2a482b90a0a30646db8c128a9308b40a4814b029a05844314505835a341c0de81e70a0a1404284c2cd18891416280815106363302280c1a31829120e0e0875087ff045401a83ff059a05f46c08147047208b40a6868f05250ffe01a80f7059a240400e8bd51b6e2f4a0cfc2d70cd6120a08dc13b033d045601a8115001a002474f82cd11b9045607b8035023600941e58e9f07fe2d046bf86810c4608bc08a43ff879600941988681019a3d1c1ba837f17062e1416680711c960ffc41944e386261b8a198c3cb004a10f45ab411b9d3e2d0c08d8b69066235fc270ccc90c6e18242e8867f191e0f4e1c3836d85ae07ca08dc11b0663007447082cd80c6004476b813d0159046e5a18d7f0c120b34470811b197e0dd464a42cd96ca0a460a8831b04bd046e0318f0500223b5c056411596922d2c5a68f1d02fa379a066c3231afe0bd40d886370c120db41668870815b1b7c75b8f088093003400488f28077008c00d88f0806b00d407b803b009202b400689930166095419885db022a01c2056c049007601b6004800d11210126024806d0076002400680cd006a03dc08d88f304aa19740b08b9b17522eac19b808b023a02b40218cc717622eb414a81cb870e1bf2024c03501ee0f4c066811b00da00ec004800d006a03dc082877511e2138408e865d0d6a0cdc47e81cb02c2064c66388f9070e336c0fe804880db00d407b81050522095432e86b50dbe010c6c7829503060aec77681db043e10b403644e191e2197419b8161011d127e12a8462823700ec004800d019a00d407b8105171623bc08d82550cba1ad436f80431b1e2e5c14a8eed03060aec0ed842c86030e3c0f78cd31eca0f4217fc30105fe32e2239c165067a199a11ec2d71ec201d201dc03b006a03dc239849f047a38744ca423d806a03dc27082f706ea1df435a8e1d029a226400f823c89c3197435a8161029a33344de449f88e600ec01a80f709c609544c984e10662127a271c03501ee138c14886b5029a26fc18880b300e20dd477681bd09a913ae16b8d4889c700d407b82f706ea1df4270c035052203da24fc80f08c511ce01d803501ee264412a86b5135e38744d88473052100ee01a80f700760f4e12a865d0dbe363c2ed804307a60a5415d8eed0efa087c0ed838507560202239c47308eb06f47764473829a00d407b877f0b8e3274231c5db076e0dc422dc3750ef90f6e3038c9d110621c41b783db06e1115e63187970bb510de70e8b9c87b7100c1f1839d06a615ba01dc03501ee00ec70e8291122623d448f837912090a4635a82910cb90de619b802305ee001c799863d0c460af479342919a660a3c09e818b035e01ba01dc035007603da11ec31304bd07ce00b87b5010100ee00d865d0d6a058401d81191a65033601a80f7019a0de4004800d000225ec5a188dd16820cdc12a865d0bb6010c0b08b49076e0304234823c819b00d407b80cd06f20a4401a80f71c3a03341bc8b6303e62de2148ce1d1305033601a80f7019a0de41ed82550cba1ad40b0814d086e0a444c2898108ae10b428d897a88af11a44c58eaf0bba12d2148c023066e0a4422b8b710b7e2d1222bc1f308ad0a462aa82910859115e3448b84886f25f40f98b56885b15546f483c6881b0e1c74643db806a03dc08282550cba1ad43e5819303060a5402143c384aa197473886b486fb095432e86b518e2064c1db8e6486b30e3c74640e18f7e194a066c359006a03dc1bc82550cba1ad40b0819306fa05ec06685551b8e14cc1e982750d4e3b1c2838e0f027a118c3d48d48819b2d845b5838f020a01b40f3820d01c204f423c406d80f602040668eab1d2e329421b806c86fb197435a8193020a0a3c0c14379806a33e407b4359806a03dc67c8b5086930f2c01282e7866a39fa119c025055908be19a86be83330ce42368cee81e30e1c3fb40e78aaa10346d640e38b12179439940dd866e0b7407383db1c41021616b80e2809304fc2a24035806a003402480851325024e1c780f10ca902160cc8049006a0b9c004800d000226441e587ab0f5a02144cd83310bde31ac3c38c9b18e208cc117834f0b5e0df41bc833301ba0d6404943319e322642042c7ab0f5a26442628f1901090b9e0248035001a263a0ccc049006a003474f897a810b31ac6388cd319360d3c1998c5b07d216941698389070501260428049006a00240068001173623cc36f8b8d19c6022c5d88199175204741738bad0aaa0cc40b08de48663047466383870ecd))))) (q (q (q (ReplayFast.packedGroup 6 0x377458e846d166515262a48e3a8d1f38a42338e4c8d173714311468986263af233ec91d08ce245233dc467173d19d662289148ce3006c48e466d9546002c462466988ce2d92333c5c70bc603d47318d068c1b36943c345158a2a11722fdcdeb156d17b66e688f100122a522eec96b006a25522ecca75001a2bea2e9c991001a25522e8c961001a26722e6ca71001223222e2cc970f7203aa2e0c94d001a259a036c06d0f8d1696582800b11b1162e0f787d88aff002447e456f82b60a4a2b6ce87059115a6234846f1789158e0eb81008aa311a42378ad68a9b007c445454988da11bc56e453588de2752297c46908de312228fc46908de2e1a0b7c2bb02de3c8a1f2c46907c9144e0b0834c8a131f34627450588d211b44e644a189421482163c535058d13ae6b188c8894b0c4c12e40db84c6036a24dc00b1b9111c60058f62886f08fc59643d985463b8a197c01f111109762378d88846709cc74a403581da00d210ec00b1981070e0e086571aba17ba0b5c023057104a6237846d167d033601283cb0361022e01a8aa7152e0b740458035152e03340058001154e0b74094848b008237541948ac308d23b82066c035154e2a5c16e808b006a2a5c55380cd1b0204a64ab8eb31585033612a80f7004a04a2045cda915890146128832e806b0144066816b001a2e6c08e816b0012003410e80cd006a2e34479808b00c62ec4009801105ae3b5c05681fd045213d42aa8bad03862eaa0b5c16b00a303340288035020a08cc5d4416b82d603340288035020a08cc5cd421d843a3a7c0668b6100a22dbc5a2800d0f9e182412e831116e10d6e189825c843b033438540f19cbe2f52066c035019a0144082821d197e018c16b80111dae02b41108225010203c403a40cd806a03340068051020a0d6c5c540cd80a200d408280cd043a018c0088ed7027e089403a8eed06ea18cc07b435b843a32fc031842900223b5c09f8221044a01d404083750f120e1c652835b0cca12940a7423384660872198c49101ed033601a80cd00a20cc45ce8b8b086e36c43cf80f70c26007447886df00c6126c0098ba505ae0e2c69f82d2866300d402883310467018c00980111dae02b411082251a0208ca198c051006a041410ec3311dae0872198c367002e10bc1d683b105db3a74419423386ce32fc03a811905ae0bb41ba8c72843b04fc74c822104b505ae3cf8e1d004a03da066c0351d3e05ac06682551c3a0034004804311b9033619880351d3e05ac2388051020a03dc01283cb019a08cc00488dd00c632fc00882d7085232cc76b813f044a088411483d900ea3404368872506ea0e141d48123098a0872238c11d1686003416e87cf0c1219a412e845316ca11c43c3416b806a3a7c198805116c62d1c06680f704aa197435a80c91b0202840bc816b04e62dec15d846d067e2dfc265c1fd00f5120e1c78efc84670f2c11985770d02132c5a640cd801a0f2c01280cd0906163a24dc51f0f650cc601a8e9f1682126c46f800d16a200d4198805116aa04745a880351be2172407a814d00c61ad401e80f7061a3a0a26ac25501ed126e5a8831309360cc65ac817d0cba0cc407b449b88da3a0c77980f7076e10fe12a876488070f2c07b43bd804a35fc33e861508da0cd41b2874b0362201c1a98403077a0e7430685690ac6126a049c3351971014601a805101250fae2b0853280a31ad432e825500a2356c75a827300dd014609e836d00220bac1748051014202a405b8efe86db04f400b43019a921eec21f42db982a119460d40438192010a13fc37f09a907360598d1c836f0e1c74e40f1870e1c8a04bc46d0a25024e01a80970126002400682cd11e5025e04980f7012e2e6c0128f471755025e07b80350126025c0db80f08147207c0518f450c360b5c1c38c5103e506de07b8025006a3a7c0498cc9000e17442f18623036e0ae4399827f039a30ac61b8c3108d20c442aa817d10060c1a0e6c2b9000e182430a8cc90ce2171c28c81cd02fa051c11c814d18be21540df811906020db41888ea10d5e1dec16d83ea86db30b408d82cd02bd0c062348d6909d630b20e6cc29039a30ca0dbc0070c462dc42348311060e0d941948b7302fa051c11c84a918ea045625c815e81e33a7c5b0811517fa332415c85d10bc630043998c030a0e36dc5ff817d0aaa344407884aa822b00741668910812f025c0498b8c812f025c04981150e15053e236846917d5045607b8025006a0b344818bdf08d2045418881510a362f946468ef30f0a08b42fd411585722f8a083c64311cd025e5e7809381ee041c0a781150602024c1e58009001a000401a81b706da360411682cd0012003404b88fa86db0024006800106d906de1e5836d059a23dc0db88fc86db0b3417388f88603041c004800d006a0b34477414f820e00d400680090a11041e08a80f7020e00941e5814f1afe18cc7278cc90d023c541c385c70ba2178c18084830a0a0db45e045059cc22f0a241c0251afe1824311861507961e747288d6887ff0af4182436d8a9215b2180c0251afe188c1178cc90ba2393c1c38f150c1218545df879d06da35a20a7c107022a03dc01a814f02fa36040a3822d029a0c041ff848317290ffe6b7849117d90c0607b8025006a36041168301172211a40db8c8d172d0c0601a80f7079612440be8239028e) (q (ReplayFast.packedGroup 6 0x28e0018349024a17f4051894f150e008c0b8c5bf1515028e1a486990bfa081c7528171052e000415e83451bf216fc07b83c3076e29e476e80a2868b2ad423985d8857b002c0008ea5101e37e42df80f70cba07ec36f88bc852f17f47528379101e29d415e86df07160a5c6d980f6852f095432e8d8f156e060c3b982971ce90af61bc88b7003621620b8c699040e17f4108817106f21d0a108c001088a184c3f582d1157a0afc2d8417182e217f4752821101ee008440f42118dbe09546c7844906f22ad20b8c21110520e3c55e88c3004605c2108c5ed01c21f12103c20712aa11b42fe82111bf203dc32e86b50786064c374421192aa11b42fe80a502d2084436f8449104908464aa846d00da0842103c9550c162582092c0030bfa15241a48207057a04940008345088a1e1c309858905a20b5416b82bf070e16c40f98a74868b00042a48ea5088a184c16882bf0b62203a092c5491d4a0d146698379156a049453a43458a923a941bc880e857b25544b183c9012a256a108c95511160c4c2ff82af12b1081e3fb81c504220004048820684230de4103cefb03f30e3c55e41c5957e182c57140c386fe11c2001c0030692030c55987f5038a137c3908a7703f2022c07b83bd059a37f20fcc2550eca0edc04a8ac2838b2acc19a81c501ee009474841c5898607e455940c380062acc19a8ac908d62a243fa80c309be1c8453b81c501ee071c11a8e231ad60ef430f83870bc220c20e2cac908d6111430981c48187000c5598a890d5a03dc06181f994ee2b1c54480e30c2a07160db874a8187032439f8d2b06be0d1420b84111a321d9410381f90486019415d40038692000c0e2821101862a1a108ca8708da0cd4547838f04b203dc12a865d0d06058453788270ef107165438a9107922a2c04ac335105631bc181405b87de0f5a001c003012a0d2402d80c388da0cd46fc842b01ed016e3ec8349097e03dc2228dbd116e1b7c55b872114ea11146de88b7071634fc32b866b088a184c6eb866505a6016c55d8375057a3c3a04ac0030a920d2404a8df901ee0324061874d070e34640f381fd0c7e220204ac54906922afc2228c890b5a32742f084bf01ee071c11a8dbd1a6a221c2c88ded11020e1c1bd8211038a079c65d8094897f111430980c90186125c6ad814b1db608b425f44978192132a001c349000616043b3846d157a29d41c781ef01c6185434a849705a91d9e3a183351bf203dc12a8765076e06dc65b4743957a090453a458182ea197407b812d0b021a6623687d88b03016c1c780cd9bf22af202dc5810e822ad2001c3490a921d0c34c805b157a0cd41e48cb7070e3a7407b80030199016e7218a7503de038c34a805a8d332afc5408ae3071e038c34c474382ea1a0c1168881088a079c3098c6f1db603dc11787668c7f356c678461b9ac2194a1a4c34915391606012874286930d2454b8a83152a11b419a8e9f1546390c1e48aa1040a351469c822d01ee35ac0668d3b0b0111263b8874481272b8c0498abe8693112454b8a95066a0d244a880230c7e2a8c3b680f70f4e0f2c30d87428edb19740b088030eda2a6a401c6b50cba064c15783c30dd3060c1db8297041239d465b463f952e0f2420086e90c370e1c30d8c51100629c431f8c871921200e052880b02c2030413c4349952a0cd4401842b069203da418c581190e341a215c2550cba03243b280c3076e356c65b81fd0855200e54a833515460f2465b83871d3a03dc012809089ef0e5474e44cd89ee13322fec335067a2552224c831152e200c5508a95066a11b412c89df04aa19740b0888514e21a0c4a884490bfa347a40fc81f157a25842368672903f0e3c40f8e4512a920d619a846d019920a641a88290a9a255241ac81f1a260cd44aa483195462a8454b8e4315291ab65648ac70d5a2aca3fbc9610fee2552414c63d003622da413c1e704b51d0e1e5874282e305c476748259d4a2562410c869009d207e19e8d12901f0abc55a480b870e3c1c401480783ce016a401ca97071e2a823fbce4312c5016e1c7805a8fd70cf440e47e98fd22afa3ddca870f763a7c55f47bb8f761fa62338ab68fb3119455b47cb803a1f2a0d9c1e703651f2e1e686808f772acc5528a870f762ad454a82dd1d5e2af474f81c71bda1f1e7738aba8f772ad454a82dd1d5e351c55e47b99a861ad23dbc63710ad1ed600f87dc8f5f009466447a9803e37ca3cbc0c90141050e12181428f1b178c6b68c5e8f13008c00f888e8f0303ac758856c853f0a7c018458b8b16160a379c3c90de51dee6ad814a8a870c4c70643eb84aa197435a8d8b0186150c1f5476f80160bda3b6c95115323b6454e46698046007c44b44358cd22db2002c0050f7210d23b3c089038e2afc3b38abc8cf719ec5d34767846a322464c888119f614b23acc0ab00e11d4e2338c0e8ea3371448e47499b2214840bb81e702323324333474581fa0aea399c46517f9022e045803515811c8e236874919410fc61f883f51a3913c600584f08e3f326c2228c6b0586332238bc46d08d22e02385c5e50edd1c1e236846918511bce2378edd1c191bbe6c881770a42079c08c8f350ccd1b8e2348ad089c7002c271412781fa049c15d46db88de11b45e446cf88da11a459946bf88da33ca35ec00d001622c2357c7cd1c591a9e2df8a788d27) (ReplayFast.packedGroup 6 0xb417e8b4516e23acc5b042fd812600b417e802300be2d0c5b28b670a261c143b98ea5071e2d8c1578b6a85fb00b40498cc905fa13245b282ad05e22e042eb8b7889933d1c415805f16cd0bf602f8b4910562d2a049c02d05fa017c16d84c90046006c5cd8bff17fa244419e886b1d4a0b5c0498bfa89930b6c2c142fd805a0bf401080f70036008c02f85151912334c2e184811932316c0de85490992115c753822d04963a6c40a88808993006c01184c90a8a24643f5891303f2246a2a4ceed0075145660e86b50cba064c33a8ea707d512866ec8b9e85fb00b400386370c2a332402f8583183a145417e837904aa12846ed84630a910bf6016805f1992160c28a80070c2a0de42b5814f0fd63b7c3d982fd181115262a285491822301c3f581f9029d15261488c448a8b348416e854398223d0448b45158d7e2e7c4158ba08a271c5c2894505804a14142c144c980361322289cb6508ca2d9a267c3870b41132e00f88908993017c48b44bf9846119c60a44a18382171c3dc447380460cdc22fc3c908de06c2219c3350b610f7e0e085908693053411684b2824f0cdc1ef404d927e007444b402d809a254c0168ab100be0d2455385d5154901360268b5312fa00b45af8b510046017c3ca8e92809b00b402689a3135a268423783c90866263c2f388931d4e049a219c9a313420f2407b823500be269c2be856b13550f9e2d585e107cd03f62338bd2809b03f402643c39d4e07ea07ec12702ba1e9467e404d805a01341e1846f0866240c00486ef120603f477a8b8c886709f4016804d0dde00b402683c300461754484854317250f0e016804d078600345cc43c380be1d845fa404d97b60f0c02f804d17aa117c5eb81c10865117e0cc812687872404004801b0e922f5423583c3120110ae010842a889300842bd85a9079a07ac3e0858e805f054418d802e886711ac306442b99921e321f5ccd90e890f9e64c83d087bb05844ca86b9132d0f4611a83cd1a6a341c34380988787006c26743319bda2a4a191c3f706410c1e1898b9085fb0b5c63b427d801a002447741779532002c45d402d805a2d4c5a0897d16a22a1400681770046001c31185b282ef282c32e825502c205dc13e8b58805b00b4553805f12a62a9455582fd06721cea165c4bd155109f6011857b0b361b0419c83b71041082e00d8dca81fb37dc4d1402d805a03f20ccc1e119f905a632e86b5016605cc704806e81fb03f40b788ee81fb05a407e816f120e066432e82cb0d6906660b78331120105be36f812682d3240c4d186df179e008c006816917c615ec2b9861d18c22f7c3c9846906220dd418381991e0a0ca45f083dd0ab205ba093ccd9024d05a64d18bcf0046003415c410f884a0e1c7a7402d805a06bc004820b00be2f5c07e8cd9004e0fac21981690b76043c2a2420b838212840788480835f02941058cd902e616ec69181af031d00b6016898f171a0bf4004827d0dde2e4a13ec3cb003e09f2016c02d05fb03dc32e86b502e60b2e704818f99b2062c037402d803e00b44d183cb087a2692016c01f001200b40bb81130786364202fc17702260f9c685818e805b0c4c004802d17c20f2c271832317e60dd46cd807517d6079c0de82fc805b0c4c00f800908da0ce4767872d0c320b5c2c98c6100260b2c02f83750eb200b21e1c1e70232199c0048cc88523002414843bd801a002447f421b83ce086a1b4c00d001223721afc00d0afd0d260018aaa868b000c55242db8e0e1ccc5ff414f85b611a42368c4281e3053c07842fd82a21a72174c3030e9a0dac30242bd871e31a407584c907a10a5e1c786468437341c66485e284330c4c00f82188423000c553412b9a8204ac00b807507620d9a102c51508bd07e60978d4905d23d520f5cd830da907161fa83d6832f1af453841258bf622da066cc830295028e011854c80070d240018ac51572028c74f8add0a920f246f68ad903aa07aa051c00315722b141a481250146000400588bf15a2124421e89eb076e39a2051c00315721b8c00180cd14f6028c56d8ac515720d2410d8acd15a214742228c5705fa2b62092c003158a2ae41a48add024a0004379412580062b1455c8add07920d242a48ded15b2028c56d8ad11bf6111432b8acd0c0e0da2066c00301462b6c1a480cd024a002c10388be824b000c55c80a315b61c844ae80231e8e2b42066c00301462b6c55c83490a921c844ae83371d4a0abc56640a380062a3455c80a314f6038c78a8ad08147000c55c80a3019a0cdc261895c819b00040018ab9069216fc56840a38146000c562838f15720d2431e895d025a2b346fd8ad08147000c5628ab9056e2b72049c5f5025e349c417845e8007024c0018ab31d3e2b240518ac7040a34e407b8d3f1ad5028e559846d066a028c07b8025038e31c2051c33519f22b24289847c8127000c1a48e9f0a92024c1028d3901ee071c6f68df90f8d024e74f80930fee17f40e28211088a3bec79a81f881273a7c09280a301ee071c0498cd10199028e74f824f01921d9405083b707ea37b41eb841101462aec56f8e4315c1049674f8329066a2afc55e838f1bae2aec05180f7038e34d462c862f045a1a3440381ba814734e43c784e51a1e07fc0cb8ef680070d2400180a3024a255a103c6df03f6052c1268f22824b0cf455980231d21))) (q (ReplayFast.packedGroup 6 0xdc4a88ded12bd00de0428037154d02160168085006e29ca042c037154a008c0428aab06722a4c2df8aa8810b00dc042808f154a008c0958a851526044c00588b50dbe1b4c24e8f0503b60dd477689e1194618c430e82ca82272a942bd861d155211a41888241061207e4557408f95622a940118a93079210f45544085806e2a940478aab02ca11b419c808513c20f2c3588279070e030403e4085806e02140478aab154a0ce4236802d00460df2047c08f010a00dc5528e9f150a2a4c00588b50dbe1b4c097849d155e0a8c37e80a503fa0e5c06a807a814b1b7c12a83c6811f00dc5528023155a2a4c1bf8caf05ea160a042c085006e2ac423783c906622ab2042caa5006f00dc09240518f7e388201bc02d006e04840168a75006f014401b8085014a023c011833702d211a4089838f0ca632e430883b707961a4407b8253151505a60708a8f02570944023408f80460cdc0958469011e32e456a412b80460cdc638808f879603dc32e8161011e044e55085bf15a902960288037010a008c19b80a51d3e04aa052c00303f20cdc0894085814a021419b81691e5a32e454881c9038d02160528337010a141c33c8a910392071c0e78cb6814b029430d8168814b008c19b80850a0e02940b98aa2814b008c19b8401079211bc1c3830b09f231bc3e4408580460cdc0b785bf014a3a94565403780a200dc0c78003010a2af41c781ef1b86038c26e8613193a1a5440e829709da0ca40a086b2827707bc2268edf0bbe18bc30883eb191502160018555152a04ec45b85ed003615dc101817102322ad46a480851c1d04ee2aa86d30dbe127428580e583fa13d201bc02d027607ec55f8a95157a2a1c1c781c9006e34d4072862f18b60b4c16080a50cc907ee55f8abd071e07bc07186370d2a0dcc27685230a4a22020cbc4450c260b4c16086648277000c028802d02761eec2838a87039200dc0e38021032e17b43698437008d065e0e7858e827701440cb850702762afc05280030da601440fd8db301ee058c1c584f909ea0e1c2ad866507720aea0fdc7870bca111464e85ad00020f4407b81630efa0e2c1ba8f1709f1065e028813b152a2ad40528741070e02040cc838a82772a5400188b70bda006c67680070c6e05c455a85071b86079c27c84f5070e156c6a5836f05ae0dd46a4813b19d105c645b801b19da1f841c387c90101058e1218d2e80a30144092cab300460cdc0b84051824a00b40288a7d14ea29c40fd800306f2058c0cb41fb86b229fa0b1c6df0da61274151840d0df901460b1812503f601440118337025608040e484030871080656a8a9b06b22b4a028c023066e000c2aa8051025507ee0b18023066e07ec10085bf15aa1f545694201953e1f5455041fb82c60cdc092800303f2044e65b838719b6079c01183371b86184c6378f351c420c2c18282bf022507e61db83cb09aa371a0b1c12502c6063e74f8a8682c72aec54a837f0fe61464001848b031e2af41c781ef1926394c43986a50c5e0cec628868d1026313427681630425063e54a80030aaa2aec1bf818f156e37ac45b86d30dbe12741c58710831f000c2aa8abb06fe2ad416e83b2824b063c5598a9515762afc09280a5156e32246f6853d0c9e071c23a87e6824b2a541bf8124831f0cdc011817102de3a4c0b9c5bf15ad05c67488a9682df2a8c33c8a9482d319e4571412f81c63c545544121866e008c090412b82e22a0a090c6a714e1045e0238aac805b00b40e482010b76045a089c469153502962a887e8805b00b4049805f0005024e0528093005a174c00689930226267c28a80010121044e006899300be174c036800d1332044c19a846d00da096410385d0814b024c01680a500be0034090804900022eb45cd8bb308de0cdc17385b1076e00ac18685db0cee090c12581411e45048602f8121066e0004749800d0db62f2419f874d05fa2f32090c00d174e017c0068ba11df60e1c1c78f3117490296016809302de0292089c16901ed029602485ed0012003447b846901c223f405288f90a4204bc11b40a5801a002423480e111fa0bf43b94093812602944c08173005a017c4c3897f0226260c090898503f214744c441218c16262a089c75b0a9d029602f80a502e6024c016812107ba044c4e389af13820cd477a8897025617d40b0834d07862712095c9bd1bf626fa089c3dd022604bc15481e7191212044408c99037a08b40a484571a65044e1ee87871912172464c812b1a46053407a8119022605042318d328243024c052885f0d6a05343c385c901ea04640b48d32814b05cc049802d0242017c49b8987014a263423585b712fd029649b8981130e25fc382846d04b2262c15780a5130605840fd854f0e461b7c2da412180be024c016818f01ee0f7426489c1135e389c09082e68993322464c85e10b6e26ec2c88eb1110d0f7629a89d508d626d20c7c173012600b407b818f135e389c4e08d97137d063e0c783dd0552079c0fc885f0b6e322444089b919320fae348822d052d0f7628289b5136226cc232844b02de22520c7c505136e11dc4d9417380be00b4049897b132626644c8833502e6267c721899d055e0f740524173932213244cc86b50cba064c0b9846d0386266c1f581e1031d132649c89970992145602f8998899311942db899085fb0e1c79840938126) (q (ReplayFast.packedGroup 6 0x10c5a18043168208dc4bd8d6311ba2d243eb8b4908d2007c0b485b107960cd45048ec1169508de6b18b41066e008c5a484690fae16c2028c3370b0616c415f805083e30cfc4c1414f8046007c44c40e38076132a021c0e300862f3c0a78d631205053e5c682a917bd038e02180e31ac607c40a7877703c61c4c0a68375050a241c1898236850b11a4188849108e21e1464d88a70a760edc366414f829e2fb41c58906829f1244142814f114d0a16234844509220c4400580c31de63cd451a83b7087e26a2101c21d08d2195a0f8c1f11ac623ba0f8cb9102d20f2c50d814f8cba0a3c1d940e380862e2c0718e1103c61c4c1ba8bd3120237ac238800b0636268407886611b020e1c0f8808081c7358c5c58bd306622f5c48080f106fe37ac65883eb1341010e142814f1c22010c18280e304050a160a78df50232384402183050e260dd45cd8bfb12220bb4005810b0ebe07bc601414f9ac6053c14280e380860ad407182831241038e78a80e305ba11a41888dfb058a3a943a0800100160cac63587a10f46102a15ac043060a0ad46b1891e856b010c1828c250553007c0058f46850b358c165814f056a010c18281a7020a0b6c4888bfd0fa6005c1b38387076210bc680807d050a0aa441942db92222ff4005831b002e0d9c2ff83b51b4e0b6a176cbfd05ba173c5ff42cb829e0ad4021811905ba2ff416585cf02162ffa165cc0306b2300215ac043060a2fea0a7c043060a053c101cbab08d2080c08c83c3002e0d9c0088993076210bc1d6806305d9080e5d5846919a631444098c971762079c1018bad1a7e1d320a7cb9b00870c140a78042846f007c0d5414f83c60b2c6fa81190eee38443898375029e08dc15a82dd05060cfc6d4892b021624b215ac2b5124a002c189801f0aee0d9461c820318790ad62348f15058a19942c483d2846f0ad45e1815503ba08dc4cb83bd057b3ae43bd42b588d2171433281e71a7d08de19b8873070e0ad41d9414f8e260dd40f182cb1bea38440a78ba5181a027c48d8c1507a232c44dc83eb05f9053e38983751bea04643bb814d03ba078c708809f029e0af416e810b046e0bf448a8c1100160b241a6856c85fb0b7408c85cf136a245c681831b0c12210c3848dc50652003c27280c4846f0b7411b8542857b301c489831b0356006c00e89b1018a095437a87030ef606a40fe86fa8357002c10e8572829f078c7088b9d173e053c0d58990829f07743d885eb174205c4149413b828210b2021c31d060a053c15e804302760a0c17e833f85ba11a46fd874100020cfa17ecd631259010e15e82fd00860e3c0718f150f0630ea021cc3d188211a424880c314b6095402142fd866e008c2df8c3d0faa30ea15ec2bd06fa0bf422685df19a6322c23486bf045a36044cb42fd9786267423482fd0b890df619b837d01c21f542348bc086fb2f0c23483c2857b2eec5dc8bb503de11a415e414f860a0c741e3837d02760f7460a8c1f13720dfc36280c31962053c1f5cec101890f761be813b07a30b746b1891b1e8230521e3c31d060a2e745d2844d0bbe18bc3ef8eb11ca50ef60fe83bc8787334c62884450c2616841e98e20863b077418e83b2877b096c74c43b383ba04c42f582ba863b09342ab831c835706ac17ec1e70403077409885eb040106ae0ee8d63035617140aa82fd093a05f40eb865d05250e2e1bf876e86fb302c39b8c0c86b3204c43c87f8869b0d343ed4237846e34821a6c48f1bfe1802021c9291396010c52d42b584120202085c2dd0aaa042c0f38cdb09ea0e1c27f849309d1042e08582b50b960e1c31d87c285df0bbc705433f858a0dac21e40b1938a300c0588c2c86770cec752844d12620cd448d433b9226249c305892886632f5c5e980c312010c7618e853886132fdc4868bef01862f92182c2af1ac604e407f42fd8d7e128217ac24d0aae1e44299862900dd0b2e0f7887b071e1c2c1ba86951c090016005800482f709342ac817b094e09e425b8347082214e2160cdad01ce3702157c1dd011e04cc6ad848c81ff34cc07f42a98196083214bc3cb02d109e607484aa8213042c08481e702c20a6a12ec25d0cb61642103c893134a24ec0bb89ac81fb081c07e42598ea6301a105c33508bd04ce0aa813301fd0136105804c84a7002400e879c846f32f443342179d6a051a109c01f1205081e234846f17e103f607e8bda84030aec068807a83f7046425a41cf9a12056c0998d72831f079c4118c9d0a7a119c3cd83730a4e06a41c3854b099905de18b8ebc82e72d445b387b116c505c60748ec502df052c0aa824b057505a600f8c7e805f002401740db8aca036a0b2c4690ed504de3ba8176825f0ef4336412b805a1702092c6bd0b9904862c2802c8147021453b409381da024a047c1370ac50216261802c80ef085c2b34037806e255c01b895b006e254401680770bba11a4042812b129e12442228933193a0954231806d01462162042c03712b600dc4a8802d12be01dc2ee846918f21dac0618933076e39a44454077806e258c0428077011d044e1c780e30f6d01de01b8955006e2544001802d129a0f242378df9056e11143c3893312c231bc2f281c91cfa253c4458c9b0da6058c059837500ee06f40ed81ad057603a41c5822d0196156c14d408f806e254a042c03712aa00dc4b1846f0792) (ReplayFast.packedGroup 6 0x16440de86570cd6334c32584af05ba1d746c9844f06ea121206dc68f015e01fc57d800d01b618340e08b2081b7141c30681bd054e353c709827b029102c65928b1d1b3a2c82057c0af1622036c5808b330d9e01fc0068311165237ec5988df914021ad40a6851b1d5a09fc59d40af80fe036c0588af9161e1464076831116160684586872f095e15d42488477119602bc07b80b3034a1b620d0c31108da03b40d080f70d6a053428d8b13038209fa0d0c311001a009425e8c790796180c30c8b1310ee067e1ba819e8163085c19a846d034202c47528b2e842f11b422281a1001a3cd412e80b1059a25c2058c46d066a111463786050606085c058425d812e11b42228c6f066a233c17488d2834311b42228c9d18de0cd40768aff15fa197c11788c9093e03da094cea505e617fa06dc0db1602036c5998b3f162201fc00683111bf62cc459483c91a4a05942398375167625cc7098e4b04e206f40ed854704ba356c6cc8d0f1401036e03f812901b606845878819102e2ce419a83c90e7202446698c67003e316c3a582d1071a17ca0d0c0db0252137c3c385e5088a327463781a110021ffc58b8af90792215c39c800d06220dec7a18587060506860768335045e03dc0d08b070c0a025410bc36b0e9906861e488570e7206d433c8c67070e0e341c487fd0ff6259c18a830f1a32079c395838281b72c9c09480b189be334c62d8afd001a0c443028f4316162034408809505b2102c3a5407f81da021403f8ae715e203b40428ae915ea182c575407f81da021403f8ddd163a03b404286cf00ff03b4042807f162a2c140768085167a003459180ed088a025c79a88d912ee085c1ba8b2b1bf21df407b407f80fe03b40428afd01da0214006860d037a2c64593871d0c0901fe0768085088a184c03f8b11163e2c042418653056e00346fc82cf12e62cfc07b8b310d6a197416680b11b1501fe0768085088a31bc30387870b2e01fc5848b0f15f23a841888491001a11dc1bb837501ee18340de8c631196007c73e8ef502a23cec24d83bf065a036c3c2407f8f0e1794634848306ea0edc0388075037a09bc07581ad03ce08b403d80810ac23aac20d842f075a14e46948013105a01fc11281a085531b4c6ca8d8102ba3cf2123c0b301ed08de08a84a880c30f24567402f8636018401742178f0e17242b88875061a0b5c1b1421390362312103c005150506060c0828b00a9043e1e4810e80cf1104033889a840311bc66e41f1870e3562067c0630686033a0f5c5990939040e098810283bb04c409a8103820607660ac82bc8207085c0814135826a07620e8c6130f9105ee18b830682e7007c0b941798f0e160c6e2801f018905de1098bce82e70094454410f879a0312084c13906020112058c24704e61e5a050c3370b45010e011801f113d00166b1800503ba17ac6ad80cb026208041498cf502950016050817b000a2eac47980431766287c0bb8b9a8143010c002804d000a010c0bd802b088a326c64e837506e6043c419404d8ad219ea002c1091ac60ecc0508043016230d400282a91b01001602180a1016205e40bd8173076607740268731000a07bc08381eb03e105e64918467124102c60bc80a10f0e05ec05888e31302283c0058d82816302842228c6f03ba0a4c0de81e303d603ac0f780b10611061e2348467180905ce5bb846716e104260e88cab01f5041e29784be814302840e88cab014203ee6bc8101030d02866b181dd01f602840808d5b055e0eca080c1d71d32040207dc0a1019707742f581728153056471b40a183ba02840548cab052502a66b180a10406078c1038043019603f468d833118d6326c16180a8819717ac0ee80cb01d203ea07fc51f0869032e0218c1d19a60ad462d80ff0016041c09c833a814317ac1d981dd040e010c12580a11e4208dc08081190496334c62880cb021108de1d98237049602cc1ec847e846f06f402181dd0bd602840b883b3040e334c62d810701d6079c03f41078e0a041c11b42b58406160a103c20702f30ecc0bc82af82960aa61438200850b0aac2b7860e840f07741d981eb195607c2101c7e5065e03120f8c2090526032c03d41eb8766082403d828f051611fc07dc0ff01f6051a0bdc5eb07660774147816e82e7356c0b7c16f028d05a61aa82ba815311141988f35040d02860b88c1c80ff032c12580a901420fd41eb840f00fd04ce1bf81ea816f0c4c79d40518eca03243cb80b707ae103c03e404399ce01440218b4516c2358c471801f00162d4c09982af16de37ec5b8413396c22d4c4c083370b7e2dc2085c46d086501466738169008601446b182af021604cc3bb81e3029a05cc46f8b57003e0c4c101417382e611a4188833f0cae239400f821c8267042c09988df16ae154c5ad4133826605ce473828316f104ce234833f16fa030c472410b96a22d8c5b288e100160c6c42187d30bfe0ca41c7851316d605f4719405182d2010c6b181331bea046409c805116a225fc5b18b6511c205cc3e9810b071e2daa099cd63026605ec028c05116ae2de44c288e70c860cdc42140518f1211a402881f112f9014602887dd11bd041e3c485130e0a041a0bdcd6316a225fc5b18b651ea62382099c1dd1ac6023c09982bb05ea05ec289870519a6316c11b8789020f16fc08385b0846f2d4440e8b6a82d3)))) (q (q (ReplayFast.packedGroup 6 0x48c0b38b1908ee0b747a08b21119a1b7c0598ec703b601ba091c12d1d3e11a406e8ae9032203dc0c4846916362c240b3800d05ba360c2158609037a1c7443840dd9d3e04b45748b1b161206446ca817d05822c8c58c816701ba0b747588122827701cc74f812d15de2c74587813b12e236540be8d810cba0b041168b2701ee2cdc1e58025071e19543b1863103ce01ec2d48cca827704b40398b0f165e064458e802305e2059a096c17f0059039e67c807e80e704b403980e6823f3a7c078c03500fd039e34980e5806a000c0784073825a01cc2aa80e5006e00d40c480e702ce00340d4811f045a091412a825101d203dc574850d0042086c27a411f8aaa371c299811f07aa0fcc35a813b04ea383c074813d1a5106a603980e5006e04b401a8167001a06242348b2706f22c3a0b3caff08d22bea08fc5551b8e14cc1f9811f085a052208fcc6d1c1d039e072814b1b5a12e42aa84ab01ce091412682bb0a1a0d1c7818d1081cb15540be82391b5a12e424e850d01c901ce74f80731b0208b40b38035034a2a1c5528abd156607bc645838f023d059e039817d0cba04b411c8e9f032206a457d816715d106a60be865d08d22bfc57781678a020372039c12d00e600dc01a818902ce11a457f8b0f164e00341bc4167806a2c8c57d8b09163200340b386df0da6127409e851108c20b5c1dc87e282cf2bec0068b1d119a361400d815104bd04b6096802c80e7059c74f807282cf059c01a80371b2a05f411c815f05623b5c25c8204834b11a406f8a8a80e701cc0c8ca7908d229d2039c07308d22c3c5778b3715fe2cd4593838f1d1a070406e897080e72c845848ae916462bec58e8b19071e01ca0c4c97108d225aa0b3c1671b2a1ad40a386df0da6127409e80170b76088c22e84a30312329420784250a6106267a7807d084a105429841678dbe1b4c24e813d002e1b7c369849d027a059c0c2c071046600420b3c2eb070a0b3421283f907de0e6429b82551e9d047e7b385de819f018c06484e5019e226c1a083f10ea9022e06f80f3000a00d4001803702fa197407b8d81045a047c0b381890115059e01a8005000600dc0be865d01ee047c0028003006e3604116817d047236540b38329046e009c0c28189879637e42f88aa0830b000c2458dd3006d059e0028025191a31c41e58ac6823f00d40028003006e3604126817d047236542aa8dad058212ac25c832902be127437e850d070e13d40e882d481e7037c01a80051552146407981c30622047c07b82550d6a2a9c0a687851e2a11142cb8c9d08c622d4005801f01860a7a08fc035000a2aa428c81c309220842079c005006a00dc28c8d9502fa3604554814d0cba08b407b802503860c446468aaf0aaa36b425584ad0652130206fc0df01e6001401a8469155103ce00280df006a11a456180df006a0014001803708d236540be8d8104721974116824d01ee0f2c2f88ad50aaa36b416084ab09720ca40af81cb196d037e234846f000a10ec2b4855101fa0034079862d05ee0de406f8c4706ea274c0258c4901ba064461f40f388d211bc61740df85fe0e3c17d869a81bb36541a48d8081b3008c338407782fa36546c086bb0472092c0ce84970575012e08e80dd096a05843c385e50b92012c0d68e630475012e245811d01ba047c25a81ed03d2069410b8645000203cc004816119121aac669864b088a184c3c3859f03520624025845108aa12b41ab82e10952129c194854b1d2631c42d882d50a520eec1e2847b07220c7c31386408097070403b80d901be108428186970696059c19b804a80ef01dc0c2839f05a5062606e811f0352122c08e84b503da07a40d282170c8a000407987870bca06fc669864b1bc205842228c9d106e15e43518685031211541d184431719062664486ab19a6192c245818508a212b41ab84a9094e12c4194854b189e11ec2944185874a01da079ccd30c9637843c385c9053a06240c2845108a603cc69e83a50352140c34b869f0d421adc31a8617045e0b8c1a883530b6108be222861305be08c47498c71045e0b52118c333081219441dd852c837f08c40df81ac845f0f141c84217823a12d40b087870b92085a0d2c11d096a05843c385c9023e079c0d28217999e21520d2c445193a00d40028bb3034a096c07b8d3f0ca9069601a8081133e133c0e140dd806a085c2b4846f023a00d4006822f138e03740d2422f801a11bc01a822f135a008c3cf422f801a00d41bc873c842f36540a68035042e00342b44217823a001436e80f503ce171c664802504b603da0e6c44d1951070e0028a93006a2e620d2cbe708de2f3a0cbc1970b0506860e480c4832f0e3c0cb419f81b6124459c40db88de37e2049c4671e5d01fe03f80b10e42024a058c0af15ca2bc45748ae700fe2bac577800d066a11b40da851d06222bdc579854f15da146c0a686b513e60f2c11786030e9e067c30c40af816202bc58f40b180fe02c40578b1d08ca2024402851915f6003406d81a11642141c58c8757105618342e481bd09b20dd41ed857110ea360c1868d8505ae0d8c4b541a1801a11940e140db95f62c745848b1b05ba1194225886b0b9e23344b581191ac902c60578b090d1e02bc06d8afb001a111430980b1163a2c6c39785ff1a42233418681cd12d502c63c385e5164a2c7406280b11636) (q (ReplayFast.packedGroup 6 0xa8c152806b027e02fc03880b909b101c6083801505460a9409f82091caa0d9a035c015054201cc03585e91a9d01ae00a8209007f01d40378e550179005603880a7024201c400a82bb04da00fa00ac015017e07f40408387028e00dc112801705ae06f40a6814b045a06141ba8cff00d62e2c0e18b8d0792214c5a0406b809a1da201fc0bf0556066405d8d7d007200fc0358322824333f415d81fd032e08aa053c015028e01c409080a702460e5c1ca80d5020e0d9c03d81fd027d048e7a7807d084e107c27940a780e201cc0838123057604fc13982671cee029c1eb842f06cd048e0fe819709f20e54091412180e2048415d81fd032e13e420c807b072a0354091c09d06cd04860388073017e041c155826d027e0a9c05cc3af06cd01c60348121002a051a01ec04d192d005603880690326065400a803d00720ff41b0832080e301c40b08073006e02fc15d816302ba34bc07b80d7045a099405c8123033a0432091c04d00e600ac1e7800d0bde36cc01640b9820e0aec0ae8d2f04ca09ac05c8d4f075e16f41b340b9857634bc135826509ad02761128eec80e3065c0fe84f9072a01cc03d8123083202e40c4809d07de01c205cc1610172067400840b980d6110405c80a7028200fc1fb8070833b04640cdc04d0969065e114850f0a1a0d9a0c8c2291ac906261eb8413081e13f20c3cd2d1ab5060675a818d037105b60a58239028e0a1c140410d8dee1b9407786ea81cb013408640bf839202fc072816c817f02fc0dd81b903fe1aa40a4417f809a16da0bac04d1be502fe124823f057601a40ab80bf028d059e026819682ab0c44587415386222c9a099c13304423592099c28719ee0aec1338dae825701346fc410790960212043c261010d03fe0268cd2814b02944b2896d12d6259c4b880ff005a31e449a8165079233e44bc40ff814a25944b6896701fe25c44b583e50922041c1ba89351cde3852083c0a512ca259c4b8896b062225b4706849112f219bc49a40a592ce25c44b5896d014a04ac026810712da069c4b3896b1c2200dc4b48df9126a02c43698163026625dc28d814d0fa2055415d4133809a25b422d8c68814b041c6b1804d12da25ac4b38971005a05941e48979034e25a41bf8c6912ee31e449a8107006e029403f412b92de0cfc4b44107809a259c44687b512d50406026865681ff006409540fd809a1112078c0f1009a32242f0809b029605240b081fb1a6503c6002803700e6016a06fc04d04a500be0268151005d036e02685e6805b26a401680db035e25d206dc99b009a001401b8073088a036c4c480df113a1ea44db40df801a26dc3d7805b128d00b606f807312ea040401640df93b2275c06f89c281b727644e180f1128e036c4db40f1849e35144eb80df856e26da06cc04d0d850346026874080e7001401a803680bf01342c140598302095a026c07300be307406c805901e2119c592800501a200dc39e80df01ee008407e8c211dca011c0268287047e0a4433e816d04ed03f603980f1030e017c039805901e2119c592800501a200dc026800d0e7a037c07b80211b061382078c05917fa016402f8b1d000a034401b8073009a003439e80fd182e036406f80f7021e0084099868118263b9c08340df8392036202cc0d901fa017c039846f08d22ce400280d1006e1cf4026800d185e059c0e4805881b3017c03980ff02a6037c03980ff00e6054c078805f164a001407b804d01a21cf401b8c1700b60364148891c81e3017c0398153164a0014068873d006e0134006858d0c6e2194010879f1b863014078825882a701cc02f846f08ce2c7400280d1006e1cf4026800d02ea03dc010823502a606f42248bfc82eb01cc237805f08ce2c7400280d1006e0134006873d02ea245400d8ced0de20ae43cf8dc3020e304c12c81e703462ff20bac07308de017c2338b1d000a034401b804d00b702cc0388eed06ea06f40ba822d014e39dc02d4175835a12cc2f1814d0c0e1c6c33b40fd80e603f20b6c2a303ea0204273807a82cf0cdc01183cb1b0618cc799862307fd05560ed8eec813708b40d68d07037a079c037809b00f504f60de81b280bf01cc02f8c1c8277236c0058b06823f23e400d899881e32e9c0f381ef0102308c1c381a30cfe3082068c07301a2307206fc46901be2ce2068cd9502fa08e406886bb033a018c0af40d19b0203c4039817d0472095c068828700f503c6039811f027603c433e807308de11a4497413b804e047c6c0823f1b2a057c03281218336004208fc073183903c615480e580c607d40b6801081bb2c3c0a888ca811f03c453d407381ba047c0728073000a04843f6813b08d2023c587413b800a0624466801b000a23340b38d8503ae183c096c14d0355048612a81d70509023e4698167000a0a0c0478b2e81bb01cc09080dd064a3be206ec073023e0372090c073023e091408881551d86037208fc07301ca0402088c2451d6d04061938d630241039603980e509f605d4341814703b2044467a85b881cb01cc06e8d9502fa056c0aa81d90cba040206ec0050d2501ce03980dd01ca021474f807f14e903962368085023e29ea06ec0e500e701cc06e8035006e36041168e9f02fa36540d282c10f762a9455e8ab3039a2ad2091c1fd0b7503760398e9f025a064409d846916122c6c57480dd0312) (ReplayFast.packedGroup 6 0x3cd407e410781fa04a4664405782b2050a023ca7119f2093c5838aff002a011c46487cd001e007c0a882010a7a1864335805681cf2be45388ae5015e041c2fb810d01cd048600a88c8821b048403b8b04820f3b0457c80e7814a29c40708b05066e024c011845f020e2c1c0fc80e681f71f3457f408d95ca2be4003808d014a0434049c015024902360038af9011a3a7c583409187960482046ca7115fe00940498091160a2c046ca814d01f61ebc2e3808c81f7005407d8124830f017c0ae8006830b002c0b48006817b0dfc05e4179968a2d845b7816d862602720b4c01f00bd023632c808c82c70f2406d88de828f051c0a4824301d105760128e1682af19740be807e809b01343da4153809a1912094c04d0251050602687a8827f013438f4133809a05e2050c04d0141048e0268240818701340614121809a120a089c04d10b1038602680e0821b01343394107809a06c207cc04d10e903d60268ea481e7013471540ef809a3cba075c04d1de503560268e7c81a7013477a40cf809a3aba05fc04d0a5902f60268e888177013439a40b9809a3922059c04d0f3902c60268dec815b013433140a7809a12ea04ec04d0bfd026e02687bc810f01342b84081809a17ba03ec04d193501e602685b080e701346444071809a315a035c04d090d01a6026830a80af0134244403f809a14aa01cc04d1101006e0268c8c801f0134581801511ae1ed4003cb1915f6003c00d8a751612015c01f800f0036001c53a400f801e0dfc01c8b20801f2c240268b1b05ba003c2b6403980d229d458481e3007101a6003803f00ae2c2200dcb19003623340ad80448037013458e8afb027237d40618b20800f2c2403f8055001a001c6ca8057001a001c0be8d810472006c574803f807e068200dc00d002a17240a680f9037a179404d8292800f006c00340678236057a031c3490295015e58c804d16420dfc0318057029a003463485831646006c6a281f7031a051a031cb2115d2016e0e0800d00b301343064057809a003402a85c901ea04643bf81bd047a005a02ac04d0f0d003e005800e807f005404481d50e32011a01cc04d1c22396c4668d8515f62c6c00585fe8037029400d800f919a381c0074033809a1f7200ec0c5003a017a010c153163100566b1800e8027004c58483391621004e19e8337163d003e00980bf020e015400a8033001e00fc00b8eed0efa076c1d883ef070900560098107002a029401b8033004202fc01c85f7001a00fc00b82d700b211d402b4059809a2c2c58c833702a60b1a02bc00d08b60b2467f8609029a17940a4822d035a1b84574403f801e02740194015804202fc00a40398066003c1078021004e1b44776877d0166089c26986d70e4a1c9c1d482631da100ce00782ab0546008400980bf020e035c41682571b02052c2dd8033043e1bda019c0130042003c05f81bd00de06f415587290546095c083882d01ae00cc15980110e4e08a411084d70e4a1bfc2638af2801f004c05f810700aa1b4c08380bf002600fc02a8021105a035c013805702ba08e46968149051200dc13482650e4e00e436b86f7021a0fb4007870d0da20e9c10a808680af0aec074814b02da01c41468279094e0d7424c8347082e020a01fc163007e1b4c0748168807f058c01f82bb00d2055c682403f817e041c009824b0296061c05880368043004c05f8107004200dc01f80b10dbe1b4c24e403f804200dc00980bf007e015c03f403f804200dc02c82210446087c00b80111dda00fc03a806f088e0bac1fd8033070a131402d806301de1be42d386ca80c71b1c2d386e680b71b242d386ec80b30a8c040807b1d563aa41d5877d01a9015e0fe81971901008600980bf020e359465f80211dae02b40fe8d0100b601560588053800629ca009c0bf0026015400a8035150a000c6c086d3022204cc0c880211b4e016a00ac05302fa00540104055802602fc02b806700b200560318053030e07f40cb8015190613d2029c06318ea014c02a405980ce015c0098063017e01ac6ca8d8102ba0162035c4f7019d019e01a806b00ae004c0338cbf076a369a033c05700e6082400986fd00c60e5c03c8d6500aa019c0ca83f10266371a039c05700260204039839500b7359402d8cbe80e700d4035c00301e60d1202dc55503a6116427a4057802602fc010401581a60052010c063020e359465f806b075a3aac1cc8015883a015a009c0bf002a01cc01b80130042016c5ae8b7516d619e45c4405b809a016c5a88b6116da3cbc634845b01ed016e02680231be62d045a78f2d168900864bf897d1302263415b898a802700540538021002626e2010c04d00e600dc03e8df30042016c07b40a7809a00dc03e800d088a1ebc07880f68027013401b807d001a07bc64680eb0f0208b40de82d71dda01bc0098033029101f600a8073014e01f44ce8993131e044c4cf407d809a029c00a8037004601f41e18b96814f005401b8ba5171626445cd807d03de0e3c01082471d1d01f6026858a80e308e40a5828b057500fe05f8107007e01ac0388ea9085208840098069027d01c60838ca51d2e004c03a80691b3d01ae04082f900f900fe1b38017084e0eb41d8877d1e9d005605f8107002a0a8415182a5041200fc0f2808100f60e5414c84f50a0e04fc1b3403f802a082401f8107002a))) (q (q (ReplayFast.packedGroup 6 0x1cc7828059017206f411684db0296052413a8d5a80f3001c0338035121e01345ed4067800e00140338ab101162a92033c007000a22d405b8aa48037001c00280670116006c01b88b515620c4c10c801f070e080474e861f07ce278200dc00700ce022c006807101fa187479a8079003626b4035889280f32fe4486806b8792035200dc00700e21874033808b003608b4035890f01aa014468a406b800e03f464e806710ae08d41c38e9d02a1019e0038005120206245ec8aa5006a2f6c07e801b19da08b411a89a100a20312031cb8b000e0014549801504fa05a44774041800e00be03180050082019c5a98a8916c2005401a836911c62d140bc801f01a6025c017832916e603dc6ca8d8102fa090c11b406780d6019c00a88f3171a01e418b8baa80f3001400a88f3003e3a7c5d98079049e3af407b40799b02042c5d6406b800a01ac553800d002a05dc02f406b80ce00140358211002a01e46fe88b902da2b0203ccd951b0205f41338237008a0d0c740406b9d3e00140ba8025010603da017c0fd0c0e01c4326861d0b2a025c1ad84a5005e30ba033c00515662e6c00a8911009201aa031c00500ce01e40428b8b152a20ec41c8015031203f40a98062810b01e40338005010a023402e8a83006a2d3a02ec519092a390c1948b4b02fa0174255408d9d3e0adc0488151049e36043058bc8810b01e400a81c311de0f240bd80ea80f3005403c4083849e014203cc067000a01e4041838f025603dc0428d81049e3b0415b804d11d902163a6804d039223a2041c08300ff01fc68d80710c3a03544538491120d020e0028e9f006a2a1203fc1c902c62d7a03cc07916a23a7c0e480fd193a2f6c68d80c5110e02c41ba8f6b17ad01e60c4800500f22a1c00188b71d3e360455f824f0f96054203cc38f01a2041401a805501fa033c30982d705aa0ca403c80c503922d8c687836d051e083412d407981de1d42033c015000a019c5d28b4d154207241af807e80cf00540338b6b12360624035c1c90265019e002812b01ee072402688ea80c70e3c3098c9d0f660b54729837307420d4420283e10f15015e00a812e80a7079c76d4047845a00e2022c115094d00fe00f80b2806700541b4402782a6001a010cd190eca1e5c1cb81c4803300544744013883213d42af80cc801f043c01f4007801e212c003400f810a001e0038063001e008400c8013004e00cc000801f0046029400a88c71192014c0838ec11b023654468813b04860adc03388d8806701e4013c027008e00cc010806302ce015a013c027008a023a02bc047008a00cc0078063000e18ac6cb8b2f02122cda023c4eb004f01140198063000e009c0c28b0115fe0cd42844045801e004c054813502e100ce0078013000e008c052803302fa04d402b4033800e007c01180a5001e004c010806300661e64081813b0792011446488d3012a2352022c0af195500ce003801f0002003c0318e11119204a446840138026011c5008007008a358c0ae809b00c5004e0b78047000e00841e5800f008a00cc09d8d6302ba018c098813503ba04440098c550b4a06541c3806b028a056415d8557041214e4299829b082a1502035c183052a08240414047801e0114019813b026204d40f5404581260112019c0330126358c28c80d7000e00841e4809f01f61c3a019c00f000e017c012815d1c2203da00cc00f003200ca022c07f000d00ce0e481a70042001c04680f71d3e067a010c00f004200cc0228e11119d01160058afc80670084051800d15f90086003803300bd003e0078afd001e063400780210146001c00f8291164d0086038800f15fa00840228063000e187432680f3014a05f46ca814d02b62c9c03588cf0cbe12b419484a8808b003c57e800f00c62ca40038021021600ce00f818c801f01140078033008e018c00380ad07960b9c5808c79166502b6500809b93fe365c4fa4047800e0004012862d13e901160198047001e011401b89db1b2a29c4003819301590116019800f1ac601144fa88a30016061a022cd63000e011435780ac808b358c57f88c9052e001a019c007008a007c01980798126017a019c045000e007c013803300c6001c57f87cd00f20cdc06580a4808b003c02380450242001c05e81930d6a206c09d4045801e018c00380930242026c0c88139008a34240658d3281370dfc07e860701620bbc07a408f802a2352023c0ed012603b4003804700ff05fc07b4047808e33e403f8157014901fe0238cf904aa1ad400780ed00c6001c01180e1055a023c216816b15e9011e003813b0792003c023816509c600544694047800e03b40bf80f7008e039a031c00715f20554003806313ee2c2c57c819700fe232c708809b14e501fe585868b014d018e0318af9002a232c0038313003e01fc539810101ba087203fc06315f2001c00a88cb0626007c0cb812d0eed018e57c8197037a076c0ea81e303c22b9c539807f028e03a40314197800e2c2c007801511960e2c57c419585aa31940344193800e0c44357815b14f1064600a88d0815f077c0e7408d811a27d2029c0af00a5063600a88ce8277001c00a813a82df05fc003413b91b6007c09d805e815f069c057405780ae05ba009c0131ae1062600285ec82a3001407b4143808200da04dc00d013503ee35780fa824b2a9c0028b0a821b) (ReplayFast.packedGroup 6 0xc01a800d144e2f2c00f802d1a320e1c5d183c9196e0ca419a8bc71a1d007e009800d003e001c0018035179611cc5d1401f8006002400f401b805202ec00340138032006c28380070052000c01a80230026079c0fe820909ba062c08d853f00dd008e00c8017002a00a4003800d00ee008c4c88027831200ec0894023801a0054071800b000e00a40018035000a044c02b867900d9006e00580170036005401480070006006426f8005004e008c09b40278006003407e80150032009c47a8ced00ee265200dc015000e00a40018035001a001407e802b023a2ef45db88f5026e00c4676801b132100ae00380ff18b6066c01e816103ce3b6c0038003001a00a407f8c51002a00ac433811f11f20024089402b802a001c0018035001a001403689991122267c01889908053004400380030052015400a83690f9d00a60088003001a28240038035169e00645a38b4300160f2405080ff007225ea011c007004e012c0c44003800e001400c800d13be002c0038005006e01dc0014019802200340038005003200dc54b8aa115062a540458aa30792002c0018da10be1006600680110032008c014897b001a00440038035169e2d145a18f2d168100a60088007001a00d45a18b41002200345a7805d1689008e0038123003300540068ba506be00340b488fc802300440058e9f001a006407e859d18de00a45d98ce31326049c01180a1002e0edc62e80c11ce6013a014ce9f001a002c07e8c9d00320044014899f005613444ce402b8016001c00c8029002200146a38015002e01b40bf40299d3e0034050867901c200ac6a38bcc803f003400a88fa8033001c0068055002226440e480171b0600540c44011834e004200bc151000d00360038005001a005c0e4801502a237f40958dcc802f001c74f81a7000a005c01b800b0006010400c804d0f75006600380051d3e351c0e38151002a04ac06d88b8802f069c00b80118082351400a8007000a07dc21b818100ca3d340084017802e03f466480150405005e0038d7708fa05340b080d9027a0392006c017003e002c0068b7316c20cd4069801511c50036003801f001603f402a86130b12003438282d107a60b52006c01f000e00a400c80ff00aa002c0068015005e23843e78b63026600e612d8e9d03ce13bc0f840198032001c00f800b0052003401a8005106a017c07b81b70e99006600f802916ce050400c4029800e00140018a84802f007c0038005002e000c0054017802a00e4005800702ea01542c48101190a03f4309800d00b206f403a837501f2021c16b81f3002e0e1c08c82d510aa0bcc01489108073003402181330072001a021c043000e01542c480fd193a011407c83d306dd0116006800706ea0dfc48c8059004e048c0de89131c26246a021c007000a04ac07b803981e2001c01a801a803f011c00f8045002a0144005800d000e03f479a8613000a009c095811300b60bdc09180f706ea01640de80431b0205f411680530071010e0a780431c2600b2028c007008e007c0228015001a014433480b280a3007c0068007006a02cc00d8172808b011c00f8045002a001c0ba80f104050116023801f1b2a05340038101190a215408c80fd0c2600340138035002a0114489801b0265011600a8007001636546c0826702fa001411b832908f20b4200fc007000a00dc6ca8d8102fa002c133801f002a17b445b8051008a0134760855501ee1c5455e4051800a00dc55a81330e8e03d2026c007000a00dc00a88b7156636546c0826702fa08dc0228343051a157455b815f0186046c55d401f800e001401b8d951b02099c005817d009a005445c8dfd0626007c04e8ac1046e0ca4748404d800e022c00380050016005402680510626007c65a806101b5014646288bb0792041c000813e809b001c0028037002a3604095815104963654133817d046e01141a1855d02be046c028804d0425011e003800500c600540238a8680c7018c6ca8d8104ce05f4003800d000a03f402a8c6f0f9e019c0358b6f002a238c11b843116e101ae003800b001a01543e78067000e013401a801511ce06d4476406780c636546c08267000e00bc0028b6116c60054470815f16ca046c0618b6880c7018c4bf8175002a38e2031c00b001a001c01a805f021a260202fc04d00be0054447405f809a19e400a88ec80a3230405b8ae0808f0134459401b8192014400d807a8063007c105401d80e6326439c8e0d1d26215c1f48407069e0e6c2fc86251b0e017a00dc1e7008d002e00a80630062002c480801b11be3a7c03f400b803a002c00d8007000a019c5428aa5049e0c4c05e811680cf006c003803500e218740338b5100d62d7a033c1c9003b001c03380351a36002c038861d01aa0072033c01b000e001454289e1154a3a7c72380da80632f3c003890300c600146fe801b16a6007c1898007020a049401a8be7000a1a2403880eb01ee16541db8e85015639b4018401b800e041400d812510922114481803517ce01c407e80550c3a181c2e48bcf062613c406980d5010e0e842028351077617e431086390c2e0e040e0870105c9006e041807900ce03f464e800d0036137c4808841107e01640de807506ea0dbc1b8808701f20f8c1e08319073a0e4a041c07900ce01c430e80fd001a0f2479a873901aa02c41ba88931216)) (q (ReplayFast.packedGroup 3 0x380c5d140018012001c01a800d0002005447f40018002002c0088003079a08d402a80fd00fa16bc2f28c9d035a145c1b940118022004c0198011001a081c003401380060044006817f1685002e0068007000a2a5c001801501be23ca001c0150016003400380031736012401f88f28017002c0148007000600d400c801b03ce004c040822d002e008400e8029001a264400a800d004e001a00ec0070052000c01a800d002603f400d8019000a007c00e867900ae3cd200ec07119ae040432487ad133e1eac1e4818f002a038c00e401f802e00a4001800700260204116801b03ce00d401080188027006c0f380070026) (ReplayFast.packedGroup 2 0x800d000e001454a800d000e001400087f10fde004400580fd193a31bc02a85af0286000c04580250796029c034865519462a8c1a783e9080e0e6c11a8423017e031c04c4001801600440008007000605fc0388cd700aa179401a8089001a02d45d3807d046a0f7c2c8800f06ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24861 : (runProg 6 (evenMask 217) (s24861,get4 s24861 0) p24861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h50 h51 h57 h68 h69 h74 h75 h85 h117 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u67 := (R u75 (R u68 (R u65 Z116 65) 68) 75)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u76 := (R u75 (R u74 (R u68 Z593 68) 74) 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1659 97)
  have u98 := (R u113 (R u97 (R u65 Z1695 65) 97) 113)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have u114 := (R u113 (R u97 Z2509 97) 113)
  have u115 := (R u113 (R u97 Z2513 97) 113)
  have u121 := (R u113 (R u97 Z2518 97) 113)
  have good : Claims4 f s24861 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6415 u99 99),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u75 Z1400 75),Z7419,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2401,(R (R Z7800 u101 101) u105 105),Z2401,Z2401⟩,Z3633⟩,⟨⟨(R (R u75 (R (R Z562 u67 67) u73 73) 75) u76 76),(R Z6676 u118 118),(R (R u75 (R (R Z562 u67 67) u73 73) 75) u76 76),(R (R u75 (R (R Z562 u67 67) u73 73) 75) u76 76)⟩,⟨(R u32 Z1579 32),Z7500,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2754,Z3830⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7001 u99 99) u101 101),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1891,(R Z7593 u98 98),Z1891,Z1891⟩,Z3054,(R u97 Z4512 97)⟩,⟨⟨Z1194,(R Z7121 u105 105),Z1194,Z1194⟩,⟨(R Z2159 u10 10),(R Z7723 u118 118),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3324,Z5827⟩⟩,⟨⟨⟨(R u1 Z205 1),Z6448,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1444 96),(R Z7447 u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2467 48),(R Z7816 u101 101),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3668⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z6932,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1643 96),(R Z7529 u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2813 u51 51),Z3863⟩,⟨⟨Z1016,(R (R Z7017 u105 105) u118 118),Z1016,Z1016⟩,⟨(R (R (R Z1971 u98 98) u101 101) u118 118),(R Z7609 u101 101),(R (R (R Z1971 u98 98) u101 101) u118 118),(R (R (R Z1971 u98 98) u101 101) u118 118)⟩,Z3115,(R u97 Z4676 97)⟩,⟨⟨(R u96 Z1244 96),(R (R Z7137 u99 99) u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2253 48),(R (R Z7744 u98 98) u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3397,(R Z6073 u105 105)⟩⟩,⟨⟨⟨Z300,(R (R Z6571 u99 99) u101 101),Z300,Z300⟩,⟨Z1499,(R Z7464 u101 101),Z1499,Z1499⟩,⟨(R u112 Z2487 112),Z7840,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3721⟩,⟨⟨Z724,Z6956,Z724,Z724⟩,⟨Z1727,(R Z7546 u105 105),Z1727,Z1727⟩,Z2891,(R u97 Z3938 97)⟩,⟨⟨(R u85 Z1070 85),Z7076,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2013,(R (R Z7688 u98 98) u99 99),Z2013,Z2013⟩,Z3190,Z5526⟩,⟨⟨Z1316,(R Z7154 u105 105),Z1316,Z1316⟩,⟨Z2307,(R (R Z7760 u98 98) u118 118),Z2307,Z2307⟩,Z3489,Z6305⟩⟩,⟨⟨⟨(R Z378 u4 4),(R Z6617 u101 101),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1531 32),(R Z7480 u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R (R Z2678 u114 114) u115 115),Z3774⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6984 u101 101),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1826,Z7565,Z1826,Z1826⟩,Z3005,Z4269⟩,⟨⟨Z1148,Z7093,Z1148,Z1148⟩,⟨(R u112 Z2067 112),(R (R Z7705 u101 101) u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3262,Z5726⟩,⟨⟨(R u74 Z1352 74),(R Z7402 u99 99),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2349 48),(R (R Z7778 u99 99) u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3559,Z6345⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6419 u101 101),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u75 Z1405 75),(R Z7434 u98 98),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2409 48),(R Z7804 u101 101),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3641⟩,⟨⟨Z618,Z6886,Z618,Z618⟩,⟨(R u96 Z1600 96),(R Z7515 u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2759 u50 50),Z3847⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R Z7005 u99 99),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1896 u33 33),(R (R Z7597 u99 99) u101 101),(R Z1896 u33 33),(R Z1896 u33 33)⟩,Z3081,(R u97 Z4556 97)⟩,⟨⟨(R u32 Z1210 32),Z7125,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2191,Z7732,Z2191,Z2191⟩,Z3328,Z5831⟩⟩,⟨⟨⟨Z257,(R Z6501 u101 101),Z257,Z257⟩,⟨(R u96 Z1457 96),(R Z7451 u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2474 112),(R (R Z7823 u105 105) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3679⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6939 u105 105),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1647 96),(R (R Z7534 u99 99) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R Z2836 u115 115) u117 117),Z3869⟩,⟨⟨Z1022,Z7025,Z1022,Z1022⟩,⟨Z1977,(R Z7614 u105 105),Z1977,Z1977⟩,(R Z3127 u57 57),(R u97 Z4708 97)⟩,⟨⟨Z1255,(R Z7142 u99 99),Z1255,Z1255⟩,⟨(R u48 Z2261 48),(R (R Z7748 u98 98) u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3445,Z6128⟩⟩,⟨⟨⟨Z320,(R (R Z6575 u99 99) u105 105),Z320,Z320⟩,⟨(R u85 Z1503 85),(R Z7468 u105 105),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2646,(R Z7848 u118 118),Z2646,Z2646⟩,Z3758⟩,⟨⟨(R u75 Z761 75),(R Z6961 u98 98),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7551 u105 105),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,Z2962,(R u97 (R Z4064 u76 76) 97)⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z7080,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z2026 u99 99) u101 101),(R (R Z7692 u98 98) u118 118),(R (R Z2026 u99 99) u101 101),(R (R Z2026 u99 99) u101 101)⟩,(R Z3210 u118 118),Z5574⟩,⟨⟨(R u74 Z1336 74),(R Z7158 u118 118),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2312,(R Z7765 u98 98),Z2312,Z2312⟩,Z3496,(R Z6318 u101 101)⟩⟩,⟨⟨⟨(R u68 Z391 68),(R Z6632 u105 105),(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1548 96),Z7486,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u49 Z2687 49),Z3800⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6988,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u68 Z1863 68),(R Z7580 u101 101),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R Z3020 u51 51) u57 57),Z4337⟩,⟨⟨(R u85 Z1175 85),(R Z7098 u99 99),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2076 112),(R Z7709 u101 101),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u48 (R u32 Z3284 32) 48),Z5738⟩,⟨⟨Z1362,(R Z7406 u118 118),Z1362,Z1362⟩,⟨(R u48 Z2359 48),(R (R Z7782 u99 99) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3575,Z6357⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u76 76),(R Z6423 u105 105),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u76 76),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u76 76)⟩,⟨(R u32 Z1414 32),Z7438,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2429 112),(R (R Z7808 u101 101) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3647⟩,⟨⟨Z634,(R Z6891 u98 98),Z634,Z634⟩,⟨(R u96 Z1604 96),Z7521,(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2795,Z3855⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R Z7009 u101 101) u105 105),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1930,(R Z7601 u99 99),Z1930,Z1930⟩,Z3093,Z4625⟩,⟨⟨(R u32 Z1221 32),(R (R Z7129 u98 98) u101 101),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2212 u11 11),(R (R (R Z7736 u98 98) u99 99) u118 118),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3339,Z5856⟩⟩,⟨⟨⟨Z272,Z6520,Z272,Z272⟩,⟨Z1473,(R Z7455 u99 99),Z1473,Z1473⟩,⟨(R u112 Z2478 112),(R Z7827 u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3701⟩,⟨⟨(R Z697 u10 10),Z6946,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1652 96),(R Z7538 u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2864,Z3875⟩,⟨⟨(R u68 Z1027 68),Z7032,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1984,Z7619,Z1984,Z1984⟩,(R (R Z3152 u117 117) u121 121),Z4850⟩,⟨⟨Z1281,(R Z7146 u101 101),Z1281,Z1281⟩,⟨(R u112 Z2279 112),(R (R Z7752 u98 98) u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3452,(R Z6136 u99 99)⟩⟩,⟨⟨⟨Z334,(R (R Z6584 u99 99) u118 118),Z334,Z334⟩,⟨(R u85 Z1510 85),(R Z7472 u105 105),(R u85 Z1510 85),(R u85 Z1510 85)⟩,(R (R Z2650 u50 50) u51 51),Z3762⟩,⟨⟨(R u75 Z767 75),Z6965,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7557 u118 118),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R (R Z2971 u50 50) u57 57),(R u97 (R Z4104 u76 76) 97)⟩,⟨⟨Z1114,(R Z7085 u98 98),Z1114,Z1114⟩,⟨(R u48 Z2035 48),(R (R Z7697 u99 99) u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3235,Z5683⟩,⟨⟨(R u74 Z1341 74),(R Z7165 u118 118),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2319,(R (R Z7770 u99 99) u101 101),Z2319,Z2319⟩,Z3505,(R Z6324 u105 105)⟩⟩,⟨⟨⟨(R (R u74 (R (R Z507 u66 66) u73 73) 74) u76 76),(R Z6640 u105 105),(R (R u74 (R (R Z507 u66 66) u73 73) 74) u76 76),(R (R u74 (R (R Z507 u66 66) u73 73) 74) u76 76)⟩,⟨(R u96 Z1558 96),(R Z7491 u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2737,Z3816⟩,⟨⟨Z897,(R (R Z6993 u98 98) u101 101),Z897,Z897⟩,⟨Z1874,Z7584,Z1874,Z1874⟩,Z3044,Z4389⟩,⟨⟨Z1184,(R Z7102 u118 118),Z1184,Z1184⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7713 u105 105) u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u112 (R u96 Z3310 96) 112),Z5743⟩,⟨⟨(R Z1381 u11 11),Z7410,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u112 Z2376 112),(R (R Z7790 u99 99) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3613,(R Z6363 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u76 76),(R Z6431 u118 118),(R (R u68 (R Z193 u66 66) 68) u76 76),(R (R u68 (R Z193 u66 66) 68) u76 76)⟩,⟨(R u32 Z1430 32),Z7443,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2433 112),(R Z7812 u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3661⟩,⟨⟨(R Z644 u9 9),Z6895,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1608 96),(R Z7525 u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2807,Z3859⟩,⟨⟨Z989,(R Z7013 u101 101),Z989,Z989⟩,⟨Z1937,(R (R Z7605 u101 101) u105 105),Z1937,Z1937⟩,Z3105,Z4633⟩,⟨⟨(R u96 Z1236 96),(R Z7133 u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2236 u99 99) u105 105),(R (R Z7740 u98 98) u99 99),(R (R Z2236 u99 99) u105 105),(R (R Z2236 u99 99) u105 105)⟩,Z3384,Z5867⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z6537 u98 98) u101 101),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1488 u21 21),(R Z7460 u99 99),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2482 112),(R Z7833 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3708⟩,⟨⟨Z706,(R Z6952 u105 105),Z706,Z706⟩,⟨(R u96 Z1656 96),(R Z7542 u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2873,Z3881⟩,⟨⟨(R u68 Z1031 68),(R Z7072 u98 98),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1993,(R Z7626 u118 118),Z1993,Z1993⟩,(R (R Z3157 u117 117) u121 121),Z5305⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R Z7150 u101 101),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2302,(R Z7756 u98 98),Z2302,Z2302⟩,Z3462,Z6164⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z6604 u101 101) u105 105),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1519,Z7476,Z1519,Z1519⟩,Z2674,Z3767⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6969,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1819,Z7561,Z1819,Z1819⟩,(R (R Z2996 u114 114) u121 121),(R u97 Z4176 97)⟩,⟨⟨(R u85 Z1126 85),Z7089,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2050 48),(R Z7701 u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3252,Z5700⟩,⟨⟨Z1348,Z7171,Z1348,Z1348⟩,⟨(R (R Z2343 u101 101) u105 105),(R (R Z7774 u99 99) u101 101),(R (R Z2343 u101 101) u105 105),(R (R Z2343 u101 101) u105 105)⟩,Z3534,Z6337⟩⟩,⟨⟨⟨(R u75 Z557 75),Z6660,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1573 32),(R Z7496 u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2744,Z3823⟩,⟨⟨(R Z908 u50 50),(R Z6997 u98 98),(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1881,(R (R Z7588 u98 98) u99 99),Z1881,Z1881⟩,(R (R Z3049 u115 115) u121 121),(R u97 Z4460 97)⟩,⟨⟨(R u85 Z1188 85),Z7106,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2139,(R Z7718 u118 118),Z2139,Z2139⟩,Z3320,Z5823⟩,⟨⟨(R u75 Z1394 75),(R Z7415 u101 101),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2386 112),(R Z7796 u99 99),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3618,Z6408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6416 u99 99),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1401,Z7420,Z1401,Z1401⟩,⟨(R u48 Z2402 48),(R (R Z7801 u101 101) u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3635⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z6696,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1581 32),(R Z7512 u98 98),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R Z2755 u50 50),Z3831⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z7002 u99 99) u105 105),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R Z1892 u33 33),(R Z7594 u98 98),(R Z1892 u33 33),(R Z1892 u33 33)⟩,Z3075,(R u97 Z4520 97)⟩,⟨⟨Z1199,Z7122,Z1199,Z1199⟩,⟨(R Z2162 u10 10),(R Z7724 u118 118),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3325,Z5828⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6498 u99 99),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1446 96),(R (R Z7448 u98 98) u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2471 48),(R Z7817 u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3670⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z6933,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1644 96),(R Z7530 u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2822,Z3864⟩,⟨⟨Z1017,(R Z7021 u105 105),Z1017,Z1017⟩,⟨(R (R Z1972 u98 98) u101 101),(R Z7610 u101 101),(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩,Z3119,(R u97 Z4696 97)⟩,⟨⟨(R u96 Z1245 96),(R (R Z7138 u99 99) u105 105),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2254 48),(R (R Z7745 u98 98) u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3433,(R Z6075 u105 105)⟩⟩,⟨⟨⟨Z308,(R (R Z6572 u99 99) u101 101),Z308,Z308⟩,⟨(R u85 Z1500 85),(R Z7465 u101 101),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u49 Z2501 49),(R Z7844 u118 118),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3735⟩,⟨⟨Z738,Z6957,Z738,Z738⟩,⟨Z1730,(R (R Z7547 u105 105) u118 118),Z1730,Z1730⟩,(R Z2892 u118 118),(R u97 Z3954 97)⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z7077 u118 118),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2023,(R (R Z7689 u98 98) u101 101),Z2023,Z2023⟩,Z3191,Z5529⟩,⟨⟨(R Z1330 u10 10),(R Z7155 u105 105),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2308,(R (R Z7761 u98 98) u118 118),Z2308,Z2308⟩,Z3491,Z6307⟩⟩,⟨⟨⟨(R u68 Z380 68),(R Z6622 u101 101),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1535 32),(R Z7481 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z2680 u114 114),Z3793⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6985 u105 105),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1840 u4 4),Z7566,(R Z1840 u4 4),(R Z1840 u4 4)⟩,Z3006,Z4281⟩,⟨⟨Z1154,Z7094,Z1154,Z1154⟩,⟨(R u112 Z2070 112),(R Z7706 u101 101),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5727⟩,⟨⟨(R u74 Z1353 74),(R Z7403 u101 101),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2350 48),(R (R Z7779 u99 99) u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3560,Z6346⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6420 u101 101),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u75 Z1406 75),(R Z7435 u99 99),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2410 48),(R Z7805 u101 101),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3642⟩,⟨⟨Z621,Z6887,Z621,Z621⟩,⟨(R u96 Z1601 96),(R Z7517 u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2787,Z3848⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R Z7006 u99 99),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1897 u33 33),(R (R Z7598 u99 99) u105 105),(R Z1897 u33 33),(R Z1897 u33 33)⟩,Z3082,(R u97 Z4564 97)⟩,⟨⟨(R u32 Z1216 32),Z7126,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2197,(R (R (R Z7733 u98 98) u99 99) u101 101),Z2197,Z2197⟩,Z3333,Z5836⟩⟩,⟨⟨⟨Z262,(R Z6502 u101 101),Z262,Z262⟩,⟨(R Z1463 u76 76),(R Z7452 u98 98),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u112 Z2475 112),(R (R Z7824 u105 105) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3684⟩,⟨⟨Z671,Z6940,Z671,Z671⟩,⟨(R u96 Z1648 96),(R Z7535 u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z2839 u115 115) u117 117),Z3870⟩,⟨⟨(R u68 Z1023 68),(R Z7027 u118 118),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1978,(R Z7616 u105 105),Z1978,Z1978⟩,(R Z3130 u57 57),(R u97 Z4720 97)⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R Z7143 u99 99),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2269 112),(R (R (R Z7749 u98 98) u105 105) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3446,(R Z6129 u98 98)⟩⟩,⟨⟨⟨(R Z322 u3 3),(R (R Z6576 u99 99) u105 105),(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u85 Z1506 85),(R (R Z7469 u105 105) u118 118),(R u85 Z1506 85),(R u85 Z1506 85)⟩,Z2647,Z3759⟩,⟨⟨(R u75 Z762 75),(R Z6962 u99 99),(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7552 u118 118),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R (R Z2967 u50 50) u57 57),(R u97 (R Z4072 u76 76) 97)⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z7081,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2028 u99 99),(R Z7693 u98 98),(R Z2028 u99 99),(R Z2028 u99 99)⟩,Z3211,Z5576⟩,⟨⟨Z1337,Z7161,Z1337,Z1337⟩,⟨Z2313,(R Z7767 u98 98),Z2313,Z2313⟩,Z3498,(R Z6319 u101 101)⟩⟩,⟨⟨⟨(R u68 Z392 68),(R (R Z6636 u105 105) u118 118),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1549 96),Z7487,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u49 Z2692 49),Z3810⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6990,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u68 Z1864 68),(R Z7581 u105 105),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R Z3023 u51 51) u57 57),(R u97 Z4352 97)⟩,⟨⟨(R u85 Z1177 85),(R Z7099 u101 101),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2084,(R Z7710 u101 101),Z2084,Z2084⟩,(R u112 (R u96 Z3300 96) 112),Z5740⟩,⟨⟨Z1369,Z7407,Z1369,Z1369⟩,⟨(R u48 Z2360 48),(R (R Z7787 u99 99) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3591,Z6358⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u76 76),(R Z6424 u105 105),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u76 76),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u76 76)⟩,⟨(R u32 Z1424 32),(R Z7439 u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2430 112),(R (R Z7809 u101 101) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3649⟩,⟨⟨(R Z640 u9 9),(R Z6892 u99 99),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1605 96),(R (R Z7522 u98 98) u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2796,Z3856⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z7010 u101 101),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1931,(R Z7602 u99 99),Z1931,Z1931⟩,Z3094,(R u97 Z4628 97)⟩,⟨⟨(R u96 Z1229 96),(R (R Z7130 u98 98) u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2214 u11 11),(R (R Z7737 u98 98) u99 99),(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3372,Z5860⟩⟩,⟨⟨⟨Z287,Z6528,Z287,Z287⟩,⟨Z1478,(R (R Z7456 u99 99) u118 118),Z1478,Z1478⟩,⟨(R u112 Z2479 112),(R Z7828 u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3703⟩,⟨⟨(R u74 Z702 74),Z6948,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1653 96),(R (R Z7539 u101 101) u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2865,Z3876⟩,⟨⟨Z1028,Z7068,Z1028,Z1028⟩,⟨Z1988,(R Z7623 u118 118),Z1988,Z1988⟩,(R (R Z3153 u117 117) u121 121),Z4874⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z7147 u101 101) u118 118),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2280 112),(R (R Z7753 u98 98) u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3454,(R Z6140 u101 101)⟩⟩,⟨⟨⟨Z346,(R Z6588 u99 99),Z346,Z346⟩,⟨Z1511,(R Z7473 u105 105),Z1511,Z1511⟩,(R (R Z2651 u50 50) u51 51),Z3763⟩,⟨⟨(R u75 Z768 75),(R Z6966 u118 118),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7558 u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2991,(R u97 Z4124 97)⟩,⟨⟨(R Z1119 u21 21),(R Z7086 u99 99),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u48 Z2041 48),(R (R Z7698 u99 99) u105 105),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3236,Z5684⟩,⟨⟨Z1342,(R Z7166 u118 118),Z1342,Z1342⟩,⟨Z2331,(R (R (R Z7771 u99 99) u101 101) u118 118),Z2331,Z2331⟩,Z3506,Z6326⟩⟩,⟨⟨⟨(R (R u74 (R Z508 u73 73) 74) u76 76),(R Z6648 u105 105),(R (R u74 (R Z508 u73 73) 74) u76 76),(R (R u74 (R Z508 u73 73) 74) u76 76)⟩,⟨(R u96 Z1559 96),(R Z7492 u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2738,Z3817⟩,⟨⟨(R Z905 u50 50),(R (R Z6994 u98 98) u105 105),(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1875,Z7585,Z1875,Z1875⟩,(R (R Z3046 u115 115) u121 121),(R u97 Z4392 97)⟩,⟨⟨(R u85 Z1185 85),Z7103,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7714 u105 105),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3317,Z5744⟩,⟨⟨Z1388,Z7412,Z1388,Z1388⟩,⟨(R u112 Z2377 112),(R Z7791 u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3614,(R Z6369 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z6436,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1431 32),(R (R Z7444 u98 98) u99 99),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2434 112),(R Z7813 u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3663⟩,⟨⟨Z647,(R Z6896 u118 118),Z647,Z647⟩,⟨Z1624,(R (R Z7526 u98 98) u118 118),Z1624,Z1624⟩,(R Z2808 u51 51),Z3860⟩,⟨⟨Z990,(R Z7014 u101 101),Z990,Z990⟩,⟨Z1943,(R Z7606 u101 101),Z1943,Z1943⟩,Z3108,(R u97 Z4644 97)⟩,⟨⟨(R u96 Z1238 96),(R Z7134 u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2243 48),(R (R (R Z7741 u98 98) u101 101) u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3385,Z5895⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z6539 u98 98) u101 101),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1490 u21 21),(R (R Z7461 u101 101) u105 105),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2483 112),(R Z7834 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3710⟩,⟨⟨(R u74 Z714 74),Z6953,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1658 96),(R Z7543 u101 101),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z2887 u118 118),Z3885⟩,⟨⟨(R u68 Z1034 68),(R Z7073 u99 99),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1995,Z7627,Z1995,Z1995⟩,Z3158,Z5391⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R Z7151 u101 101),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2303,(R Z7757 u98 98),Z2303,Z2303⟩,Z3465,Z6168⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z6605 u101 101),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1520 32),Z7477,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R Z2675 u114 114) u115 115),Z3769⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6970,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1820,Z7562,Z1820,Z1820⟩,(R (R Z2997 u114 114) u121 121),(R u97 Z4212 97)⟩,⟨⟨(R u85 Z1127 85),(R Z7090 u118 118),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2061 112),(R Z7702 u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3255,Z5720⟩,⟨⟨(R u74 Z1349 74),Z7398,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2344 u105 105),(R (R Z7775 u99 99) u101 101),(R Z2344 u105 105),(R Z2344 u105 105)⟩,Z3536,Z6338⟩⟩,⟨⟨⟨(R (R u75 (R (R Z559 u67 67) u73 73) 75) u76 76),Z6668,(R (R u75 (R (R Z559 u67 67) u73 73) 75) u76 76),(R (R u75 (R (R Z559 u67 67) u73 73) 75) u76 76)⟩,⟨(R u32 Z1575 32),Z7497,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2748,Z3824⟩,⟨⟨Z920,(R Z6998 u98 98),Z920,Z920⟩,⟨Z1885,(R (R Z7589 u98 98) u101 101),Z1885,Z1885⟩,(R Z3050 u115 115),(R u97 Z4480 97)⟩,⟨⟨(R u85 Z1189 85),(R Z7118 u98 98),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2141,Z7719,Z2141,Z2141⟩,Z3321,Z5824⟩,⟨⟨Z1395,(R Z7416 u105 105),Z1395,Z1395⟩,⟨(R u112 Z2387 112),(R (R Z7797 u101 101) u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3619,(R Z6409 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z6417 u101 101),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u75 Z1402 75),Z7421,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u48 Z2403 48),(R (R Z7802 u101 101) u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3637⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z6700,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1582 32),(R Z7513 u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2756 u50 50),Z3832⟩,⟨⟨Z936,(R Z7003 u99 99),Z936,Z936⟩,⟨(R Z1893 u33 33),(R Z7595 u98 98),(R Z1893 u33 33),(R Z1893 u33 33)⟩,Z3078,Z4521⟩,⟨⟨(R u32 Z1203 32),(R Z7123 u118 118),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2183 u98 98) u105 105),(R Z7725 u118 118),(R (R Z2183 u98 98) u105 105),(R (R Z2183 u98 98) u105 105)⟩,Z3326,Z5829⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z6499 u99 99),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1450 96),(R Z7449 u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2472 112),(R (R Z7818 u105 105) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3672⟩,⟨⟨(R Z668 u69 69),(R Z6936 u98 98),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1645 96),(R (R Z7531 u99 99) u101 101),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2834 u115 115) u117 117),Z3866⟩,⟨⟨(R u68 Z1018 68),(R Z7022 u118 118),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R (R (R Z1973 u98 98) u101 101) u118 118),(R Z7611 u101 101),(R (R (R Z1973 u98 98) u101 101) u118 118),(R (R (R Z1973 u98 98) u101 101) u118 118)⟩,Z3121,(R u97 Z4700 97)⟩,⟨⟨(R u96 Z1247 96),(R (R Z7140 u99 99) u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2259 48),(R (R Z7746 u98 98) u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3434,Z6110⟩⟩,⟨⟨⟨Z309,(R (R Z6573 u99 99) u105 105),Z309,Z309⟩,⟨(R u85 Z1501 85),(R Z7466 u101 101),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z7845 u118 118),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3741⟩,⟨⟨(R Z747 u11 11),Z6958,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7548 u105 105),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2946,Z4017⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z7078,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z2024 u99 99) u101 101),(R (R Z7690 u98 98) u105 105),(R (R Z2024 u99 99) u101 101),(R (R Z2024 u99 99) u101 101)⟩,Z3207,Z5560⟩,⟨⟨(R Z1333 u10 10),(R Z7156 u105 105),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2309,(R (R Z7762 u98 98) u118 118),Z2309,Z2309⟩,Z3493,(R Z6310 u98 98)⟩⟩,⟨⟨⟨(R u68 Z385 68),(R Z6624 u101 101),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1546 96),(R Z7482 u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u49 Z2682 49),Z3794⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6986,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1843 u4 4),(R Z7578 u98 98),(R Z1843 u4 4),(R Z1843 u4 4)⟩,Z3009,(R u97 Z4296 97)⟩,⟨⟨Z1167,Z7096,Z1167,Z1167⟩,⟨(R u112 Z2073 112),(R (R Z7707 u101 101) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5730⟩,⟨⟨Z1355,(R Z7404 u105 105),Z1355,Z1355⟩,⟨(R u48 Z2351 48),(R (R Z7780 u99 99) u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3561,Z6347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6421 u105 105),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1408,(R Z7436 u101 101),Z1408,Z1408⟩,⟨(R u48 Z2411 48),(R Z7806 u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3644⟩,⟨⟨Z622,Z6888,Z622,Z622⟩,⟨(R u96 Z1602 96),Z7518,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2789,Z3852⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z7007 u99 99),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1924,(R Z7599 u99 99),Z1924,Z1924⟩,Z3087,(R u97 Z4572 97)⟩,⟨⟨(R u32 Z1218 32),Z7127,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2200,(R (R (R Z7734 u98 98) u99 99) u105 105),Z2200,Z2200⟩,Z3335,Z5854⟩⟩,⟨⟨⟨Z269,(R Z6504 u101 101),Z269,Z269⟩,⟨Z1466,(R (R Z7453 u99 99) u101 101),Z1466,Z1466⟩,⟨(R u112 Z2476 112),(R (R Z7825 u105 105) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3697⟩,⟨⟨(R Z694 u10 10),Z6943,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1650 96),(R Z7536 u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2840,Z3871⟩,⟨⟨Z1024,(R Z7029 u118 118),Z1024,Z1024⟩,⟨Z1980,(R Z7617 u105 105),Z1980,Z1980⟩,(R Z3131 u57 57),(R u97 Z4732 97)⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R Z7144 u99 99),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2273 112),(R (R Z7750 u98 98) u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3447,(R Z6131 u98 98)⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z6580 u99 99),(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u85 Z1507 85),(R Z7470 u105 105),(R u85 Z1507 85),(R u85 Z1507 85)⟩,Z2648,Z3760⟩,⟨⟨(R u75 Z763 75),(R Z6963 u101 101),(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1770,Z7553,Z1770,Z1770⟩,(R (R Z2968 u50 50) u57 57),(R Z4077 u76 76)⟩,⟨⟨Z1095,Z7082,Z1095,Z1095⟩,⟨(R (R Z2029 u99 99) u101 101),(R Z7695 u98 98),(R (R Z2029 u99 99) u101 101),(R (R Z2029 u99 99) u101 101)⟩,Z3222,Z5585⟩,⟨⟨(R u74 Z1339 74),(R Z7163 u118 118),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2314,(R Z7768 u98 98),Z2314,Z2314⟩,Z3500,(R Z6320 u101 101)⟩⟩,⟨⟨⟨Z403,(R Z6637 u105 105),Z403,Z403⟩,⟨(R u96 Z1556 96),Z7488,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u49 Z2693 49),Z3811⟩,⟨⟨Z883,Z6991,Z883,Z883⟩,⟨(R (R Z1865 u98 98) u99 99),Z7582,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,(R (R Z3025 u51 51) u57 57),(R u97 Z4360 97)⟩,⟨⟨(R u85 Z1178 85),(R Z7100 u105 105),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7711 u101 101),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u112 (R u96 Z3306 96) 112),Z5741⟩,⟨⟨Z1371,Z7408,Z1371,Z1371⟩,⟨(R u48 Z2364 48),(R (R Z7788 u99 99) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3593,Z6359⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z6428,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u32 Z1425 32),Z7440,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2431 112),(R (R Z7810 u101 101) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3651⟩,⟨⟨(R Z641 u9 9),(R Z6893 u101 101),(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u96 Z1606 96),(R (R Z7523 u98 98) u101 101),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2797,Z3857⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z7011 u101 101) u118 118),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1932,(R Z7603 u99 99),Z1932,Z1932⟩,Z3101,Z4629⟩,⟨⟨(R u96 Z1232 96),(R Z7131 u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u75 Z2225 75),(R (R Z7738 u98 98) u99 99),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3375,Z5861⟩⟩,⟨⟨⟨Z288,Z6532,Z288,Z288⟩,⟨Z1485,(R Z7458 u99 99),Z1485,Z1485⟩,⟨(R u112 Z2480 112),(R Z7829 u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3704⟩,⟨⟨(R u74 Z703 74),(R Z6950 u99 99),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1654 96),(R Z7540 u101 101),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2866,Z3878⟩,⟨⟨(R u68 Z1029 68),Z7069,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1989,(R Z7624 u118 118),Z1989,Z1989⟩,(R Z3155 u117 117),(R Z5027 u76 76)⟩,⟨⟨(R (R Z1302 u81 81) u121 121),(R Z7148 u101 101),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2285 112),(R (R Z7754 u98 98) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3456,Z6156⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6596 u99 99),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u85 Z1512 85),(R Z7474 u118 118),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R (R Z2652 u50 50) u51 51),Z3764⟩,⟨⟨Z774,Z6967,Z774,Z774⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7559 u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R (R Z2993 u114 114) u121 121),(R u97 Z4148 97)⟩,⟨⟨(R u85 Z1122 85),(R Z7087 u101 101),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2044 48),(R Z7699 u99 99),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3248,Z5696⟩,⟨⟨(R u74 Z1343 74),Z7169,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2337,(R (R Z7772 u99 99) u101 101),Z2337,Z2337⟩,Z3515,(R Z6330 u118 118)⟩⟩,⟨⟨⟨(R (R u74 (R (R Z509 u66 66) u73 73) 74) u76 76),(R Z6652 u105 105),(R (R u74 (R (R Z509 u66 66) u73 73) 74) u76 76),(R (R u74 (R (R Z509 u66 66) u73 73) 74) u76 76)⟩,⟨(R u96 Z1560 96),(R Z7493 u101 101),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2742,Z3820⟩,⟨⟨(R Z906 u50 50),(R Z6995 u98 98),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1879,Z7586,Z1879,Z1879⟩,(R (R Z3047 u115 115) u121 121),(R u97 Z4436 97)⟩,⟨⟨(R u85 Z1186 85),Z7104,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2136,(R Z7716 u105 105),Z2136,Z2136⟩,Z3318,Z5746⟩,⟨⟨(R u75 Z1389 75),(R Z7413 u98 98),(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u112 Z2378 112),(R Z7793 u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3615,(R Z6373 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z6440,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1432 32),(R (R Z7445 u98 98) u101 101),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2436 112),(R Z7814 u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3665⟩,⟨⟨Z648,Z6898,Z648,Z648⟩,⟨(R u32 Z1639 32),(R Z7527 u98 98),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R Z2810 u51 51),Z3861⟩,⟨⟨Z993,(R Z7015 u101 101),Z993,Z993⟩,⟨Z1948,(R (R Z7607 u101 101) u118 118),Z1948,Z1948⟩,Z3109,Z4645⟩,⟨⟨(R u96 Z1241 96),(R Z7135 u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2247 48),(R (R Z7742 u98 98) u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3388,Z6042⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z6551 u98 98) u118 118),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1492 u21 21),(R Z7462 u101 101),(R Z1492 u21 21),(R Z1492 u21 21)⟩,⟨(R u112 Z2484 112),(R Z7835 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3716⟩,⟨⟨(R u74 Z715 74),(R Z6954 u118 118),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1723,(R Z7544 u101 101),Z1723,Z1723⟩,(R Z2888 u118 118),(R u97 Z3894 97)⟩,⟨⟨(R u68 Z1035 68),(R Z7074 u101 101),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1996,Z7628,Z1996,Z1996⟩,Z3163,Z5407⟩,⟨⟨Z1307,(R Z7152 u105 105),Z1307,Z1307⟩,⟨Z2304,(R Z7758 u98 98),Z2304,Z2304⟩,Z3467,Z6294⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6613 u101 101),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1522 32),Z7478,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R (R Z2676 u114 114) u115 115),Z3771⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6982 u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1821,Z7563,Z1821,Z1821⟩,(R Z2998 u114 114),Z4221⟩,⟨⟨(R u85 Z1129 85),Z7091,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u112 Z2064 112),(R Z7703 u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3260,Z5723⟩,⟨⟨(R u74 Z1350 74),Z7400,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2346 u101 101) u105 105),(R (R Z7776 u99 99) u105 105),(R (R Z2346 u101 101) u105 105),(R (R Z2346 u101 101) u105 105)⟩,Z3553,Z6339⟩⟩,⟨⟨⟨(R (R u75 (R (R Z560 u67 67) u73 73) 75) u76 76),Z6672,(R (R u75 (R (R Z560 u67 67) u73 73) 75) u76 76),(R (R u75 (R (R Z560 u67 67) u73 73) 75) u76 76)⟩,⟨(R u32 Z1576 32),Z7498,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2749,Z3825⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z6999 u98 98),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1886,(R (R Z7590 u98 98) u105 105),Z1886,Z1886⟩,(R (R Z3051 u115 115) u121 121),Z4481⟩,⟨⟨(R u85 Z1190 85),(R Z7119 u99 99),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2142,Z7720,Z2142,Z2142⟩,Z3322,Z5825⟩,⟨⟨(R u75 Z1396 75),Z7417,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2389 112),(R (R (R Z7798 u101 101) u105 105) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3620,(R Z6411 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R Z6418 u101 101),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R u75 Z1403 75),Z7422,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2406 48),(R (R Z7803 u101 101) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3639⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z6712,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1599 96),(R Z7514 u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2757 u50 50),Z3842⟩,⟨⟨Z941,(R (R Z7004 u99 99) u118 118),Z941,Z941⟩,⟨(R Z1894 u33 33),(R Z7596 u98 98),(R Z1894 u33 33),(R Z1894 u33 33)⟩,Z3080,(R u97 Z4536 97)⟩,⟨⟨(R u32 Z1206 32),Z7124,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2189,(R Z7726 u118 118),Z2189,Z2189⟩,Z3327,Z5830⟩⟩,⟨⟨⟨Z247,(R Z6500 u99 99),Z247,Z247⟩,⟨(R u96 Z1452 96),(R Z7450 u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2473 112),(R Z7819 u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3675⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6937 u99 99),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1646 96),(R (R Z7532 u99 99) u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z2835 u115 115) u117 117),Z3868⟩,⟨⟨(R u68 Z1021 68),Z7023,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R (R (R Z1975 u98 98) u101 101) u118 118),(R (R Z7613 u105 105) u118 118),(R (R (R Z1975 u98 98) u101 101) u118 118),(R (R (R Z1975 u98 98) u101 101) u118 118)⟩,(R Z3126 u57 57),(R u97 Z4704 97)⟩,⟨⟨Z1254,(R Z7141 u99 99),Z1254,Z1254⟩,⟨(R u48 Z2260 48),(R (R Z7747 u98 98) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3437,Z6126⟩⟩,⟨⟨⟨Z310,(R (R Z6574 u99 99) u105 105),Z310,Z310⟩,⟨Z1502,(R Z7467 u101 101),Z1502,Z1502⟩,⟨Z2628,(R Z7847 u118 118),Z2628,Z2628⟩,Z3756⟩,⟨⟨(R Z749 u11 11),Z6960,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7550 u105 105),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z2959,(R u97 (R Z4060 u76 76) 97)⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z7079,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z2025 u99 99) u101 101),(R Z7691 u98 98),(R (R Z2025 u99 99) u101 101),(R (R Z2025 u99 99) u101 101)⟩,(R Z3208 u118 118),Z5561⟩,⟨⟨Z1335,(R Z7157 u105 105),Z1335,Z1335⟩,⟨Z2310,(R Z7763 u98 98),Z2310,Z2310⟩,Z3495,(R Z6317 u101 101)⟩⟩,⟨⟨⟨(R u68 Z386 68),(R Z6628 u101 101),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1547 96),Z7485,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u49 Z2686 49),Z3799⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6987 u118 118),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1844 u4 4),(R Z7579 u99 99),(R Z1844 u4 4),(R Z1844 u4 4)⟩,Z3018,(R u97 Z4304 97)⟩,⟨⟨(R Z1172 u21 21),(R Z7097 u98 98),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u112 Z2074 112),(R Z7708 u101 101),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5731⟩,⟨⟨Z1360,Z7405,Z1360,Z1360⟩,⟨(R u48 Z2352 48),(R (R Z7781 u99 99) u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3566,Z6348⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),(R Z6422 u105 105),(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1413,(R Z7437 u105 105),Z1413,Z1413⟩,⟨(R u112 Z2428 112),(R Z7807 u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3645⟩,⟨⟨Z628,Z6890,Z628,Z628⟩,⟨(R u96 Z1603 96),Z7520,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2790,Z3854⟩,⟨⟨Z967,(R Z7008 u99 99),Z967,Z967⟩,⟨Z1927,(R (R Z7600 u99 99) u118 118),Z1927,Z1927⟩,Z3088,(R u97 Z4604 97)⟩,⟨⟨(R u32 Z1219 32),(R (R Z7128 u98 98) u99 99),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2203,(R (R Z7735 u98 98) u99 99),Z2203,Z2203⟩,Z3337,Z5855⟩⟩,⟨⟨⟨Z270,(R Z6508 u105 105),Z270,Z270⟩,⟨Z1472,(R (R Z7454 u99 99) u105 105),Z1472,Z1472⟩,⟨(R u112 Z2477 112),(R (R Z7826 u105 105) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3699⟩,⟨⟨Z695,Z6944,Z695,Z695⟩,⟨(R u96 Z1651 96),(R Z7537 u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2841,Z3874⟩,⟨⟨(R u68 Z1025 68),(R Z7030 u118 118),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1981,(R Z7618 u118 118),Z1981,Z1981⟩,Z3147,Z4759⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R (R Z7145 u101 101) u105 105),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2274 112),(R (R Z7751 u98 98) u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3449,(R Z6135 u99 99)⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R Z6583 u99 99) u118 118),(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u85 Z1509 85),(R Z7471 u105 105),(R u85 Z1509 85),(R u85 Z1509 85)⟩,(R (R Z2649 u50 50) u51 51),Z3761⟩,⟨⟨Z765,(R Z6964 u105 105),Z765,Z765⟩,⟨(R (R Z1787 u3 3) u33 33),Z7556,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R (R Z2970 u50 50) u57 57),(R u97 (R Z4088 u76 76) 97)⟩,⟨⟨Z1107,Z7084,Z1107,Z1107⟩,⟨(R u48 Z2032 48),(R Z7696 u98 98),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3228,Z5681⟩,⟨⟨Z1340,(R Z7164 u118 118),Z1340,Z1340⟩,⟨Z2315,(R (R (R Z7769 u99 99) u101 101) u105 105),Z2315,Z2315⟩,Z3501,(R Z6322 u105 105)⟩⟩,⟨⟨⟨(R (R u74 (R (R Z506 u66 66) u73 73) 74) u76 76),(R Z6639 u105 105),(R (R u74 (R (R Z506 u66 66) u73 73) 74) u76 76),(R (R u74 (R (R Z506 u66 66) u73 73) 74) u76 76)⟩,⟨(R u96 Z1557 96),Z7490,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u49 Z2698 49),Z3813⟩,⟨⟨Z894,(R (R Z6992 u98 98) u99 99),Z894,Z894⟩,⟨Z1873,(R Z7583 u118 118),Z1873,Z1873⟩,Z3035,(R u97 Z4388 97)⟩,⟨⟨Z1181,Z7101,Z1181,Z1181⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7712 u105 105),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u112 (R u96 Z3309 96) 112),Z5742⟩,⟨⟨Z1375,Z7409,Z1375,Z1375⟩,⟨(R u112 Z2375 112),(R (R Z7789 u99 99) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3595,(R Z6361 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R (R Z191 u66 66) u67 67) 68) u76 76),(R Z6429 u118 118),(R (R u68 (R (R Z191 u66 66) u67 67) 68) u76 76),(R (R u68 (R (R Z191 u66 66) u67 67) 68) u76 76)⟩,⟨(R u32 Z1426 32),Z7442,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2432 112),(R (R Z7811 u101 101) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3656⟩,⟨⟨(R Z643 u9 9),(R Z6894 u105 105),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1607 96),(R (R Z7524 u98 98) u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2801,Z3858⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z7012 u101 101),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1934,(R Z7604 u99 99),Z1934,Z1934⟩,Z3104,(R u97 Z4632 97)⟩,⟨⟨(R u96 Z1235 96),(R (R Z7132 u98 98) u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u75 Z2234 75),(R (R Z7739 u98 98) u99 99),(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3380,Z5864⟩⟩,⟨⟨⟨Z293,(R (R Z6533 u98 98) u99 99),Z293,Z293⟩,⟨(R Z1487 u21 21),(R Z7459 u99 99),(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2481 112),(R Z7830 u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3706⟩,⟨⟨(R u74 Z704 74),(R Z6951 u101 101),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1655 96),(R (R Z7541 u101 101) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2872,Z3880⟩,⟨⟨Z1030,Z7071,Z1030,Z1030⟩,⟨Z1990,(R Z7625 u118 118),Z1990,Z1990⟩,(R (R Z3156 u117 117) u121 121),Z5163⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R Z7149 u101 101),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2295,(R Z7755 u98 98),Z2295,Z2295⟩,Z3460,Z6163⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6600 u99 99),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1515,Z7475,Z1515,Z1515⟩,Z2671,Z3765⟩,⟨⟨Z777,Z6968,Z777,Z777⟩,⟨Z1818,(R Z7560 u118 118),Z1818,Z1818⟩,(R (R Z2994 u114 114) u121 121),(R u97 Z4172 97)⟩,⟨⟨(R u85 Z1124 85),(R Z7088 u105 105),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2047 48),(R (R Z7700 u99 99) u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3250,Z5699⟩,⟨⟨(R u74 Z1347 74),Z7170,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2342 u101 101) u105 105),(R (R Z7773 u99 99) u101 101),(R (R Z2342 u101 101) u105 105),(R (R Z2342 u101 101) u105 105)⟩,Z3530,Z6336⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z6656 u118 118),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1561 96),(R Z7494 u105 105),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2743,Z3821⟩,⟨⟨(R Z907 u50 50),(R (R Z6996 u98 98) u118 118),(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1880,Z7587,Z1880,Z1880⟩,(R Z3048 u121 121),(R u97 Z4452 97)⟩,⟨⟨(R u85 Z1187 85),Z7105,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2138,(R Z7717 u105 105),Z2138,Z2138⟩,Z3319,Z5810⟩,⟨⟨Z1390,(R Z7414 u99 99),Z1390,Z1390⟩,⟨(R u112 Z2385 112),(R Z7794 u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3616,Z6406⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z6444,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1440 96),(R (R Z7446 u98 98) u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2437 112),(R Z7815 u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3666⟩,⟨⟨Z660,Z6899,Z660,Z660⟩,⟨(R u32 Z1642 32),(R Z7528 u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z2812 u51 51),Z3862⟩,⟨⟨(R Z1015 u4 4),(R Z7016 u105 105),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1950,(R Z7608 u101 101),Z1950,Z1950⟩,Z3113,(R u97 Z4648 97)⟩,⟨⟨(R u96 Z1242 96),(R Z7136 u98 98),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z7743 u98 98) u101 101) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3390,Z6058⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z6569 u99 99) u101 101),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 Z1497 85),(R (R Z7463 u101 101) u118 118),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2485 112),(R Z7836 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3719⟩,⟨⟨Z721,Z6955,Z721,Z721⟩,⟨Z1725,(R Z7545 u101 101),Z1725,Z1725⟩,(R Z2890 u118 118),(R u97 Z3902 97)⟩,⟨⟨Z1037,(R Z7075 u105 105),Z1037,Z1037⟩,⟨Z2001,Z7629,Z2001,Z2001⟩,Z3181,Z5482⟩,⟨⟨Z1312,(R (R Z7153 u105 105) u118 118),Z1312,Z1312⟩,⟨Z2306,(R (R Z7759 u98 98) u118 118),Z2306,Z2306⟩,Z3488,Z6298⟩⟩,⟨⟨⟨Z353,(R Z6616 u101 101),Z353,Z353⟩,⟨(R u32 Z1530 32),(R Z7479 u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R (R Z2677 u114 114) u115 115),Z3773⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6983 u99 99),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1824,Z7564,Z1824,Z1824⟩,Z2999,(R u97 Z4236 97)⟩,⟨⟨(R Z1147 u118 118),Z7092,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2065 112),(R Z7704 u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3261,Z5724⟩,⟨⟨Z1351,(R Z7401 u98 98),Z1351,Z1351⟩,⟨(R (R Z2347 u101 101) u105 105),(R (R (R Z7777 u99 99) u105 105) u118 118),(R (R Z2347 u101 101) u105 105),(R (R Z2347 u101 101) u105 105)⟩,Z3555,Z6344⟩⟩,⟨⟨⟨(R (R u75 (R Z561 u73 73) 75) u76 76),(R Z6675 u118 118),(R (R u75 (R Z561 u73 73) 75) u76 76),(R (R u75 (R Z561 u73 73) 75) u76 76)⟩,⟨(R u32 Z1577 32),Z7499,(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2750,Z3829⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z7000 u98 98),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1887,(R (R Z7592 u98 98) u118 118),Z1887,Z1887⟩,Z3052,(R u97 Z4496 97)⟩,⟨⟨Z1193,(R Z7120 u101 101),Z1193,Z1193⟩,⟨Z2144,Z7721,Z2144,Z2144⟩,Z3323,Z5826⟩,⟨⟨(R u75 Z1398 75),(R Z7418 u118 118),(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u112 Z2390 112),(R (R Z7799 u101 101) u105 105),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3632,(R Z6413 u99 99)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24861 ok24861)
