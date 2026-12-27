import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s39724 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 8855256902879259574312) (lf 8560090982201348735014) (lf 1171593)) (node (lf 64325524299827) (lf 1157562552315494408) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327403610195) (lf 8781388844198808289288) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641205941) (lf 127552879165544) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 30238650343447) (lf 9372080991117006307372) (lf 111063828627524) (lf 30238650343447)) (node (lf 12416622745) (lf 1157522970835828758) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 115458251522130) (lf 16711884953) (lf 16711884953)) (node (lf 139105067163867) (lf 1044942872669356052) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 29140078370853) (lf 8855274924974350483510) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548465) (lf 1044932978742722610) (lf 1548465) (lf 1548465)) (node (lf 2105567) (lf 111062620930098) (lf 2105567) (lf 2105567)) (node (lf 3457297) (lf 9076680872263355498518) (lf 3457297) (lf 3457297))) (node (node (lf 7315267629) (lf 9298140910026889052236) (lf 7315267629) (lf 7315267629)) (node (lf 128657491869899) (lf 76974941634568) (lf 128657491869899) (lf 128657491869899)) (node (lf 68177238007852) (lf 1125982379745165334) (lf 68177238007852) (lf 68177238007852)) (node (lf 3391869) (lf 137452510724218) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11342585993) (lf 9150548923247225389096) (lf 1098989370893828134) (lf 11342585993)) (node (lf 134702859460773) (lf 141303217225838) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206597) (lf 7748434226463977652232) (lf 134705007206597) (lf 134705007206597)) (node (lf 69277286588470) (lf 801723200399654932) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 84628054252200188107210760) (lf 9371783754641110941742) (lf 1126007667170312260) (lf 84628054252200188107210760)) (node (lf 1126004373065261234) (lf 141300398768196) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 138003676356763) (lf 9396125716) (lf 138003676356763) (lf 138003676356763)) (node (lf 68727732019261) (lf 1099005860212703252) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 29689901285415) (lf 9150548930943806783542) (lf 29689901285415) (lf 29689901285415)) (node (lf 117111747322053) (lf 1157562556342026308) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 115462278053970) (lf 1990887) (lf 1990887)) (node (lf 3457321) (lf 9224416954439885979670) (lf 3457321) (lf 3457321))) (node (node (lf 131403519221927) (lf 9372081009808703979598) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 1071934785767456776) (lf 1695823) (lf 1695823)) (node (lf 132507191861423) (lf 111061681422372) (lf 132507191861423) (lf 132507191861423)) (node (lf 7379409281792660979736) (lf 9076545771971115532324) (lf 7379409281792660979736) (lf 7379409281792660979736)))) (node (node (node (lf 918828892453732493) (lf 8855247897879028072492) (lf 1107976775717978150) (lf 918828892453732493)) (node (lf 93696104730989123407757334) (lf 13557309582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6376054807) (lf 1044946173352017928) (lf 6376054807) (lf 6376054807)) (node (lf 9372058511608756486326) (lf 130852219371540) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1286173) (lf 9150548926545760272430) (lf 1126034060818202740) (lf 1286173)) (node (lf 16980091061) (lf 882795697723179044) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 1125982379610947606) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711704186097745982) (lf 1107970180795777046) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 22542605918217) (lf 9298086856935755857978) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436416069) (lf 1157555960211685458) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365787996326) (lf 134149814780012) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3539273) (lf 1107975678622351396) (lf 3539273) (lf 3539273))) (node (node (lf 3288670225) (lf 9298276037806919712880) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 1125974681820758024) (lf 7583965263) (lf 7583965263)) (node (lf 132507192074449) (lf 1107976777328672806) (lf 132507192074449) (lf 132507192074449)) (node (lf 9372080980121890029592) (lf 9076680879959936892964) (lf 9372080980121890029592) (lf 9372080980121890029592)))) (node (node (node (lf 97316511015053) (lf 9298086849239174463532) (lf 111062620667954) (lf 97316511015053)) (node (lf 7010591510958326464662) (lf 137449759162490) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 9224416946743304585224) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 1044926379994693652) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 122606218076303) (lf 9297996781644673400884) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819292335) (lf 882796795087323174) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 111061681405988) (lf 14967070935) (lf 14967070935)) (node (lf 1056895) (lf 7748380190965030502422) (lf 1056895) (lf 1056895))) (node (node (lf 128104984289445) (lf 9150539933640156676168) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035209) (lf 1157562559160598638) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835670185) (lf 130851414065172) (lf 136904835670185) (lf 136904835670185)) (node (lf 3514795) (lf 1071954578184716338) (lf 3514795) (lf 3514795))) (node (node (lf 31889461510195) (lf 882780298318979080) (lf 31889461510195) (lf 31889461510195)) (node (lf 14027399313) (lf 801725405194502152) (lf 14027399313) (lf 14027399313)) (node (lf 16846315699) (lf 1098986070748332100) (lf 16846315699) (lf 16846315699)) (node (lf 9371864810638310735902) (lf 8781695104366632828964) (lf 9371864810638310735902) (lf 9371864810638310735902))))) (node (node (node (node (lf 1368207) (lf 9297996775047603634216) (lf 909834888008990758) (lf 1368207)) (node (lf 64325255864357) (lf 10805788812) (lf 64325255864357) (lf 64325255864357)) (node (lf 46734814781461) (lf 6567788562548890320904) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513108) (lf 1126027459721904232) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 29688827412503) (lf 7896026214343152943150) (lf 8560235113882099269700) (lf 29688827412503)) (node (lf 16711622809) (lf 1157552657650221078) (lf 16711622809) (lf 16711622809)) (node (lf 1558312547588472923) (lf 134149949194356) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 140204578791643) (lf 1107993268392067092) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 3490021413) (lf 8855337975369133785142) (lf 3490021413) (lf 3490021413)) (node (lf 1515681) (lf 1157559256599134258) (lf 1515681) (lf 1515681)) (node (lf 2105565) (lf 1071954577245192242) (lf 2105565) (lf 2105565)) (node (lf 3424537) (lf 111060741619734) (lf 3424537) (lf 3424537))) (node (node (lf 97318390243469) (lf 9372026965513663807564) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495254456089575501) (lf 1125976881784373256) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 69826572574799) (lf 107762475450436) (lf 69826572574799) (lf 69826572574799)) (node (lf 3383707) (lf 1098993768135032914) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13490266249) (lf 9371927866530652176424) (lf 945847188461338662) (lf 13490266249)) (node (lf 1098981675319574692) (lf 10805690388) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1098997070630109380) (lf 9002812823478508863496) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204444672231) (lf 82470620020756) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 972878685320454294) (lf 9371846805035894243374) (lf 9076897070334237114436) (lf 972878685320454294)) (node (lf 1126004372998078618) (lf 17248632986) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138003407790235) (lf 84672462815254) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245789) (lf 134148204101652) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 100617059377319) (lf 9372026953419035902006) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026937276964864197) (lf 13557309548) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15638241477) (lf 135253487353974) (lf 15638241477) (lf 15638241477)) (node (lf 3457325) (lf 9076870023447705403414) (lf 3457325) (lf 3457325))) (node (node (lf 131404458745999) (lf 9372026969911710318676) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967755) (lf 675614712372822024) (lf 131405666967755) (lf 131405666967755)) (node (lf 9372026984762366017710) (lf 1071946880798015524) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 9371720692151699734552) (lf 7748434241857140441124) (lf 9371720692151699734552) (lf 9371720692151699734552)))) (node (node (node (lf 113811198713999) (lf 7600896322462261133356) (lf 9076897053841562697766) (lf 113811198713999)) (node (lf 101717107859607) (lf 115459526606930) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 1107996568135319560) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440295481) (lf 111061680554004) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 103914386186381) (lf 9371927869829187059758) (lf 1098993765584830546) (lf 103914386186381)) (node (lf 1564735) (lf 141300801503268) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 107762475434052) (lf 16980353237) (lf 16980353237)) (node (lf 140204578889919) (lf 7231862349700968775702) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 57727112224777) (lf 8855419042361449857082) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047094345) (lf 1157562557281550418) (lf 7047094345) (lf 7047094345)) (node (lf 62129453998121) (lf 1108016359613055086) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359055) (lf 111061815738406) (lf 3359055) (lf 3359055))) (node (node (lf 11879702697) (lf 17247862817) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 6567716504954852261896) (lf 5436448785) (lf 5436448785)) (node (lf 1153054011731804336) (lf 945853787812806706) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 9372026939125384740892) (lf 111061681143844) (lf 9372026939125384740892) (lf 9372026939125384740892)))) (node (node (node (lf 7674566190327676371080) (lf 8043744281021662281772) (lf 8560235103986494619698) (lf 7674566190327676371080)) (node (lf 9076653869361651826838) (lf 91270269943828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 9003083039456151584776) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 1107976775717404692) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104918) (lf 8855392017465150701620) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 141300801519654) (lf 17114325167) (lf 17114325167)) (node (lf 14967038159) (lf 1071946880663797796) (lf 14967038159) (lf 14967038159)) (node (lf 2105599) (lf 9224119716864478986262) (lf 2105599) (lf 2105599))) (node (node (lf 6789194545579406164104) (lf 9298122893429356281928) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1044949476249731208) (lf 1157562559697469558) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9150634525732254580904) (lf 84672462831638) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3441009) (lf 945863684222763076) (lf 3441009) (lf 3441009))) (node (node (lf 102816619602099) (lf 111059801481224) (lf 102816619602099) (lf 102816619602099)) (node (lf 49483795300435) (lf 1044919785072951304) (lf 49483795300435) (lf 49483795300435)) (node (lf 68727597867093) (lf 127556905975912) (lf 68727597867093) (lf 68727597867093)) (node (lf 9298275992726942973982) (lf 1098968476817391652) (lf 9298275992726942973982) (lf 9298275992726942973982))))) (node (node (node (node (lf 22541666230281) (lf 8855337967672552390696) (lf 8781532975879558823974) (lf 22541666230281)) (node (lf 93091568025198314593337380) (lf 107762945196100) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 8560036922513145774088) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 1099009160492515438) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671562903) (lf 7379535394676855488558) (lf 9076743947946906239044) (lf 10671562903)) (node (lf 8254906427) (lf 1157559254720086038) (lf 8254906427) (lf 8254906427)) (node (lf 138003542139083) (lf 10335911956) (lf 138003542139083) (lf 138003542139083)) (node (lf 9372081034555501134010) (lf 135253487173652) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 125906229502117) (lf 9371864823832450269238) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105505) (lf 141300801765444) (lf 2105505) (lf 2105505)) (node (lf 1777825) (lf 111063828889668) (lf 1777825) (lf 1777825)) (node (lf 3391773) (lf 1126010967584358422) (lf 3391773) (lf 3391773))) (node (node (lf 103365905588364) (lf 9150548944137946316878) (lf 103365905588364) (lf 103365905588364)) (node (lf 121509793849541) (lf 738668413341433864) (lf 121509793849541) (lf 121509793849541)) (node (lf 69276749652014) (lf 10335928428) (lf 69276749652014) (lf 69276749652014)) (node (lf 7822131135164449013776) (lf 6567788577942053109796) (lf 7822131135164449013776) (lf 7822131135164449013776)))) (node (node (node (lf 95118293082253) (lf 9372062974519473537064) (lf 9224317884044176670758) (lf 95118293082253)) (node (lf 34638307680295) (lf 17248239758) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401683) (lf 7748515291257270468616) (lf 5973401683) (lf 5973401683)) (node (lf 135805995245751) (lf 1125982378402168852) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 120407194837147) (lf 9150512897748741242926) (lf 1071972173591986258) (lf 120407194837147)) (node (lf 8389107757) (lf 141302814687336) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029609626) (lf 882787999732498454) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609204125884) (lf 1108019656671526932) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 127005875314855) (lf 8043681238323460374586) (lf 127005875314855) (lf 127005875314855)) (node (lf 125358554316997) (lf 141303620386932) (lf 125358554316997) (lf 125358554316997)) (node (lf 15369543845) (lf 1071972169431236690) (lf 15369543845) (lf 15369543845)) (node (lf 3506487) (lf 801730903960600612) (lf 3506487) (lf 3506487))) (node (node (lf 1071961176731410574) (lf 9372026971011221946454) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609439694991) (lf 801715503818244104) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372022478413690945710) (lf 801732002666922022) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 7896017195049270280216) (lf 9002812838871671652388) (lf 7896017195049270280216) (lf 7896017195049270280216)))) (node (node (node (lf 113811198828687) (lf 9297996777246626889772) (lf 8560172053591711318066) (lf 113811198828687)) (node (lf 135802505322675) (lf 9530343457) (lf 135802505322675) (lf 135802505322675)) (node (lf 135804116164759) (lf 8781596009781667708936) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955257345633878072) (lf 1071946878649925652) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1302559) (lf 9298276001523035996206) (lf 1108013059601694824) (lf 1302559)) (node (lf 8523341879) (lf 1157555957124677668) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 10335912044) (lf 16980353181) (lf 16980353181)) (node (lf 140204310388927) (lf 738672809508896790) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 97318121824421) (lf 9298239979323086733370) (lf 97318121824421) (lf 97318121824421)) (node (lf 57730333745221) (lf 1157560359734657128) (lf 57730333745221) (lf 57730333745221)) (node (lf 61579698176040) (lf 90169483231252) (lf 61579698176040) (lf 61579698176040)) (node (lf 3424599) (lf 1071947981114949670) (lf 3424599) (lf 3424599))) (node (node (lf 11879686289) (lf 141296774742024) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 8559964864919107715080) (lf 14027448525) (lf 14027448525)) (node (lf 16577896691) (lf 1098976175143682098) (lf 16577896691) (lf 16577896691)) (node (lf 9371720695450234617886) (lf 1126010968523882532) (lf 9371720695450234617886) (lf 9371720695450234617886)))) (node (node (node (lf 29139004497941) (lf 9371909854331165917228) (lf 9076743938051301589042) (lf 29139004497941)) (node (lf 8120639541) (lf 141302814277652) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 9530605588) (lf 14564384981) (lf 14564384981)) (node (lf 69827243499579) (lf 945853783786012692) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270365) (lf 9298122882434240004148) (lf 270365) (lf 270365)) (node (lf 499761) (lf 1157555957258895398) (lf 499761) (lf 499761)) (node (lf 14966972575) (lf 801732002532704294) (lf 14966972575) (lf 14966972575)) (node (lf 3416479) (lf 8560090973405255712790) (lf 3416479) (lf 3416479))) (node (node (lf 8560118009301034123400) (lf 9298239987019668127816) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 120410416455883) (lf 84671791693832) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943819) (lf 882787999866716182) (lf 16040943819) (lf 16040943819)) (node (lf 3539313) (lf 1098986071553638468) (lf 3539313) (lf 3539313))) (node (node (lf 1089973376620331187) (lf 945830697196208136) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 120410953392339) (lf 1107970179856252936) (lf 120410953392339) (lf 120410953392339)) (node (lf 68177774944340) (lf 135253487370358) (lf 68177774944340) (lf 68177774944340)) (node (lf 7379481348182792060968) (lf 9076870031144286797860) (lf 7379481348182792060968) (lf 7379481348182792060968))))) (node (node (node (node (lf 21991843299337) (lf 9298077839840896450600) (lf 945866983562952742) (lf 21991843299337)) (node (lf 103915996995749) (lf 115459526590546) (lf 103915996995749) (lf 103915996995749)) (node (lf 121510330785989) (lf 9076545756577952743432) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511223) (lf 1126034056791670900) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14429905047) (lf 8043618181331607306286) (lf 9076843027138708570180) (lf 14429905047)) (node (lf 105015911276699) (lf 141298251284516) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003676356819) (lf 107761535320084) (lf 138003676356819) (lf 138003676356819)) (node (lf 9372076526007534436538) (lf 1098993765584617492) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 125356406538405) (lf 9371873831031705026614) (lf 125356406538405) (lf 125356406538405)) (node (lf 46184589230149) (lf 1071964470836232225) (lf 46184589230149) (lf 46184589230149)) (node (lf 1892581) (lf 1071964472849842244) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 9224317875248083648534) (lf 3473695) (lf 3473695))) (node (node (lf 3288719399) (lf 9150666037728258162766) (lf 3288719399) (lf 3288719399)) (node (lf 121509793800333) (lf 111060204978184) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192090799) (lf 137449289400442) (lf 132507192090799) (lf 132507192090799)) (node (lf 9371864802941729341456) (lf 8560036937906308562980) (lf 9371864802941729341456) (lf 9371864802941729341456)))) (node (node (node (lf 94568470151309) (lf 8855220876281263800364) (lf 9076843010646034153510) (lf 94568470151309)) (node (lf 65424633258007) (lf 141299190710322) (lf 65424633258007) (lf 65424633258007)) (node (lf 7986667603) (lf 9002893888271801679880) (lf 7986667603) (lf 7986667603)) (node (lf 9372063017957968363702) (lf 107762474844180) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 119857371906203) (lf 9150539919346505515054) (lf 1071984268219891816) (lf 119857371906203)) (node (lf 12685107357) (lf 141303754211446) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 82472768208918) (lf 8389369941) (lf 8389369941)) (node (lf 69827243728959) (lf 801725406134026262) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1035927981531660455) (lf 9298077849736501100602) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 639048) (lf 137452510519418) (lf 639048) (lf 639048)) (node (lf 15638257831) (lf 127552744947816) (lf 15638257831) (lf 15638257831)) (node (lf 3506497) (lf 1044925283839049764) (lf 3506497) (lf 3506497))) (node (node (lf 3288719377) (lf 9298239996915272777818) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378728590) (lf 1044909887320129544) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 62129722695729) (lf 1044926382545371174) (lf 62129722695729) (lf 62129722695729)) (node (lf 7896107267041817853976) (lf 7748515306650433257508) (lf 7896107267041817853976) (lf 7896107267041817853976)))) (node (node (node (lf 1225023082331373585) (lf 8043699245025388494892) (lf 9076680887656518287410) (lf 1225023082331373585)) (node (lf 105015642742935) (lf 141303217242222) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 1044909887589253128) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775456473) (lf 801731996492808212) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 87421577519247) (lf 7896026217641687826484) (lf 1108016358136594540) (lf 87421577519247)) (node (lf 12819325111) (lf 1157562554194542628) (lf 12819325111) (lf 12819325111)) (node (lf 6376054863) (lf 137449289384058) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099733975230) (lf 9224110709665224228886) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128104984289447) (lf 8855365006862502707272) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455598217) (lf 141303753916524) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 13557153812) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408225) (lf 882803393834811442) (lf 3408225) (lf 3408225))) (node (node (lf 16174686353) (lf 141297580048392) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 9076473698983914684424) (lf 14027432137) (lf 14027432137)) (node (lf 16846348531) (lf 945863683417456708) (lf 16846348531) (lf 16846348531)) (node (lf 7822230222052832739358) (lf 9002956954059747770404) (lf 7822230222052832739358) (lf 7822230222052832739358)))) (node (node (node (lf 46181367611413) (lf 9150666019036560490540) (lf 9076843017243103920178) (lf 46181367611413)) (node (lf 12416639145) (lf 141303619682324) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 91268995711014) (lf 14564368585) (lf 14564368585)) (node (lf 69277487677498) (lf 1098976173398310932) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 1319069) (lf 9298276004821570879540) (lf 1319069) (lf 1319069)) (node (lf 1564849) (lf 1157562554328760358) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 1098969577939697702) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3547567) (lf 8560172038198548529174) (lf 3547567) (lf 3547567))) (node (node (lf 483373) (lf 9372081006510169096264) (lf 483373) (lf 483373)) (node (lf 1053962173398221003) (lf 882782501905924104) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 68727060930605) (lf 82472902426646) (lf 68727060930605) (lf 68727060930605)) (node (lf 3449251) (lf 13557252204) (lf 3449251) (lf 3449251))) (node (node (lf 1482805) (lf 141296371859464) (lf 1482805) (lf 1482805)) (node (lf 133055538430163) (lf 909817293809418248) (lf 133055538430163) (lf 133055538430163)) (node (lf 136905641320629) (lf 1071972169565454418) (lf 136905641320629) (lf 136905641320629)) (node (lf 9150368779262130241576) (lf 9224480012531250675748) (lf 9150368779262130241576) (lf 9150368779262130241576)))))) (node (node (node (node (node (lf 1237129) (lf 9150404808059149271080) (lf 801732000385220646) (lf 1237129)) (node (lf 29140480991253) (lf 10805690508) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995625029) (lf 9002749773083725561864) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641074869) (lf 1071984264193359976) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47830836387863) (lf 7822230230848925761582) (lf 1071967775142821956) (lf 47830836387863)) (node (lf 16711622837) (lf 882794047717539862) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 127552879427688) (lf 1794139) (lf 1794139)) (node (lf 139105067032763) (lf 107759387836436) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 28590255439909) (lf 9150422830154240180278) (lf 28590255439909) (lf 28590255439909)) (node (lf 1548449) (lf 1157552659529269298) (lf 1548449) (lf 1548449)) (node (lf 1826977) (lf 945853787678588978) (lf 1826977) (lf 1826977)) (node (lf 3490065) (lf 9224254824853300346902) (lf 3490065) (lf 3490065))) (node (node (lf 4094009381) (lf 9371927886321861476428) (lf 4094009381) (lf 4094009381)) (node (lf 1679437) (lf 1071933686255829000) (lf 1679437) (lf 1679437)) (node (lf 61579966644268) (lf 90170289405988) (lf 61579966644268) (lf 61579966644268)) (node (lf 3416479) (lf 1044950572606488658) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13490069641) (lf 9298122875837170237480) (lf 1107996570148585510) (lf 13490069641)) (node (lf 9002857885867424759972) (lf 141303619879028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 8560090965708674318344) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 65978684325942) (lf 882787994900283412) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 84628054252200188107194376) (lf 7600959373956556062766) (lf 9003083072441500418116) (lf 84628054252200188107194376)) (node (lf 9224227824150620029082) (lf 13557252129) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855819) (lf 130851279847444) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366077) (lf 1108013059601661972) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3087335463) (lf 9298122883533751631926) (lf 3087335463) (lf 3087335463)) (node (lf 125907840344261) (lf 115462278226002) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 127556905959528) (lf 1990891) (lf 1990891)) (node (lf 3522857) (lf 1071939182069121046) (lf 3522857) (lf 3522857))) (node (node (lf 131403519221903) (lf 9298122900026426048596) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449747535) (lf 1098956383531728904) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485231) (lf 945846091231412260) (lf 140203773485231) (lf 140203773485231)) (node (lf 7379454317788934766616) (lf 9224119724561060380708) (lf 7379454317788934766616) (lf 7379454317788934766616)))) (node (node (node (lf 10671497359) (lf 9150395803058917769260) (lf 9003083055948826001446) (lf 10671497359)) (node (lf 101717107957927) (lf 13557153921) (lf 101717107957927) (lf 101717107957927)) (node (lf 7986667543) (lf 111059802095624) (lf 7986667543) (lf 7986667543)) (node (lf 2039929) (lf 747687700647411732) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020239958036) (lf 9371909855430677545006) (lf 1044950569519480914) (lf 10478164998020239958036)) (node (lf 12684992669) (lf 1157532867380150308) (lf 12684992669) (lf 12684992669)) (node (lf 16980353243) (lf 90170289389604) (lf 16980353243) (lf 16980353243)) (node (lf 115457138711701987074490430) (lf 1125984579305291798) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 57727112241189) (lf 9371873833230728282170) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973286981) (lf 1098993766457311314) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 135249326424172) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 1125990077131866148) (lf 3391821) (lf 3391821))) (node (node (lf 7583703081) (lf 9372063014101892137072) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 693636815114125320) (lf 5436465169) (lf 5436465169)) (node (lf 132507192074417) (lf 1125991175838187558) (lf 132507192074417) (lf 132507192074417)) (node (lf 9371765730346996776988) (lf 9224254832549881741348) (lf 9371765730346996776988) (lf 9371765730346996776988)))) (node (node (node (lf 114908697059469) (lf 9371873825534146887724) (lf 1071967773934862386) (lf 114908697059469)) (node (lf 9076653869361651925158) (lf 141304022548602) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401685) (lf 1071931485487726600) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812229816) (lf 91266713174036) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 122608365592719) (lf 9371783757939645825076) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819292319) (lf 1157532867514368038) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 945846091097194532) (lf 14967070927) (lf 14967070927)) (node (lf 1056893) (lf 747680008763654166) (lf 1056893) (lf 1056893))) (node (node (lf 101716168319113) (lf 9298113886230101524552) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906121) (lf 1108019659557224564) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052579048063176) (lf 134149948997652) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3539297) (lf 1098976175948988466) (lf 3539297) (lf 3539297))) (node (node (lf 3624304691) (lf 882794046778015752) (lf 3624304691) (lf 3624304691)) (node (lf 16174948497) (lf 882790198487318536) (lf 16174948497) (lf 16174948497)) (node (lf 16309182643) (lf 1107993270003089476) (lf 16309182643) (lf 16309182643)) (node (lf 8855419026968287068190) (lf 9003056033251550101540) (lf 8855419026968287068190) (lf 8855419026968287068190))))) (node (node (node (node (lf 1368215) (lf 9371783751342576058408) (lf 7748515307749944885286) (lf 1368215)) (node (lf 64325255864341) (lf 17248239756) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158293) (lf 7231871349203642138632) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618513076) (lf 134149948997740) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 47281013456919) (lf 8855256906177794457646) (lf 945863681135755332) (lf 47281013456919)) (node (lf 1531963) (lf 141297311383574) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 135249460822134) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578791611) (lf 115462277578772) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 99517413531813) (lf 9150485880549023481910) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105529) (lf 1157560356110778418) (lf 2105529) (lf 2105529)) (node (lf 1810593) (lf 1098976175009464370) (lf 1810593) (lf 1810593)) (node (lf 3473689) (lf 1071967772055814166) (lf 3473689) (lf 3473689))) (node (node (lf 103915460010125) (lf 9298276018015710412876) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124504285802504260) (lf 78074452541448) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 69826572574767) (lf 13557252238) (lf 69826572574767) (lf 69826572574767)) (node (lf 3441023) (lf 1108000967389790290) (lf 3441023) (lf 3441023)))) (node (node (node (lf 110512261177481) (lf 9298239969427482083368) (lf 8781596026274342125606) (lf 110512261177481)) (node (lf 1098981675520925860) (lf 17248141332) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269653364932) (lf 9076599799773481287688) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204444672215) (lf 1071939182068416532) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7969822190145161576584) (lf 8855355985369596788782) (lf 9224471022924181962820) (lf 7969822190145161576584)) (node (lf 8389107771) (lf 115459526705234) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675210) (lf 738672811656380438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975708) (lf 135247849947156) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11745435815) (lf 9298276005921082507318) (lf 11745435815) (lf 11745435815)) (node (lf 116561924391109) (lf 17248632940) (lf 116561924391109) (lf 116561924391109)) (node (lf 15638241445) (lf 137452510609530) (lf 15638241445) (lf 15638241445)) (node (lf 3506477) (lf 9224443976037650251798) (lf 3506477) (lf 3506477))) (node (node (lf 855780697969049742) (lf 9298276022413756923988) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858300559) (lf 84671522308104) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855513644349823500462) (lf 1098968478562287652) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 6862972505321892069400) (lf 8560090981101837107236) (lf 6862972505321892069400) (lf 6862972505321892069400)))) (node (node (node (lf 11745353871) (lf 8043618180232095678508) (lf 9224480013630762303526) (lf 11745353871)) (node (lf 135802102669479) (lf 141301338194002) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 1126010966644834312) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528306077785) (lf 945846087204503572) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121506572230797) (lf 9150666020136072118318) (lf 9003083080138081812562) (lf 121506572230797)) (node (lf 4228341791) (lf 1157540563961659428) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 13557252236) (lf 14832803997) (lf 14832803997)) (node (lf 140204578824383) (lf 909817294748942358) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727649128457) (lf 9150566947541339553850) (lf 57727649128457) (lf 57727649128457)) (node (lf 7047159881) (lf 141302814310504) (lf 7047159881) (lf 7047159881)) (node (lf 66527500509225) (lf 1126034056657453172) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457359) (lf 945847191548346406) (lf 3457359) (lf 3457359))) (node (node (lf 11879702673) (lf 141303216980001) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 7231799291609604079624) (lf 7583965257) (lf 7583965257)) (node (lf 1153054011731607728) (lf 1044932979615137842) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 9372080982320913285148) (lf 1071967772995338276) (lf 9372080982320913285148) (lf 9372080982320913285148)))) (node (node (node (lf 7674638256168252850316) (lf 8855401020266358947884) (lf 945853785531105330) (lf 7674638256168252850316)) (node (lf 9076653868811560468630) (lf 141298384551956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 9076870015751124008968) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979483) (lf 1125991174495322132) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8191210140627843104910) (lf 9150539922645040398388) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 1157540564095877158) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 1098968478428069924) (lf 17114587351) (lf 17114587351)) (node (lf 2105597) (lf 7231925400095752077334) (lf 2105597) (lf 2105597))) (node (node (lf 8560118009301034123428) (lf 9371909869724328706120) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1044953874296242312) (lf 78074721927176) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9150666052579047833768) (lf 738672811790598166) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3457393) (lf 1044942876025094212) (lf 3457393) (lf 3457393))) (node (node (lf 133602945179827) (lf 111059802267656) (lf 133602945179827) (lf 133602945179827)) (node (lf 5772050515) (lf 84671523029000) (lf 5772050515) (lf 5772050515)) (node (lf 68727597867061) (lf 13557153900) (lf 68727597867061) (lf 68727597867061)) (node (lf 9372080983420424912926) (lf 1107975676206350372) (lf 9372080983420424912926) (lf 9372080983420424912926))))) (node (node (node (node (lf 40133852274697) (lf 9298059825442386935848) (lf 9002893904764476096550) (lf 40133852274697)) (node (lf 93091568025198314593222676) (lf 13557137441) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400518164) (lf 747672312182259720) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298276040562678857908) (lf 1108016359747272814) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 118209782161559) (lf 7527109347266800336942) (lf 9224317900536851087428) (lf 118209782161559)) (node (lf 8254873651) (lf 1107974029086474262) (lf 8254873651) (lf 8254873651)) (node (lf 121510733373595) (lf 90169349013524) (lf 121510733373595) (lf 121510733373595)) (node (lf 9372081034555501002938) (lf 1044950569250865172) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 98967590600869) (lf 7896134305132256542774) (lf 98967590600869) (lf 98967590600869)) (node (lf 9445588753034933305504) (lf 1157540566109143108) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105553) (lf 945863683283238980) (lf 2105553) (lf 2105553)) (node (lf 3440925) (lf 8781596017478249103382) (lf 3440925) (lf 3440925))) (node (node (lf 103365704188044) (lf 9371909873022863589454) (lf 103365704188044) (lf 103365704188044)) (node (lf 112713566560397) (lf 747675612596191240) (lf 112713566560397) (lf 112713566560397)) (node (lf 61580100878382) (lf 130852219633774) (lf 61580100878382) (lf 61580100878382)) (node (lf 9371765723749927010320) (lf 7231871364596804927524) (lf 9371765723749927010320) (lf 9371765723749927010320)))) (node (node (node (lf 112710479126669) (lf 9372080988917983051816) (lf 1044926380263669798) (lf 112710479126669)) (node (lf 65425170161715) (lf 90170759168036) (lf 65425170161715) (lf 65425170161715)) (node (lf 7986683991) (lf 8560172030501967134728) (lf 7986683991) (lf 7986683991)) (node (lf 140204310192311) (lf 90170288537620) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120409073885339) (lf 9298086850338686091310) (lf 1098993771356258386) (lf 120409073885339)) (node (lf 8389107741) (lf 17248239724) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 111060741881878) (lf 6241869909) (lf 6241869909)) (node (lf 2089087) (lf 1126035154961088532) (lf 2089087) (lf 2089087))) (node (node (lf 15503532199) (lf 8855337977568157040698) (lf 15503532199) (lf 15503532199)) (node (lf 5839118409) (lf 141303754604662) (lf 5839118409) (lf 5839118409)) (node (lf 1099005867796758692) (lf 1098993767195508818) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3522871) (lf 882795697253416996) (lf 3522871) (lf 3522871))) (node (node (lf 8781505959783715618958) (lf 9298276023513268551766) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717199) (lf 882780298318872584) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 882796795959738406) (lf 1974385) (lf 1974385)) (node (lf 7896026202248525037592) (lf 9076599815166644076580) (lf 7896026202248525037592) (lf 7896026202248525037592)))) (node (node (node (lf 927837191354318991) (lf 9371783753541599313964) (lf 882803390747803698) (lf 927837191354318991)) (node (lf 100617327796375) (lf 10805690476) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 9002956938666584981512) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775554793) (lf 1098968476816801812) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1288081172622204950) (lf 9372062977818008420398) (lf 9003083092232709718120) (lf 1288081172622204950)) (node (lf 4228243487) (lf 1157559255659610148) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 130852219617390) (lf 6376087639) (lf 6376087639)) (node (lf 140203773386943) (lf 8781388851895389683734) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 101716168335525) (lf 9298276008120105762874) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 1157562558757945448) (lf 57729259970569) (lf 57729259970569)) (node (lf 65977744687144) (lf 91268994875412) (lf 65977744687144) (lf 65977744687144)) (node (lf 3359067) (lf 1098969578879221798) (lf 3359067) (lf 3359067))) (node (node (lf 16174686381) (lf 141296371138568) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 675614718144200712) (lf 14027448521) (lf 14027448521)) (node (lf 16846332147) (lf 1107983374398439474) (lf 16846332147) (lf 16846332147)) (node (lf 8855220868584682405918) (lf 8560235096289913225252) (lf 8855220868584682405918) (lf 8855220868584682405918)))) (node (node (node (lf 46731190542357) (lf 8855419034664868462636) (lf 1044932977333436466) (lf 46731190542357)) (node (lf 8120639529) (lf 17247862804) (lf 8120639529) (lf 8120639529)) (node (lf 14564384969) (lf 82472902688790) (lf 14564384969) (lf 14564384969)) (node (lf 69277555056730) (lf 1044932977064558612) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 270361) (lf 9150666023434607001652) (lf 270361) (lf 270361)) (node (lf 96718788214909369626001440) (lf 1098969579348983846) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587295) (lf 882796795825520678) (lf 17114587295) (lf 17114587295)) (node (lf 3449251) (lf 8781451902290172985366) (lf 3449251) (lf 3449251))) (node (node (lf 8560118009301034107016) (lf 9372026963314640552008) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 129206509478091) (lf 738667313829806088) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250187) (lf 111060741898262) (lf 16846250187) (lf 16846250187)) (node (lf 3375481) (lf 1126007669317910596) (lf 3375481) (lf 3375481))) (node (node (lf 133053122248883) (lf 1157540562082611208) (lf 133053122248883) (lf 133053122248883)) (node (lf 1089990970954121427) (lf 6125057697579801018376) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 68177774944308) (lf 137452510625914) (lf 68177774944308) (lf 68177774944308)) (node (lf 7600842277067709333544) (lf 9224443983734231646244) (lf 7600842277067709333544) (lf 7600842277067709333544))))) (node (node (node (node (lf 39584029343753) (lf 9371864816135868874792) (lf 1044946175365283878) (lf 39584029343753)) (node (lf 134702859460787) (lf 141301338177618) (lf 134702859460787) (lf 134702859460787)) (node (lf 134705007206611) (lf 9224119709167897591816) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440148023) (lf 1126035156303298678) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386419859607) (lf 8855274920576303972398) (lf 9224416979728653418564) (lf 963870386419859607)) (node (lf 138001528610995) (lf 141298385502246) (lf 138001528610995) (lf 138001528610995)) (node (lf 122610245066907) (lf 13557137428) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072701) (lf 1108000964973576212) (lf 2072701) (lf 2072701))) (node (node (lf 125356406571173) (lf 9371900852629469298742) (lf 125356406571173) (lf 125356406571173)) (node (lf 5100863557) (lf 1157555959272161348) (lf 5100863557) (lf 5100863557)) (node (lf 1925349) (lf 1098986070614114372) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 8781695096670051434518) (lf 3490079) (lf 3490079))) (node (node (lf 4228243495) (lf 9298239990318203011150) (lf 4228243495) (lf 4228243495)) (node (lf 990906280989769924) (lf 945833996200853512) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507192058031) (lf 747687707626749988) (lf 132507192058031) (lf 132507192058031)) (node (lf 9372026932528314974224) (lf 747687705345048612) (lf 9372026932528314974224) (lf 9372026932528314974224)))) (node (node (node (lf 112160656195725) (lf 9297942734051098345516) (lf 9224416963235979001894) (lf 112160656195725)) (node (lf 65425170161703) (lf 107762945212484) (lf 65425170161703) (lf 65425170161703)) (node (lf 5839151127) (lf 9076680864566774104072) (lf 5839151127) (lf 5839151127)) (node (lf 9372063017957968232630) (lf 13557252116) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 981886983952629915) (lf 9298113871936450363438) (lf 1099005865984163944) (lf 981886983952629915)) (node (lf 16980091067) (lf 141304022646906) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 1071939184082403350) (lf 8389369933) (lf 8389369933)) (node (lf 69827243663455) (lf 882790199426842646) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1384489) (lf 9371864826031473524794) (lf 1384489) (lf 1384489)) (node (lf 704584) (lf 141304023040122) (lf 704584) (lf 704584)) (node (lf 16577847527) (lf 1071984264059142248) (lf 16577847527) (lf 16577847527)) (node (lf 3522881) (lf 90170289127460) (lf 3522881) (lf 3522881))) (node (node (lf 7583703087) (lf 9372026973210245202010) (lf 7583703087) (lf 7583703087)) (node (lf 1071978771065200782) (lf 74774038609928) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 111225898279995991999184944) (lf 91268995448870) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 9371864807339775852568) (lf 8560172045895129923620) (lf 9371864807339775852568) (lf 9371864807339775852568)))) (node (node (node (lf 10035389090458612408328) (lf 9150503889449974857772) (lf 9224254840246463135794) (lf 10035389090458612408328)) (node (lf 135802505322663) (lf 134151224279156) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004270019068054) (lf 8781695088973470040072) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905775456441) (lf 882796790993436692) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 105014032031895) (lf 9371765743541136310324) (lf 9224471046013926146158) (lf 105014032031895)) (node (lf 12819325103) (lf 1157522971909570598) (lf 12819325103) (lf 12819325103)) (node (lf 8523604055) (lf 747687707492532260) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099197104318) (lf 6567788570245471715350) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 128105521160359) (lf 9371873840927309676616) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906181) (lf 141304022384748) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899561) (lf 115458251046932) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440993) (lf 111062621044786) (lf 3440993) (lf 3440993))) (node (node (lf 8855234388183685070992) (lf 747686057956655112) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948557) (lf 9224047651573859532808) (lf 16174948557) (lf 16174948557)) (node (lf 16577880275) (lf 1044942875219787844) (lf 16577880275) (lf 16577880275)) (node (lf 7896017198347805163550) (lf 9076743930354720194596) (lf 7896017198347805163550) (lf 7896017198347805163550)))) (node (node (node (lf 46182978224149) (lf 9298239971626505338924) (lf 9076870038840868192306) (lf 46182978224149)) (node (lf 12416639129) (lf 141303753916436) (lf 12416639129) (lf 12416639129)) (node (lf 16711885013) (lf 97866065477682) (lf 16711885013) (lf 16711885013)) (node (lf 140204713140467) (lf 1107983372787269652) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1319065) (lf 9372080995515052818484) (lf 1319065) (lf 1319065)) (node (lf 1564833) (lf 1157532868319674418) (lf 1564833) (lf 1564833)) (node (lf 1827037) (lf 1107976777194455078) (lf 1827037) (lf 1827037)) (node (lf 3383707) (lf 882787997585014806) (lf 3383707) (lf 3383707))) (node (node (lf 483375) (lf 9371900864724097204300) (lf 483375) (lf 483375)) (node (lf 119860593524939) (lf 111060070760456) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129722466349) (lf 1071939184216621078) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473785) (lf 130855440957550) (lf 3473785) (lf 3473785))) (node (node (lf 64325255864371) (lf 1071945231127920648) (lf 64325255864371) (lf 64325255864371)) (node (lf 133055538446547) (lf 7748371176069194350600) (lf 133055538446547) (lf 133055538446547)) (node (lf 134706483601589) (lf 1098993767329726546) (lf 134706483601589) (lf 134706483601589)) (node (lf 9371729708147047514152) (lf 7231925408891845099558) (lf 9371729708147047514152) (lf 9371729708147047514152)))))) (node (node (node (node (node (lf 1368201) (lf 9371765736944066543656) (lf 8781451911086266007590) (lf 1368201)) (node (lf 64324987412517) (lf 17248124948) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045651) (lf 9076536749378697986056) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664330421) (lf 1099005861957632104) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447000599) (lf 9297969756748374245422) (lf 1098989372907094084) (lf 47832447000599)) (node (lf 12416524441) (lf 111061480161302) (lf 12416524441) (lf 12416524441)) (node (lf 67626206978131) (lf 9530605676) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204578857179) (lf 1071964470836232212) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 2953117733) (lf 9297996782744185028662) (lf 2953117733) (lf 2953117733)) (node (lf 2105533) (lf 141299190431794) (lf 2105533) (lf 2105533)) (node (lf 1810649) (lf 1044932979480920114) (lf 1810649) (lf 1810649)) (node (lf 3522833) (lf 945866982489210902) (lf 3522833) (lf 3522833))) (node (node (lf 7315234853) (lf 9150666036628746534988) (lf 7315234853) (lf 7315234853)) (node (lf 59928820162629) (lf 1098955284020101128) (lf 59928820162629) (lf 59928820162629)) (node (lf 68177036410924) (lf 91269801033766) (lf 68177036410924) (lf 68177036410924)) (node (lf 3473789) (lf 115459056566354) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11342651529) (lf 9371909852132142661672) (lf 1126010968658100262) (lf 11342651529)) (node (lf 1098981675520925874) (lf 141303754096758) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 990910679573217476) (lf 801715507710803976) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69277219209270) (lf 111060740915220) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 828750302635278472) (lf 8855337970971087274030) (lf 9076870048736472842308) (lf 828750302635278472)) (node (lf 1126004373065261210) (lf 13557309594) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 120410684874907) (lf 134149814779924) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 1126027458379579412) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3624206375) (lf 9150666024534118629430) (lf 3624206375) (lf 3624206375)) (node (lf 125908377215173) (lf 141301338685522) (lf 125908377215173) (lf 125908377215173)) (node (lf 133056612319460) (lf 13557137516) (lf 133056612319460) (lf 133056612319460)) (node (lf 3375405) (lf 1107967979624955926) (lf 3375405) (lf 3375405))) (node (node (lf 131404458746023) (lf 9150666041026793046100) (lf 131404458746023) (lf 131404458746023)) (node (lf 7449862223) (lf 1107963582786486280) (lf 7449862223) (lf 7449862223)) (node (lf 140203773255855) (lf 1044925283033743396) (lf 140203773255855) (lf 140203773255855)) (node (lf 7895963151853741735960) (lf 7231925407792333471780) (lf 7895963151853741735960) (lf 7895963151853741735960)))) (node (node (node (lf 11745239183) (lf 9297969755648862617644) (lf 9076870032243798425638) (lf 11745239183)) (node (lf 101717107957911) (lf 17248632974) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 1071967771116290056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393833) (lf 801730896981164052) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1279072875734892573) (lf 8855419035764380090414) (lf 9003056058540317540434) (lf 1279072875734892573)) (node (lf 16980091053) (lf 111061680554017) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 91269801017382) (lf 14832853149) (lf 14832853149)) (node (lf 140204578889967) (lf 6125057705276382412822) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 26940786663433) (lf 9371900854828492554298) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047028805) (lf 1157559258746617938) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642313) (lf 137448349712492) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457357) (lf 801732003472228390) (lf 3457357) (lf 3457357))) (node (node (lf 7583703057) (lf 9372081028500401651824) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 6051207670890045292552) (lf 5436448841) (lf 5436448841)) (node (lf 132507191877809) (lf 882803393029505074) (lf 132507191877809) (lf 132507191877809)) (node (lf 9371783744745506291740) (lf 945866983428735012) (lf 9371783744745506291740) (lf 9371783744745506291740)))) (node (node (node (lf 97316510998665) (lf 8855392013067104190508) (lf 1098989371699134514) (lf 97316510998665)) (node (lf 9076653869361651925142) (lf 141297310679060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 1098953083654602760) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302006923448) (lf 1071947978161569812) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7010483411371519295630) (lf 9298077846437966217268) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325175) (lf 111061814788129) (lf 17114325175) (lf 17114325175)) (node (lf 17114587355) (lf 1044925282899525668) (lf 17114587355) (lf 17114587355)) (node (lf 1056889) (lf 9002758787979561713686) (lf 1056889) (lf 1056889))) (node (node (lf 128105521160357) (lf 8855401035659521736776) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044953874766045380) (lf 1157560360539963508) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 9150666052579048063144) (lf 135249460641812) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375473) (lf 1107983375203745842) (lf 3375473) (lf 3375473))) (node (node (lf 3892740147) (lf 882780302412906504) (lf 3892740147) (lf 3892740147)) (node (lf 1728595) (lf 111061010284552) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1126007668512604228) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 9298239963929923944478) (lf 9076843009546522525732) (lf 9298239963929923944478) (lf 9298239963929923944478))))) (node (node (node (node (lf 91269532598408) (lf 7822320299542938452008) (lf 8560172046994641551398) (lf 91269532598408)) (node (lf 64325524299813) (lf 141298251169828) (lf 64325524299813) (lf 64325524299813)) (node (lf 48933972254741) (lf 909818393321062408) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298276040563618382004) (lf 135249460641900) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 47282624069655) (lf 9150404811357684154414) (lf 8781596042767016542276) (lf 47282624069655)) (node (lf 8254890043) (lf 1157555956185153558) (lf 8254890043) (lf 8254890043)) (node (lf 138003542139091) (lf 137448484077690) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578660539) (lf 130855440597012) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 125905692598437) (lf 9298059833138968330294) (lf 125905692598437) (lf 125905692598437)) (node (lf 1450145) (lf 1157562555134066738) (lf 1450145) (lf 1450145)) (node (lf 1777873) (lf 1107983374264221746) (lf 1777873) (lf 1777873)) (node (lf 3490073) (lf 1098989369820086294) (lf 3490073) (lf 3490073))) (node (node (lf 103365905588388) (lf 9372062994310682837068) (lf 103365905588388) (lf 103365905588388)) (node (lf 114912724082885) (lf 675618018558132232) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856700463) (lf 115459056844882) (lf 62129856700463) (lf 62129856700463)) (node (lf 3506559) (lf 1071984264998666344) (lf 3506559) (lf 3506559)))) (node (node (node (lf 110512261243017) (lf 9372026945722454507560) (lf 9002956955159259398182) (lf 110512261243017)) (node (lf 1499191) (lf 141297311662102) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716100) (lf 9224173752363426136072) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204444672183) (lf 1098960780235292692) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 972878685320454280) (lf 9298077843139431333934) (lf 1044950575827714130) (lf 972878685320454280)) (node (lf 4094074925) (lf 141301338292306) (lf 4094074925) (lf 4094074925)) (node (lf 8191345281055680184474) (lf 747680010911137814) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975676) (lf 1099009158747635732) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 127005338443943) (lf 9372062982216054931510) (lf 127005338443943) (lf 127005338443943)) (node (lf 125358017413317) (lf 141303217733742) (lf 125358017413317) (lf 125358017413317)) (node (lf 16443547845) (lf 1044950571666964562) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 9224480004834669281302) (lf 3391797) (lf 3391797))) (node (node (lf 1071961176731410598) (lf 9372081013107238862932) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131405666967695) (lf 738665108095533064) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762365821102) (lf 1107975677817045028) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 6715425574329711493144) (lf 801730900873592868) (lf 6715425574329711493144) (lf 6715425574329711493144)))) (node (node (node (lf 13892837519) (lf 8855274919476792344620) (lf 909834888814297138) (lf 13892837519)) (node (lf 105015642841255) (lf 127554154512488) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068499) (lf 8560235080896750436360) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445950812216) (lf 1044925280483049492) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 990895282853224602) (lf 9298239972726016966702) (lf 9224471030620763357266) (lf 990895282853224602)) (node (lf 4228309039) (lf 1157552658589745188) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 115459056828498) (lf 16980353229) (lf 16980353229)) (node (lf 140204578693311) (lf 7748371183765775745046) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 89464347826477860678582280) (lf 9298140900131284402234) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5973286921) (lf 1157555961688080488) (lf 5973286921) (lf 5973286921)) (node (lf 65978214719560) (lf 82472901722132) (lf 65978214719560) (lf 65978214719560)) (node (lf 3539279) (lf 1044926383350677542) (lf 3539279) (lf 3539279))) (node (node (lf 16174686383) (lf 88520082391048) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 909809597227909128) (lf 5436416017) (lf 5436416017)) (node (lf 9445818464106941382832) (lf 97866065215538) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 6420241643651337650206) (lf 1098989370759610404) (lf 6420241643651337650206) (lf 6420241643651337650206)))) (node (node (node (lf 7674638256168252850312) (lf 9150548925446248644652) (lf 8781596032871411892274) (lf 7674638256168252850312)) (node (lf 8120639543) (lf 141300398063636) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 9224443968341068857352) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979451) (lf 882803388063301652) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8191210140627843072142) (lf 9298113875234985246772) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9371806279240076607646) (lf 1157552658723962918) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967038111) (lf 1107975677682827300) (lf 14967038111) (lf 14967038111)) (node (lf 2105593) (lf 909824991330451478) (lf 2105593) (lf 2105593))) (node (node (lf 8560081976655523119240) (lf 9298140907827865796680) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1044953874766045320) (lf 76974940913672) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 9150666052578913616040) (lf 747680011045355542) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3482023) (lf 107762475171908) (lf 3482023) (lf 3482023))) (node (node (lf 133603213615283) (lf 141300801273864) (lf 133603213615283) (lf 133603213615283)) (node (lf 6040485971) (lf 1071941382837223432) (lf 6040485971) (lf 6040485971)) (node (lf 66528305913909) (lf 130855440859246) (lf 66528305913909) (lf 66528305913909)) (node (lf 8855211866882985787432) (lf 1125990074984267812) (lf 8855211866882985787432) (lf 8855211866882985787432))))) (node (node (node (node (lf 40134926016521) (lf 9371846801737359360040) (lf 9076680881059448520742) (lf 40134926016521)) (node (lf 101716973740197) (lf 13557309580) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530437) (lf 8781397851398063046664) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 1126030758256787566) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 7600896323561772761134) (lf 8781695121958818873412) (lf 12282224791)) (node (lf 103916399648923) (lf 1157560354231730198) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139035) (lf 91268860657684) (lf 138003542139035) (lf 138003542139035)) (node (lf 9372081034554964132026) (lf 115455969345556) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1026919682631073957) (lf 8855364996966898057270) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1613893) (lf 1157552660737228868) (lf 1613893) (lf 1613893)) (node (lf 1712289) (lf 1044942875085570116) (lf 1712289) (lf 1712289)) (node (lf 3473693) (lf 9002956946363166375958) (lf 3473693) (lf 3473693))) (node (node (lf 846773498580074636) (lf 9298140911126400680014) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 801718808124735496) (lf 121509793849485) (lf 121509793849485)) (node (lf 69276682272814) (lf 134150754517108) (lf 69276682272814) (lf 69276682272814)) (node (lf 9371783738148436525072) (lf 909818395200110628) (lf 9371783738148436525072) (lf 9371783738148436525072)))) (node (node (node (lf 112711552868493) (lf 7600842279266732589100) (lf 8781695105466144456742) (lf 112711552868493)) (node (lf 30239992635415) (lf 141298251186212) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401623) (lf 882780301003620360) (lf 5973401623) (lf 5973401623)) (node (lf 135805189939383) (lf 91269800181780) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 120409073901723) (lf 9371873826633658515502) (lf 1108000970611015762) (lf 120409073901723)) (node (lf 12685107381) (lf 141303217340526) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 945838394515800086) (lf 6241869901) (lf 6241869901)) (node (lf 69827243729007) (lf 738675011350724630) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 12282355879) (lf 9298059835337991585850) (lf 12282355879) (lf 12282355879)) (node (lf 5772001352) (lf 137452510461985) (lf 5772001352) (lf 5772001352)) (node (lf 16040927463) (lf 1108000966450266194) (lf 16040927463) (lf 16040927463)) (node (lf 3440961) (lf 111061681520676) (lf 3440961) (lf 3440961))) (node (node (lf 1071961176664227982) (lf 9372062999808240975958) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131406606491791) (lf 111059801374728) (lf 131406606491791) (lf 131406606491791)) (node (lf 62129856946281) (lf 111061815640102) (lf 62129856946281) (lf 62129856946281)) (node (lf 9371765728147973521432) (lf 9224173767756588924964) (lf 9371765728147973521432) (lf 9371765728147973521432)))) (node (node (node (lf 1187857) (lf 7896107278036934131756) (lf 8781532982476628590642) (lf 1187857)) (node (lf 135801968418983) (lf 9530515564) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568621101266) (lf 9076743914961557405704) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905775554777) (lf 1107975676205760532) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1288081174635479071) (lf 9372080992216517935150) (lf 9224444021117626990696) (lf 1288081174635479071)) (node (lf 8523341871) (lf 1157560355171254308) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 134150754500724) (lf 6376087631) (lf 6376087631)) (node (lf 9445881521099734106334) (lf 9002749780780306956310) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 92919941079177) (lf 9372062984415078187066) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485861384) (lf 141303216980076) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404873) (lf 97866064740372) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391835) (lf 1107976778133979174) (lf 3391835) (lf 3391835))) (node (node (lf 11879653521) (lf 1157507576733286408) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 8781325793804024987656) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 1125997772907954226) (lf 16443662547) (lf 16443662547)) (node (lf 9297942726354516951070) (lf 945846088949710884) (lf 9297942726354516951070) (lf 9297942726354516951070)))) (node (node (node (lf 46732801155093) (lf 9298140892434703007788) (lf 8781695112063214223410) (lf 46732801155093)) (node (lf 8120639513) (lf 130852689133588) (lf 8120639513) (lf 8120639513)) (node (lf 16711885015) (lf 10335928460) (lf 16711885015) (lf 16711885015)) (node (lf 69277555056698) (lf 97863783038996) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 270353) (lf 9298239976024551850036) (lf 270353) (lf 270353)) (node (lf 1564861) (lf 1157559255793827878) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 945847190608822310) (lf 778333) (lf 778333)) (node (lf 3482023) (lf 909834886935248918) (lf 3482023) (lf 3482023))) (node (node (lf 3959808045) (lf 9298276015816687157320) (lf 3959808045) (lf 3959808045)) (node (lf 129207314784459) (lf 747674513084563464) (lf 129207314784459) (lf 129207314784459)) (node (lf 137454927306954) (lf 945838394650017814) (lf 137454927306954) (lf 137454927306954)) (node (lf 3408249) (lf 115462278168658) (lf 3408249) (lf 3408249))) (node (node (lf 133053390684339) (lf 1044923633363648520) (lf 133053390684339) (lf 133053390684339)) (node (lf 119861130461395) (lf 6567779555349635563528) (lf 119861130461395) (lf 119861130461395)) (node (lf 65978550091828) (lf 1044950571801182290) (lf 65978550091828) (lf 65978550091828)) (node (lf 7895990182247599030312) (lf 9076897052742051069988) (lf 7895990182247599030312) (lf 7895990182247599030312))))) (node (node (node (node (lf 39585103085577) (lf 9298113868637915480104) (lf 111061815361574) (lf 39585103085577)) (node (lf 134702322573477) (lf 127554154496104) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470319301) (lf 7231925392399170682888) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975031351) (lf 738672804676943892) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 13745439023113) (lf 9150422825756193669166) (lf 1071964470836559940) (lf 13745439023113)) (node (lf 138001260109979) (lf 141299190808626) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003676356811) (lf 115458116829204) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727732084845) (lf 1126015363751493652) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1368103) (lf 8043744286519220420662) (lf 1368103) (lf 1368103)) (node (lf 5637734469) (lf 1157559257807093828) (lf 5637734469) (lf 5637734469)) (node (lf 1990885) (lf 1107993269868871748) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 9003056025554968707094) (lf 3522847) (lf 3522847))) (node (node (lf 7449468967) (lf 9372026966613175435342) (lf 7449468967) (lf 7449468967)) (node (lf 990906280989769868) (lf 1044913188003184648) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203907735759) (lf 801730903155294244) (lf 140203907735759) (lf 140203907735759)) (node (lf 9372080975723843518480) (lf 8781397866791225835556) (lf 9372080975723843518480) (lf 9372080975723843518480)))) (node (node (node (lf 112161729937549) (lf 9371729710346070769708) (lf 1071947978162143270) (lf 112161729937549)) (node (lf 65424633159703) (lf 141300398669892) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 9224254817156718952456) (lf 65426781003799) (lf 65426781003799)) (node (lf 9150697582724241866934) (lf 127553684439060) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 119859250954395) (lf 9371900848231422787630) (lf 1108013065238921320) (lf 119859250954395)) (node (lf 12685058221) (lf 1157516374705487908) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 1098960781846675478) (lf 8389369885) (lf 8389369885)) (node (lf 69827243663423) (lf 111061010399254) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 26940786663461) (lf 8043708259921224646714) (lf 26940786663461) (lf 26940786663461)) (node (lf 704590) (lf 1157552661676752978) (lf 704590) (lf 704590)) (node (lf 16040911015) (lf 1108013061078171752) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 1071946881603321892) (lf 3547567) (lf 3547567))) (node (node (lf 3288702993) (lf 9298276025712291807322) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 1071931485487005704) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279995991730552880) (lf 1071947980309643302) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 9372026936926361485336) (lf 8781532974780047196196) (lf 9372026936926361485336) (lf 9372026936926361485336)))) (node (node (node (lf 10035389090458612408328) (lf 9371864818334892130348) (lf 945866984368259122) (lf 10035389090458612408328)) (node (lf 135802505322647) (lf 141303619895412) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568621101206) (lf 9003056017858387312648) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 136905775325369) (lf 111061814788116) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 122606218076311) (lf 7822257255745224917044) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325087) (lf 882796790993436705) (lf 12819325087) (lf 12819325087)) (node (lf 6375989279) (lf 801730903021076516) (lf 6375989279) (lf 6375989279)) (node (lf 9445881518900173848766) (lf 7231871356900223533078) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 128104447402121) (lf 7896161336625625464904) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 1157559260625666158) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108474212521) (lf 127552879132692) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473761) (lf 945853788618113074) (lf 3473761) (lf 3473761))) (node (node (lf 1466419) (lf 1157516372826439688) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 738675010411200520) (lf 14027432081) (lf 14027432081)) (node (lf 16577880243) (lf 107761669865540) (lf 16577880243) (lf 16577880243)) (node (lf 8855274911780210950174) (lf 9224317882944665042980) (lf 8855274911780210950174) (lf 8855274911780210950174)))) (node (node (node (lf 46182978256917) (lf 9372026947921477763116) (lf 945866985576218692) (lf 46182978256917)) (node (lf 16711622839) (lf 141304022384660) (lf 16711622839) (lf 16711622839)) (node (lf 14564368537) (lf 107761670127684) (lf 14564368537) (lf 14564368537)) (node (lf 140204713140459) (lf 111063828299796) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1319057) (lf 7600896327959819272246) (lf 1319057) (lf 1319057)) (node (lf 2105535) (lf 141300801617970) (lf 2105535) (lf 2105535)) (node (lf 1827033) (lf 1125991175703969830) (lf 1827033) (lf 1827033)) (node (lf 3408145) (lf 8781532967083465801750) (lf 3408145) (lf 3408145))) (node (node (lf 3892690988) (lf 8855401037858544992332) (lf 3892690988) (lf 3892690988)) (node (lf 128656686547147) (lf 945832896689225736) (lf 128656686547147) (lf 128656686547147)) (node (lf 68726792233005) (lf 1098960781980893206) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506553) (lf 134153975840884) (lf 3506553) (lf 3506553))) (node (node (lf 33538661834789) (lf 1157555955245629448) (lf 33538661834789) (lf 33538661834789)) (node (lf 1744981) (lf 8560027915313891016712) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 1108000966584483922) (lf 139104933028053) (lf 139104933028053)) (node (lf 6863008542915004121128) (lf 909824992404193318) (lf 6863008542915004121128) (lf 6863008542915004121128)))))) (node (node (node (node (node (lf 1237135) (lf 8043618178033072422952) (lf 9076599816266155704358) (lf 1237135)) (node (lf 64324987412501) (lf 88520753512470) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158341) (lf 9224110701968642834440) (lf 64327135158341) (lf 64327135158341)) (node (lf 134705544077493) (lf 1108013061212389480) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47832447049751) (lf 6863008546213539004462) (lf 1107996572161851460) (lf 47832447049751)) (node (lf 16711622825) (lf 1157540563022135318) (lf 16711622825) (lf 16711622825)) (node (lf 67626341195859) (lf 130851414311022) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204578857147) (lf 1098986069003108372) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 3489988645) (lf 7896107283534492270646) (lf 3489988645) (lf 3489988645)) (node (lf 1515697) (lf 1157555958064201778) (lf 1515697) (lf 1515697)) (node (lf 1810641) (lf 97865930997810) (lf 1810641) (lf 1810641)) (node (lf 3408153) (lf 1044946174291542038) (lf 3408153) (lf 3408153))) (node (node (lf 11068532865974057410596) (lf 9298239989218691383372) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 59929625468997) (lf 1107962483274858504) (lf 59929625468997) (lf 59929625468997)) (node (lf 1957999) (lf 97866870800434) (lf 1957999) (lf 1957999)) (node (lf 3359103) (lf 1071972170370760786) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13490135177) (lf 9298140890235679752232) (lf 8560235097389424853030) (lf 13490135177)) (node (lf 1098979476296319140) (lf 141304022532218) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1098999269854716114) (lf 8781451894593591590920) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775538359) (lf 945838390622994452) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 972865490711134344) (lf 9150485876150976970798) (lf 9224444001326417690692) (lf 972865490711134344)) (node (lf 1126003273486450842) (lf 13557252225) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138003407855771) (lf 137448349712404) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792886373586534460) (lf 130849266565140) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3624255527) (lf 9298239977124063477814) (lf 3624255527) (lf 3624255527)) (node (lf 125908377247941) (lf 141302815080552) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 134153975726196) (lf 16443580645) (lf 16443580645)) (node (lf 3391789) (lf 9003083047152732979222) (lf 3391789) (lf 3391789))) (node (node (lf 131403384938639) (lf 9298239993616737894484) (lf 131403384938639) (lf 131403384938639)) (node (lf 1504262754990161999) (lf 1125977981296001032) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 9372026984762366017742) (lf 90169483821092) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 6420241640352802766872) (lf 909824992269975588) (lf 6420241640352802766872) (lf 6420241640352802766872)))) (node (node (node (lf 13892722831) (lf 9371765739143089799212) (lf 9224443984833743274022) (lf 13892722831)) (node (lf 135802102669491) (lf 115458251046945) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415315) (lf 1098989368880562184) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440295513) (lf 882795691481792532) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10478164998020239958036) (lf 9298140893534214635566) (lf 9224416987425234813010) (lf 10478164998020239958036)) (node (lf 16980091037) (lf 111061681315876) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 97866870784050) (lf 14832804045) (lf 14832804045)) (node (lf 140204578889951) (lf 6567779563046216957974) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 57727112241161) (lf 9298122885732774887482) (lf 57727112241161) (lf 57727112241161)) (node (lf 4899512329) (lf 1157560358258262098) (lf 4899512329) (lf 4899512329)) (node (lf 66528037642281) (lf 1099009160358297710) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490125) (lf 882796796765044774) (lf 3490125) (lf 3490125))) (node (node (lf 11879702701) (lf 9372081032898448162936) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 6124994647185017716744) (lf 7583965261) (lf 7583965261)) (node (lf 132506789224625) (lf 111062620946482) (lf 132506789224625) (lf 132506789224625)) (node (lf 9371864809538799108124) (lf 1044946175231066148) (lf 9371864809538799108124) (lf 9371864809538799108124)))) (node (node (node (lf 114908697043081) (lf 9298113870836938735660) (lf 1107996570953891890) (lf 114908697043081)) (node (lf 9076626847213796245654) (lf 17248239636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901719) (lf 1107960283043561480) (lf 8120901719) (lf 8120901719)) (node (lf 9445854496202495295672) (lf 1098969576328445972) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8191075032088930599054) (lf 9371864822732938641460) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 111061815533606) (lf 12819226783) (lf 12819226783)) (node (lf 14967070879) (lf 90169349603364) (lf 14967070879) (lf 14967070879)) (node (lf 1056881) (lf 9076545764274534137878) (lf 1056881) (lf 1056881))) (node (node (lf 128104447385737) (lf 9150548940839411433544) (lf 128104447385737) (lf 128104447385737)) (node (lf 972891882211803272) (lf 1157562559563251828) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8855486620552901755048) (lf 137448483930132) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408241) (lf 111063829004356) (lf 3408241) (lf 3408241))) (node (node (lf 3892756531) (lf 1157532865501102088) (lf 3892756531) (lf 3892756531)) (node (lf 50033618231379) (lf 945840593270620168) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 115462278070354) (lf 2007157) (lf 2007157)) (node (lf 9372026940224896368670) (lf 9224416962136467374116) (lf 9372026940224896368670) (lf 9372026940224896368670))))) (node (node (node (node (lf 1122313) (lf 7896107275837910876200) (lf 882796793678037030) (lf 1122313)) (node (lf 64324987297813) (lf 141299190693938) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995510293) (lf 7748380183268449107976) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150688575524852891828) (lf 137448483930220) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 47282624118807) (lf 9371765740242601426990) (lf 9002956971651933814852) (lf 47282624118807)) (node (lf 67624193450035) (lf 1098966829831716886) (lf 67624193450035) (lf 67624193450035)) (node (lf 121510733439131) (lf 82472767504404) (lf 121510733439131) (lf 121510733439131)) (node (lf 9372081034555501134042) (lf 134153975529492) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 125906229469349) (lf 9371846809433940754486) (lf 125906229469349) (lf 125906229469349)) (node (lf 2105521) (lf 111063829061700) (lf 2105521) (lf 2105521)) (node (lf 2105561) (lf 1125997772773736498) (lf 2105561) (lf 2105561)) (node (lf 3375389) (lf 1107996569074843670) (lf 3375389) (lf 3375389))) (node (node (lf 96768634421388) (lf 9372081008709192351820) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912724082829) (lf 84671925911560) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438094895) (lf 127553684750440) (lf 69826438094895) (lf 69826438094895)) (node (lf 7895891089861657165840) (lf 1108016360552579182) (lf 7895891089861657165840) (lf 7895891089861657165840)))) (node (node (node (lf 900812294652559497) (lf 9298275998224501112872) (lf 9076743931454231822374) (lf 900812294652559497)) (node (lf 31339772796967) (lf 10805788814) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 909834885995724808) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 1107967979624251412) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 102815008792731) (lf 9371864819434403758126) (lf 115462277791826) (lf 102815008792731)) (node (lf 8389107765) (lf 127554154610792) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675162) (lf 801723206439682070) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606779068) (lf 1126030756914511892) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12282306727) (lf 9372080996614564446262) (lf 12282306727) (lf 12282306727)) (node (lf 125358554284229) (lf 134153975898228) (lf 125358554284229) (lf 125358554284229)) (node (lf 16443547813) (lf 115458117042258) (lf 16443547813) (lf 16443547813)) (node (lf 3424565) (lf 747687708432056356) (lf 3424565) (lf 3424565))) (node (node (lf 1071953480082833550) (lf 9150666042126304673878) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131406606491851) (lf 747672307484491784) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762097385646) (lf 1125990076326559780) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 7822230218754297856024) (lf 8781451909986754379812) (lf 7822230218754297856024) (lf 7822230218754297856024)))) (node (node (node (lf 13892968591) (lf 9150422824656682041388) (lf 7748515314347014651954) (lf 13892968591)) (node (lf 105015642841239) (lf 141302814589032) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631447) (lf 945830695786921992) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955258445145505848) (lf 90167201529876) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 990895282853224588) (lf 9372026949020989390894) (lf 1099005860212736104) (lf 990895282853224588)) (node (lf 4228309023) (lf 141298250907684) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 127553684734056) (lf 14832738461) (lf 14832738461)) (node (lf 140204310388959) (lf 8560027923010472411158) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 89464347826477860678565896) (lf 9371927876426256826426) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7047028745) (lf 1157559260223012968) (lf 7047028745) (lf 7047028745)) (node (lf 65978214719528) (lf 10335928340) (lf 65978214719528) (lf 65978214719528)) (node (lf 3391829) (lf 91269800755238) (lf 3391829) (lf 3391829))) (node (node (lf 11879686313) (lf 141296640524296) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 7748308125674411048968) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011328954544) (lf 1071954577379409970) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 9297933719155262193694) (lf 1107996570014367780) (lf 9297933719155262193694) (lf 9297933719155262193694)))) (node (node (node (lf 7674638256168252833928) (lf 9298122878036193493036) (lf 9002956961756329164850) (lf 7674638256168252833928)) (node (lf 3825639449) (lf 141301337702420) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 9076897037348888281096) (lf 8120901657) (lf 8120901657)) (node (lf 68727731871803) (lf 111062620192788) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270367) (lf 9371900851529957670964) (lf 270367) (lf 270367)) (node (lf 516145) (lf 141298385125414) (lf 516145) (lf 516145)) (node (lf 17114587343) (lf 1125990076192342052) (lf 17114587343) (lf 17114587343)) (node (lf 2105585) (lf 7748434234160559046678) (lf 2105585) (lf 2105585))) (node (node (lf 8560118005452542083208) (lf 9371927884122838220872) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443753096) (lf 675616919046504456) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846282987) (lf 801723206573899798) (lf 16846282987) (lf 16846282987)) (node (lf 3506545) (lf 1071964473789366340) (lf 3506545) (lf 3506545))) (node (node (lf 102266796671155) (lf 945830694041690120) (lf 102266796671155) (lf 102266796671155)) (node (lf 6040502355) (lf 1098962980601495560) (lf 6040502355) (lf 6040502355)) (node (lf 68727329169461) (lf 134153975742580) (lf 68727329169461) (lf 68727329169461)) (node (lf 6862972514117985091624) (lf 9003083054849314373668) (lf 6862972514117985091624) (lf 6862972514117985091624))))) (node (node (node (node (lf 40134926082057) (lf 8855355982071061905448) (lf 9224254833649393369126) (lf 40134926082057)) (node (lf 134702591025331) (lf 13557137537) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771155) (lf 9002758780282980319240) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511255) (lf 1108019658282156148) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118209782210711) (lf 7822257252446690033710) (lf 9003056050843736145988) (lf 118209782210711)) (node (lf 138001394393267) (lf 1157562553255018518) (lf 138001394393267) (lf 138001394393267)) (node (lf 122610245066955) (lf 97865930522644) (lf 122610245066955) (lf 122610245066955)) (node (lf 9298289549712696230074) (lf 1071972167417741332) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 125355869667493) (lf 9150512902146787754038) (lf 125355869667493) (lf 125355869667493)) (node (lf 46734412161093) (lf 141300398391364) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445732885817342951584) (lf 107761535647812) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359007) (lf 9076743922658138800150) (lf 3359007) (lf 3359007))) (node (node (lf 1433647) (lf 9371927887421373104206) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 882783601417551880) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735787) (lf 135250266144886) (lf 140203907735787) (lf 140203907735787)) (node (lf 7896107262643771342864) (lf 7748380198661611896868) (lf 7896107262643771342864) (lf 7896107262643771342864)))) (node (node (node (lf 112711552966797) (lf 7822203208151649861676) (lf 9003056034351061729318) (lf 112711552966797)) (node (lf 65424633258023) (lf 141298385403942) (lf 65424633258023) (lf 65424633258023)) (node (lf 6376054867) (lf 8781532959386884407304) (lf 6376054867) (lf 6376054867)) (node (lf 9372063017957968363734) (lf 97866870046740) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 102265185861787) (lf 8855392014166615818286) (lf 1126015369120530514) (lf 102265185861787)) (node (lf 12685107373) (lf 141303619993716) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 1044917586318131222) (lf 8389369947) (lf 8389369947)) (node (lf 69827243728991) (lf 747682210605482006) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 127005875364007) (lf 8855355991966666555450) (lf 127005875364007) (lf 127005875364007)) (node (lf 5772001352) (lf 137452510781562) (lf 5772001352) (lf 5772001352)) (node (lf 16577798375) (lf 1126015364959780946) (lf 16577798375) (lf 16577798375)) (node (lf 3473729) (lf 945846092036718628) (lf 3473729) (lf 3473729))) (node (node (lf 3288719405) (lf 9372081014206750490710) (lf 3288719405) (lf 3288719405)) (node (lf 1071978771065200842) (lf 945830694041583624) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 62129722695761) (lf 945847190743040038) (lf 62129722695761) (lf 62129722695761)) (node (lf 8855274908481676066840) (lf 909834887874773028) (lf 8855274908481676066840) (lf 8855274908481676066840)))) (node (node (node (lf 1225005489071464456) (lf 7896125292435443646508) (lf 9002893911361545863218) (lf 1225005489071464456)) (node (lf 135801968418967) (lf 17248141420) (lf 135801968418967) (lf 135801968418967)) (node (lf 999917878962176150) (lf 9224317867551502254088) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 136905775554745) (lf 1125990074983677972) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10551960982613844549654) (lf 7822239241346715402292) (lf 9076897090125446414440) (lf 10551960982613844549654)) (node (lf 8523341855) (lf 1125990077601628196) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 135250266128502) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099734106302) (lf 9076536757075279380502) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 128104447402149) (lf 9371864833728054919240) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 141303619682412) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608430249) (lf 107761669537812) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375457) (lf 1125991176643493926) (lf 3375457) (lf 3375457))) (node (node (lf 16174686377) (lf 88521021915144) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 9002686722688942260232) (lf 14027448465) (lf 14027448465)) (node (lf 16443662515) (lf 111063828906052) (lf 16443662515) (lf 16443662515)) (node (lf 6715425577628246376478) (lf 8781596025174830497828) (lf 6715425577628246376478) (lf 6715425577628246376478)))) (node (node (node (lf 28589181566997) (lf 9371927868729675431980) (lf 9003056040948131495986) (lf 28589181566997)) (node (lf 12416639157) (lf 141303216979988) (lf 12416639157) (lf 12416639157)) (node (lf 14564384921) (lf 90169484083236) (lf 14564384921) (lf 14564384921)) (node (lf 68177976049722) (lf 1071954575231434772) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 1319071) (lf 9372026952319524274228) (lf 1319071) (lf 1319071)) (node (lf 1564857) (lf 1157560355305472038) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 91268861231142) (lf 778321) (lf 778321)) (node (lf 3514795) (lf 7748515298953851863062) (lf 3514795) (lf 3514795))) (node (node (lf 385069) (lf 9372062992111659581512) (lf 385069) (lf 385069)) (node (lf 129207314800843) (lf 801717708613107720) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930637) (lf 1044917586452348950) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424633) (lf 127556906074216) (lf 3424633) (lf 3424633))) (node (node (lf 133053390700723) (lf 1157552656710696968) (lf 133053390700723) (lf 133053390700723)) (node (lf 133055269994707) (lf 7231862342004387381256) (lf 133055269994707) (lf 133055269994707)) (node (lf 68177573347380) (lf 115458251259986) (lf 68177573347380) (lf 68177573347380)) (node (lf 8855220874082240544808) (lf 9224471005331995918372) (lf 8855220874082240544808) (lf 8855220874082240544808))))) (node (node (node (node (lf 39585103151113) (lf 8855401018067335692328) (lf 1071967773129556006) (lf 39585103151113)) (node (lf 134702591025317) (lf 17248125036) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 909824990390927368) (lf 134704738771141) (lf 134704738771141)) (node (lf 69277286588502) (lf 747680004065902612) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 84628054252200188107210772) (lf 9297996778346138517550) (lf 1098986069003436100) (lf 84628054252200188107210772)) (node (lf 855787295844221082) (lf 107762945310788) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245001371) (lf 127552744914964) (lf 122610245001371) (lf 122610245001371)) (node (lf 68727732019293) (lf 1071984262045827092) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 30239724216359) (lf 8855401025763917086774) (lf 30239724216359) (lf 30239724216359)) (node (lf 5637767237) (lf 1157560357318737988) (lf 5637767237) (lf 5637767237)) (node (lf 1925351) (lf 1126007668378386500) (lf 1925351) (lf 1925351)) (node (lf 3424553) (lf 9076843001849941131286) (lf 3424553) (lf 3424553))) (node (node (lf 97318524477583) (lf 9372062995410194464846) (lf 97318524477583) (lf 97318524477583)) (node (lf 990906280989720716) (lf 78074453262344) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140203907735727) (lf 882795696448110628) (lf 140203907735727) (lf 140203907735727)) (node (lf 6641539518842936737816) (lf 9002758795676143108132) (lf 6641539518842936737816) (lf 6641539518842936737816)))) (node (node (node (lf 112161730035853) (lf 6862999537914772619308) (lf 1098969576329019430) (lf 112161730035853)) (node (lf 93696104730989123407855638) (lf 13557153825) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986733143) (lf 945866981549686792) (lf 7986733143) (lf 7986733143)) (node (lf 9372063017957162926262) (lf 10335649812) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 119859250970779) (lf 8855401021365870575662) (lf 1126027463748436072) (lf 119859250970779)) (node (lf 12685058205) (lf 1157522971775352868) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 1107967981101432854) (lf 14832853205) (lf 14832853205)) (node (lf 115457138711704186634616894) (lf 1071941383776747542) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 31338833174565) (lf 8855364999165921312826) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 141301337915474) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 130851279847532) (lf 16577781927) (lf 16577781927)) (node (lf 3457353) (lf 1098968479367594020) (lf 3457353) (lf 3457353))) (node (node (lf 7583703085) (lf 9372063002007264231514) (lf 7583703085) (lf 7583703085)) (node (lf 5436465225) (lf 1098953083653881864) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279994892218925104) (lf 1098969578073915430) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 9298275989428408090648) (lf 9002893903664964468772) (lf 9298275989428408090648) (lf 9298275989428408090648)))) (node (node (node (lf 79724190736521) (lf 8855364991469339918380) (lf 1044946176170590258) (lf 79724190736521)) (node (lf 135801968320663) (lf 141303754113142) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 9076842994153359736840) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641238745) (lf 945847186716147732) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 105014032031887) (lf 9150422829054728552500) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 882796797234806822) (lf 17114325179) (lf 17114325179)) (node (lf 8523603999) (lf 882795696313892900) (lf 8523603999) (lf 8523603999)) (node (lf 2105473) (lf 909818394260586518) (lf 2105473) (lf 2105473))) (node (node (lf 97318121808009) (lf 8855392028460266979400) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 1157560360137310318) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803241) (lf 9530343444) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490145) (lf 1044932980420444210) (lf 3490145) (lf 3490145))) (node (node (lf 32439284441139) (lf 1157522969896304648) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 747682209665957896) (lf 16174948553) (lf 16174948553)) (node (lf 16846315731) (lf 1071964472984059972) (lf 16846315731) (lf 16846315731)) (node (lf 9297996769550045495326) (lf 1044925280752042020) (lf 9297996769550045495326) (lf 9297996769550045495326)))) (node (node (node (lf 1237015) (lf 9298276000423524368428) (lf 1044946177378549828) (lf 1237015)) (node (lf 12416622761) (lf 1157516373765963798) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 13557153932) (lf 16711885001) (lf 16711885001)) (node (lf 140204713140443) (lf 945863679390810132) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1351717) (lf 7896044233139708969014) (lf 1351717) (lf 1351717)) (node (lf 1548473) (lf 1157540564901183538) (lf 1548473) (lf 1548473)) (node (lf 1827025) (lf 882803392895287346) (lf 1827025) (lf 1827025)) (node (lf 3440913) (lf 9002893895968383074326) (lf 3440913) (lf 3440913))) (node (node (lf 1417261) (lf 8855419052257054507084) (lf 1417261) (lf 1417261)) (node (lf 128657491853515) (lf 1044912088491556872) (lf 128657491853515) (lf 128657491853515)) (node (lf 68177238007884) (lf 1107967981235650582) (lf 68177238007884) (lf 68177238007884)) (node (lf 3375485) (lf 135253487468662) (lf 3375485) (lf 3375485))) (node (node (lf 33538661834773) (lf 1157559253780561928) (lf 33538661834773) (lf 33538661834773)) (node (lf 48933972369477) (lf 738665112927502344) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028021) (lf 1126015365093998674) (lf 139104933028021) (lf 139104933028021)) (node (lf 7379517376979811090472) (lf 7748434242956652068902) (lf 7379517376979811090472) (lf 7379517376979811090472)))))))
set_option maxRecDepth 524288 in
private def p39724 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11ac375892f0bd21bbc494805f0aee24442bc88470dbe0c3c18286510eee1bcc37f872113ee463c4ff87930a4e07143098609123214840ca919982161592390c6e90dda24b448d846b0dd624bc2f486df0ca21dec37a87210eee1bcc37f86ef1252017c2bb89110af2211c2898509061e0c148ce8919073e0654191835f01fe2d3c0a786130216201248cc0350f2603d48cc405f8dd21bb449686ef12521bac49786df13f22d2c1af919d00be1da43798777233e246448d85e908d6194248cc6e90dda24b44fc919f067e2464233833aa33f09cc13a8805005a1ed248cc9f916960d7c37486ef1252467402f87690de61ddc376892d0dbe143c28486510b77179c216405f8dd21bbc49486df0a26142428085bf0b760f1c1e083cf0b0e244448c8793073e017c1dd519d83860714402802b0f25466e37486ef12521bac4978321122215dc4fc835f169546661e7805ca32f1f0c01b80cea32b0acc25e86510d4e1dd43c18780a327463c3c98011232302b43da518f8a260c44187803500dd463646d810b0455462e581829316a516be5b38293161116b62d7851f0b59462628783110616461e0548003015945ee2ef917aa30b178414e81f6a30714740fb518196aa067457750f18a5e175c878517f8a76169a8bec29d016d45ee37586e90d1e129c0b55179861e0bf40058007035545de1078108a2eb1ba42778516a2e7073c0858168a2e3119c372826d059a186c179864f22df451c39a516787b2459a31fc5010dd218fa8b6c5dd04c1459607c80cc958713e43618ac30ead1e1e07c84c522c91dfe3c387890efd45ae07c82b905b20c4a8b4c1c70321459e1908366a2cb138c28b516388f2109a8abc3d309c6457c8ab851706e211e41985161825605a22e7c6ef0b9d457e25f84c1066145761b883b8a2b716d42c9515983ea178c2eb8426a2af0f4c1dc515587ea0fdc2ef84b0a2a7042c0b9512f8c7644bc31c85db08ad45462e886388c7f0ee41dd85710b5118ee31d85210c7d453e11a8e68a29b17740fa514b8bb218da8a4c6f90ec5451e3798776a28b04ac0d5475f8dee1d7c27c474789fa0ee2395c4bb0afa061c1c5872b0ec21d1a561c7890f0d2b065618ac10625450e294832ea2830a6c126913f8bc207da56bc5610ccd1cbe56b8ad906251c4e07d91330a1e0c4a063c0c704261c4c3bc872ea27b1764292513b8a72149289cc5310735029607d80a4a26f11f489951358bc21492899c0fb015544c616d82a481cb03dc16e80e4a25f14fc006512d8a761492895c6c50a761902894c56f0a491b0e37086c2a24f1b9c2de912585e61dac3b68736a2471e0c3b351218a5e1492885c5dd0a4943be2ee863c8ecb1d943a4c7890e91266e37786eb0dd226842c5899a915b1bac87788aca20f0c3c17e857103592aa62ed910682d7047437786e9061e0bf40b5856f2216169c2d481ab07662aa2885c16b0a6a2ac4885814713b20004518510b82d615bc3748aa90dde28c41d985ad032e048a87cc00102e143b60038a8891571bbc37688aaa1d30e84533c42f067924ae37786ed0ac6249619f8338916f1bbc37685490a962492455c5490a9626ba447c439067905ae37586e9060a0bf4876816b0d2a1a3c2f0829e82d743b437586e9221622ac447851d0d2205ac55a47ed880e0fb20b5caad023a0bf418781ad05161424377850f02d6108c3f6852b033a2adc5598aa11562101c2da88b68fdb2acc8748a99030a05f20b5c5270a5e0c14187818d061604740b586ef15662a643f68ab0911f22ac533892b0a12442c24190ed023a1bb4374850f061e0c2c17e81ad0a4a174c2ec85e108462c2c1318aff160e2c2457d819d080e223c45e8619117122ae533892b2216120c876811d061e0bf489088ab035a14942f08b07023a1bb4374830b05fa17642f08b0b04c6067444790f907dd22ae2948ab1156614c4182830f031a047417e81ad156a14a4185830f023a14c40b586ef0dda16d40ce88cb0fee43bc2a588ab06462292890c11d0dde0c3c185830516822bfc2f085250a6214a4565816b031a2cf459f87ed828606142da87ec94cf442c5338aaca2230e4c1984a678dd6148488885190a12140488584ad0dda143c188830514ce182487880cd084a282c18783050726063401f4a67956e120c1f6840b14cd44468768521222124562c7858b1229447e29085190dda1bac1f783ed085e0ff430481e70dda1ba411682370c762d9288ec43907dd446e0018170a233102c53b51178bd60792889c5ed07d929ee2f783ec9257442c88985d30bb22ab455b8a7b023a077417e830b04c6120c37686eb03c624ac1f6488f8dda1ba40ce888f111a445630b83ee94f708dc5b2848307da102c53d511383ba43b4888c6eb0dd20c1417e910f853e1a42886cb65080e2c7a885c4a3155144260a18124a20f1bb4374830b05fa18dc31c845104c124ae2f685ef1255441628c86ef0dda144c28783670ad9440e11a8a94a20308dc0f350ff840a079287ec20703c943ee011806ca1f3186c87bc61d11a543d630d899ea1e31bb4375821d0c1543be37786eb21e243ba879c22d024d43c637786eb0af615f446650ef907615dc41c50ed8ae62aa2875c18515a143a60ce8ab4a1cf18dc12b8456a1cb15ec2be89b8a1c7067454650e1833a2d3286fc53f0c7143765a0819d15d5) (ReplayFast.packedGroup 6 0xb44ab846d07961514057885d02160434473832d0bd60abc13886510eea1bc43968211018e2d3c4028562818f1bb4375850f0a12182c20985d5084902be0df85790562061c2df91230e4d00b607f86e90dd6263c3778989018e003c015879901ea07141e7805d0dfa1bc4393802d11ce042c42e85790562061a016c6e9018e00b43dd802b0f321bb44c686eb131e17ac05740c791b61ba4376898d0dd6263c37789890a26143c188830f0616031c2f588e7021621742bc89f9015a29cc3dd809d007a2a2c069c00700d9031e46d80ff0dda1ba44c686eb131e143c188830b051e1e6406987c7007e12f4159810b11ce09c406380710e9d031e07880c681a7144c187831100da236c07f86e90dd6263c37789890dbe143c284830b060a00c442e81bf0af20ac44e489f9030e1c9439486fb0dea1c5c3c280ad14e6033435387bb013a13d454580d301b21f82147c8db00aa0a3c085803c851f1ba428783110616239c3a780af8dda1ba44c682710dd6263c15786ef1312071407a80ff0dbe1424188830508de246403887c7019a24a4378872d0f02084405782f30e6a1bcc3bb891a815f077437486eb131e1b7c49687e1015e02c449d8983051e12dc352492d8dd20c2c17e82d3059e22bc02f812b22f20982494c6ed0dd2263413886df0eea246e32885431221246637686e9131a09c4375898f055e1bbc4c483cf038a03d407f82130e5a1bc437e805891b70c3c182819111b52446289850f121f00a41b648db8dd21bbc4c486eb131e21742bc8a1e908f14ac37786ed0a72055c2b247c38f862bba402c1dd06160bf429c853715ea2d943e1c263046e017a3dac6eb0dd207941f6828b0cde1a445a947938baa2cf43748a710bf60bc44bd840916291d9e5ae86e9061e0bf40d68af5033a22ba3a7c0ad0f751cfe185830504551c861878305031915b62b685190ad5184e4f3834513ed183632883550ef612e63b6873e8827184c28e860c829f0c3c18590f880bf1ba4377892900be243c1e586ed125a1514375892f029e211c2bc86df037e16fc3b386f10e4e104c5ab85eb11b60ac41858305030e03fc115414f8dd2104c37789290dda24b402f890f0a8a1bac497830b060a12e42f588db029e24442bb8b4b0456065637786ed0222042c2b6414f8dd246243da80f30dde24a43a7814f006e00d43e18793038a246437e86f10e221c820a7c74f0dd21bb449686eb125e12e42f588db23121ed413a86ef1252017c487854508da0f2c2898509061e0c141cf8195062a03fc0858355100a1d040e1814f0e471be439144b98dd21bb449691890f6a09d420986ef1252017c487854508da0f2c375892f0dbe144c2848b570ca215dc3bd89110dea1cfc3a7835509720c541cf474f8dd246243da805f121e003c009918f0f2516ee0b3811688271ba437789290dda24b402f890f0a8a11b41e586eb125e1b7c28783110616179c2098847037e15e42df87690de61ddc2dd86508827104c29386ed0dd61bbc02f85630a42182c2b6830f060a042c0c644b98dd21bbc49486ed125a017c487854508da0f2c36f82750ca21ddc37984b901e61bfc3e180310f26071402e44b98dd21bbc49486ed125a017c487854508da1bac49786df232a12e42bb8793006a2442209c6e90dde24a4375892f0dda24b402f890f0a8a2d2c2bb89110af2211c2f3846d0a1e0c441858413006a00dc3c987c3097216ee13a91870f69104e37486ef12521bb4496805f121e1514375892f169615e4423830f060a06421c5c40914e50bc6296833080bf144c02f800f0a1e0db42a185bb062a1ba43778929082624441e386eb125e15dc25d86ed125a1b7c185830507161d0c3a286f10dea1d9c3c285bf05e206fc0e186a7108e20142f385eb231916ee02f800f0a1e144c1b3441380be003c37786ed0a26143c28484130b760c841b791050aca149c21645bb8dd21bbc4948413100a017c00786eb125e143c188830b0b7615e48c988468b771bac374892f0dda24b448d85e90dde24a420988050a8e2d2c5ab85272321104e02f800f0a26143c209854306d9104e20985bb16ae2d2c2ae874f23231bb437586130c1207e42eb81e316091d3e02f800f0a1e459a2ddc6e90dda24b4375892f0a1e14242f385e9123611ae190842c8827017c00786e90dde24a4375892f0a26143c2848579233a211c8c7879308260e7c1b780370a861f0c235891b0e9e16ec25c474f80be003c37486ed125a143c188830b08de464225cc6eb0dd224bc15984bd01ea1bb449686df097111ae37586e9125e0acc25e80f50dda24b436f85e908d612e6328919f0ee9104e37486ef12521bac4978579108e467402f800f0dda24b436f850f0a120c441858305062a0c8448d85e908d612e48cd85430ca21dd4378874f082602b43da8073232d466e02f800f0a26143c1b6405f8dd21bb449686ef12521bac49785130a1e0c3c185805f0a86151c402919b13f20dbc0b985790aee14c4423891102160c8446d86130bd627fa8cdc6e90dde24a4376892d00be151c01488048e431bac374892f097a0acc062405f8dd21bbc49486eb125e144c284805f0af215dc4238911233a1c848cd839f006a00dc3c987c301ea071425e82b312321bf48cfc6f10e2203128cec6e90dda24b42878311061609d48cf91908e431ba4376892d1236)) (q (ReplayFast.packedGroup 6 0xbf402c86ff05621bcc16784f68abb1ba437686ef138646243de827508de03cc36f830b05fa06e402c86ff05621bcc16684f78eee017c327861504d1015e2358009019a24442a186e90dde46243de879b04261bb44e1827508de03cc37589c50dbe143c026804f0fce233c16981b90562016402b84f70792027401680d722ce1c5c4d486fb0bd21dcc32842b18dd21bb437789c304ea11bc07986eb138a1b7c18586ff0e021bcc37a87770e6e194417985eb056223dc8b9887c88d71bbc066850f0a260d9c4888557061e0bf449482af228a18fa157c0cd0dd21bbc3cd86ed138646243de846f01e61bac4e286df133a070446785ad0372296402c83a50e02291437a83930eba00b425d84f883830c3c17e9144819b1ba4377879b23121ef4079882d002207040668721055e1bcc37f8056855f070400886e90dda1bbc4e1827508de03cc36f85130a1e1c2438f8777014201fc1b68543029a193c08e86151275033637486ef0f3620b40e091890f7a004410986ed138609d423780f30dd6271436f85130a1e1424280831106160c1417e80010006001401780ed0fce0abc02e86ff0de61c243bb80a11276020c04086151362017c327864d08ae09842a185e90bd60d944d488f706420fc40f4803b017e0332157c6e90dde46243de86ed0a26143c284850106160c141e483c3005a26741dc83bb07260d9429a85650a4e14ac147c22b085a23dc03a89a884271ba4377879b0dda270c8c487bd04ea11bc07986df0a26143c2808213051e0f241e183cd005a26744b9846b105a004405189d30e1a000400180050dee0ee4532877d072624ec157836488d71bbc37486eb138a1bb44e185130a1e1404014891112520d9c8b3855d0aae013c1c989a9076e17a42d4879314f1084e37486ef23121ef418782fd037207040de88cf105a21f4095821313a600040d542af8c2a150c327428f8dd21bbc3cd86ed138646243de827508de1bac4e2850f0a12260c009801112e620b44888543042600f414785e70bd211ac4d4428f8dd21bbc37689c323121ef413a846f0dbe25ec3284213801e0c2c18786e90dde0044416898902d203fc00989731222150c37689c304ea11bc37589c50dbe0abc8b988f70bd60a3c10942af8dd61ba437789c506160abc47b917313130024515498381e6028c02e87090ef21bfa4bdc0f30eee1bcc37f805892af144c287830f061605c41b6872092771bbc374850f0a020c2c17e845d04d224b64d8808500bd24a637486ef0a260c3c188806d0f36143c28083c3079a0f244ce8973005a0ee448dc39306cd1cce37c8732923310ec4d848e78efa22be3b0870c90bb0d1458f843916251e063c083450f33438457647819636067457146138f32184c1a78b14815f2c2457a830b05fa2a4413080ae8e9f1bbc374874f0a8a1e023a7c6ef0dd21d3c4b9481b89f201643ae88058dea1c02048c50f0a020c4418582fd012244cc00080ec8fc31c5c06a47c78f121c5a3e1c6ed0dd2174431b87bb885e0faa3dac52f0c151e661a386128e532cfc21c8b5889eb1bbc37586e909ea1ca44e247938a4618223c2cb0516b20c2c17e87c28f03152c41647678a5e04623a7c54710291cd622b86368e5b1bb437586e9138e186c4db47298af6220227ac6ef0dd213d2393c30f06160c1417e800500161c4a390c6ef0dda15b437489c30f7a20b44b9854b002e27da351cb0b22062bda27ac5770afa21f2063c6ef0dda144c287830f061605a41b385390ac500b601686e90dde2624375898f018e15e4390885c851f194439687830ee9061e1af832c82bb1bbc376853902ba1592063c187018e08460048a56818f27e40168acf0dd20c3c18580c6830f000452b40c782d22bbc0a0881a815f08d402f402d8dd21bb44c686eb131e1bbc4c4802d1036151c057885d022e15e42958b4a815f02bc374802d10361bb44c686ef13120c3c18582fd0222031c8788187108e15b42b2833f0a6a14dc0d68263115e017c08f8af115ee163430d8334830f02bc06390f1022207e437686e9131a1bbc4c4802d1036151c375898f060a0bf43c98b030c120ff410881870a3e1a4434787b5053e129c59e41878dda1ba44c686ef131200b440d8547018e43c40c3821196061ba418282fd16a60a84149893a830f1bb4374898d0dde2624016881b0a8e031c0578793022214942b78b4d0d461bb4374898d0dde2624016881b0a8e031c0578793022214942b7830f05fa1bf445740c7815e044437686e9131a1bbc4c4802d1036151c375898f06160c14063818716961a745a9821109ea22bc392856f051d1c9618782fd0dfb06b4353c009036113d637686e9131a1bbc4c4802d1036151c27a856f169a1a8e0ce8a4f00122bb227ac0af06160c14147c5250bc20892108c6eb0dd2147c290868f164e06fe2548ab0830f1ba4376898d0dd6263c06385e912f602bc08886ef005a0c3c17e88470aca14d40d688af23021a8c37482fd108e0c3c0d688af0dde1bb4016856d067e26344c4881b0a8e070c139850f0a120c44185842d06be02b43dd80f306721634578819b0782449a063c0af02221bb4374898d0dde2624016881b0a8e2d3c42385650a6a1d9a057c6ed0dd226343778989005a206c2a386eb131e239c08c85eb0a5e14ac5a7402d81fe1ba4376898d0dd6263c37789890dbe) (q (ReplayFast.packedGroup 6 0x1ba437584f50f3a0f3c0e280f50dda271c36f83110a1e140417e800f000600a401380ed10661f043f5854704e611bc2de876b0eda1dec385864f0142185437b41bb8dde1bb4289850f061e0bf41b683670a5245142b2405b8dd21bac4d081bb00b645e40e0c6e90dde16b452c405b8dd61ba44d0805b037613d43ce86ef0622143c18580ab0f82274452c80110b5a0704419405b8376015c1e086e90dd613d43ce81c501ea1bb44e386df001e00a441985470b7a016c3b787610e0513d61888513061e43ea0ddc6eb0dd2015c376850f0a020c3c17e85870b1a23540d98727026a002c00287c1125e44bc27a40d38dd61ba437689c700ae1b7c2f380d30a8646243e080f304ea11bc32887770ef21bfc3b481bb0e261e740e283cf0b7a01742c3801110661c5c4d081c10e111c5e289850107751c4e37786ed0622144c187806d004600842b641bb8dd61ba437689c70bce46243e0827501a6150c36f846f0ca21ddc3bc87690dfe03cc02b87110f3a011402388d5134206ec1e0858d0b791c460e283cf00b11c262c688d48def020c306c45d136d13d622e84f481a71bac37486ed138e015c06980010c1a034c00186eb0dd21bb44e380570a26143c280836500520a3c41984570a8e1bda383ca8908762cf2306c9790a8a293a069c6e90dd6144c28780d306da25e2069c6e90dd646243e08701062a1bb44e382750bce015c36f83110a260c3c2a2860d14e2004c04e879d01a62a22380c6eb0dd2144c287836f0c2625e2306c3cb0a8a11b430646fb82fe00fa37ccacd030a2d2a37bcb3d151210ec4db46f58c7613d2379c5d10a4e1bc629b85248b7f06145664091812200b22abc509073d0a3e296828e89eb1bac374872d09ea26da27bc5d10a4913d60428a94897b14b4292446b956a16d455843cd8df21c721e4cabb05262a720dec54704e644942df40c380ae1bb437489550a8e202a038caed16a208dc58140578dde1ba42848311060a015c03880cf0f91024627a8a1e80e301c402b85130a120f241ce88da80e3024423586ef0dd201c44dd84a5037a01fc37786e90a1e1404188830b05fa000407684570fce26c404183cc81231bbc374846b037a01c44dd84a509ee1bcc37786e908d6024437689c3061e0bf4182830b037a01fc38987bd04ea11bc289831100ae01bc3cd80711376129425486eb138a0acc25e80f10dbe143c280809d0022030c41687110de21dd448885430ca2193c2f385eb0c2a23dc2f2845903d624b2048c6e90dde0c3c17e8305061606f403f87130f7a144c188805700de1e6c235807113761294287850109ee1bcc008882d1222155c22b80911362020c3f346f380ae273a27bc6e90dde0c3c17e8305061601fc38987bd0a260c4402b806f0f36143c2808973002627cc22b891880e3120c23580c1017a120c0de807f0dde1ba42878311061613dc37a80a90de61ef403888f703d207b402f808513621bdc37686e90a1e140428f863908b90246280807f05fa0c4407686ef0dda1ba4287809100121ef422b863712751bde28081bd00fe0bf4188846b018202e4076804d07011bd618282fd05411bce02b8a048abb0c2c17e82610a7e099227bc48308d606f403f86eb0dd21bbc287850106220c2c17e829d0ae61a3c2ec85df04ca116402f89b1010a0f32235c05714150f3605487bc8793015c1878305143e064427a43c38a620cba0dec6e90dde06f437887110dd6271415984bd018b03c406241bd8dd61ba437789c5056603c402b86ed13861b7c289850f0a120c4418787070eea0f0c47b91890f7a11bc13a80a1013e003c039806f13521e6c0088013105a25cc23580ff021621f40de836f079a10b20dec1bd062a0c8401683c90e5511ae36f830f06160c141158173079b179c2a1865087871ba437686ef13861c1c1e191890f790f0e13880f108de01c404f42cf9562191455c42b18dda1ba429f82550bba18e2157c6ed0dd24542147c6ed0dd610742ea86088427144c188830f009201b20dcc425082503368b782f280af1ba43778057019a001c0048045008e233c2d681b921c629fa0dcc6e90dde015c8c487bd019a010c3f38047133a137402288cf05a6000400489570a86001c37689c304ea11bc07986df12761854167864e819b1ba437686ef1386144c188830f00da008c010874f0ada293a02bc6e90dde46243de86ed0a1e1424187830b060a0bf43cd8213019a015c0078001000600140148973079a0abc2a181670372233c0d985350ac6149c294828e83731ba437786ed138646243de827508de03cc36f81b900ba28b437f893b0de618543bb864e855f1ba4377805700020bf4001800523121ef418781ab119e0abc51b8a2d033a24ec29d8a58855f1bbc3748057000a0c3c17e80010f3603340148973079a06ac46785130c7e0ac4157878085631bbc37485130c7e16b202bc0cd0dd21bbc3cd91890f7a015c4b9801305622742177c6ef0dda1ba4187830b0a6a158c28d852b22c216a2158c6ef0dda0c3c18580070012053c4ea8169127614ac29b856280af033437486ef0f361bb44e191890f7a09d423780f30dd6271436f830b1222150c23580070012015c4ce83c30aba233c02587e709ba0ac417781bd10fa45cc47b85eb0ca20b3e3b986fb0fc10ac637486ed0dde270c8c487bd04ea11bc07986df0616) (ReplayFast.packedGroup 6 0x1c8428f838109061c3400386ef0dda1f8411e8a870872048c45589650a8e259a3f0ca95168e1f2e21d83ee8e1b0c2c17e870d0f931bbc37687e1116e24242a3890a8e432d44093823d21d91c4e390853d0a761484185830505fa0a9438947218a3e0ecc1c084830a7a14ec29a830505fa0a8439084a50f82001c3e58a7f15f22bdc56d82390f911f2e29e853b0f7a14d429d84830f821bbc37485ad032e1f2c3e4c53b0a1e140422a853d05fa0c2c13186eb00be1f24149866d16162bfc21c89228f972da41888b0c8f832d4488e8b3c8e4314f417e853b0616098c18282a10dde1ba42d681970a6a0f2439087c90f822a6a3e4c53d0a6a1bbc37689011206151c0a787fc8f8314ec29e80070f7b1a8c11b823d15011e765b4910116191c865768071024d0f2e29e853b0a6a147c18582fd14c6293c51b83cb07421f043ce853b14be14f451b8535149e148437686eb03ee0a2c3de871d0f921f2c3bb87e10c3220bc33587208fc31bbc3768801100615143ff47cb8a6a144c287800306d91f2629e8535061e0c2c88d47bd94be1bbc376850f0a0228b422e823d088624843de891e8f8328dc52f8a630dde1bb4185830505fa0a8451c8263046e0a4c48089030f7b151c092479d845a09a4092871d828e000c4e844f589ea291459d8b2d0e3a14e429f8b2716661ad402b85b516551c7627a8b2d0dde1bb418782fd035a2ba40ce879d0a6e2c9c0a787090e3a1fc43fb85450ff11e7627a8b2d15d2067418782fd035a1e6e599850f0a020c2c17e800708ba09a41b4477b913619b446647778dda1ba43a788308eeb2bc45468b0705261dbe11a81e68ed72d840ce8af88b2b1ad42ca43698dda1ba41b447698dd6208c455896886d30da43b486190c2e22223b4c6e90dda0da402f861b11851d0602b85b523011cde5af819d15ed1c5e2da8b5a89eb14d429e84f50e2e065c39b8ae88e7b151441047378e3a048a396caeb046e2bfa395c5210a1e14041fd80bf01b21172393c52106160bf4389471789ea14ec29e85350dde1ba42d683a116661c5c19e8521085e10e41fd8b248e2f2cec5998ae909061c5c38e8721867a049438fc61d0cf11c765938147000227b238bc52106160bf4145829315fa1c4e0fb870d800e09a2385c9c11056152c4b847098a26143c0d9470595de2d6411b8b048ce319c433780128e0706cc19647018dee265c33689948dff146419646f78dd61ba449e89430cd6250237ac6e90026232433788a08dcf20e42c488348ca3212c33688748b1f163c2c680568c1b2bc40aa89fc8aaf26044bf857910b113d628f85130a020ee41e5446d9146256c2c5895887971bbc374830f05fa16b42d3853d03550e760e8806a86d7139436e4369911a43dc4604311846e049a177c3e303b201b20ddc3690a1a0daa0cac2c70d5d061e1e8915c81a70f642608516819f1b9c2de40af81f2033a055c09b00060a0405640918bba0fea039c529030d0096049827b0049017627d84ff0739016e23984e907a6145a012c4770151004e048802500021bac37480d30a1e0174284842d135a0c44289830b015a1f0400987cb00e629b44e98367068e25e2009c0d30dd21bac287805d0a1210b44d686ed138e02ac2f688fb00b6144c380836712f2065400988810f3a00cc0dd40ab8dd21bac188830b0a1e02b43e080d3004a27fc53c809d000e2a4204fc5d90d2102461878305013e0644048409f8a26155c02ec02501a61bac37483110a1e0c2c18280010012001c05587c100ba0894057809f11f6081c540809d13bd017637486eb06220c2c01280070a1e000405587c10012017429486ef0dda0bf4177822d04d214dc2b2813b0796049453f809d13b90f2e0928a6a85df1ba4375831106160094003850f000202ac3e0805d0dda24bc37a86ed0dd2143c280845708ba178c29b8638813f1ba4375831106160094003850f000202ac3e0800900ba150c37689c70a020bf4130892f013e02144db845708ba14dc554409f88de09d407986df013e2a0453f870d046e1d843be864e836700041b6405d804a1bac374805d14e20004003918913ee2a2404e87c080bb1bac37486ed138e015c289850f0a8a151c4bc890f1065016e06986eb0dd20c44287850906160c1411580ad036610b447d87c114f201d44d640138dd21bac188830b0a1e02b43e080d30dda271c02b801300ba27fc02d89d284e714d42b241c1872600ea02ec46f079e071407a8545002601741aa87050e7a1d020a6c273029906ee37486eb131e034c02b857b16ae2c5c539805b81a61bac374850f0a120c54208805a8367034c37586e90dda271c287850906160c14115842d11f617b44d64027894a1152012c6eb0dd21bb44e38057004e25e42a28025149d016e21689ac804b1bac374850105fa0c4402d800301da1fac0778005001e015c37689c7004e25e42a283cb0dde1b7c289830f0e2615b43ce8025038a1f040e085bd0b0e0eec0d981ba83831bac37486ed138e09d423680570a8a1b7c28785010ed61db43bd870b0c9e028430a84430c19016e02b86eb0dd21bb44e3802712f215145278513061e009c37786ed0a020bf42b6805b077606ec09581b283771bac37489a100ae23542c681c080b71bbc37682ef0ad9009e37785130a1e016c38b802706da14d40dd863e804f016c38b858700ae)))) (q (q (ReplayFast.packedGroup 6 0x1bac01386910d1e1bb42878501060a0a7c25484a7148a001c2ae84570c7504c60138131079600242de4709922618644c847058dde1bb44d78619123d1a8e21c8443150d18d6377874e8b7b1ba4290851f0dd61a4414e8a30879704c437485210a3e1bac013868f0d220c1417e829f095200245224131804e04c428f86e90a421bac348868f09060f2c2de84f5061e0bf40d686ef0a261404185830504c60a7c25483b7000e04dc02f89150f3516f65788b5f22f644745a043cb8dd2148428f86eb0d220f2c27ac29d02d62a6a1e5c5350dd2148428f86eb0d1e120c348830b060a0bf4131829f094e1c240a787c10f92001c09bc7bd14fe1a8c11c8ada82631ba4290851f0dd6009c3478a3702d612a452240298dde1bb4375870a804f0f2c27a850f0a0200a409b80270a7214fc2de822d04a604c422e87410e0a1c2438b876b0eee18d438e866b0d6a1c843b4477796a22a2435a84430c491dae280850f08ba2d345af8b410e3a10e43f747178a02143c22e86ef16c22d4c5b48a9708861c5c3a7c81f11562592382c5010a1e11745318a59149e297c51686b508861c122dec027001216f231ac6350e3a1ad4390cb4708762a5238ec6ed0dd2015c3a787770a9225da31ac7050d6a0fbc5a345bd804e14fc01483cb09ea147c37485130a1e140418782fd14c629640d88a5f07761ad41c084a51496115421c83690b1e264a013c30f05fa0f2c0d68029026e13d401385370b7a053c38487eb045a095c31a87410ed61c743fa879d0e42049c53f843b15d51c8637786ed0e411e7637786e915121e7459e47f58a6e2d343fa8b408ed714dc3cc876b21ba1fd40ce858f14fe1ff621d833c8feb14dc384814f151a10ec38287ef8ed219ac1f747eb8a3e1bb4374850f0a0218ec003842f08ae129439583808fc3151c2a488a68e570e8419e471d8dde1bb45b0876b16a61c5c37ac8cb0fee152c45245bd8a3e144c2808a59146e0eec0ce8381094a43cc29b8a4f0dda1ba428785010c76115c38e8122804f0c3c17e83cb035a00a427a830b004e09a4003851f0dd2144c287850114c6296451b8a5f0776067435a8381094a292c22a84391185009e18782fd079606b401484f50dde1ba428785010b7a009c003845d0dea1cac1b48a950e822d1c3cec43b118622fc2c4833c8e83148425283fa8e571cdc2c7819d14fe1c36221833c8deb1404287845d0dd62bc45af8a8d088608f402f89230cd6247425283ef1681009e28f85130a1e140452c8a3714be0eec0ce8369004e0e022dec50f0a02298c3b58b6906d2001c22e4137860a0bf415083cb0dd20c2c2de853f0e1a1bd409b8265000e296452f8a390e561ad414988a08deb13d41e58029060a0bf415085bd0e1a14fc3f0874100120c3c17e81b10dea297a3a0c3cb060a0bf415085bd0e1a1f84004872b8a2614041dd8a3905261f9a386c00914c51c1637686e900ae26d42a388248b7b0c1417e82a100520f2c27a86ef0dd2144c280830f035a1c3439585bd0aba001c51b83bb1472067414988a11136162444a45bd89ea0f2c014830505fa0a8418781ad0e1a1cac2de85370e0a1bbc37686e90a2614043a0879d1142227444d85470b121fbc44a814f07751e7637786eb05261fac336879d11991fae02b879d8b6a2c123a0c6e90dda16f431d84f5079600a418282fd05420c3c0d6870d0e5614dc38286ef0dd6143c280819d146e2b6c14987410b1625443358949094a1c4e00384568e0b1bb437586e916062bb43cc82931142227c44e866b1132129459e9117223d16f627a83cb00520c1417e82a1061e06b4395870d0616150413185430b7a1bd458582930e0a1c4a37ac50f0a021ad41b480270de916f617e830b04c60c3c1e581ad060a0a8401484f50e6e067435a8a3715b61e7402f8293047216f453f83710eeb036405f472b8e1a298c57c876b161a1cac3ba853716a61bbc38b888b046a001c54b472b8a1e140418582fd04c62da41b48455094a1caa386ca590e1a2d823bac0070ab91c36003877480530f2c38680290a7e2aec55a8ab90d6a015c2da8ab28fc3002452c472191821fd42a388be80530f2c014830505fa0a94390822d156a2a6c194c19d024d00a61e5870d061e0bf40d68543060a0a9437786ed06160f24194889d1136151c2a287ef112200a40b8432987920f2c194822d0fc206740f38ada8fc3079c58343298fc20f2c1e4870d1576150c18282fd054a13d428c86ef0dda1bac37485090a0218ec55a819d146e1f9c3a0858b12a219ac4a48371095e0fc438483290f0224ca3f3c58f0dde1ba449f858b12851f861e5870d0a861502386c70d0a722ac2393c22d03cd1c36386853715611c3617e8a31060a0a94393870c8e4314840fb470d861e0bf41e581ad060a0a9427a83c90e1a16f4382872115351e7602b8013005a15dc8c0470585fa0c2c13186ef0dd61ba4450889f1136221c335889906e2224c2bb87048e431cdc0ce9101160d16f617e830b04c61ba438987370b7a2bc435a858f12851c4e37786ed0dd22254450889d1136221c30c858916bd16f617e830b04c61bbc36f8737033a0664583823700be240447e86b7078216f43b283a68e1b1e7457c43cb8a7a14ec29a84f50a3e1bbc37483cb076616b41c0819709061c4c252870d15ee4474575470d8a1e140422a8709029e) (q (ReplayFast.packedGroup 6 0xce2733cabd159a2b440ce855c93bb399c4fb814313b9399e0a0814915d92c962f58b5c95fb09f43324ae3897e12c256bc2c303212ab60e685ca947b16d42c14a3b947628f428b4aa98bbe129c1fc4a9d8c8a153a54ac33f0acd2a460ce8122951b0ff424183f8951308dc0924a7193060b9453886b0950f08f40924a81885e29fe1fe83f694e313ec36e4a6d8a6205fc08d81f9070615f43b683fd0bed29ae253894894cb2de44bbc147069e25dc09248d582fe2352516c301060e0892515c1cf0321286e11c81e694330af40e3831292ff1a6434884c312fd282e50d8a19062527fe5568aab06251d963b280ce93fb174c302869693cf101c2fb49df846e078a4eac6450be5274e4bd811693a30f6c2e749cf880e399a4e2c119022e09dc15e8224916f178410c88b6938711f405449bf87b626ee0e985ca936307e408c49af846e26b6092813b135324fc08c49a19b120d1c5c7499f9b8a0d1c5ca499d868e2fa24cdc4390675266613f8170932b08740f9499382ca264610f8766931f0ff44c6c48307d90e761ee839c93130d7c8a149838d2e1a44172836a93031a6434782bb0d6125fe16086b084d709f4331426784d60bdc133497b8276048a4bcc345063510ce1a18433067525de19d861b0aa525ce217833a911308f40938625032e22224b5c147024912e6296841d06610d561aa84b90eb525a619f832c92cf2e8c8bb8b8a92b7123424c851692b31a5c35882f50db9255e20e83f69293177c1fd494380c200e249fc1f903c524f61ea85ca927707e42094933827624b2497c56f097924b62da8550925702e407c80cb0a2d24a60e3818c9247174c490c5270a49247e11c88fe8d2b0cfc18c46938d2a148c349491d8282041248cc3471789245e11e8126922b1c6c179478ba28e1e2a489c3fd066124462949143065a11c42638516921f159c2b18287121711d4331490989060fba483c28b0ee9240e294852491ff08140f148fd867e0ff419748fb8282048a47bc6230a9604923c1c18502111b061a2833a85a3188c30f86e105a21e0c36048db869e0cea467c53102fe233c46ac13b022d233e1c1857b065a0cfc2a848c38c8a17d2460c88d065922fe203831e916f0a5c0fa48b1843e054c3b348ab840e078a453c5310235228e1ee806c913b0e64198489385c603b2448c1851095223619f833a91170d1c19d48898d6616c2440c4070816391a43ecfbf0812394a425c1490209040e11681df027204ec08148398276041241ac40b07d520ce0cb85b30b5520c620483ea897b174c25e478d856e06423c4c40707d51e0e3af878c8ef308743b1476d8a620cc23b1c5e1053a07d20e1c5d3224106f60e181bc8c7f009c31f4761804e24aa382c70500ad1d763768ad68c9f1b9432746bf8dc21afa360c6e10d811936372864c80b303d402c40a381e6028a050c0f301411a9637186a48e371d8438d474b8eda1d2a3a2c76d0e891d463bc87508eab1e0c3aa47438f061d0a3a9c7890ea513e63b184f88eb71d7427c47598eb613e23abc75909f11ce63ab84f885e71ce417940ef8dde009c37485a681ab03bc06a40d781de035a400c5731001061e271818686d71ba41b541958dd606521cec0fd073920b615b91688e2303d4388482988f2459a412c27f22e51cee2c7899a80df03f4037406981fa01a2036c0fd00d901ae07e806a81db03dc07640e981ee03a22e6c6ef0b99172e37785ca8b931bbc2e440ad81f602b2053c0fb014d02a607d80a88d631bac35846678dda199a36ec6e90db9199637686648cc71bb433140e781ee039a075c0f701d51b6e37486da8db31ba436c46d78dd21b5a36ac6e90da91abe37586ae8d5b1bac35646ab8dd61aaa177c0fd05dd009607d8024855f009c157471f8d361a5a0dac2f309f2452439d41af83ce1c7c1f7415d835e0be40da40c7908e009c37786ed0aca057406347098e12163c1b448238baa1492405c80b15e11cd631c825f0e691fae01386ed0dd218e411688228f7b009c37686e90a1e14043de47098fd61bb437487089047079c33883ee90431ad433c470182861fe204fc6eb0dd2027a37bc6f70ce21c0240fc69d169d1c0637586e90e01202e583823716bd200e35a805690031bac37484a90bb21a3a3ffc5ef13651fe610281028ad7009c37786ed0a26143c187830b02d20d9c2b546078c0e10b23fac52b04550c96289850f064a0d923dec5dd21ce18e238ec7bd0e390c8e289850f06460d923f7c2fd0616098c376850f0a0204dc22e805f11fe185c48147eb8dda1ba43f590f500bd1fae30b861d122d1f8632286228f7b1ef431a47c9894a0e023e0c6eb0dd2128c34747bd8c3a1f220b5c4a902d51e765af8b0704722a32384c70913251e6e39e8b5e8eef162c5af455d8dda15723b5c4a90d1d1d3e3a78b688ed32d4421c8b3c8abb15743f087f90a8a1fc2390c1470fe118d637686350e411d0637686e9120e1d044b5474f88722d2239ec439168118d6376863511561cf23a0c6190c3a259a390c63512ce151c40747178dda1ba402b89bf0a8e20a2385c6ef0dd6015c4dc866d12911bd634e867688db1bbc374846c8b7b0cfc09d856c8abb1bbc37686f489eb2d7c2218a8c87971a8c3904131933e22c42c58998804f009c09883cb0a7e1ba4290851f0dd613d434843cb85fa04c437485210a3e) (ReplayFast.packedGroup 6 0x1f3c2da85870a361f04375830f060a0bf415287d115761f540c68ab11532149c0c2856b156d1f56295846a8fa3147428d87c105fa0c1415283c903ea07e423687cf0b6a2ac4295884f02122a623e7c7cd01a211b409b83a10a3a009c37686e900ae1f3c3e886b515721f4e53386368fa303443e7851b0f822aea3e7c46d0b0e017c28d87c10a3a1bbc289850f0a121404187830b060a0bf42528887017e18fc1fd83f90542117419382b1223610b400085270a5e0d9c0b486131cce277440847cd826e017c28082fd0fa21f3444a846d026e0e8402f851b0f82147437786eb0a1e140418282fd0fca1f3c25280bf0fc60fec150866b08ba0ac454b8af9033a1f4a3e7c6ef0dd61f9418282fd054a2aec33687dc8f9b11b42c3851b0f821bac187830512021f3455d846b0a4e14ac55b818d15321a740c287ce8f9b1f44236858b1202017c28d87c10a3a1bac289850f0a12140418282fd094a221c05c80bf07f60fe4150845d064e0ac41cf911b006e1f542bc87cc920304dc02f850105fa22523e8c46d0b0e04dc02f850105fa015c0098577005a0dc43e88895809a03b23e8c057002615dc01685790dd20c3c18287d1031a064401b852b017211aa3e9c6ef0fa60cf488d844305622da231fc51b0c7e221a3f7ca5714c6297c35a8057002616d434e8a4f0a4e2972236c51b0fde11b4443c4a506fd1fbe09b851d07060dc41fc83fd064e18fc1d9831f163518fe289851d026e0dc41fd805f0a36009c37786ed0dd2143c280845d0c7e18e409a911a88db11b455a456b8d3a2142236c137076628c209bc51b0f820c1417e87c9054a146c3e480ef0f82147418583050fde04dc28d87c90f8214741e481f52306146c3e480ef156a0c3c17e8895110e15ac309846d026a06b22b5c6ef0dda14ac2b5812f0ad9221e44a851b01de2ad4187830505fa000400281b1146e24040c68886920314ac087855d1561225628d80ef156a144c287830f060a0bf41b283670a5600040c681b1110f1b9c427cab3030a2a6209bc2fd0a3603bc1878137109b1bf442441378a361f240778ab480bf146c3e0830f060a0bf402f80ef0f920a9409b83c9000e06c455a88498fce225209bc05f026d1fbe298852d0c0e28343f7883f845607d23f7c305061e063417e82a50dde1bb437586e906160f24111884910a621344278851107e1624592460787260df202fc60708a2017a3bbc57b0af224e2303c51d004e1bb4374863700bf146c377851300be002c88d863e826f146c3e082fd060a1f2415291830a3a07d4287850901320df41fb83270c0d017e28d87c10a3a009c37786e90a1e1404185830505fa0024003911b04d211742d483fb094a0a948c1813707921fbc02f89010eee221a890c3a106711c0e289850f0e05291637786eb0af615f44b8461d96821e6c1f541a7a2422cac8ae83a122ce2ccc37686eb061e0c148bd8b2d01de15bc59d81a716621a7432285f30aa607e409d8119031a2b240c2887e834f44848b38b33165645741d0916f22f62cb437786e90b5a45cc077856f1676065c37686eb0a12140430483fd034e004c2bb8579063200b40be8b1106420a2c338828f095624c20d3c197166629140d38ae9024e187419d517b965644842da917380ae153430b833aa2df2cac01386ef0dd2148c2d38b2d0b6a153402b86450d6a2cc42e98b3aa2cf45741d08b2b2242009c37786e90a12140418282fd22ce148c2ec85dd0bb6169c59d82a109562cb449980c2a2cf009c37686e912e618da8b0c3fd063945768908338a2a3001457443358c2e0cd28a4c29303cd013e02783b8a28b16b45b0512f844a046a892c18510f1439e11c8622943f439c1f7472f861e0c2c18282fd16b606143974a0d943e06145065123800a184a890c34f13da000452249bd83ce2c224b7c6b516b925862ee82a089f31f1c06a43cd879a13e24a5c6b50c3d1c664028718905f050c0914549867e1bb437580290a921514417482782aa045a406c20f020d202637786ed12c220342a3895e900f04a431c4717845a07e40f940c3900e030c3388716900f1bbc37686eb100e19c4335895112a6151c40448078dd61c2c4a58547104e19b4403494b8dda1bac4de866d129525b600481ac92631bac374893112de19b44b6511f868a2d3288dc0270dde1ba418782fd035a06ac1d985a6a20b05fc0be409f860a0bf404f510396a61f0459e88b907d6009c37686e9085e452c3b4409f813e200414f50fb82aa184a87bc6450c3d1f062ef87c0a1c710b41fb49c78dda1bac374831f0212101c2f685ef21ea271a441c50f0a120fc421147fb8dda1bac44147f7880e0fa23f9c6ef0dd21fec3fb85890fe51dee37786eb0ef52266375870b0b1622642c590f68f8718241fe87c28263438c37786ed0dd204c287cc589119943de33688c691772be45b48237161922e659e8407169d226e203841114dd225644a86ef0dd2226c4504883917222ec2f58882a1eb2d1c35a8b489137162444d50ed96a61ad45a84a37833a28da373c6ef0dd21b9a873c48305161a4a871c58f0dde1bb437488cb0b12234a560cb27068a2c42454cb21068a2d4a41ec69116c11b9e42f86e710792296187830b060a0bf456683451581217e2c786ef0dd2217c2c5886288db1bbc374846d0b1e22942c488a8829f00240a750e1868a))) (q (ReplayFast.packedGroup 6 0x33c376887f002604dc02f851d0a36009c374850f0a02446c235845510de1e6c30b85a70766297a067c13700be146c01386ef0dda1bac37485130a1e142410983250a6214bc2958b1506ca108c5a68b4b1172258c2d481811356269c1a083470c26446c0678155023a1dc440e872302990c9609b851b004e1bbc37486f90a52149c19285a921d62d52192c5090a1e017c21182cf0a3a146c375850122360c9458b8b57080e11ac22a8729134511ae01386ed0dd2143c2808734864b146c09b80270dde1ba40c28ad10b4e0ecc51a42138a3a146c01386ef0dd2150c192846b0b4e16a41d0911b0e7e28343c08393007a001410947818a86144c28783650f020d144528185162d1e0600980270dda1bac37489750a8e204c09486390f9a243239fc51b2236150c167805f0a26143c28485310a5e108c1b2873f0a8643ec2a4473f8026147401386ed0dd61ba44ba8963066a151c8868807102511ae167813700be1bac289850f0a122d540c28ad10a6214bc58d842306ca2d7488f840712c50c962a181370a36009c37786eb0dd2144c28783250b5223345aa818515a214c4235857f06ca1e0452243258dd61bb437789c10a86147428d85130a1e446c23587cf025200a44158365064a14b44d3873f11ea04042f68ad28f9f1bac37686ef1382004c01386e90c72249c3e6c6190b7f1f345ac446b8a861bbc37585130a1e14c41b2897121f600a2167c05f0a3604dc5a086e9004e1bbc2d381b98766292a09bc05f026e0b3c0dc846b0b7e1a743e78b448b7f11ac0dc813700be1f542da8b3d0a5616fa3eac46b00be1f545a281b9026e1bbc375850f0a120614565853108462c4c44d89a68fab017c23581b9026e1f3e29785bf830a2b2a235c1b9059e04dc28d85bf0b6a11ac2bf838306fe0df41d084830b2605d433b446b859e04dc2df85b500ae1ad40dc869d08d62d9429787cd830a2b52235c5b500ae19ac23545bf859e06e409b851d004e1bb437485bf0a52149c3e685790d3a015c58e86b516ca18dc21787d48f9b0b3c00986b50a1216fc293850f00be14a421181b9026e1bbc37587cd16ca2c7c20389a70af60c7a3e6c5bf0a560b3c0dc813700be147401386ed0dd218dc21787eb0f7a061455f463f80261bbc37590f9116516fe167813700be147401386ed0dd216fc2f3846d0d6a2d4431b842f0fd61ef458145bf837204dc5a7852f0b7d06e616781370f9a16f431f82cf00be04dc3e680570b6a004c34e87cf0a3a009c37486ed037218dc21785290a4e2c743eac83114f11f3e59e852716891f3602f8137059e1f343e78b3d0b6a160434e8b450a5e2b2c082884b028627cc0028aea8f9f017c3e685270a562d14565917714dd1f360dc82cf026e1f34235866b0b0911ae28e80270dd21bb423547cd8a360e0c1bf84830a3a009c37486ed037211ae31b842f07dd06e6167813700be19a423585bd21ea1ad4375850f0a120c3c18281b916ca1a743b585290a562c7c2118407031a219a3b5cb510b6a16020dcc6ed0dd6143c284852d0a5e2b5408481f9037116f602b8577002511ae37786ed08d61ad4009869d0c7e14a4293852b163a2b4c08285bd063518fe02b85b50dda1bac236852d0a5e2c545668109063e15ae0fc83fd082511b602b80130b6a207a235ca3d16a21614293869d16c90b3e09b805f0a3a146c37586e9059e1a3c1bf856b07062da42358ad90e5e11b22b5c51d004e1ba43768637085e1bac28d82cf0d1e017c09b837f070615ac397863f0a521daa31fc6e90dd6147428d82cf0d1e017c09b80270dda18dc217837f070615ac397863f0a4e1dae51e8b528c7f2c845a488bf16cd15ae37486eb0a3a146c3478b490a6214bc590878916cd11b651e8b530a52149c59089c716cd0b3e2b582ce88d72d2437786ed0a1e1424298852f0a562c842118b6716a6101c2da864513490b3e31f846d090604dc02f851d0a361bac37485090a020c3c185830505fa12bc348816b13fe2ae416785270a5e2ac454d8a99112200144ec42cf8b0e1dac558846b156e0b3c54e854d02760cfc37586ed0dde27041f78a7b085e23cc0f4871c8ed714a41f68aa1080e2ada31fc05f0a3a146c37586e90a12140418282fd0ad6443c257456b88da120c02f856b16921d3c1f7446d8906017c28e80270dda1ba431b842f07160fbc5a4438b8dda009c374851d0c6e017c287850108ae147428d846d013d04de1c58b5b026e2a2c37486eb0a3a146c3478b5b02d6002c577438b80be2cfc28e838b160a18fc30f87eb16b1187e37686eb0d6a004c30f83ef07d617a433883fd16ae24ec0f2463f8a3a009c37686e9085e18dc394438b8a3a04dc545838b08db009c37686e904ae18e21c5c137151619a400387ee826f017c59f851d0dda1ba4287850100fe04dc559846d08b22d642b58b5b0d6a004c4da83eb0bd22d5c296838b162d15ae28e851b0dd61ba43b5446d9566147402f8b3f026e009c37686e90c7220041168b5b08da1fac582446d8b0e0ac45779181024d04de01386ed0dd210bc21e863716b1017e02f8ab3026e0e8428e84a514ce0fea02fc46d00be146c3e0851d004e1bb4374850f0a12140418282fd0f9a03443e785b50ad6129444380bf0c7e0fec1fc82a108ba0c9c1588639045a10b400085270a5e27dc5668aed0fa30504092456b88da) (q (ReplayFast.packedGroup 6 0x9c38584a50a4a2bfc1ba87f707d22bec1fe911105e1031e18282fd05420abc01480270dda1bac37480c70c6e1cbc30581f90d2a2c2c384c29303c91a5601386e90dda18dc2c381a700520c3c18582fd0e521ad402b8013005a15e434a8263035a1c241b985248d2b069c01480270dd20c3c182852506ea253c43b8293031a211c581428f86ea21da063c0290dda1bac063872f0c12182c1fe81f9055e1a5414782930e690a3e287850115f60a3c22a4695855e00a401386ef0dda1cd41498b0b0e521ad458185bd0d2a158a39ac2af10420794585472f855e2d942d78820818f009c37686e90c7208b406385af1379031e37680270dd218e417e830b018e026413047038ef6015a063c6ed00521bac30480270dd218e418282fd05420abc12f80290a26143c2808457051e0fc40638365224624c231ac1a70ae243aa1c5c1a706e60ddc1c542af8052009c37786ed055e2d4c2b2856302760cfc19c83a10c6a2be442387808c6b1bbc3748123033a065c8a2456b8aa223542c142af8a860abc2b580290e06298a2b5c2af034e0e4c51342af8ad60abc5a9456b8052009c37786ed0a26143c2b2856302760d9c0b38780855f2c841578b67068a1cfc18e42af855e15ac14788a90f7a2c822b5c305061e1d040c6872f0ad62c342eb87348ad72d2437686e90a1e14043a786350ad611545b4886d0c3221c23a0c2af16a643c4586879b14021d041478b490e9e18d42b5800511751d06289850f0a020d944548b210f7a2d243a786350ad611545b4822d0e811ef601486ed0dd617548b086088f3700a437686eb069e0cec3a785d5051e18248b08b208e9f2d2431a874e855f1bb437780270052159409d82af0f032b6439781048ee30e4c03942af8dda1bbc01380290aca04ec42390f115f2049411682af11751cfe2088a7c8e6b00a437686eb21e2182c56c872f03f204222b5c6ed0dd60fac2b581e2809f1bbc376804e8e2b129c05c44ad87e212b2388c0c50e22201438a45778b6a2d02016c5bd00590e2e37786eb0716216443a857710e50e2e0bf86ef0dd643941c547298b6a200a391c147024518d601480270dda1bac2e887c285e30ff41788a2308162812309c56f01dd155e01487608a8b08d40f144f5946e2962235c42f0a8a13d20d3c02908d6069c59386ef004e1bb44238ac90aca04ec5958547830a0412235c547032e11aa2a3cae90052009c37786ed0dd211ac0d38b27033a158c596833f224216b22a2c0270dda1ba418582fd0c7645b431b446b95d200a401386ef0dda069c59383cb92f61592191c5d70a49017e37786eb00ae233433588c4809f0c8c4c240298a361bbc3748027005216a42d3805f0a261404027438b8dde1bac2ab40cf908a15ec47a402980be2cac59680290276033c298852b164e16d45608550864b04ac0d643238dda1bac4c5857910b504368a38758805300a4067c305061e063402f85130a020edc08680cf1592061439286e6859f1bbc37580130b1221ea109c211230104de203831c805300a4086c05f165500a602f852b0a62033c59385b5021a2c9c289850f06ca00a2086c05f0a622c442898509227214bc598852b164e16d4086851d0a361bac374857d0d3a2cec3478691051604dc2a6817d06a606748a889ec826f017c2958b270a5e2cc4298851d004e1bbc37686e90c8a17ac2f48b330c6e220c474811110c9043637786ed021a261440b85e90a960c62086c6ef0dda1bac4c388190a8e262a067cb2d00bf033c167813700be147428d86eb0dd2143c284830f060a0634298852f0a560434211832304261a3c1c58483064a2c6c3f68b5c864b009c37786e90a26143c28085a906ca1154192863522f20f2a192d10316290c8e28d8137059e033c182830f031a14c4297852b021a1424287805f08460c8c28e80270dde1ba40a685a70b520e8488d846b22f20f2c19e43238a26143c58b8b571696101c1b283451011084e289850f16422d9c5a9840706ca22a4404414d8dde1bb43758b1b16ba2d34203869d134e26ac2a3881c819f0b3c09b805f0a3a146c01386ef0dda1ba40a685a9019e18dc3de809f085e2c1c3f58b60819f04dc28d86ef0dd2009c0a685a916aa017c06782cf0a1e140422a879b042621ac2bb8857064614a42938b1b117e2d72191c6ed10da1bbc4358b4d0646151442a421396aa1bbc289850f030a15e456885310a560d9458d911f12c9053606782cf00be147428d86ef0a26143c284911b08d605341098729087206142bc8ad50a6214bc2958365084644343b4885d12bd084e28d8137004e1bbc374821316aa1cac2d34213829a1404287805f0a3a146c88d846b08aa033c16786ef0a2614240c285790afa25f41098a2515aa0e4c297852b06ca2c7c211910d16a20d144ae4213819e05342bc85010a1e017c28e851b223611ac22a81350e090536280850f00be147428d911b08d611540cb80cf026e1bac374814d0f3621c40be828b0cda20f20a6c5010a1e017c28e851b223611ac22a80cf059e009c37786e90b4e0ecc0a6843914bd0536374851b004e1bbc2d383b30a3a1bac435887114ae15dc42b83710d1e21a43358a62819f04dc02f851b004e1bbc37480cf042605342d442138dd60c1417e82130f7a027c58382a116c20a4c42842138dd6143c28084550f3621ba0a6c6eb0dde) (ReplayFast.packedGroup 6 0xa840d785db055e1bac187818d10a206142df86b515a1053e0d782af00be1bbc375830505fa2cfc5a0814f0ba217745a282a115fe1a7414989510b1208042ab8b3c835f017c1578013035e17442ed8b450d3a2cfa0d7c01300ae0abc02f86e9061e0c1417e81af051e2cfc2bc869d168a175c1508aff0526214c0c6884721ba05f2147c01300be0abc37686e906160c1417e85d50bc60a841478b0516ae1e14149884712aa088c2f588e2851f0c1417e805f0bc60a842ea80290dde009c37685630aca004c02b82af034e1ba4289850f061e00b42bc869d0b5e214c0c6819102ce246a0d7c05f055e06bc1478b4b169a2cf42ea846c851f0c1417e82a100ae017c15786ed0dd208042ea828f160a2d5c5ac82930c8a2552147c01300ae16d4108c69d16b908062bb8b3e835f017c15785e30bae2cfc2368b40819f1bbc37580cf11c9060635a8b0a829f43d45a0414d96be06bc5834131840e29ca02fc1a70052009c02f80c78ae2149202fc05f04260534063805f16aa0abc4e486e90dbe0c3c17e814f05160a4414681f7045a08440d68aef02621c0c1f4866d116a0f040de8120829f031c02f8b5500520c3c17e8a57000200240d68aef029e048c46a817c829f2bbc4fc830f06162b3c0b481410fe50536063805f16aa0abc187830505fa2c1415082931099031e02f82af060a0bf40638b0505420a4c1088b55034e00a401386eb0dd20c3c17e81ad2302228444f866b0a4a0ddc44c40c78742017c15781a70052009c29280c7220e46041d080290a26143c52b80010ec2053c5a5836d0ab9031e5aa82b116b2084c2ca40c38dd219c4336887680bf0abc0d38029004e1bb4375805f018e14942b880c30d3a2d7430590f103f218d414740c38186017c01480270a4a0c3c1828201031a18d40c081a7055e0dbc0a6837a86df069c2b8836f007a28821b7c5130a020b3e02383ba8403017c0d38201059e0dec1d081a70052009c292857114b2001c004846b06790b3e02f80c70052009c2928201059e05fc0c042cf834e15c48788b5d00520b3c510839302362c6c0fc8a7705ab10442fb42cf9442069c0148513061e00f41bd8117008e0084036420181860abc0a6c4830ced030e02f81a70052009c06385250ae20abc37786ed0a1e1424187830505162ad40fa8201059e06340c8810b21e215945a680c3094a2d04213911102990b3e14581a70052009c2928571156a07dc15786710dd60b3c31a8175022e04bc88388c706ea22b2167c01303ea069c01480270a4a15c415786eb0a1e142432884a516820b3c8788b5d084e29dc2058866859f07e40d38029004e14942b8828f82122b42100c671034e15c4374830f060a1a743368b5d00ae00b4878828e818f00a401380c70a4907ee0fc81e4818f017c0d38571055e031c34e8b5d160e1bb401486eb0c1607e438482ae818f017c0d38571055e2c1c149830505fa0a8406386eb061e21440c686770dd60abc14988510dda254c37789510026069c2b889cb00521b7c24184d7030224e425a83c7059e030c2dc810b0c1623840be8b5d03f6080416a864b03690b3e37586ef12a2004c0d38571139600a401386ed169a1594423810b220e2bc430588e1113e06645ae81fb04020b54893418187061612063c1a700521bbc37585130a1e05fc06385710c6a2c1c1498a210302045c16789510eee0dcc1ba83930dee253458d84d50792047442388270c1a2d341b7835312690f2637586ef12a20f040d38571061e0c2c883889f09ea00040b883a70a861d92167c1a70dde15e42be8057126e19ac1ba870a818f00a4013852480bf00a40138525055e031c33881a7060a0bf402f866b00ae00b42bc8373059e0a843f3817c859f0abc063867100be1a7433580570af2069c0168373059e0c3c182863f21e20f2231fc2af061e0c1423688470793063442f817c859f161c1578029004e1bbc376830f060a0bf40d686e71092063415090f108da2bd42b2819d12f5017e15780c70ce2161c0d3830f05fa0b3c02f81ad07d20dcc88288ac80bf0b3c15780c70ce2120c2c3830f05fa017c15780c70ce200a401386ef0dda1bac374830505fa18e4158822d0542227c4a881290b6a15940f38b0280bf0e2c353805e87170abc00986b50b6a43b442385bf02f90b3e15780130d6a031c33886ef0dd60c1417e819d0b16163c4a882a1059e0ac4178c00914bd0b3e01386ed0dd21f4c57b40c78b0e0abc0d38029004e1bbc37686eb0dd20c3c17e80c70a4a0bc41678639056208b40d6838b21e20f241f48377118e162c4dc43e98e7618fa1e4c2af0d3a0ca457a438b8b0e0c3c17e80c7059e0ac40d686ed004e1ba431c822d00521494182818d07161b9c0c2832915790b3e15780c70052009c29282f10d6a0c3c18283c9031a16fc1c5885f059e19b40be42cf8dd60b3c43043c9855e0bc435a8587034e1bbc375830f05fa43c45b2869d079226e41bb873b0dfa18fa1e4c587034e1bac18782fd0b6a162c2c490ed108e06b44598377118d0bc62c381a70dd20c3c18282fd00ae004c016857906e60dd44cb88770b1e063446490f1035a211c236428f831a15e414740c7855e031c34e80130d6a0c1417e82a1004e1bb437486f505260f245858637085e0bc42da8589160600a437780270dda158c19f842f066d0bc615781a70052))))) (q (q (q (ReplayFast.packedGroup 6 0x17742f180130a4603bc1d0876906790146028805700be148c37786e9004e004c2d48197034e03bc1d9817d030a28d202bc05f0a46004c0d380ef0766295a028c05102fe069c02f85230dde1ba401380130b52446c014812b022d014602f852300261bbc37480270b5200b60cb817c8027017c15786ed0dd21b7c187830505fa053c02880570026024c2e885d70542030c5aa89cb16be2c1c01685790d421a7c149910112aa214c578818d032200d44238795169a07141e781e7029a191c3248233090e06d2061c09300a2004c02b82af034e1ba418783050302048401685b50af205d41088213031a218c1b880c28427017c2eb918b055e211c0ce829315b50846157805f0126175c028801300ae048434f86a10af200b418282fd05421ba41878853032200d401b87950e221f12090c05f0126174409041818b1e05d602f80930ba205d4090c12116b105d602f80930bae01440098057055e069c01480270dde1bb42de802d0b6a15e40be82932316283c2b18393067e0c6c57d4121860a0bf402f80930bae0a84028814f055e1bb43748b050526187c0f3861b12a9024e0288013055e017c29181a7060a0bf4090809305160a842ee81750d3a2d6410988210b2a120c1d0838082eb069c17e83050126017c15085dd05160abc02880130242148c01480270dde1bb45ab8b6508da158c410833f090644841c04093855e014400981210052009c37786ed01262d5c2de802d08da158c19f81a714460c6c1c98b1c81270abc02880130242024c02f830f05fa1a741498b050bba2d640ba86fd055e014400981210d3a053c1f2805f0a46069c01480270dde1bb4374850f0a12234c2f486450b2a22f45a583a10846158c190837c82eb014400982af0d3a084a090c21116a9024e028801300ae0abc374830f060a0bf40498b570af211b4429818d108e06b457a819d1141024e37686e900a22554009814f07ca143c28485e9084e2512028c14f055e017c37686eb060a0bf404985d10bba0a840288b0516ae0a4c0908051055e017c04985dd160a0a4c0a785d116ae0c1417e82a10dda0c2c335911714f6089446f4051829e017c04985dd0ba20abc028869d161219ac33686ed0dd20fbc21787270c75035e1c180cf87420df2028c0cf085e0144157867107de053a067c1a700be024c2ee80510302148c067918b0b6a15fc2c0838306fa0e840ba915a819f024c37486ed0c76017c2ee818105fa144c280830f0616033c0d6826107d2001c1dd40cf8dda1bbc01380290aca024c374863b00be17442ee80510b5e0abc3388181060a0bf4150814f034e1bac187830b108e04a40c6822307d222641b888ad019e162c88989c080a30abc0c086bd0d760c1417e805f01261774150814f07ca00a401386ef0dda1bac18789510b1616242da889f128206b40d8811d00a21f7c06b86310252097c4a385650e0d035e37586ed12a61854374850f0a0218ec482845704da01fc12080d70e361cc20c0c30505fa017c04985dd054217440a782af0dda1bac5aa8b5d160e1a74149812192a61bb437481e7045a18ec0f2842f0bda0faa049c14f055e017c29181a70052009c37786ed02422d7c13780930bae0dbc88a864509062d342b1833f07020e8419a409382422d7c137861901260abc0f3818084df024c090805f0dda1bac18282fd04de2d742eb82a1051e254a137c12116aa053c157869d223217c2049c2af02422d7c35b86b9029e017c14586710cda0a341498b070bae0dbc88a809303de07e42f9409396be053c1f2805f0dda1bac0f588f901261cf44d9409393961bb437586df0a1e140418782fd08b2025c049807f04a61fa43df81ad15e2035c13788d103322452147c12116aa053c02f82af0cd61a740a685d716b9048615786b5024206be0ce82f115ed048615781af060a0bf402f86b502422d942eb82a116b20604149828f061e1bf4381428f8af2162c0be41af855e017c35a812116ca175c0c08293060a0bf41508b590dde1bac187828e82430abc35a8b5900521bbc375830f05fa1a740d7828b02420ac41b9887b0b7e05d43818325022d0dce5ac8029004e1bbc376830f060a05fc0c691990ed50ac602f814f07ca179c2f28b59055e1a74287850922b20dca090c2af035e0a2c02f814f07ca179c2f286b516b21a7401480270dde1bb4375830f060a162c158856502760e2c0f7822d02422bdc4238129031a16fc41d438b8bce2d64157869d034e00a40fc85f707fa44348888a24835f017c0a783e50bce179415786b516b21a7437786eb061e0bf40d781ed051f25442c5838b035a227a0d7c14f055e1ad41f2805f16b21a742f385e5035e0a3c37686eb061e0bf41b9858b071606b444287fb0bda23421b9c6ef0dda1bac4e088f50bda269a147c0290dde009c37685630bce2d641f2805f0a460abc0d3850f0a12108c190837f09061bd20d7c2af0d6a2d6402f80290dde1bac158876b12a205fc2df81ed0235053e02f82af035e053c2ea85db06de0a3c5aa86b516b10dbe4b78b64851f06bc02f814f0bb60abc2f1818105260c1417e82a10dde1bb4375869d12a6254414782b116be19145a642b18b6a43b20c0c181160d0a3e18282fd00be053c2f182a10bb606bc37786eb061e0c2c4a8828f108e06b4131889f120a162c405428f860a0bf402f814f0bc6) (ReplayFast.packedGroup 6 0x99231ac0d90eea18c605b861f898a02ba2fcc5650ace11fc14181938bf2198c2ee8224831f063c180819288bf0c1c17f82770322044a22dc45f09fa116a30ec4f301d903962f1861f03ee039416e80eb089e187230fc5e305c60cd4075861d89ce0fea30cc3930dfd184e0c4818b00a1183617284eb0c661b722f6c5390acd17ae29f913c8bd315c41d9837c8bcb10ec1f545cd83a2045a034c1570a720014177806907c2159a2dfc1570a72001408b82ef0312159c1f0806c8b7b0f6c55645b78a6204622d7c6ad0d6213ec26186dd0d31166e17584f301d5165626186ae8b1f0d1c19c458982ae14ac14181188af3139434686d88aef11fc23d83c28abb0b9436c455985be1b622abc5a70b6207342e7455589c2015c239847107851526298876d06fe0cb423c84e3097e0f4c02b409f89c2027a28bc69d0bed144e26780ae8a1f132c0574509823609fc08b416382c60462280c47108b913d61a3905089af131c02b446d822e0af408c446b82ae045a22cc6390c82108e23a8666880b13bc36d4401857200e21f4c34706350f2e04e801e8793138c27483fa878f0d1418e43c18946252204fc473013d0e2e2048e4486e70ae41b7c0b322c90da613c8324866b0b8c04b84ed01d90c960e782b700a10c4e208831c861f055c29c856886170e0c18f4305854202da17ec5e307ed0bc627680e685a311c4158c4e900ad0abe29d86c50c6d0aa634681f6854f17840fa428f85ba139c05a80e8851b0cec30d812484df00ec131c2c322c90906317826a846711d433242298ade14d4491422788a2176c1fb4223850e1d72109c4eb05ca18cc36c4211858a1aba100c1d900dd07160a38552837f120405441af835e06e429285550b3617320dcc5990b9506be2ac85ce834f120433341818a5604520bac35b0ad105ae251837e829f1764896414d8a0e141427d800908ba115c2ed81310242131426583f88263130426383f8824300fc01d81d100d9040e2b8839506f9004e0098a1881df004c48840d3802624aa061c01312b5027e00980d280b7004c02d40938026455a038c0130f0d017e009916a80af004c28b405180260c4a027c2a705ea0aa2014c22905fe089a013c439066d004e37686ef004e00a400980570ba603bc027805115a606140388093169d014600980570ba601440278b09034e15cc04f8b6501862d7402f8071169e211c57a819d062101c600980570ba6030c0278b5d01de069c2b98a3d07060dfc0d3801300ae174c02784a9156d017e1858051060a004c02b85d302fe00a4897404f81de030c00980570ba601440d385730f821bbc37686eb0a1e1424187830b060a017c0c68223026201c4322810315a216d443c88f3138228342be85ef009e26941c984228207040c09880710c8a0c2c028801300ae174c182805f04460c3c0c680ef0dda06141028842820704c40388645060a0c3c02f818d01de030c02886ef0dda2c1c55f85b5224901c602f805101de00a401386ef0dda01c455f8b03030a024e41c856480e301c404986ed0dde009c0148563067e266c098407180be069c009857300a2027c0618027159a048437c90ff00e21c9408141318616014400980570ba60c1402f8223061e06340d38573013e03bc0618029004e1bbc3768b5f161616fc56a87f9040a04ec42085650b6a2d42090c1a70026014437586e91606079c14581bf0d25017e02f8051034e004c2b9809f06160bf4131800b04c9017e07780c30dde1bb402f8121026219140a685b50e4a232a0a6c12101de04c4322809300a2069c00985730f82027c06186690a1e14044e584550c3a1cf420084050e0a43dc1f785b709ae0b42098c05101de069c0098573013e030c5af915b074204c457b816b070104c602881a7002615cc04f82f08243030c0d380130ae6014404f8121035e2d7a090c19700a203bc0d380130ae61f0404f80c3004e048409c813b00162a7435185b50f3a1f82090c09300a203bc0d380130ae61f0404f80c30a1e140422a84390e0a1f842da880a80bf030c01480270dde1bb402f81210f32158c19f81311336024a098c0c3034e004c2b98051013e1cda090c05f034e004c2b98051013e00a401386ef0dda048457b83cb16a1017e0498051034e004c2b987c1013e1bac374850f0a02211c58184550ed2287c02f4121834e004c2b987c100a2027c2878501223611541b440ef81de0144582801300ae174c5ab813103c903be00981a70dd61ba4145869309522aca061c0130c260e840d383b30ae6024c028809f111e297a049c013034e15cc3e080930372184a049c1a7002615cc3e085010a1e014404f845500ae174c5a28b4701262cf4322830b05fa08042a7854d02760cfc1a7871d13e6001413140938dda1bbc01380290aca04ec0d380130ae61f0459f80570ba62d14028809f168e2bfc0498acb108e2bac3968124812706143fc405f8dda1bac0f283eb0bda1ffa02bc051034e004c2b986eb0dd20c1417e868f0d2212a414f4051834e004c2b98029004e44d2009c1a700be148c37786e9004e004c2d4911b0dda00a4028812b0ac9014602882af0526069c02f8523002603bc1d98a3900be148c00985e30bba175c07783a100ae2d144478b6480af0abc02b80930d3a017c29181a700261bbc37480270b52446c07783a1067204ac2a4409380be)) (q (ReplayFast.packedGroup 6 0x49c0bb8d951b321a546c848059ab610446fd47eb8a3a07cc8a6822d048e094440287eb0ec60c7c1c1816b1b191fae28d830b06fe201c15284a501661fac092814100a22e6c032803a900f0c0415b82b900d7146c1bf837d00d60102402cda30fea360a401c6c51003128c0b587ff872a1bf23fdc7e70ff3146c3f747f786160df23e2c7c506f91fce28e87f31b6e07cc6c287f58a3a146c25287c90e220fec1d78335088e034a3f9cdbf0a36101c3f7c3ed0fd30c7c24187e88fd7146c18f80110fd30e0c1bf46fb8822083c18f838300fa45dc06086fa8fcf101c2048d628fcb0c7c06b833c8f8b0e0c45f463f85b218fa2fcc5210bf106be0e681ae837b1b940de45bf898e1f121b4c52f06d101a62df80688a9315241be47bd87a21ef23f1c5d512ad117e13c845e829f15bc0a741758a5205d20a6c00b02991e0623787808ea314dc3a8474f8a6e1d3a0b7c5e307f505b60b7830702d903ee2b780fa8df30d6c37c41b9838e06e2235c52b08d50c3e295830e82d715cc0b547878bb244aa157c5d9055d1c9616f87868e3b0b0c392470b88f61c7230ec2eb0e150f8e175861c844711fc11141a78512069a120c475048108061f18200837f0a240df457985be15e2108c4cd04211f7e2f181f68fbb14c419647d58bc607d20cac4d103291f4e87981f28f9f1ad40fa81f3051608b44108625090610bc1fd47cd8bae26523e2c4250a1a0e7a3e1c31f07060dfc6d047c1858a132435747bf856a08aa3dec5070a1a0f4c196832b0a5a109a3cec40b07d91e6e221833a8f33177412b81f28f2f071c0d5406b87ae01ac0c3803e8f2b147c28c838d065a0f4c1be47878d1a1e1627286da8f0309d432747438eae1d0c1c4477b887223023bbc53f0a491dae0cb80528ed314d4481467b8cf6240a3b2c3b308a91d8618682fb035614f40d847538d6a1892387c7530e1d1d7607b80f901761d841c1875c8ec303dc07c80bb154a03dc07c80bb0eca275c07e830d06061d840c881c107d22a7a3b2c0f701f202ec0008a2e8ec303dc07c80bb0d7a2822337c4b70cde12223aec30514111d4629386530ac51d3e29386530ac91d063938662812317740fb8633012111163ac875108891cfe181830d0319192612a85dd03e6177412a856f0d8a192429e863922560a0c23a853d0a4a18043fa86668e7b17740fb4649852e192416081f08e7709dc1344737887220d239ac4c522c91cc6440887c8e5f1314131472d852a07d2394c4e108ad02b6140847d01591c9e36c82290db91c9601b85128e3b0a0c301866683a30744037471b883e108402b471186fe0f441c0470b89e61b622aac4c107860f642aa47078f921294382c52307f51c0e0fa827703ed1bfe1c9837a8dfb15cc4c0437786ee0dc42a4436985b2046c1b4876685a30f442ef81310bbe252416883f88df310548a146eb88120fb222ac571070100b629b89028023120c01680110dd6115237bc1570acd1bae00387cb15091ae628a850b07360c1222aca41002300441b883a1005a0c14501833d0876001c503430581fa03e401d40118dd6144401686b901fa001c186800108aa0c14184800902e214541b680f90022070437b40fb8d8a45fa008c51107ca140c22b8a07087600441a789cc802303f407d87970f72004440746f78a2200b41f286b90a06001c22b830d000211541828309001205c428a836d0dee2b7c4f18a8308760d3c0a3880e8def11541be86ef870625e2376c21d0ecd1bae07e80f70d72014c0cb8455060a03e45578a1d016e1af414591048dcf0a2c0f246b988aa0df41c180fd01f2280c0e086eb060a25e4526445581fa03e41ba857108aa00ec501445581fa03dc18682fb12da014a182c02d09060c143738305005a0f94288850301ee03ec22a802d060a1bb435c85270dde001c51746ef81fa03e40e083e50a2203dc181850b095202dc35786ef0bae07a421286108ddf0c0c17d82a088ab115404d46ed805a120c3768a028d731ae4377800714051bbe241802d060a1b9a376c0070dcf0fbc21c843b15251ae618285110612198c1be8383005a03f407c8515061a0bec0e086e70a561bb43358001032e0d9c0048007035a14d42b4813b0d72048c56f46b9917e2d8c5798a87151d0c161be8537060a149435c852b0dcd1bb637588bf14b51bae28885030a2a142c51d4305805a142c28183e50bb212bc2ec85dd01ee03e418182fb06091ba621d88348dbf0cfc09d85688d7314542858903073d19c634e8411041e17da016c67101fa03dc07c86b90dd2070435e817f00760e0c00086df155602dc145802c8dbf129454f86df06351ba61848303061a0bec50584a514111b9e181830d031a1af236fc34713ad1af607e80f900711ae63388a49094a28ba338c67101fa03e401d8a148d6f080c0f246a7846a049a338c67115491a8e329860a8d4314ec34fc5db0a4919c650a867101f203dc05b80fd007205fc1c180f701f20c0c28a850b061a0bec5918b0f0e2a0a841088b37165206342f191390d2a2cbc20e821d0c211a5634e85848ce314542858315073500b61848303061a0bec2528a0b149200b4335c0fd01ee03e402983710075194629386530ad1192e2eb81f280eb0c7403a8106802303f407d813b002200bc4e646498bc20a5c348464786a60c72256c4bf09c212b231fc051052a) (q (ReplayFast.packedGroup 6 0x1f5400581f3048604f442482fd10b20b6425f850d0a2211e423d836e804b009423884770c66111c224814d0f9e1ebc28e806b11ae0fe4178843f9be235cc11c8dc685e30f9425184a5109e0bc447687d9054702046be8d790d3a10fa035c02508e218cc2238449029a1f3c282806b09f237aa035c51d07f21f3c25184a50426213c47788ed00d6099417f82a311ba19b46cc406b85ea0be40c69165061601aa319c02508ea112423984470a22143428283150a6614743ea81f30486212416c836f8c660e6c31f830102b215b42e189bb03b20dbc020463f85b2014431f8297109918ce25184a50fe9137e6d58d511b4e367410385f70d3a36bc4008da0804b009400584de89f315f46f744df862a147422e84fb09c210b41fc414d9b5635446d68d9d040e078c11c877c804b0c5441e842f0a66150c36188530f9e009426f842d000a053226fc451089a137c16b88d70fb2001404080a70f5d137e28e851901da0f8c17386390ab604e216bcd7d0afa35e2012c7cf089a185428e851b045a0cd401282410c660b5c283813107760df43c542d7862a10b43ec87af11d623bc3c084df05ae13e43b9485388563682361c315107a113422885330a86147428d858710ba1f3c3618005029a029c21683f90f5e214c2518839109e015c4768a5b14a61a74530485391ae14646b988530102156c3ec813905ce03b2361c7cf062a146c1168335004a1b0c21688070f17078c6e346c38c661f643d788ef09be1854120863311d623bc3c082d70f161b0a42ecda71006367241ec51d001604f441e884890b7072c03647cf8f9e358c1018dd090b30bf40b78857897e10b242ac1970271214e002800b0a3a146431e8853088e029a429c00500160c5428e85190c7a18e4223814d07c610b43d787d911ae02046b948518b820f642b6484f89861aaa426c4b109fa1384871484982de0fe4238842d09f61172423c347173920ee3598674900736846a88dab040e1474401882b8a2e36ba3e7c205041e3552104c0a30f9e20ec10487f91bdd08260518209102f1794409c00b1ae5082605185e5001608246a647d3801635323e7cda30bca1df60058d6a86870a1c33342f39aa2082628d87e90f3904f612a81f28147028c10482f3027a37ba179c26f0c2e0bcc40083fd0a3a0d0c7088e1907ee1f4c28d842f067a0cec1d0834707020df45d1848b092e0e3c00180571afa111c40b875f847a1d4a1a1c3fd0a3a0d0c1fb46bb833a20ba1a1c3fd0fa6104428e851b06860fe424584970d76015c1c790e906f91aee2248d4c868710446b08801036a43a420887d30a3a146c1c0837d0916125c1c78057088e359c40b87cf1aa909be4098daa8413028c415826f1b4237b418a85330a8637bc1048df31bd615f41028dc70ec6362a104c31d068637ac18f831d078a14742be83870d3a290c51f8205041217c46e387d50f9e0a2c32786750efa1aec3af426f9056028c13748018a3a146c40084a3108b0e0438884ef077509be28d831f07060dfc1be88870916125c1dd83d704de00f2421c64f0be120ae4158da1107617946f58def0afa35cc1028dc70f320e146f8482b90561fe441dcdfb107621062be8df69077083c6ad482b8ff2368a3e1c51b07da120c3e1480b8c8617d2403c4bf098e0dfa3e9ca5b082228a230bc6170fce37ea30bc407101510ce27285a68147185c051851d08660ff417987e7102e20ec1fe851d082220ac20887d306760d1c403483d89c2117241dcdfb107610bc1fb483b8a36146419e833b07420d1c5d18003111235f241cc3a9071e0df2415c42f07ee356a40bce1708223592407c33d100b0e844848380886710cc70b8def08560c7422183470e8735f40018ba2886710cc6f5857d041e3562219c433100910fe6ba84a31b0110ce18f842b08660c74221843f068e0d04407857d0bee295452884bb0e85203e10788079a9a000c5c548059c1a15f41078d648c2f028c30b8daa8fff0d144cd46179b5a369c2148da31026368430b842a8fcb128c0b582d107011f4e11e851b0a321894359833d100e245a30bc51d085e0f041fd8daf09061a742f886170ce510ae28d87e48853101c1c2c43907d50bce4078dbe841b45dc6ac41b5840a1512081c42b0a0a10a2051c1031bde040c6d08db5014604f62088d58814714745218a3f1bd615f40c2831f040a083c104820d070a0e1c6e38105123a0c743cc81f30fa604f41a18d73045a066c0da82f3088222bc051808c8ff708142bec31f0bee15f408447eb88761b02081c7fb0fd6147441581030d8a200c3ff84a91b19040e0818dd11b5638642ce81851c151676149810502fa047c8a4410390720c5428e851b0a66205c10281090b3a0ff42088a29100a0fdc217844d088e0cf41d0837d02060e3c02b459d8a360c2c2ce837c90733674418cdaf052643f46a8482b8a3a366c6df8db11b6e200c6e18821852643fa40fc5f5085e207611688198c8618f22cec3a10a3a14642fa8107067a0ce4321813b085e0cfc31b859d0ad9205e6e88dd51b9a19c46aa481388223542407c4111aa51ffe28e851b0ffe0dfa404c3470639201e1d081970b611fce1ca80568fd71fec3f587f2900b06146fb47f5854a0c2c40347eb8a3a1fac0f9914d045a09443fa88090d8a20046c647f58fea2012405c4111ab5202615288070706) (ReplayFast.packedGroup 6 0x1fde1d987f6920b14dc48248f987a623e22fcc51d0bf106be1ef81ae8fcb15cc3f245558aaa1db2034c52b00d11a8e29386a292ab149c4aa49cd8bb604f241cc5711071272e13f8168921b149c48649c9833a38424e3c93f023527062048d58937b0e7c1bd49b9881239a24dac3df137526ce1ef847306cd26ae29c85731245269e0b38118934b120c22a49478812101c74746a38ba21a8a2c9c593128d268e21c872b1281265e1e39036928f0ce44a381228d0b0e0434285a6916b15cc45a48658ae621924cac23503ce262e0bd8126930f04ec09249858a6e44f24c1c19d21e525f6311897b867e03ce321856881e306744ba407981e203cc03c497583f625c64bd811892df11c431e496d8232046c0a9861292cb0f6c4ae49638dc21b8c33a495f8ad225760eb85ca92b715c427bc53b09ed255e1d9894092ab174432986088eef17443bb443386e210cc25749538ae2172a4a8c6b50ce5253e0ea806c929b13ac36a494782762a524a2c2eb0db9164e2d9859292830e0424186ea927b15cc0e1493b813a0232476c5d111d924e61b7822490bf07e442f860e926f08d41944935821205e40f2493189961092495c2070e11249e066864c923713ac36d48cd84722332464c56f1191245611a8239205d23b632988ed0c1613242124911a04215c4821490d8a46147c329914b0cfa182a202c4050c6d241632987510ad2075c49e49018ae60e0247cc50709fe0f64257837a8ad716d42b548f59f4217447cf48f38ba223b2478c38306f523be2b9913c91db194c30748eb81960482474c09d03f201ea473c6530c6d23962f0912891c7194c08d87c18c1e1f0430546a98c1e182c354842491c30ac402b849306f5237e2b9913491bb0464236822491b308f419448d7840e145a46ac2df0db9234e266839e91a308d44d648cd9d8208d47aa48cb8ae623262ef8524918f190c34d860a918b0ad411248bf844a044a45ec09d00f522ee1a983ca917338042938e0a881b0524431435186a2103418e48b589520dfa459c6db0c7122be244875515462a9c3ab44058c7a0b9420248ad84721d4a454c34f013a051c00f48a584fa199a450c2dd01d11e066df852d1b6501de07880f300ed02863c088e70141227e450889e914740cc293903e914314ac29790ce913f3fa42938fde91373df42938f76913322647ec8531211d2266297852d1f7122562968d1691132224298852d1da92226764852f1dfd22163628698910732ac2988cb091033eb4298905290ff101c2f2487d8812101c754487b83a6173a43cc409080e329243bcda50a62376a43ac203194921ce69d83b3190521c620383c690df0504431486d82e2044a435c5b510d3051c2a848678822083c2be486589520e02431c203020d21860a08106819f0e0c067833890bf190c2a9485d898a00fa38fc4830e3e17da42cc143020d215e101870890a706148bb484d84061e0a424c49d0775200e1fe8802907b050c41e48479dfe14a478e48418d3a279a41ec235024920ae28d85190aad205e20387fa900724941954801868e0c4a3fcc347026d1fd61a387f388120c723edc41121911f6610785168faf102432347c384aa18f23d8c4830f3916be2d789828f5f10241e3457b868a04144bc857b0aa11eb621d833a8f3f11c4212478b89f6141422b477d807200f426791648ee737a41a98b988617050c0a08b9c821b0a940fb40a38072228c01f4025804a043405142a38506199a086c10d0a3a0c2c1fe82a289f30d14423430b861637bc18581f909f2368237dc1a1027114ce15a87de86df0afc15e836f0df50c2e299810d0a360c2c18f8383110e3652185c1f90a3615f418588871b211d0e1fc86c307f51bee18082bf057a01b401c46c388e210b2299c10d03f2146c6d58a331b4e1f94415410d8c2e0432179c15b027104360868def021a36840fc8817108109be12a8138821b04343fc8dfa821b04340fc800b0afa37dc2f28d78821b0bcc6d140a3804a028c086853304de193e0fc863f821206146f5453384de0ff40fc851d07f21294084813f830a3642086c025021a36840fc813f1bdd10ae17087de827f15f437d8d5e821b028c01281f90c7e1b0c08687831c15043601281f910120c5429985430afa29545288b9f000635e418f842b020e0c742fa85f7088610d4220813f0682193c25d810c8d8736fc2be8dba8c7f369c6d5831f0bee0e0c34e816b1b5d028e30b80a28c67095c8c240a3804a028c6d08def03f213e62be8dea8147028c6fd88090bca1d0a051c025014607e43fc884081471f0c6d140258146009430b83fd0a3a0a8e1fb842f0545137e286845c887f0ba431c436f807e0f7401c42d785b20142158c38f0fe50a8e44582a284c7098c01e42a3800a2e2c2088ba284131914873414d87021c4415840258412009405140e789f613f421640858a0e143421640838d8a1a3a040c8d90fae020c3d6406b810a1f6c04087b0804b0c54299802500d6039c0a6427b84f602a2073c00b09f20dbc3e7851d09be0fdc1fd847d087e13f428283e50782129435580e705460b5c042c087010a1e7a151c7db0f620a8c47844df8f9e137a27cc7cf0a3a14641b786590c7a08b426fc4df03c6373226fc7cf03c615f46e8436f862a1474178c3f710ae0fea0a6cda71b3a137c401814c80d7009418a85330a3a)))) (q (q (ReplayFast.packedGroup 6 0x8dc7174a119dce10e47704075868e01d2504c3db0ac527ee1038e4e90fb083c64b449189220dfa3edca0913f621f43ed4a09a116427c2058e82940b2814101820f20ed281675082051ce527ee741887d1d2927e626a83bd074d27de66c8293198d27d614080a493db28c42288433016a05ba150c0b905720a824f3c4e709da05ba4edc5b50b21078611b81e092db25b4614820f176125b61028203177d22162ec856f110925861e8890386ae0cb2470c4e9065a0f4426b47e5883a1e82077c529065a0e5c0774319868a0c623d0c7a107ed1c4e28684ff0e251ee61e983df01f500460088a4c86d300441b447a18022279a26bc01109ad1dde00889f6829b00440a6476b802228123b0c01113f11d760088a488e7f00444f642d780220b5a39ec01112d91c6e00888e08e2b00443f242b180220ac235ec0110e35184e008861286ef00441bb409f8022027a2aac0110aa90b4600882d0864b0044192454980221522009c011002503be00880ee81870044061405b8022016a055c0110155024e00880928d7300448ba40578022015a028c01100a110ce12b873c83a300d40e840d38a5a1dda008c0110866034a281c33f065d03f62ef83f281f312f435840d381a603f407c850315490c1629d83048a07070450443058ae2442a07bc3fd0bc9034e069850301ee03e400880b9153d0aa62ec8a2304aa0aa2069c30501ee03e4069801101722822182c30514211a1e21786c08d0b0cfc1e1466b8bb218f2313c3a10ed514561c187dc8a230ff417e450b8a6a2392281c5150a160e7c069c6bd01a60c120d5c1ab0b6110ce07b80f901710c3629c89028613000c1b34303802e01ea17dc53b0c720a7e2cb8562810f1e8404387b883d7055c29c8138838b19140e24193851605f2041c5d9010504d629a83ba81a704d400080d2826b1cfc09a83150d72189c0bf8511061203dc07c83030a160c3417d819300220e043ae81eb0bbe1c5414f8a3b02de10b429786ed043a05c40f9898501321ab20f5c75d0a22140c07b83030a2a0bec54541938326034e00885110a0603dc28a80d3145d064e18a86b903260ecc54a4193862a1ae4288850301ee145418682fb035a19ac3ae80d305162aac0c9817d033a29a43fa89da832727ec3fa8a74826b002439f81eb0d0e064c28e8111026a27d20c9c3150d720c3417d81b10a2a189c3b081930b9e140c07b80f90606142c292812b02322a3c0c385a70d0a10cc36c8961016d2a3e3ae81ed1525064e00285110a2a0d9c0ab852b0232149428883090606064c187468783d61d8418682fb03621cfc00283150d72189c28883090a2a1a1c29583670a4a1a8418785d50cc51a1e0f5873f062a1ae43b08135061a0bec0d885150b9e1a1c28e811113eb07cc0088a928d0f189c28182fb0a4a232c35085e30db22a4c0c385a683d71cfc00283150d72189c0f5852b07060c6c1a2834713e9189e288850301ee0c0c28a82fb06ea15cc54741eb8a2a0c54288873f000a0d9c35c8309061a0bec34389bb0b9e14f40ab830f0a4a046409c800b0c4e07ac13246878a2a140c34383bb152b00441c046878a060c0c17d853d0b5616a429281870eba1a1c150910b0db12a4e288850301ee0c0c28a82fb0eba034c14f4a8f8eba2a2e06982a4934f14ac4d34a858bba07ca541c1cf02e129f631c868b14f70b7c1524a79898e109a53bc153042a29ce08c851d03e529be294856894cf0d3c2a94a638a7e43ba50ac5e305ba28522e6c52b02c21732054c477015114ce12a853313992986272816e84df14fc13746ad82de28ec23884e908b9123635686b1091a132451d477f88ba0bc2211c5e30cca2734385821d08460bf2332c665046611ec1fb47578d5a165452986ae8dbb1b741b584eb02dd1d561408a0e88ef11dc23e83f68d7f177486f8a230d4b11d4151466d85263cc22ddc52b0b7503ae074800701d5136e26d866d0d7e1dfc35242a7852e0a9a244c7570eaa12220e5c1cb0b59297e16c826894bb14c408b44d189a21ac252dc1cf15ad2966265842694af0afc0574a55857e143a529c41b0b3d0b4e16980d494a3051c54342d784ee0b5a527c1570ecd23de21c823711ee266a526ca0f0faa046408d8245049e0c92040c06b0101292e29483570acd292625f84e500ad05660d08159027129162f183fb0d8628ea520c3fb089e11341344a3b8bc60fe24fbc80713ed16861ea85a1155928e62608371096128de10a8247141d28d634e85f29467095c3204a31844e114412b87991453000c513c0ad013528961a38bf29447177412a853f0c811cee3ef873b0fa928864e7900b2026102c72d49cf9442273c72f4a21882210248164a1fa2be12ba50ec5b10b5a14d42e74a19816e285617181f6941f178c0f94a0d8bba178436b4a0b89964592503c30122c90da62eb821d03e60da40fa4075828201d400f4a058baa0fdc29689e68b3f17541fc41cd8ca6174429f8009026a04ac31c874f0b3e0ba40e681b09407055c29581188373055c29c846b037204e2500c03b07ae011c09049ff855e053c3c3827d0a52199a4fcc5210a3e0dfc1fc83fb098e27de238814c810715bc04149f3897e0fc43cf49ed897e11c4270805693cf0cbc198809f07f1135e197832d08e2135a4f1c393065927762048e5093b3102473b43238a4e0c8a4ebc04d017d) (q (ReplayFast.packedGroup 6 0x138e2718a3882b314e40ac48f38a4e23ca09ec5dd02791a0e15d8682928b13cc4a246a98ba61aa2576c6530ba2149c30482c111e5073629b81cd0271289e31e84eb0c7100ae1f0802b129d2576028861302c22972072c003000e0bf40728a268ea30cb429b8aed0ea2194c27f895d14dd1cfe585873e96cb2d9419d4b698c8218e43c58b0b09da2d9e23a805696cb023400b8124806700cc1cf4b6398ee06146424b6187aa16c25afc6c508b121f6103887c96bb06746ef4b5b833a3a125a3cb4717412d66586840b0822413a5abc40907092d560ec85ca814308d411b80a090fb080c7f748758766219233ec67d10ea21f466e4b53828e3f825a8c18519c52d3e6498185194128465088443087640ba5a6cf17046e3bba5a5ceb7046e3b025a4c3fd07d525260618948968f05046de42e985d20b6c34848d589d6235258bc2db002529a60e791529493292458b8a68968b0ba40094b41962630cc0a18c0a967f095c21984510e4a2cf650785e302de0bf458186410a6e1c2a59dc6c514f527f6270845d0a0a12c236ec25b0496014210dc21704360142048c4a715521d8c14e91850c0a27f434982e50ade024436e4b378ae6128c1bc467d83ba21d41038205192519ee33e867a966716d42bf4b318bb60fea597c07313120d7c2dd89a702ce00d401789c38502270a067c345019e25e2596c0510c26057c0894b1589fe15c458a46d7845a1b5a595c34512592ca611a896a964f0a140524b25869e1e6a591c26500a2074c3a74b21893e1bfa58fc53111a12c761ec847f88fe0d9a58dc34f0f59145619f8514962f05040a48e6095872b0c7168eff08123c52561cac31c4e104477b4a0582922812561c40b080e388a370c6e115852c561d7855696272fdc7dd81471f2529265dc8a4917592c467c983451f3129d65888a7518292c460a0814318b504565168114961f08142f94b0d9ce239e42038e6c90eb33ac43a8d0a8d071a0c2ca4b0b89fe143422b46818d021202584c05b06592c1e1c68056960b0d1418943218ae6181c4f1911107a60c82581c7df0c7a18ec29d872483af194c28d851f0ea215a40eb8168937b125c27f84fb13792bfe24b84ff09f605bc27489bc95f710742cf4af983f2283a48dc63d0c720b7c48d4af7860e242c28f851b121e075c2b44af58832015a397c03b0e5e00f2579c25523091b9e03e80c10dce02f2578caa915aa22d2307c51b0a46183a577c5190a42183a576c32f0ea20f6c35e44538ba2194c31e844b08a6015a575c51d15d30d1456486c095bf0eac1be4a63a2220e4c506c51b06f9211624d8aa480930f5c02446d783f2192a345c46d032116be368825b08b1169654f82e7016d168e11c81e286d714fc0a9824b02710b1612a8a62858728dc30942978b2e09ca0f8c0510c26058408b41a18bbe14d4894419f84ca0bd4112412d825a0b0c1748a770342014415b8a9f0256044a096c1f1033e14640968116833f07c41748a0d14ee067c36d891b0dae13f412a87c308d61f34333419f85861c9417482970d16067c42282c305d20a5c0cf829d1b150b0e1748a77058628340f881f50432087402881c903ee095436b85af022d0b0e1748a770342014445b82e914ee0684028821903ea0ba453b81a100a208642d185a50a3a177430e86d909f613fc27282c3025207ba161ca770342014410c873d022a16dc161839f01760de466541f185d229dc0e38051058a184c4168013141a07c412a812906d61b5c236851b0d2d0a5e14b8051035a29de1218a768e8f085400945af8a3616ba38cc50d0e8d0b2e2e782290b95016602c871905950b5e15a82d695b711fc331496f8ca6174447984c90c15239e295913a864b0b6408d811904f20c923aac47b12dd11f629b88e6864315cc35e8321093a0dfa13dc0a908fa09ec3aa45a98a7616a2367c51b0a320df41c089d10982169c2bc86cf0d1a12ba56cc5310236045c0fc813b117a0f2c342c3fd0d092b5e2ed83f907ee122c223805695ab12941c9838d0722105402b82b910b713b42788706857302fc05c82b90a250126024885a95a719142a94ad18496096c30945c5846e25aa07dc6c50ade03ec2ab85c513a12b3e1ec836c933b0d144ce4acd81720b7405e4acb8292041a564c42f14ff29fc18e40d78672035c18d4ac18742219255ec51d094a2af41fd4abf80c600ea55ec51d0a3612943bb83f8957705242bd4ab989460fe24b4c6ff07260e841bf83390a3625a20c3c4e3030e0cac19883d30a3a0ee455bc3f70916016a4ffc2af08f627fa55ac16f0eee28ea559c9ed01ca28c2315c2eb0c5516a6362856f0b5112462b9849080470f84011806c956302544494aaf85ea0c040d84a8ba2d2071c17a81b0945f28bc5458e1e955b0ba436c4aab88320cc420c8aa78a3a0fe20e5c1d903951e4e1ad91428e831b6c4ad86d885970b2c06a44818a361e4a144c289090244ca16ec2dd01d918ae27980e883a30f740e842338c5611d4275874104652a962ed844d07f52a867c78ebf047a3d4254fc2b505b6014233bc1e507da17bc33b4a9d882a015a487c51b0a3e243a54dc3d306d92a66049837e952f15c454ac3930a912a4e11e844301191dae20e876a951f0f4c02b4a8b8472453a53ad03502923e72534ce43028e3932526c345183929260a18bae89eb0d3c27a4a2f846a) (ReplayFast.packedGroup 6 0x1d1a469c37f0e22234a88fc8571ac12d9e11b8de2924f08dc11a8f0e8eef13845b346e589064472150c2a1017d18c631880be83fb1b9410281fd124d16962ed83f90eee2cc22adc55b0b49145651e85151259229620385f4909f279c57146ab8d56213c20c8a3a8e8f18dc45286408b37176c31e863b013614ec00382eb0b3629ac36d442b88561d1a882c49b017d43ee11282bf00812c26296841f22212b5e8828886941b176c56b849707f11c16031872e8c9b1c1444343a9875219321ebc3a106f5053620c8b09029a0b0439783e107ae2834196414d882a10640b7814d0dfe016c87d4b09894a2af40b78b090dfd399e195833107930f4c1e446b987a61ae21d5c3ab1ccd446e34484b0a23311e423982fc884f13ec27e8426a22f016c1bd5115955a0dfa555c48b1555444e2b8837d06fe0ea45564a9d8e3a02f2263c4c7153923162908aef118a1822887c16f05fa126c54e447580ae11d423d915481d3014c0038a1501d10b0620a8aac8423084435782c1114d439634e8dfa93a337dc2da8df49243146419748c585821aba3a0ca2d057b0af40c844f389e61d02387c3fb07ea175407341d993a20764872466f914e1424462436587b20d92159c5d51241031615984b70cde1c3c062510d87260ae2883c1d30ad9441629183f8a207146c1974af588e22bd287dc51b065943e65a88d2e8f1b073c3c6478b8f160e4c303837f00b61cfc19550f780b6278a59bcf0d1e121a7478845b980ae26042dc852906d92a9e20c8aa7130116e620c85b89303106444e49598506242a46ac98111aa256204fc331013e0cba1acc35900ad2a3e5838419166e2a3c19643218a5a0c82583c391160d43d60a18862a1e312cc24448fd87d623f44cd50e386b20cb25b4c3e316d12d06252876096272d0458990e302924032876cedd1796051c77c50eb824605dc08250dd822e11b486e4b1583ee0ad40f94afd89ca2c52419c723106621a20d5c6d903552ab624b8afc8aaf2ab42ab4f739ee60a4c7ac4aad955a1b642d582f913a1439e1ed839ea1cb274443d83010ef92816208831e92db28144b650e382822c4a86ed1690322074c2d550cf82a2054c0284fdf82a2054c297873d1a9308840284d458a3e202c31b4d17872e00f255bc32f14f20cb2403c7ad11fa17921e4c51d0a360f241db8807156e0fe21e4c51d0791201e403847900ad319635a89da94cf11ec17e489f8d4a18e23aec14322121c5e38b81068c1b041c09281f9045a283a288c42f0a210aa60a48a66851b14cc1f88a23055229ea07cc0f90012321207cccf701f2442407c8cf7113e437465040f9845a0a3467b8d390a52345c3ae823d1a8634e42948d17219e34bc07c8d07113e14740f981f7056a03fc28c860d0c7231948c28cd098cb29ec55e8d248c1b179c2c6c65b04550b1e141822a851b33dc163822d02860a322a8c1f9020d0a3609181970a3a146c28c83450d820ce42a98551085e0e84321828d0b66163431e85ab1a910b1e3068143101a328207cc2c701f23492163c2c71fbe0792163c60d18ca350207cc51d0a361464145829319a2351445a84a90e221a5c05e82c7099a03e41cf50cf8eba319443f8d408ebb31946a090cf1a5e146c6508407063e1d743ce50cf9972433c0018b80a1bb049c0bb9176a19f1474864c80907fa0fdc83bc42f11153f7e1038ca09f1f0ff43234c658bce227c28e834518ca34bc56485e70d82227a632cc6508123282632c5e7078e227a44ac1431f1d1d761c1848306fe3492306c8951a810a7e28d829e8b2f176c1fb83fb0a6e149c379847d0f0a194c20b85970eba0d842b1448d8bc207dc34b86930ade1832153c48d05820a9a52aca3b0faa295405e48b9957a0c12451c4a9017d1b8e37186e50be1227e44f8fdf114622e4632903f923a050481bc177024522e600088b89fbf002445c4f8f8a3a041c7a8c71702493196632852718b13aa628e85190f32095c754439d84fe2a7a06ac4dd01a900d601a839c9e3b0a4c6e64f1784f209fc507412984f204a20adc5230a36147c005815b0cb618f4513856908af11cc22b4ebf8a3e056c28d865b0aca148c1b581af061d26961d089a4904714bc4114eb78a3a146c4c04ea98d8a1e1c0a785a50c7139e611e893a9cd3201c23c8e678762015a722c417088e0fca717c573097930560a38a90903f147428c8207081622ac40f883496bb0e4c2f4464d875e015a2dcc399065503362a985510dca19342dc80cc8e3f147428d871f07d9134616384d091ff08dc47f4b5981960e6a4b2c56912ca158a4afc95f0ac52d2e5ae8db295fb122c02b47858ca611f431e82e50f09182e1028aca898b182c308847b15f909ce2e18272877311e43ae437389d20ee20b4c4c506e504a60e4812902d12a060fa832515092436295890d11c5180632985270a6e1d3c2b483df06cd0c661a2831915020cea2d2c6010d49136e17c85a481f3146c07c42fb8a360bea155c2ab09b523b629388ec81cb03945074b038bce2d62466c8cd1695114e29b845294eb03fc53a4ab98bb62c0a07dc53b01f5067e13b819e84f7178c13d4a4d869e293235fc2550d7d24162938904919b01fc4664a338bba28ca3e1c53f0f85286614c8a18884729dc21146f78a721bda534c27f14d111f62e8847c92df149c4b74a398bbe2ae24b0c52912c1))) (q (ReplayFast.packedGroup 6 0x2f940088725051a08b47a4806b12d63dda035cf5b00223dd40d7872504a200a451b82fd02de12fc2f1852b0a6e149403581c501ce021457184750d12452a0e2c0290a563dd4192821912ba332a035c16f043a453434186a2802306bc7ba8f5b02de00a47bf80111eee01ac7be81c51e922f947bb834f00161e6c75e41c597ca06d61a781c480d7178c297821d0f9a1f5434184c480232f947ad80291c7600440ab83691efa20047b385b703f244aa008cf7f1e92004429a8a09230100467ba80291eb614ac71d8be5035e0bf41fe8011064a23a475e40119eea00a45f28f7f1eb614ac71d8f4900d63df44008f670df228240d782fd07fa00440fc82150cc63de42fb81250d3a04ec7c08a6f06ae2522035cf5b06d200a601480a71eea06bc79a87fb055e00a42ed83f707fa01ac7bb83c71ece1f8c7be81b522a5029e0028f4880d706bc7ba87fb0bb60fdc1fe8b3100520abc79a85370b2e3df4102913d103a17d2014cbe500523ddc79a814922760aba014c7fb0a6e2f9415781dd1eea176c79a81af07ee0ff471d820310123d9c3f18415005221bc7a4800b1d7a029c0f1822d00d618ac32042af8ff63cd40d78f751eb60bf40b7828d1e921c9411682af22123dda157cf75035e1fec7ad8f3514623df446a82fd07fa14dc1578f6706be38ec10781070276202c53742af8ff63dd40d78f5b1e6a28c47be884f11aa0bf40b784bf0bb60c5471d827b01ce0bc4042820f15c611d41b18107055e04ec2b68b55005d1c960b782fd0fbe2cf427287250d8a2b8a518c8d51eea1fec7ad81af05fa05bc1fe87e31ece44cc2cbc5970de61a2423e484f82de0bf459f825714621e1c42748d59eea1fec7ad81af05fa05bc1468f3517ca235453f8ebc851b095414687de94ff06bc89748d584ae03923fdcf3511aa3dfc3fd8f6722ae3df448f8ebd00162b3a3fdcacf000a3cd446a8be514fe3df48b987fa94ff0d1c0d78f750baa29fa46acacf1e6a23548aa8f7d1eb638ec107912b9eea06bc17e8e3b07fa44aa8aacf75035e3d6c3f18f67000a3dd40d782fd07fa20245f24acf9e6a3d247bf9167159d454e0018ebca2670f1c7bb4acf97ca05040928a09835e3dd4116823d046e3af40728f5a936700140ab876b0c010e7629c81570aca26cc18741af835e00141ce41af873a002c75e81af085e2f94450c93b1c7506be1ce8005114208b4504839d085e2f940d7896111b63dda4b0cf5b1eea055c295800b023211b475e82391efe176c4738ebf044906be450822d073a3dd42ea9153088e06bc7bb86871ece107425c8acf078506be29f815703d6194c3008a6f035e1d3a450c22d14123d6c1ce8f3522aa3df4102896111423d9c1ce8f75000a44cc7bf8447089a332c07783570b7144ce1ce822d141244cc7ad5155914245628a9c22d14123d6c1ce8f7f226708e40058ebc94130e742178f75141e1f7c5048a77225a3ddc00288db17c944b60f58b1708d528267ba8a0f03f20e7479a88a11ece25847ba8a0f0bc600142948be5225a1e824b0cf77159623560028be491430e74217800511162f921cec39d1eee10bc46d916a8fcb45543d044ad901a38ea1cecf4922a63d9c2568f5b0fca3df41ce913c895b3d248a98f67073a12b429a8f7b06523d22256cf750a52178c3f284ad1e6a0c943d08219042a22842268af512c20d5c3ee83db07ba292c2b18161048201443ef8d8b142a0b6c02948a19eea14a43f2839d095a3cd4192842f231112b62948e3b1efa083c430810717ca04ec4c4807306be159c53783db04822bd4507844d12b10e7629487e51eea08b48bf8f5b0bc6283c58a87df095a1144226802d0a6e22848b2865b04561e8457a896106ae1f741ed83dd149605841ce9132895b08b47ba917f1eb6283c0fc85e3162a14a43f28f7d1efe256411e8ebd089e282428f85350f420ff420c84ad1ef2235428b8f8094133dd42f18529085e45d43d08af506ae28243ee51759eea08ac78b888d14dd454e7a48f7522ea45e47ad917f23061f947be91791eb63dd48c3845122a5461e7ba91791eb645fc3f28f7d0a5610bc8c38be5134e46264ac86dea30f0d1c8b9831ca2ff08dc11a8f7f08a23af28bcd17f22f2460e29a918186523dea8bcd17f0a561f94217917904821b7e19d86df024945fe3f28f7d045a38ec20891790a6e3dfc11e831d1d7a0d1c0018be4a2f31f947be8f75141e38ec20881f90bc614ac2929179101645928bdc1670b9a00ba8bcc52b12b20c7419f83470ad2059c5f247fb8ff63de28bacf350fca44a68948f7ca2e7104471d47e59eea175429391730fca3d9a8b9c42f111645aa8b7c185033a05f28b6c09d152545ae5f291678002362a8b2cb1514fa1f7a8aec8631eb545667b391578ed63dd2079c13b01e6188a8aac3fd03f2230a8a9d1431d7945464688ebca29f14bc468514581ce2b8a8a1c235227b22ac71d513b90c638ea89ac235226a049a88dc5d50de611f4300850509fa446c7225135832e0d1c04e858f003602241d0805501a244ce0298d8a84c3194c23e863d05ca264c130512f9c763d247ba87d1045a08d47ad82fd141e0ff4474512d87fa38ec0fc912b801622f475e4325941e0c943ea51299c761044107857d1ef1449e1a9886aa24b105c506435d874220ca1acc35d06b1438e8718af4a24714ec36282af08f6) (q (ReplayFast.packedGroup 6 0x5cc13746858ca608aa341c3470f35135e26b8bec8d0314b427b467b8d8a15bc0928123045a065c3c390e90b6118ae35e86088b8f176c28284fd096239122cdc5db1c8a1954340458d851620ea272c22d0249135e0008d9289a713943a344c78bba246c0fb44c5881238ca25fc2350fa112ee47d8be2896f0d1c1e544ad8866095c48d4475845a1b7a237c1f90f31119e3cc8257113e28ca1b1c451109d028623780a0859b178c15542cb8a520202156ca0f04fe1f7a155c1410e2e1f4213fcb15054a0bdc115422f97c207fe0008d86820f171c2b140eb927e16da008c0110012362a066c6530ba214fc12a800b0f86289c585845705f6257a053c53f0c7a289c0058b0b08ae135a040c43911f9016618e83fd10be041a008c0111c7601640668f8101023df420583eb08763af47bc869d0bee07e410387991eb502067a48081014e14c46c583691eb623440038ebc819b020402c80a70a6203341658f48819b02040538531027616dc52e81f902fe03347c080eb1efa09847bc40eb819a3e04053813b0dda3d6c1498474819b0204053813b0b6e07e452e801100b214c40668e3b0cd2053c7bd80eb1eee07fc7be840b0f3a0fac2fa84d308ce152c2fb8339096e0e8c45741ff810201640538531019a04ec52e814f01d63ddc7bd817f0b6e07e47a486150bce1bb47ad8f790b6a28f40f18383023e08c42c088c103ca276c25d82aa81d701cc1af8537137e159a066c0111c7601647a48be501d63de413f8f77055a3e040928123045a0d8c7bd853b019a3df4205869d106a17dc2f8842f040e190c8778f5a819b0164166801117ca3de47bb8f491c76029c30a8aa30bce05ec1b48f5b045e07940ff834f067610c406644758102029c2db86ed03f207947ad43639ef20d3c49642ad80b202040538531029e3dec5f280eb1ef209fc7bb8f49206e145213fcbe501d60d8c23a8f7d01d60d8c7c08f790d3a38ec008840b00b214dc2a18f49014e020455182ad024a048c1f5822d04fe10bc2fb85610c7a081c2ee8f5a88eb3e0402c8081014e14c42e888e303f208743848f5a86c73d2404080a70a620164165c14f15223dea075cf490276051c7bb80eb1f020ab67bc80a7010229740bf85b703f214c415682611ef90ab602c85370102029c2db81f90a6211b452e85d1043a26443a786531eb6074c5378051136a1b4431c822d03c503ae02c8f49028e3ddc0538081027629740bf85b703f238ec008853101d60ab47be840b07d60fb4269807d0bee03140be42ad829e1d3c3a883df03a60b2a13fc7dd07860e0c1fe858507d617dc2f882ad036e45c2075c081014e14c402c8f49029e03aa130c6950d3a0e0c48985f6814f09847be8f491e6a029c7bb814309590986008827f1d7a0984146c33f0f59098613f8ebd00220204296843b16920cba053c0a7010200444c483fd04c209fe00180a684c3179475e41bf8a6e174432986f303ae29bc17b827904fe289c31c82fb0d4619ec36d41af8ca6163202cc08100b200440d38f7e80b33cd47bf8f49037e3ddc0a18059000606ba0dfc1af00223dfc040898907fa0e120d7cf7f014e06bc0df8f7c839f10e446d41c5847a2d920dfc0110e6e38ea0d7c3691eb63d240e280811e9216dc0fc89de834f0e14342899a814f3d245f28f35028238ec4068f7d014e45720a5c43d1cf1029e0148f4881033d240088f670102029c0a58e3b034e3df43749152834f004420481a70a5e059c29b86530ad20cfc18e41a78f5e3dda0a5cf671e6a44a400885d1034e3d6c71d82030812078c1e3822d0295069e2f380111c76069c11682571d7a1ebc21d8f77113614dc32986de834f004471d84090ba20f1c0a5cf770a6e194c3dd863c814f3dfc7b3801116ae38ea040cf6717ca0204404408983f22182040c011081238ea02cca871d7900a60a081250dae2182008c059014e004401480810a6202248a840eb833a3dea040c059014e3d9c0408f77068a38ec07583131ef903ae014852f0022022475e88d1005102260018058810300a402c8f75051a176c00881dd035e001429b8f4900063af425f82611ef901667ba828d0bb600440ee8029035e03ac29f800b1d7a016471d80870fc63df410388ab045a18f43208577034e0a8c3158080810f14fc2ed85310a4a055c75f85b708da1dac1124059835e0a347ba85db01d614fc0058ebd17ca3d9c1a381cf037638ec04e80871eee004404e834721c225e436081e7077a110445d801b0112052c02c4087845a18f432081bf0c56021a0e7cf75035e0a34075801103ba00a40ab911b1efa258489e40eb97ca3d241b180eb1d7a004458f802881d70a340148be506c63dd471d8011035e1f8c7be847501d608b445540eb844e10543f18b31098a16dc45381cf068605c431d82f7050a1394075809a898b2cc411380ad0e1628a4273859a88eb00441468f751c7606bc3f18f7d040e089c1fe8b310bb600b46a284e508e90d8e71d8f4906c63af47b39135002112fe8a1801086c70d8c7b344758d122b8a1b1cf75051a089c1fe8808855f14ac378406b934e26244e1806a851b459c0088f7f17ca0a347a4800b1d7a08e422188a0851b2f940088f7f046e0a3475e844316c90a360038d8a838b04ec5444011a2ce0042035c16700e60d7c597805d098e0f7401740119eea06bc7ad82fd02de) (ReplayFast.packedGroup 6 0x2b32529c48f14a52d8627d80cb091e2b32168c5e105a1006604e801896ab000460e4b4981220042597c00118bd2c360a78d3c95c7050c8754acf8002308a551c00117712a660008c4094ff001c7834a318a6a14924ffc96508f62ada3a7c4bd136a1d3a4eccb0d1606102483749d793b241b2449c20f10c10226044864f000203e481f8995000e2f32044c64f1126000407c8089113740fc41e408981f21d8c044889a9343250c028497f865231124b0c0071de9226e0fc87831885225614e876301b218d415f917c912703e40084885887210ec780483d8002307a40bc52706be1d423e2c0031ae51a463488d728ddb1074554464f81f2193c358c66b1ab11a5e19f84bc89130f14244448d880e1c7a048ca6b094e024414e82a70919193e07c80111b8e193c3b1469180062e62328cc4310ce311a2a1c56f0d8a14ec5b085a889e31b142ec856f110a130e34884c30d6112fe2b78768897b14dc32843e580ca1df2168c97f03e9077e27483ba81f31c5416880f903be0f947e98f3710ca21d41d08fd71faa06748ad43e587ca077c48982d101f2112c7dc8f3710ca00041d0858f17f5112e294835b13c50f9616880f919c50d661a7886a85a303e41ac844b07ca12f425488b5000e0e4c43282d1074200042788ef7097e30c2278c58f132a2f3a25ec3e50952219445a82d106b2112c07c82b901b2265465a444b86b203e41f28865116a12a449182d10896413c1c98d02889712a443288b505a2248c1d0858f000230821f2c71501f240fc37643598e2a077e0ef80f907ca363443288b507420e4c6ec858f06b22e6a1f2cd8d012a37221acc003132a35d20efc0f903be219445a84a905a232020efc0f90e2a363207cc0f906b2219445a83a10726077c22588751246001c1f28fa51f7a24dc76443e580020f944ca84918b1e2f12225c1df01f20d6445a83931b3e077c2258491132a35aa248c1df06b202546ce444b86b2077c43283a10006163c5c843e58b1e2fd20efc0f906b222d41c9886507420f9443a8923000e077c22584910ffa213471144919df624dc84e444b8ffa3baa0efc007124621d443283a10ae6163c8708001089626545e98bd5030a067449a812703be05f2225cc271792308c46c887f11350f9645a839310ca0e8404a83e508961ff46b8444b8ae6438422589951af235dc40b880f11d1112e3fe8d6e87cb22d41c7839300060f9481f8b9687cb025443283a10b1e43841f2844b173e2e7440b82291745112e43283a10b1e12a41dd84f1017e2e845cf828b22dd0f962c78b9486b303e42b9835907ca112c4058f3288970d64719835907ca00043fa8bdc87cb360c1acc0f90ae6112c40580f9089615cc30c84bd07260dfc24e8607074212441f2811d0a861e2c006835906561ef444783bb13fe365a2a1c57301f2112c0018093171e135e6c888911b1d112e07c8697089600045f184d71ed622447b644d7889600045f1844b1c721c9c7b787650452120c3ce8f7088970004225903f1786135c21d86c117d1135e2a18573178610ec41e84d70f8a224a41ec8d90f1228c2225c0010ae6112c4ce80d6889700044898573089620745f08bab0cd7080c49a444b8ae620ec5d589a317e2112c12b85370cb219aa34bcd8901f215cc34b8d93107a000c6b489951b0e25846c78143150e22540a78d9691272fb45f4822917dd1a5e35d8d8f0d2e35a4001883d9342035a34bc43b11b21e246cb86f31b2903e607c8697107a21d4491800719ba33a449b8caa90df001c655483d81f2330a3ddc6430c751a5e63b80f9912603e434b8865116a21d44918383000e0e842b987bb0bb200b4437883d030a1ff465d8a3d196d20f669c883d197121be68286bb1a111eee3fe880f197d1a5e449869700023244663886f16e11a5e2f080f9112615cc0008b7102822a4466987690f76333a07cc89301f2248c25488b50d2e0ae406880d919fe32c411a843b011d1a5e07c88b5070621941d084a91126438449182b901b2275c34b8879063d275e6828995196d248e2548865053a275a044c0890ec51a5e2b98697124503e66648c910ae610244d18cd701f20f1c66740f98ae6261437980f910ce3352518cbf10de62fba449cc75012a31ec4ca90eb18e605040018b6a812b12a44328573012a178414e889309de1a62449d185053a224c05f40958952461414e8095017d28261a78868940f00045fa480f8872203a4edc0071da5270e723879d1f7d1f161d987c492c308a4012850a92930e843fe493f9d52053a489c57312260df41c0849d0561244e1d883ab0562124247ec9171bf923a66be86f31afd23565488efc90170e4c303880b06fd22be0908a0700d922860038f0090bf217c682489f9a2a261468e489b98561bcc614485f9a1a1bcc685484f8bd20ecc07d483b8ae620761a380d689d713ac37e467b8a7619ea405c0470e5d024e1c9860706fe14a4049832c8ff7081408447c3830a050c08246198f86146430c83931532181a3e1c5190c32444430387951cd11c9e0ce88fa8d2f15cc38885210a6e234c1cf86970d1e13ec16f872687e7113407383f28f77050c7a88aca8e4b3d0429f8f2e8e2f0e0c51e46f19e9a14f47c646ed97ce1b6e0008d8c8daf14a42e886d684d7198c135828303e51b5e32980a68d130ff44614173800a0a9417b82f905b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c16e83d511d6243a346c001180d05ce3f481728be700246d141738be63d0412a853f0bba05cc54281f7001215cc71786bf0d1a1b1c1c08711077505ce12a85dd162a05cc0fb45f38be628cc3f48720946702542ee800b0a7e095409e8009098e2da458a870b050608ac069852d066244441ba82b88fd317cc3f48fd31c9a10e441a8fe30a5a33944f1800b067e1eb476747e9800a00240058b91164a35aa390c0091b5917ce2c680091b05163625290e91cce002c51d816f14aa2a0456a8295015e0dec2748acc88cf16cc2d643e783f2190c2f940b388121fa4375409f8166027c7d38fc70b1a3f142338fb7068a266c7e7853b0d821fac2178ecb0866095c519828b0f0e1acc7e8867907ce0c72233cfc50e423f3c7248fa708ce14b44038a079d9620ce0038da088cf14ec7e48fcd0dd23b2c49f84671fa11c867248737010214b47e6458d9f2a3f1c2c68fcf1c920d8c76588a90e4116367ca8fc712ee1c8204fc09f0b1a3eac4198f9086bb0d3c1ae48338ae2367440783b300023ecc5fa853b069e20ca2c6c58d013e2c447218571140e203c7d04a078a761a047cf8f9b0dd23b1449f8fa308cf1a7423347b18a5a02022c6c09f0b1a1ec42b88da51c9a255c7dd47b18ae2033c2b88d9f07662cfc0008bf68b1b15c440785710b1a1a0407c87b11aa2395c7278e530bd22d7434e8383169e16123d8c5711efe2d744b487b1140d3dfe63b8ceb0f621d922c6cdad16ba33b2233c4330b1a119a4d2c43b0ffa26941f74217848e085a04fc09f1efe3eac7d283450ae2035a7bfcd9d1e732d7466e4a518ae220e42d291251559027e04f8fd30ae23aa479c409f813e3e5c2b88a5096a700046cd4a519d523cba288c3450a221b0244cc0011b3d027e04f889914a12cfe1a789771f8214ec4194a519b063ccc377c6ef0bd1027e44c809f0002360a04fc8991e6e03e42b88a510eca17a41d98497071a0b0417e8a0d0aae146404f4a518ae22e441a78147167e2b4c5288dac967f15c44bb8a0694a314ec1aec35d0671281e6d586811b5922662b88ea91132033c7dc48998ae23aa444c8bfb13b700046d148998ae23aa407c8fdd062a368c2f48b5d000e0e0c7668fd521f2294434a8fdb11320c12059cb3f016640da390cbf901ef00046d040b381663ce40598f3d01662cfc7c08f7f01ee000439040f780024452059cb3f1f02281c07b89db01663eec5fe8347063a102472640b38166276e0008da481672ff47f08da5033a049c11680b303ee17747f2800716a502ce0ce828b02fa05fc672839312d202cc01f40f781ee276a88dced3000e36a24edc9db18023d9e0008da893b70d3c6d487ad13b503de88d80f700023d9c3f58a91028e001c5e2511b81ee1c860ae819d0e42367c3f58bff800635aa390c16d03762e441a7872081ef445460a800117fe00040ce915b07422dcc0038a6301ee2f1288ac19d222a000c6b58da70876456c1f583a107fa298c63b511597220d3c4358da69f032cfc7c090379f8e3f2c81b8da0a1df00045fc5037800230545fc4f819f022cfc81b90ef140f3eac7d78d9d033a1c8c50350ef894a05bc21790ef222a36943608d9ea22b12940b7842f14762b54886c72b06f543be2528a3b07fa43a48778fbb000220245fe50efa1d212940b7842f00021b047b350e9894a28ec0b784710832427656a8f7aa06f3f5c6d18fd3000230545fd4e67872605347338a629f033e0459f4f8d86761446288831c9f03360c00080071f0230047f08ed3069e051c1e58e509f033ce40008f7f982a2f7259fcf911f2a3cbc59f8f7c96232c447c9831d0812390a7becd9b1f2e3e64000800717e62c6c7624b3f9f3212940b7842f167e366a7bdc3ab06f52cfe00088db17e523ae2f18451167e0fea1ccc39911d53de646c8f049eef102c10388c29eeb081c72e4b4d8812392202cc14300b1245648a8b4d1dc13dc67f78fe3182a300a7b3cb1315223ef27adcecb1eb63b7a57bcaf70ad23c5c02840f3867e03ca7adc2ab1799085e10b81f296a72d4c7678c151da52d4e11e88d916a604927a8cc4b0ea631127a4c8d919d13c9e7de88d91d9103ce11e80f3150d3b0e1498ec29e373c9c78d8bd50c163b4a79ac15f022d3af606f80be94c328f4706494d929a298436a4ea9894a2ad2734d0651cde219c8304e458626397271dc2031c492b6e56d85649b17080c72e4d459d96022476f464f9b6a193c6d0427f84fe07ca69cc16f228a0bf2665c29312e9317e11b89c697df0a4c8804a8382322a0c08d4a5b8232296c08d4be99d9e24dc7f04be588be09a2462c5db118a0fda30dc61b0be529f62918a7c873b00141ce466f8a6219ba547c415151d2d9620a91148f0b14dc3c2490d8ba224323a8c5d10ea12a0627d8b6493b30c544ec43f38bb60fca256c5dd095923162ec91228b2f165c59844678bba119a355c5191189056e125815a8b371774540426d8a7e09b226dc2f709b50bee29182fa89e7105c2cd42a7854e1aaa215c42b0fa913361c6833085d70bac2794211899a084255cc4a522190a7e29a829e8067133c0194aab957205ba1b1c9ed06c51936252864c92470e4455548e38bb6391239fc3f10e7d0dce1e983728def14ac37b409592460252044c0ff01111d4629588e28b5f149c3a8426d85ee16ba050c26d01412d962478a3b0996) (ReplayFast.packedGroup 6 0x7740468009013e17ac21d87890f522fcc60188d9033a3014424c5370ca643cc26345eb8f522f12046c717012a0774764843b00123e4c04f8f271f823b245fb8e470a6e027441a808d1f7e08b42f547178e2e00244248fa91f2e24dc76648498f522fd45f98937178920c643283a10b1d1ea61a3875f0fe638723afc3470f591c7e1498a1a8e2f3b247d2893700123e4a35cc16b000e367c6d18b910fea35420b9c35715e905ae0b9816b1f9517ce221875e89db1144598417382d605cc00841e18e7e117427680b882e717cc0b9816b1f4e178c04881e11f2a027c35c8fcf0aea00b235cc8d9140d17ce0b58fc501ee05ac5fc81731f4e17cc765843b002236840048f95013e1ae47e686e91c911ae67658e49013a0234116823d230a3f3c29b85eb8ca6131a0b9c16b02e63e542f585f382d620ca2f5c9371d9507860b58173801236820b5c17303c205ac7d785eb0be63fcc5788f3c8be70a4c2f585f30d723fba2f9c52d083a444467445eb800a17cc7eb87171fe615cc67486070742223c7f885eb0a52002c3fe8f1a8e2f3fbc14986b9a1fa39422f9cce90a5a278c19f8fd70f5a002c769447d883e108435e845387561274480416b82d6078423e876b08a617cc29689e3067e1eb42968393135614e4460842f087229642e886530f0a101437f445383c2114c0b5847d0ed6338c4d58cef052645240f2822d03f21b5c6768439070a252c40783fd0c86183a23ec16b0a5a07843b586b92222278c1fe833f0be60fb4241847c8d7331dc671800519ca2dcc1a787ad10dd05ae229816b19ce0e4c7f486b91fda22d479d46b9852627ec0f2416b82d6114c0f087170a521ae42b989850e3e112c48980928e3f33ac67185730f520a2c38f880f1ca91ae635c8831001221f46d748318a52278c19f8fd90f5a002c76a471782d6114c0f088310ae61c5c1c98607116a0dfc3de880b10911c5e67587a90516232c38f8e4d169e1c5c719471f8ae6081c20587370e3e17ac67648cb9e6e2d447e987178e2e22d2418c4531062078243ec29321fa00246a8416b88a605ac7f48e4f040e079479d829315e23fb20b5c45303c205ac2948539000a232c35c8393089600244c089e322220d5c16085b902421bfc274864d115e098a35ccceb0d721ea687e8c9282d7114c0f087a9072605ac418c009106236aa3d4c4530f5239347298b4f0b6a0b747198af11cad1ea638a8ceb21fa1ae61498cee8d1b197c4af445382e6114c0f0425f84be1b5a23ed1210dfd114e0048d9c85bb1a742c041e182e607847ce8faf01f23fcc149876f223507860f082dd08a614b423e8fa30ae626147d0880f0e2a3e5a23ec52d0bce19a466d83930896444425c84211f2e230421784391b363e8447a83ab0f0a1bfa229c2dd03c23cbc40b8f7c85bb05cc0f082dd0d1a0674296847d19860e4c4f1911109720cfc1ab84211efe3d24093822d08a511f616e819d03c214b440b812710fa08dc22589e322220d5c21086bd1642016c35c847d0f5121f649b87e919551a36798852d19ba278c88883570d7a0ec46ce42dd813e24dc16e8ed1000e369a16ec09f05ba000449b800717d20d645e242dd813e24dc5ff8da506b22e420f0c17303c23e743468fae83c307840b982dd1f223e7c721852921fa0a4c7d18f2f0ae62bc44c28f970e6e3e8216ec1e102e60b7407c887d120e395c10381e3046a3b640038dae920f0a4c49b88d7052643f40038d5090fb03e47fb8293126e235c0038daa85bb14a47988cdd0896278c19f8357067236741d082dc83c3027c0f08f9d0d1b394443e80f90e123fca0f0c1e1013e1a347218f971f3e43f441a879d051610ec2418f2f1d8a1dd46cd468d83c2027c07c868d1492395c7ee879d0dd243f47a184831b5e241c76c4a49852624dc46b800312562924548468d9fee0a4c49b88d700063dc20f0c09f03c2390c7cf90fd05263e8c5788f2e83c303e40f08fe71522051c3468dae83c30674149893703c2176c46b845107f6120c2528f3f0dea3cea46bce1d21fa3b520f0c8d71622393c7f5820703c12c4687e8e4d18ca395246bcfe31fd231947fa4817894a2bea1f3c40b11ad0f5654283e7098d0b761d8871a84ff09fc0fb417382e6205c16e83d50a52330c79b89e3067e1eb40058eb494b3002c76b4173902e00140b9852914b2112c4f1800906ae2c4252cc817001231da40bc2dd03ba027c294881714b214dc46f87bf1d9e278c19f8f7f9e6e1eb475a4a5985ba077404f8529102e29644f1833f1e933cdc4cd8f4094b3205c6614a33867e278a40bc1dd013e0b7404a8a330f7e205c76785290726112c4f19111001a0d5c1d886bd0e36296450043b187622c82767c8171d9e324a40bc5370a520d7c039881712ca196455b4ecf8f7e177429b8ce316e632ac04e843b011a20d41168ceb16d307dc59fc65312351efe29b84ad0f3210cc32d86530f7d28ce0ee809f0a520b743d48a330ee2112c4f1833f06ae2cfc4cd8fd6967f2c440038b3f1f2e1eb47624b3f91b2266c7664b118732015c24f896894670b740ee809f0f521fa466d8f4919551fa60038c768f5314a47ed8ced13c60cfc3d68ed7000e36b2390c09d0f510b7616e8e6719850f560ee8173013d0b7673381dd1d521294874858d147605bc57d8a55013e106456a8295015e0dec05c84e90776)) (q (ReplayFast.packedGroup 6 0x212c1f48dda915f38048708ddc8c7f2e5c4bc8b9c80b7112c02d8b991bce18fc6f988571ab118fe51f8a430cd2276c6f6800b1ae61ff421d87ad0bca0e941d183ef069a43c202dc44b00b62e6c2778dff10ae356a277c9ab1bee034e4488df480b7112c02d84ef0c7e15c4069463fa23e3852277c9db0642321a02dc44b0a5a04fc2c384ef0c7e22bc02d8e0f1e3a1adc6af405b909a22446ae805b18e122be29688af01023832457c52d109a02046b2463f8c7e1eb45198b6a81a7034c402880f0e4b002c6bf463f80162e32277c5d30952219445a83210ae62d8c38883bb0706042427782030d1e1a6c4b98d5e8c17080c37345a58ca617543048aed0ead097e55e80c680b7194c293853f0ba21c944f1825f0842016c202425f8ba2097c39289070dfd13265d980cf1771112e22585a48107020c2648eb68b4b37bc102863e89af14a42d2444b827e112c26b871515ae182c3fd88ae95af2e8c6f087fb868e1294404831b07fa0e0c56b44d7889604fc26b8adb0c161fec4108dfe8ff71fe4457460b9042379226bc4d7040a24d226bc8b507062e8c1f48de0889704fc225871513ba1f3c26b88211919135e3848e18889704fc26b87fb15b6081430587091c12112c6464adb9c322b263e787088ff722d41c98b630ff6322226bc4d7174622be4108ba689af22d41c98b6a827f04fc6c342638a464322090c8af04c6048209fc011171e04fc6ca84d71b3236448a48547001608b409d81491ad2363c11c81cd1b2d135e4d584d6827f04fc3fd40c78a7a031a024c393007a012430346198a3e1862553d0c9035e0d145ce4a6b97ce0d1c7b44a5998a60d1c8474a4998c20d1c84d4a258ae2024a503c4470c0127ee296841d222127761c984a5157a193455390f70dfd112e2258529156e44441ab839922c5276e29e892e856714e415948c98a7a23224dec007106525f6030877c92e706142c2496d820a25b408442b9901e347206cc0d90571246621c843b197d1ece04e87b2920f1cfc3c24805887620143fe4903888625f43cd48f595b6159a46bc5d113e61e12465c54720a51a36293868c915b143432c835b86b6257a44cc439129521f61a283471881017e05f805f0171216e5058a3a8b1b178c2c6800b10651fa62c3808c8f6f065c09347258a5a22744aa8aed0d5d1c3e2da87b68d73110c456462b871e2b7a2d2c5db0f4210540778b31093616e4248c397120503be226817301dd11d625285a4866f12943e488870e220eec42d84e915721c3a0b5c5370acd03de29685d10caa18aa046c0f71b5205ac07b808d1f963ef423a8f671e7a33a460084a5068e2cc4552842f088e0ac41bd83a1066d11d67de8ff11ece300400383470f363b4a0d7cac9067503de04680f708ea12447658da1035e43bc1a3801112e629aa0d7c6b91f4e00247ca809f033a23640d78fce8d7324dc0048f948923124404680f708ea1ae4392866d1b051c966b58d9d126e00146cd46b9892203dc04686b91b06129451d83fd10122e4235cc491011a03dc23a8d83094a1c5443e86b90bb62cc41fc83d7885e0f5a35ccd6b1b5a1c7c6ce449180021242280ca3b0a0205ba248c08d01ee124435c866d894a05bc2178a3b07af0ff418f833d07060f5a248c08d08ea03dc24880011e621c547a1866d0fd21c942ed8f408e4b1c547a187e91132120c75a89371e82452433c822d0d662f7439290770c8122661fc83fd063a0d1c5ee47e98d6a19e424187e90a460e041d0870d1d6912460008490906712941fc83fb08e2117427489bc89230234252871508ea03dc43e849117ea3b1c1a3879b10663eca248c08d08ea03dc14980090922232c2ed889891973b5c49b8fa09133023407b84750526002424884a507f20fec1fe842f08e222643608aa5119623d446b8937144a0c7247ac4a516822af452986530756015c1bd83d912c9232e5f48f988923232c29187c907421c3424848cb894a1fa63f48a1b123122666028e55068e0c7440083fd0b3e3fd243ec4a51db2301c1a3879b1ff220ce2ed87e9a2c20fe223ac0031066023423a80070fd2360c252816f085e113c22482b122191ae65ee84ed868e3e3223ac0f7011a11d40038d830e2a12942768d9d1b5e0a4c6cd91011b5911d60048d83172212941a38d51100236ac8b0859e81ef02340b580f71f6e3b2423a81dd1b3e00247c9809f11b206747e08f330a6e2af42528a3b02de2a942388cdf05620dec1d0859288eb1c547d28fc31b3e0a4c7998cdf094a391c87e8fbf14a6167c20b83ab14360dec7e0838b954a0ac207bc16b000e367a046c08d1ece02344ed86b9011a05ac1c5889903ba001404f88f501ee10ec3c488cb10fa241c29b8b53000236ac293865308ea131a483c0011b59232e07c80951e5d21f600088d91b350e2e35c808d02d621f446589071d8e10ec1c583ea920f23d44ca8b5291eb00046b548cb9d923e9449b8f9290fb0014046421b8436192a15cc8b509520ae235cc003011b05ac0468fbd1fae1ae476989dd0bc913161b3895e811b05ac04686b91e663cdc75a84c50bc902360b5808d1f6e21be7e287a99b42001c7658b4d0bc902360b586b9011a368c38bcd9f1ad617ae2f284091aa1023638b809503ba023476680091f2e027c0ce88d91fb606be29b85dd024e08b454284c7162a06ba046c717012a) (q (ReplayFast.packedGroup 6 0x15c4754405b82b2012402d81870292368c0058d6b011a10ec0668da5000a236c5c841878092360c024805b011a178c12f8da082b3012402d81871b46178c6cf90c902b1061e024800b0e2d05660028b90829301246d080491b4636b40a4804900b617b46d58439106a35420a4c08d0093016c0248187139a14cc12a87df055209ec14c814900b601240c382a904aa1f7c13d829905e62acc540855b0a6611342238057058a0564028821b031a3c5c32d85eb10a205a401f8c7e858b061c024805b139a0aa4002855b03f20b12179c05b0092061c12a87df04f60a64154855b139a07e400282f3058b2e645658de88553012402d85e3030e001412a827b01222734559853f0a661f7c48d82830456194c32182c5055109ee02d8049030e09ec12a85330fbe2734898826f0276154213dc58d0091061e02d8049030e0c34048827b0c92178c8648005173119266eb827b8bc6097c252894d02de28ec00583fd08e2078441986ad000a0dec13d8383006e0c7c6f18de51ae2377c6ee8d57172e1ad40c28720861b061c02d80490bc600145c790c91b11061e02d8049061a178c0c3825f041b1dac6f58def030a08320c3c01100b60124186857118ea20e43038393156a2d940c346238122163638a8010861b163402d80490bc6188c2ba830d0ed637ac6f68df31bd237bc0c2863f8b6a0b72311c05b00922d242c6c05b0092399c63a8e670b19052617e8aab0506052438545eb950229122afc2fd0e162aaa179c76b04aa14cc4e6853d0bc600b4294815904560bcc78b865b0b321592162c9cd0e2a14fc2528a81154a0b145668e6714ad156e12a87df0c9214cc4e685e304be031c1528b3b034a288c86f855b04dd10b61268243025e09cc02842c582de28ec2388a81139a095426386030859012602482c51bcd012602482c5000a18fc5cc42c58092016c16285eb0a7a15c42af8dfd0bba095400281f3173607e45658df5064637ec4008d5a8abf188c2af46859bf637dc4338d5a8c470d1c3cd86228bd70b1402d85eb1bfa14fc12a85dd000a2a1458a8b9b03f2363457984c705062b2c3428df48bd70b142f58623801635d22f5c2c500921e6c1a3855f800a2e6a162c049058a15c44d2855f0bd6179c005805b1afe0c140128c728bd7002c47480051aee35e455d8b8c8abf10e4445800b000a2e322a5c29900a10b16024805b058a152c29f8255098e09543218a8503f2001400588a50abe2e346be8acb0ca635da2a5c0490abe1c9421c83850812222c2a5455f8bca1eb420483470a9700145c542c58092016c04a8005171e1fd46a74223801635f2024c2230092375a111c0491bb2012402d82231bc609542ee853f0589088e11189a5120d088e02d8907044637946ef84390ea62014116851f0a460b160fb8ddd05162152111c0951b1105260ac80508093001402440d38a96188a024c04900b6088c0a480cd01a50a2621782c48293016c02482230a7a2e6c6fe8df7030a151c09d8149021237d40fc8529001635d4481822d0bd62152111c0491bce01241118b9b1bf237fc02d8df7112237d429c82891bfa095436b8dfb0d3a0f52144c5290a7237dc2a3813b001635d4221879b12f6252a111c57300b6178418680d39bee034c5cd4049800a01220adc0811be1012602d828900921ac43e780cd8bba0954294802d02b605640668a8503ee2c5454f805104de0b7c51190df0446157c47085ac8d630a240248df105961f3a024c05b0d62177412a81f303f2042402d857102fe2d8c0248393107209bc4a7803c8d6315c43588a25191614a440287fa8d6315c44a4800b1356201435849ab830a381c4258ba4929338045cf81cf1c1922be2b8845506fa2bf41c685568bdb175c29680c68513016c14485dd0bda1f3c016857515e60042154cde905522e623e7cde91bd622445cc45ed80b609542ee85ed0a5200b40668a8503f214fc477800b0a0635e46c08d7d030a09822f6c00b0a0635dc6bc88911719140e21d83eb100a0ff428d85030f590a263e78df1115e14a45cc85390872266c19f8deb0a8e04ec00b80150ad217b4005828905de116c3c748af9bd2073c5cc47cf8f9e002c6bf87fd0bca0e841fe8a6319151f3e16587ce8ff70e141fe800b222231ca3e7c38507fa002c358879b100a0cfc88146b19aee073c5c645eb851607ba02dc05b1b3a016c6d0805b011a15c40058d6b0d62367c2f58da30e2a36bc1498a1b1b5a11d46c146b180b61ac463b89dd1b051ac602d800b1ad602342b88da318ee252430340838d8a177c04183f889d710ec21c8f0e8783106425183c109d62a3a09fc7cf0211016e002805b1b8e04fc02d8b950d6222bc3fd8dc4915f277463d46b180b63724457899f0d6122be02d8dc9172a1ac419f834f1b9614a44f18c7a8d631eb40058d6e8c1715c440e44ef8d3a25ca225cc29184a30b43388bb085e71b74179805080b7112c02d813f0d62175438a8abd1682205c25285250b3e0ff445782630c16355a02dc44b027e016c2778b991bce375c31fc34713820c72277c63f173637642778dff052620748a4851f045a21546fb463f8c7e22bc4d5851f13b60a4c8a486b7045a357c42ac1850a8e05f409d885493b737941a387f31acd26ae402881d120f002c6b848af974e0a4c35b8b8a8c7f26ac43288b507420e0c31f88af030a) (ReplayFast.packedGroup 6 0x11f42338c8d163e2afa233c5710a920e0c149897502ee119c63890fd1911119e1498975032e0ecc3b2848311a219e446986b308ce160a23ecd27193624ac695445381ee036468f8c991256346a1c8d09f1256428215cd093211e24ac73f40f788fa0ae407b8d011c5e15cc2f3811d198e15243ca8d0718f60e4443a84531a1218541ac885e88fb03dc15c847d198e343c63d8817000e340c6578b1b1a0a12a468685bf0be63422254c95b051a16ba23ecd0101ef0ae407b86b088a72194717887508fa0eac3c9854081ef1dac18885731c5e15243ca8383072212a46688c75199a11f422981a7160e335c07b879312b61a6c6678b3319a512a62b985d310ca12a41d08afb15e2185411b8c5f12d61c7443986990516079a34cc699128a02ea439c587097e21ca578c865074238bc2e98af1046a25ac5798afd0a6e1ff469a4afd926e34ea578caf11916001c65f4af190ca0e842b9895b130a2bc40ce915b13ee320a57dc8d30ffa34ba579c4bf16192bc665d8007190d234e65c800719091ac615c876b05720c444698af115be001c3588c8c95e3201c49b8d3095bf33043468cba91a7256c31487650b7e120c666911d19ad18a664581a7190116fe2b88549071a0e443b283b3093e2c1c35e85770f261aac457431198fe3484003880719650ae615c80d919fe0c4438a8d108623174c6888573038631f46648875116a12a468c85bf11a60674188868f0c1218a468e42b981b233fc06c8adf05712bb62b8853510452b7e63e8d11199212940038765196224dc68c4adb9bca2b5e0038f028573036468f8d13052634440788d190ae2256c15c4abf800e330255dcf2d000e386a511cf19000e37fa06cca2301b214ac2978b6d170a2c145bf4a2381b21474864852f0a360d1c18e881d10f234824fbc007196d18d622888ec81b318d45bd863501b2326c40081fb1a4d23b62ea84cd07f518d606c863516ee2dac5b884a5000e1d945b78937170518d652180d883f7175486440d981b22df406c81fb16f62db42048573063a0e141a28b87130a2dfa06cc1fb01b234842b98a2281b307ec4fb80d90fea325a06cc3470fe626546478c7101b232420fdc6351a0618d40fd8c9d1a4223b45be4ab5800e2f3a476c8011a6e34cc1498c8111da2ad469a48ed862a256c2e88d31033a1c8c0938d2d045a23cc47685370ea92ad650d886d800e32d231ac63510da325a4fbc3470fe6326a31ac635132a2dbc0038b6a8c6b0d1c3f9899518e2001c64741fb83f207ec66389f703c907ee0fd8d0303f21c2469b41fb83f618d4436c40910122dda31acc9703f707e44ca886d156a07ec14582931712330440086350442352a55ac709191921b63848ca68c4f049c313833c856f0c0415b886c9567000c6b84aab874235bc3868dd2953f23446b44a95824a08dc6cb4a8f894a1d92540c5710d4129f665b8b6f182a32ea52fc451044e1c2c31d4a4384c6207251fc5db055d289682d90530dea415a511c81d16f9276e40e8b9a89a713f427084d290370f7c2b247f78ae21fda305cba50c16206a4e0cba31c320a4c40e80f10ae238424d5d07f1bae25ac0008c2e8cef0a4c33b44c38d96130a4a7cacf1b95253654c8de89293413400388051dd5240e08e89030245245678f8bd91e52449c79249038d4e43b2470c613022d153e2da854e90ab176442a48cd829e4232456c14f2129229611689ac90ab14ec5af454f8b02153c34d86430f691e1e092822d0d0e1e1a2d4ce07000e3c7a2a1c5a90a8621ea428c88507dd130e261869890372a44709481996ce26b23dcc565136a15a207dc44701860eb43dc80fb0655200e0ce8df888a713f422947fb8ae62a5237ec8cd13591b1e1cb8abe893b22d41c6849d0776219227dc61911dd12762ec84fb093a1b1c37e47e3824a048c116819705d91f468728df68f9f08f43e84785845a44223b7ce090526372a3b4c1f314be07d2390cd77047a381a38bc11b0daf16dc52d878d01791ac6643868d852603c2327c53b028e0d3c46d835d0c9e154a0f7c4e503dd193e2178523103119262b887688bdb046408b81f902fe09822f5c53711591636286868c8abf077448a455b8a3e29f21cec52b073914ce0248b46899b17443c243998abe283a191c507073103de27e80f6829b0e4c0a6427b96ba289210bc5d1042d00ce1ee803284e307f47cb406980d2016a024c0ff009107f6004805a83b309c40fe415987b6076207ac0f510350096012805b0646366a012cdaf04f6368c01285d500b6366c0468da10ae20aa40c38d9d1b3e0a4c3b78d6b2192000c5c840259b5e36ac13d8da3011a369c34e8da10ae205646cf8c77004a354458282d51b4a081c29a8d9d0bc61492193c53501e5056613d8da3011a36842b8805b1aa205644958d9c82b307740ac427b84f6367c02d8d9b011a13346d08571055236744ca8d6b00060c9a266c27b1b3e36ac43f8d6b1b42000c04685711b3e0c9e40e8b9084f7368413d8c76864703e432742a983ba0aa2186c33f03ad0bce14e82d0858b1fa47f742a9813e14d4191427b811a15c41c9860706fe0e84241880307d9086e2ee802c831b15c42ed853b0a4a0634506850d071a444a0c6c415064e444a0c3c5d50a5a107457d8525099a248c35587770fc5056604f85e30ed105265528acc81e7110c079879a819b)))) (q (q (ReplayFast.packedGroup 6 0x7dc1cc84470d4a0ac42ad8a0106f900e638a85e30a5614dc1928a81043223ac1e880ef001a09440fb84c714f6196459e844d0562280401d837b00c62ab2018c5e301a600441b4806b000600045b08a45093600e43bf911908ee00c438c850d094e04741cd810f0e761b6414a8169008200fc10a887b0f2e283c2d6822d00c9043e17c82990b9e1f7c11682e505c216b4032c127033a11c41f24031934e059c2dd8215005e184c0188a1880730da4001800116c229142f18a37015212c430985bb00721f5410c86b100a2043c032803d03e200ba01cc29502d2014403280388963178c247c2510d150106309805100ca0102238cd7b0886384a1f2ce131c221f8470143658c260f9402841f1a2320d92069cb4901a503be2958325042a07c2069c0d30a560c9410c821503e2178c07782510e2d10ae61a8c390dea30f21e8c73510b503be08e84e900d60da400380ef058627f469c42c39476039c28040ef942a178c50c829910be1f7c11682e10bc60da403580070efe034c88c850d0a56049409d81170062014c31383b7085e14d417e847b0ad1034e035836901de0f4428c842b09620b0c2478471146e184c270822d0cce44e41ee803901921edc0694667807e00f4064806100a113862f181f7162a05a44d0447180d603bc1e88519085612c4161849b000e0da42f1877f0a1a01ac07784b10586001c08e873b02d20f4428c842b09361b642479139140200fc4158111141e08b42f18470896303bc1b4806b05ea0f4428c842b05321f5408885e314321f7c17080d300c60b94023882b045a11c619489ab21923112215c00706d2178c69c842b058627f42708a370962184c098885c8587001c1b485e314762914073813109961404161803e885734e42f182f708e227f4128869b088e10aa238c2f70bc628ec07384710cce14021e8c0ef00d60da41928219042a004436b861300a2045c03089430392034e065803d01a60e6c51d83d110db02c402946d780220c9410a80ef00d6178c08e82f9142a286414c81710fbe045c11682e10062014c1d0833910fa26aa34cc61312fa0142333c2510d3610ae33384c681df03bc0358dd715d637a2077c325043201ac1b485e3023a03bc17c842b1a721b5c51d873509c212c428386988daf04742158d3905f2178c0428a0b0d861a660368131007503be192821504320da40288613022e07540698a3b05fa00e4006816901321f7a069c08501a600e45ac803c81a7178c69c8a0b0d8604c4020406b969203bc0358531064a086410a80ef0d6200042f187a106d21b5c34c8e051c2e000c6be879b150e08f422180d28d3314c419281f90bc61e841fe85f7076a1a7470088c31c190ed670d88c31c1103be2988325042a08642f187a1082a260408e80ef076a1a64028861314ba04ec0ea886d054a13943ef486d9a2e00342dc844f221d1a6608e80ef076a13a6008842b85321a6400643b58a620c9410a82190bc61e8420a8981076a0144309806114ba1df468b81c90b72443c4f384e900a50ed629883250432178c3d0841505f2266452e842b14161b1c2dc85cf076a15d4292854110cb09442268398876b06a41da86d30b5910ae50a85e30a621e8420a8a190532217c0188037085616e402983d30659217e50a82992209205e45e8c4281df03bc1b488171d1d1c5e0fb8299002103be2f185310f420c9410c821512ba07e41fe80ef0e2e357c28b8d668e2f14c438b832481df0da42f185310f4210541928219042a2574077826b03f20ff400388170bee217c1948b37047a3a4242fc85f0d3a3a9c75583271c51217e7188eaf1d66110c29a823d0dbd205e2988325043208544ae871783f2178c3d083fd0e2d1e562e08a4a8e2f01f400880c114311b5e1288399089a438c1cb8af48d6301443098f348d3714ec12886d108b101ae001806a81df086c07785748d33093c3ef40ef81de09443688b3c8d170a640fb46798a8a03640008c7a8cdf059c34585ba8c9f059c3a785ba8c5303dc06c45bf90da32022a2c0d9000626540008c728783233484843118002000c6bd40f7800231fa06cc0f716ee03dc06c83110a622de2188c31101ee03642a28b790ed60f045bd4545862203dc06c8b7916fa069c5c3814f170606745b580070d4e2dba254cba9000e2e2a24ec8170b050c4606c80f716f20c445b68b8905261dac87e8b84862303dc06c831088cf2f6c0038ba686232de45c48b7d0526069c0788b8706222e0c4ad846688a71dac1e040f781ee14ac29880d901fe114c440905112d625dc1ac822d20b2193c82a44538a6203fc4ca8883000e31f207bc0f708a612742548545078215cc2df8c971a16340c39b8d0c8b7f053c4c28d09182a34122a2c49d1a0112a624e80d919fd127607b845301b216fc2a284a9093a0f062ef83c114711276314814f093a31d2254c0d901ee114c2df85450ae612a44d78007163e32fa254c14f130a12a40bd88d10e4627da2a2cc7f01ee326c0038d271966081c2a245d39e16053c78745bf9a2231f466485730e2a21d443283a11a32344c0ce888f0e46227a2c1c923094a1c5c3a08a570cde02f223ec0071c59114e22980f701b211f46638cff192e31ec0038caf100e2b646818741094a1b5a23ecd0108a703dc229847d09520a4c6468007163e2b7a254c975033a351c87e8ca288fb) (q (ReplayFast.packedGroup 6 0x34d200fc01902d500761a781470e4625dc46d896b182a282419c8553003e00740cd83cf09b209d41d3823f0e661d320b5cd2d115216fa07bc36902d603dc4a38245063a0d1c135cbb504c300046ac424581ee05ac4a3820b04670fac21d8def000e3c32105c1cb16722cd40f8c7890fda0c7418f8437086212d424441cb940a1e243f68385063a10dc2188485078a0d1403c86e30eb21d6c8a387450712210434e820b108503de07b816b1cfa421420583eb087625846eb416b803203dc83e90b31d1620040b2cc3f02c700046f34159842a058a087c411063a0d140878c4c829b14ac10a81650231043e400908881ef0da4087814d01ee430441a843b1e22001c6f9414d8a62201c0a4cd59000e389207bc53101ee001c6f78deb0102102c6f8846f0a2d03de29881351e123c3420588350a2e03dc27541358a62201a098cc470dd22f32087c369003242cc85b90af1bce006474580071e0a14c40008c3f15b245b40bf90b504c203de0fc859a81df00040018d7481cf2ad45cd40e5914e1e342db40d38a62296c15f8054812f07b414a88a7145616da02ec42700ba0cc202ac50f0a260cc2018cc8118e231cc3748c88803300640188055053a129c52a40558062178c02a85310f42106404b84a515aa05bc88b832c812f178c02a8531064a1e8400c836903f20ff46938d250a2e34aa035c517194101562f180310132006402a84a514762bfc28780b9012e01ac4194097894a28ec0b78ea90ae2178c00380970f9a2914042813100df0eec1bd406b8bc600c404c8757094a05bc03587cd043a18bc3da406b806212944f685e30132006451d850f029202e45228131009a0dea02ac3690032349c2f180310bce01ac02a801901a603dc2f1806e81a7006468840a99a2a299468e406f90fa06ba02ac5e70bc600c402a806b894a05bc522842f0262443202ac5e300aa15d415780190062026408e806b07fa28ec17e861f00de126c2958325042a178c04c80071432117439d80510a1a02d40b085cd076e045c8b4805280d714ac19281f9003201ac64d40558bce015204cc2190e5901ae2f385e300aa15d4157806f000e01ac161406f803231fa035c0310936178c2f3801900aa15d4157852b064a0854054877f223201ac8bd866e80d701ac28b881711a501ae68f88011711015629583250062006402a82190bc6026404280e700d60bc43bf826b061201ba035c52b0bc614d42928215043200c488c847b053e158c2b485c3027601ac028409984320bf42178959111a01be29585e30a6a1494018829f0ad22bdc09d806b942a0a643f140558a560c9410a82190bc612c402881610b86045c139816b22d2196417882330b5a0dcc1e9800106cd00c6018853100aa114c008406780a201bc0d4805280cb134c552405586d2006466a80310a620c940fc85e30f420ff400c804199b2145c66840399906230c6454031806200640008c74806b14ac2854031802200646648a4316e100be2b88a308047072c02940218322266408b401986d2178c01880390032129455e8a45064a0e540658215007e28643094019806200e41b485e3023a006400080030046008416184970efe143401787df0e7608b417282e105f201942b88035143900be1b48031007200640008003004600842f182c3092e1dfc2868579005e010401ac3a1006901062b8802310560df41928159043208542d682db0d6100d66b4870d1b2d00be1618169051600042f1802f02fe00fc1c18d8900ca0c64390402f82fa06746c94021946e00843ef87d504a208641b24021946e008c01c871506d20084017861308020a92017c2f5005e0f44506838f0075008651b802300721c541b48067004228340178613054a0864089402f8bc6094416f839908b227cc3b040238006000401c83690bc614ac4d381670b7608540c480a900460b0c24b877f0a1a446401780350082149409a837c8083147c0204023934e086407783d10b7606240b3852b000200e41b485e30a6e0abc12891650cb20bc422682b10076019c011804192a6159a01cc5e30a62043a00cc041023a00c438a8019001a00e402a87df0faa091404c82190c260bf41e8803f07fa0e0c18f8d888073047400c800d0082093c072842f1b1213e419d40198082047401880390e2a0da400380190e76015615282ff00d500662f180070586125c3bf850d0e2a0be42e780d30fbe0b9417080550fbe08b44c5801881a7178c00382c3092e1dfc28682f90b9e0bd438a828b14f60b6c00c805581a61cba00cc2c30906178c02a80470b5a00644ce81ae8033047400c842b21da051c84d90950be64262020c0310bc614ac020810f829a1e82020c52b064a086407783d1023a00c401c83690bc6043c3ef822d049e0b8400682c3092e1dfc2869119130e0102087c52b064a086407782f907a20474018803906d20b64087800d01ca113c22482b1140200ec1be82ef0046243a087c52b064a086407782db00621c5453d82f907a2047401c83690bc6001c16184970efe143488c8041027620943be803f008e0dd450e811d024a2a44550401988562a4477e80191d09010624b852b0e2a045c02081d101a7138c07440418bd228044dd837d0a3e159a01cc71506d228dc01c804100d61f5421982190d320032035c2a504320ada020c5e305ea094443283d1141e) (ReplayFast.packedGroup 6 0x3dc00b801f02d600c400080031ae21ba46f0403181ee005c00f80b5006200e400c804711160d1c21d831d026e38b40038616808f12a443f8bbe8073007c07b8017016a00c40b58b5b17661c8c6ab8e81000e14ac71180dd0a462012018c16b006210243f780470a36148c0a28038808f102400c81030fde0fac1f6831d063e146c2918483090a121c2328383078a01e406e837b033206740bd806b12c60134023873901ea1f1c1698790806305ac01890ab106a379421d8ad6806300c40ee81ab01ca05d428d852301ba067485187372149039611f80070f3237846ee81f901c908fe2ee821b0a5603740ce8efd0dd2428a10dd0970dd23be2018cc390062102c41a843b070a07e45e58799187502d607b8017003e05ac05a81ed83da15c44d2881d095107be067881d177107b64d281bd9aae068e0038e22816b15c4059816b016a14ac18281938ae205d6402880f021b22846f140b58ae202cc2b881dd021a001c3b28483016a1e7429d8c3906ba425a086cddb03562e5a018cc3901ca30d200fc369003e0064001800100610396205851681b706f42c840b58dd6214201ccc6d214e200486d4023a14e436c43f8f2a803f007c00b8023194e352c3748cc08047001c6464021900e32a200fc01701ee047400f802301b6146428e852b03ea07cc22f82d9056e014401c80210169036e00f811b023204ec3c681ee8047007c2db813b01ca07ba00fc0f7002e007c01185310a5602d628d8039000e02d2035cddf1742200470840419d5a2ef43fc8e848047008c0fc80170082007c035802301ee005c08680db0a4631f44d18c8a821b001c0ba819d003203740868523100a2b0a0bacd190fea2e0a035c023003e07e4035801681b70514643406b8bba036c0a28ead1d0a101c0354041994a3264203804081b7177406d8145833a037609389d3045a05fc0c981f681b734646a3806f8812072a035cead0a2e3a9a020c06b1949008e00b80f703f201040378023023a31d406e83fd070a322a037c041003e086407b8019023a051410d85370bd602a455b835701b610cc256856114ba064417c82a501ba109c53c806e828b01040ee80db00fe2dac00e8c8281b704740068041803e07e407b80170032047400380db028a010464841458432015410a80dd028a152453c88290aee25942908a1900a205848838a5c828b085410c851f0a4602a450c80b900a201340b0837b14f215dc0ba410d92320faa06dc80714f9010666a840b008102d64028a7c81530dd48af8097865a458c19840678aee0a8a00fc215043207e400b80f70032007c28c851d0a6214ac03380970047008c63840978a320ecc05480210a961b3a033c21504321a6c0288021007331f46448871190500862b887650bd20ecc0d184c121ce16aa00fc06701ee0c1401c801f03da148410a8219002e006408e80a9012e0082054c5710eca17a41d9861f09820e7c27f83db095e02dc30e85a680cf03dc01c801f03da148400c811d00ce31c204bc10d00a2036c6a74067843201541828215076622bc04b8066804335946ae87ff1aad007e07b8305005e00e410c811d00420be400f82a503ee08b45f28007171625ac6ae401f860a047400f800718e100e605a803903da148400b80f7060a15c410a821903f2006408e80a9021a0af402881170276036c0878c7d1346182a087c5710eca17a41d981a9098216c436984ae81b718c406f80db001904362e181610bf102a62b8802312ae02a205ac03903da148407b8305042a08640fc80170032047402a80b5012e019c63a40978ae218c405e80970c3a0ddc006804b0b61019e2b887650bd20ecc50f838d21ba139c0b08066816b008c1d988ae807303dc182802f002e08640fc811d00420be4011800717ca007c08640239912102c01c401f85f22f9400681f70eca0ecc0d18579016a008a00bc369003e006407b8017219a043c62b80011bfd043e00c88011d39005e00c80171d323a540878019047d043e34e8bb70b1e20741f483a10a3e15c41c1837b1d2e120c1948951045a0f5474d40178032005c0a2810f0002200c07787d1024e245c582822d1bfa37d429b83d4828b00046fd410f802e00641898a05078a0e0c2f48d8d0ae20e0c1bf848306fa0e842f485870032124c1d480ef148e37dc3e884610e1a0cf437a83870ce6110414886e0802f006418a81dd021e14ac0a28383048a005c5a18c5314b237ec865831d000e2a44561813b1362006a00bc313082209cc548813b023207e428b807b002e313a139c80118a109162b885e913b5051618a8a0514b20c6a00dc09d0b1e222c1e5801b117a0fa41de83a5086a051420780f4847f00046ad410f862a043c86281ab18a5007e00f80f7003205ac847909321161a7411f80190002376211fc0191cfe077461881ab211214ac6ec80071dee45b484883050a6e0f544c1908c835722a400e416b803214c4070d111152e278c21391630a0e457c26586ff059e070200fc01f00020064640401f8032327400c8d370356006407b8b7d02d60ff408e801f1a26037629580d306621e4c583849f0172038406e800c83570064666416b80322df400f852b02d5025e003852b0c9215c41828535012e152405e80b706e2127c06d90dd02c206aa0cdcef7000e37620b5c0191a66006469785bf0a2e02740fc8a930b36))) (q (ReplayFast.packedGroup 6 0x4164116811908da176c1f98f59044a2d0438a82f7050622ca0b1c483094a128c7b98a24828b031488889dd01ee005c6c340f7882a2774491839307561bfc38282c08143005c67f8017018a127400b8cc680f7104445585f5063a20041a280a100f502d605a8998818b03dc062814502c6044c2958d59001e375c6f78b051299058e07b80171b8d051607b80c51bae35646f78801173103de00080f7018a26540038ef5179a3c344008e2481ef031400b8c1f1cde4194400904c818b03dc062813780020496298811391a21f1207bc017018a03960008dc6818b044c07b80e51bce35640628dee822703dc072853111a2001c7828e251e1a031641a840b0f3a081c87e843700fa03142fb40f781ca00d407b8531173200446ac8def21fa26bc0bd8df10e46135c6f440f7800e0394298803511a203dc7128f0d002222ac26b892681ef23447128bcd1e0e3c34391817b21f90396298801701ca41746e38007100e3bb2072c017006a371c00b8c1f1cde001c776801122da06ac83380dd89ae417a069c8771bb2355c6f08f77103e378a065c0031b0102ee4958d4e816b0c1c5168a8280ab005c33c4035802e18a2010c5db005a0bec31e8a2702e5007e61890891cfe22a477b4019a19609cc74b401786d2005c01a80210195005e00c801f006a03dc00b40358042015400b801f0ae6025405a8035017638e201ac01f006a008405a80170ae6025406e852b01a6044a06ec017003e025401a80b50042178407280dd033a058a05ac021002e007c2b9809500322f9c40e8f6880d714c405a4055824a007c00b857300aa00640358095000201e2092c019002e007c03580f7812a1b6a02ac06b00aa007c00b87fb0ae602540018805195101ae00f80170bc215cc1578035012a00840358e41033a2eac07b87231d0103de71e91271c7d01ae092801f002e17842b982af004200d4035809501a703dc0694125803e005c2b98021006a01ac04a811381663dba07bc0b31eda0d647b540e5802e15cc04a80d381662f8a035c019003e005c2f08573055e02547c3804d9f063e145f38a6b10d5008602a801f002e14c43fd80950042001c63a403580d600d402680cb803e000400b8573012a006403cc0391b11013601a801f002e025400c86da806b01e40358017006a007c04a8019009a007c00b857303da02cc0c940bb903a203c5f8404d9f0601345f34079802e00d400f85730bc20474362893f109e0b4445b812500f207cc1238113001902d645385b715060bfc515406b80aa007c00b80950ff614c41828c7500bb1d94003848312320fba02ac019003e005c3fd80951999007e00f80170ef2004200fc055002e01ac01a814d003e03dc45b805102be147c072401f80d6053402a8017006a02d408e801f00224614116826905c6049c17c805f033a120c74686eb2105007e08e801700d6015400c8011029a00d429585e10132461414e814504d20b8c28f801f01a6017409b80ba803f0be48c282e3029a178450c805f0196128400f41638fea3dba02ac011002e01ac05a8035230a091c2f08099024a01440b0852b0cd2006408b80550c26349c6888a1310f2285c0f84055a30a091c092852b0bc202640288161022e184c14e853700aa017405e8137892a007a05ac3690022005c45b806b029a02d401a8019028a147c0af805101ee04da00fc52b003e015c2bb835a82bf14ac0b0811703a623d205ac06b016a0042092c29b04a244fa05ac14d0a56005c2f0801901324614128805102c2045c3098d2080d70da4092801700d622dc28d80b501cb051400840b58022049400b85e102be22dc08e91850ec60a7410a80e50169057e00881630032005c2f0806b0a6204940af8947116e04748c28763053a08540728269000e1dcc18e4163824a0064035853102be30bc83f81cf210d057e85990ad1d1641f4208864702c905162f09185053a29c4179411380a22cb40af8113105a150a092c06b028a04940b18261002200642988103002e04743b1829d000204440ae8dd7081237b40ce883702f2225a0b1c1250032058a092c0110032005c334806b0a6205140b58175230a1d8c14e822d03f204944d58147091a42ea0bac9e9176a27ac6238c2f081607c20b5d0ad215e30fc858912720f9051600b806b0a361b14179801080f3085403c4137a16a3de4858406b802e01ac3b1801080d701ac00840f78536093c89f40e58ade130a035c017042a01ac10c80e50d62461417282f30ade000400b85e101ba06746f640e5802201ac10a8219002e04748c2829d01ca31fc44a826905c618c2072c29d230a178431980010c620cd41f18ab105e613f428f8746816b000c134406b8022005c8c2822d01ca01ac05a8125028e0ca485c40e581ca004207ac6c908b1039600b9185045a25fc03580b5802e461411682150ade0bcc3658613130e045a035c06b002101e627881e910a901ae00b8b7b230a08b44b58d22809b3e240da8f8a808f14bc45385b715060a1c3e040398c2e1fba018cde10f3a355a011cc53189e1a5462b401f8a1a0d5c55b401786d203dc00b801f02d600c40018023000235346ab87e70bc9008e00f80f70062000400b8047000600e4204816b0fde146c29180dd033a27240378022808f03dc02380170062000c00089a51a99011e00b8039081203dc2b887ee8073) (q (ReplayFast.packedGroup 6 0x3965a0882281a7174432a84170c1100d66e58dcf147a373200ec01d002e39bc00f852f11a2052200ec01d006a007400f801720ce034c82e87b1070a102482640d3802e007c2ea80e5209a43240b54035803e14bc4d68237124e001c6f8401d803e00d40698145003a058c09d81750226007a0bac01d003e034c2ba86f2826f0b8421f41258a6e174416b8b3e8227194c29b85d10d92139431c40d381a6044c0928de91bce1ebc6eb4125803a034c0928137132a29fa09bc113003a034c09b819d0002079439187af185d04de85887af2105044e00e80d3024a04dc6f4801f0a5e37b40898dd71bd6449c5cc4137803a007c09b80d3024a1744003800102ea004455483fd037a3104864907e837b0f1c8408359185d05d685c8c4516523c2a092c01720c2417c831904d224e05aa069c01d02ea034c0928de91bda37ac1ac8b9881a704dc07280d3000206f2069d0ad01a629fa0dec1bd03ca034c0038f0906b22f320f2d0af06b230fa0dec01d0c2a007c29790b101a6001c2e94137803a04dc0bac01720c2005c82f906306b205aa072c76b003d007629d801f0a5e00d42e8801d028a194c36886390c6e08b421786de803b00d4072801d0d8a15bc29d801f0ba214bc4d6867b045a04ec31c81170232264447085ff05d2150a00ec01701ca0074826905f0f0e051c0b5c83d1b8d039600e80e5026f04dc00f852f0002044a09bc01f023a040c0fc8709026d040e2e8852f0236040c5414137a17e312c6f98b29000e3c42072c017209a417c09b8c1f002e039209bc147002e371c00388bb1dd9007600f853b125e174400e8137003e04743b5804703f205ac0ba800703471c246f9417582ea034c3848f1082eb42b45948f0482d71c24625401d802e039400b905f003e307c3b5905d163600720b1c52f0e9e045a0a2c9930a5e184c470811b02c23522086d14f003d040e32b87c081c3414482c897718390366108861081a7007c2978806818b41b4610835920d102861fe851680f7129456a83f4808308042d640318a62114a00fc0c5006214ac020801f00f6146c0f78001000626546a6407b8142007c01880c5008214ac28d899500f6033c0ba8e048143007c01880c5008214ac28e851b0e2a02840f780010006034c11a8d4c81a745246b340a1932a4324067807b021a381200fc031018a0104298851b0142007c73f80d3100a388a069c5310a5603fc00380d2803f00c402080a1018a14c4295851b0a3203fc0698001000e240c00f819d100a086c77e835d1795028600b8041006214c406280ff0e2a2af47b981e7046a0794050820703463622050c889000e3782020c0310a5614c428d80c5002e01047368e730142276473886471762000c4028e208143005c55e8e36808300c4295851b018a005c02080a101b2276418f838306fe120c375906f160a41a206ccabd1ec62c147af40a1818a14c428e851b002e02848278531002e146c4a48dc48143058c1bf83f907f60e5436140418062005c06c80c500020104295851b02d501062988039802e3712018c0c5007200c4050810311a201042b9881d01c101064d6822d135e23440208d5f0c2e359c6ad8d631aca1a741f582930cea17c421786b30f75010623e8007062a38c471382930cee03c424180010eca0102081c8d114860386254800100063532050c0170072151401880c50142234407081bc814323440508d5713ba353a050c17b034500e60188039018a005c7368d550142276473885e5000e3882050c0171aaa39b45218001176100e60628055028a0382018c0a1006201ec06281030ae61c544ca8175007237ea0e9cac122b5040e018801701421514062810300f626540ba89c1000635f20bac17508120c740008007068e2f5a0bac0071e29040e03d8315132a26b411b8a43020604344e081931b290436003800117ad01ee103807a820715c435080cf103a2aec14981e503f2081c08c90d702ce31ba018c0c5002e02842a281d30ff604340ba8103023a26b411b819b047e05746ef8b4b1bc200c46c480f10816120c45a828b02f22a7441b423f818a005c2a287fb11a215cc0f6819d000207fe0038f01130a240a0f6c0071df9066e468819a821b028406280170a8a074c3fd814f0219074e0e98175002e02842a280c511a2038415c839103da03c41498ada83db428c1f390a683a705d400b80a10a8a031454b88d105720e440e98de507ce37820e9c76509060fb40038ac282eb031438a801701421514062817511a206d40e98ddf0d1a37920e9c9dd1b3224ac6ca41b5800e05ec0d5cefd0d1a3c0a0bdc0f7222105d600b80a10a8a03142b88a970d42043646889ad046e0432050c017014205d44ec80c502f615cc18f83830fde22d47ae417b802e02840ba89d9018a0c741a3819902f600046ea8dd100de37220ccc31f070615c42f487ef1b9105d60628715002e031402a80a1062a05d4521817b045e064e252800300020cdc5b085230e8505ee00b8c27185230b46128a91082204ec4d8851682eb031418a80170ae21a8440e80d702ea07fc00b87c900060004555417597c22a3c4cf416b819e3412050c017014205ac82b904f16060fac6e2843b02e7001c775416b80aa03141c980a10a9202a437f83a1124a278a050c0c5002e02840a28dc5000e3bac0b1876520aa2a4446c83290276) (ReplayFast.packedGroup 6 0x5aa062c5d50a5e15c441c87650a4a128c2458aad082e1aac3308664809b006c00e8055003e14bc00b89e313f60cfc0269079133641a2026c0c5003a007c297805513c60cfc4fd81bb018a007402a8a970099031602a801d003e14bc888842116120eac37f848313f600041fe8a9707da031200dc103003605d4000899503ff000c6bb41758036003c00b894e8207040c0ba801d00aa07fc2b987fb0422033c00e42118036074e0e9801e83ff040c0ba801d003e14bc4ad801b037b06f40ce801f0a5e23440ff41bd803e14bc0de41ff9996032a0f6c01d00aa007c4fd81d38a5e234455941bd91a20c420bac01b020605d40de8039068a06ea0dec01d003e14bc02a801b13c60cfc0ddc0171b921eb40018d6e82eb040c00f801d00aa17444fd8ae90071040e000801b803605d46ae801f003a015400d852f12b606f400e801f003614bc4ad8077023a040c0fc81bb028e2a443848eae82eb007402a801b02ea2ee40e985730ff6207474041d3803e007400d81750a5e256c74f819d002e39cc6658ea482eb007400f852f12b6015400d8175037b15cc3fd84c9047e3a0c1ac8e8482eb007400f852f12b6006c03b811d020607e40ba81bb8e122f020b8ca53094a07944718f7a80ef005c73a8e7706b22ec2026c227028e2a44089401b803a0154026801b0ae61fec38a8077003a37d40598dda80ef007c00e852f12b6013400d8715003a01543fd857300ee06ec323840913b501de00e80550ff6074c5cb401b809a006c00e801f0a5e256c03b801f0a5e005c701876f01e101de0b8801d003e14bc4ad8055009a047403b80ab0e462d2c1a9864710d210244e88df88377377c1ac8ddc8157040c0fc852f2222278c58483fd06da0f840e080c100f901de0b8811d003e040c0fc804d003601dc00f811d00aa0074081821f0a5e0e4c4f18b0906da1ef447c83e10dfe00f40e080b10c26003412e80ab085e007c2978055003a0e4c4604171803e047402a801d0206087c11081f90a5e006c1088051043605c2026c01b003a007c02a81bb0ff6244c0de804d03da07fc00e8573047f207400e41ff803e007402a87fb0a5e22b40ce80070d4e3be20f6c573186602cc626404d803e00740dd8055122606f400d852f12b607fc0f68b29003a15cc059801d00aa1fec418804d000e3c4a0f6c01d003e14bc4ad80550ff6244c0de8615047e2c6c0f68359000e3bea11fc01d00aa1fec00f852f21160d641e041ff803e00740dd8055122606f400d852f12b607fc0e9c01d0ae602cc00e80550ff63144627804d033a074a0ffc01f003a015448981bd0ff615cc297895b0c2a30c461b819d100a07fa0dec4a311c506ee00d801d003e14bc4ad8055023a040c0fc81bb037a08fc1228261068e09d400f852f0d1a09ca13ac7f3218d09ce38490d484c3007c297909b0d1a4252122c01f0a5e316c3468c60847f007c00e8055023a040c0dd81bd03f214bc4ad801b00ee05d60a38b290e12001c0ba41ef803e14bc46888d480ef007400f852f12b618540ea88d100ee0d441a289790d820ce418e84d9077a102420789f10889075600f852f187a1a3461b41bd843e14bc4f18b09037a0db430980631a2d06ee00f811d020607e400d800702e305c44ca87091e4105c608e801f00aa00740818211133214bc4ad821f014a27ec0dd81f9003605c40a3834f0f460274384817595223caa0b8c01f0a5e047408181f9003623443848bda81372f2c49b8c368037007400f8055002e04740ba801b01361fec11f8dcb003e087c110801d0a5e256c02a87fb02d606ec00b811d149a2e540a381ef022e05c40ea88310ef907be00e801f0a5e256c02a81890b9207ba11fc573038614bc4ad85d115061d9c32b82790d522bbc3da85050a1a13f43cf83bb0c7619fc1c041ef823a007400f852f12b6057402a8017043e042c30986c910221fc440a858b1b9d026e00d8175002e007400f852f12b6089c04d84f502d602b63f980c48137007400f852f12b605d400d8055023a040c10f81ef044201441c9911113c62c241fe80ad06da1ef447c83e106f600ec058800d04ba026c21783eb0189089e00b8b9483df007402a801f0a5e005c17c818911c2075401e83830726372c0b5801703dd006e00e8715003a007c2978055023a040c110821f0422014400d821b844e114412e8a5f05d628a2108c21f044214bc17c818911c207543be81e5007905d600e801f0a5e256c02a8017023a05d4284811b022e08840b882f903aa1a6401e8383072605ac0f2821b03df293418d41e5894a238c1c54175803a007c297895b00aa005c0c4817503de15cc3fd81c3122605ac32a821b042207947c78aee83cb005c0b5821b023a26640f2421ba0d21fd461141e5800e06ec00b8a4d03ca08460b580170f5e30820f7c055003a05d400f852f12b6047408181f9043e184c0de816b018a10241f6807d063e120c060838314020dea062c017018a41aa0f2c147002e27d43d1809d15223bca0dec5d10c320e4c88889e316121084301836d075604dc363806311f221b41bd417580aa007400f80070036128c47189128037047400f8055003a040c0fc852f12b627ec0b5801702ea2c0461190751de213d400d4175803a015400f89fb002e29342e881ae82d7005c8298c1d20aa0d6482841498002373a089c0171b9d))))) (q (q (q (ReplayFast.packedGroup 6 0x7400f801b009a08a4021804700aa051429780f1051604344d78ec101be228a023c00700ed010e00b80450036013400f8229007e00e40218007033a005c00e80390002011c48b8eb910622f22021c1490085013601c8045009a00fc0038055003a006c00f8145062a013c297807701e20a4c0868f2d1c622d5c5114077821a3ca47158b571e25013601f80450072000400b8055003a006c00f8145062a013c0218007002e011c46c8e2116ae3bba023d0711cf61fd4615404580aa007c00e801b00720c5401f8045008e001c0264045800e000457685d5028a14bc5a084a5008a167c1fd811b082e180c22e84ff0989013600f852f023a1bf2023c03f0072007c00e801b000e0004576852f002e011c08b813b152241ec61386831de5011e00f801d00aa006c0038aed028a005c022804d1ec2236475c404594a6129406f80b90b3e1c7420b8f7a807f00e418a801f00aa006c0a282f9003a14bc08e895b0de6193c29b81630ae61d44085803f014606544aa84cb008a109423c858c808b1bcc2b98635001900fe0228055003e14bc00e801b028a00e418a895b0c9e1bcc2b982f90ea204940b1810b007e194c29b85d1138e08b4513863d000e1c4c22b895e808b007c297801d00aa006c0a28039062a256c32786f30ae60be43a8812502c6042c01f8017003a007c297895b0036058c09d864f1522010e4eb8809184d00fe37985730ca614dc4ad82f5007e1df4031895f06ce141435780d2807f129475e4039807e00e402180470159010e021803f0072001c00b811d003e007402a801b008a264c297826708b6000405289af212230ec7448f01110a08d43d9404f8ae214d41d985e90352043c2d880df05be014c01980b6808b05142978321072644444f18b090922108435e83ab0762038c37f804f0e5e0ee40038267008a0bb201fc043003e0074297895b003601540b186f30ae61d4408585370c9e174401c814505f200fc01580a3032a01dc4aa825d0eaa24c201fc01f003a14bc4ad801b00aa058c37985730ea2042c0a2803905ea00fc0038077803e0074297895b0036058c37985730ea2042c4e382350355010e021801b003e0074576805513f6175401c81450a5e047403b8b4b013615cc25187111202077c1dd80fd0d9a1a3c30289708137007c29789750526379203bc01d0e2a007c00e80550036001c0008aed13f614bc04d81b500ee45b446c8e8480ef24dc85240438036007c00e8aed00aa27ec01c852f02c61c543a886350216010c4e382351ae1010e00d801f003a2bb402a852f138e08d40da40398072010c00b8dc5008f007c02a801b003a14bc1c9911113c62c2424884210ee2048419f805722422c82021c043002e011c03b905520b223640b94077802e015400e801b003e14bc88889e316121244210833f00ae0ec4026899b1eb9013600b8f64808f005c02a801d152e0004736904f183a416400384391cf23baa021c01f00360074297895b0de6058c2b987510216010c02a801d003e14bc00b8dc500570e4c4f1802b0079010e00f801d0a5e256c00d805502c61bcc2b987510216051417c81250ca6174429b81370c9e0bd44c98017007e39b482a8c1d033a001c77580a5013a1e9c0bc87aa807f0e4c8888b090922108401f83ab0d7a2c845054039803a015400f801713f600e482c8dc5002e007402a801f13f639b400380011dd645b460e40398036007c00e8aed00aa27ec0a282f9002e047432781630e2a1d4431a8f590216049425281e5007a02fc021800c8037007c0238039003601da023c04d003a011c2b980ce809b007402a80470ff6013401c801b015b007c2978818808f0314023801b015a013401c801f0a5e23440658293220237f43d78d64818b011c0268039037a011c0268039003a015454b81d2808f011c026801b015a00e400f852f135a08dc6fe8d650fae2e92023c04d003602b401c801d003e0154297811d01c20574062839313c62c242a4836d0a4613fc3de88f907c2345c02386d506f60704085821f02d202c447088a505d9038600d804d0072007402a801f0a5e2a5c40c40ad803a007c2ea80ad0006038408184a50d0e0fea081c04d0072007c2978a9e81c302b402681ed007102b600e8055003e27ec0268039003602b406289790706038454a8147171d0386343864c818b013401c811d16961c8c0ea40ad803a015400f89fb0ae203940678d89009b00e4026801b003e01de29788d1135e16a2026c01b003a007c08e80ad0a8224f400080ad00ee001c026407780ee007402a801f007214bc88889e3161210841b683ab0d8e018c47c86ff0162120c0298197003e14bc02a801d22220ff446883ed0e46039a056c01d0bd20e0c4bc8077003a1d942418055152e001c01c801b003e14bc468819b223a3c0203bc01d0036015400f89fb000e0314000804d8072006c00f852f009a234448a82370b8a0ca45ea404d807207bc0a3809a8073005c01c8dcb0072005c739804d20a2006c83c807716ae41a203bc01b002e00e483c801d00aa007c0038ef1018a236483a4039815a01dc0268039003e175457440ad802e01dc026801b1aaa374c6e48b571b8901de0008017009a293408180e102d602b403b40e1809a005c526801d0bd20e0c00b801b06360382081c017009a293400e80550036007c2ea80c5035e) (ReplayFast.packedGroup 6 0xd5202ac089214e1c9c61e4053a11a067400088fb1861012e2ee8043000e011600082ab134a2f2a021c0012116026c618403f8002010a01cc01d0036005c08e808d1f7200fc2b887650552120c4e1401d8036011400e80390096014c5ae800700aa05042a3805d150e2a44791405d96ba2a4486c40558c322d74000800700aa2b8c02e82cb17a1017608e823d150e0ca453a852901e501562818bd880a70004003903f176a31243d88130809700040508b5d207e315407388d918a100e601c804b0002014c5b681410a8e3282029c00101122b8c02e805300aa10e4056852d207e10e45bf8b891702151c407833b129604ec28f897a80ab2e1c0a085471a85014e5c181410171012e00080548073000464d8d211a522dec003814b1965007600d801d002e02345ae80070071007602585d7008e0072025c017011a006c00e80f90eca17a424183830096324c3ce8cea80973f647ee8fd521f21a52022c01b002e177402580f9008e01140038b5d00e214b4584911113c610841d586ff0e7e13340d986c711f2018c68b80c9016224a4029407196ba0e4c003861900021774052851b10161e2c315860706fe280420280c902d201c432e883e814b0e4c30c91112216025c05484cb14021bfa022c001014a14b44ad8007015e011405b8141152202e62a38d3e816f005c08e87ad15c60cfc0df8b7e815f2df43938d30814b0004003805515c60294022843b015a328c3938b6c815b02b40a0880d0a8e3502056c835170902962ee85710c92201465b4055a07e2df2025c01b009601540038001014214b4403903f1799028661f90af0137061448e40778a6e2da202ac0070002005c08e804d00aa027c14681be80ab005c765404d802e3f12025c01b000e00e400380010bba005c08e903f1eb6311c5da86e9187d00e600b811d1f8a027c76580218a52201a00dc02100361dac00b8fa500672d540a088ca8037008400d876b00720224025804d0066013c00080771edd013e2ea85710eca0ecc2f480851072125c24582b10aae105c1fb87770d5500ce00b80010baa04747548abd16821294003857102de28ec356837b0a02105c41489e710be078401980530b7a06b418381c91482159c5078b130aa101362ea804b137a3322025c001000e421c6178e7d22da3bd201cc017023a023401f8571055100b60038ec88043005c010802d1f4a415c02a8b54805b00840168001009600e41c98b5d02f603dc53183c90655012e00b8f39011900b60108001005900e600b8b770cfa2182016c039207e307a010c01b004200b4000804b0bc6013c02680778bc60aac61d88d9000e2f2a027c04b0bc615c475480768097005c04685711d523cca016c0210bc6006c023801701f200042f1804f055a08b4025809b0c9200b204dc01701f200042f1804f055a08b4025809b005b0aac016409b8ae21d941d985e9092e0e34583855705824464490404b96ba399a023c017023a027c324808c80430084000803f0bc60aac61c8bb310a630d2010c01b004100b61948b828043011c1668007000200846248c4511b22f32010c001000e011c2f18021189200b45e640478002005c00380471f9e3b2c22181c4808f005c0468c05002e300c5e28443047a1f845fe802d8a520c9a00ec01719c1006e023801b005a007467f81711eb10076023801b005a000400e809b009605c45488f6e80972bfc6648217002e04747548a53094a12c40c78a5511c60a541d58057015e01441bd83d907ba0f6c05c81d7009605b40ed409b9172294466440858a4e00ba023c001003600b400b80471f4a415c60e8055912639b2023c047003600b42ed8055013601340ce84bb094a05bc51d8aa5085e111c042872b0e35026e2ed88b900ef0aac5f14055802e023445c8f32808f006c0168cff008e22e402a903f17c5015600b8cc2805b00042ed804f005a05ec07b851b0c562832016c02d198d013e49184a507f2105484e402d802e063404685db21d2399c1558b708037005c00d80891f6e02242ed8017011a15bc0a784bf0d02020c46283f101f5006e0008017003600b4021808c809b0aac61b4047802e34645bc872719bd00b600d802c808b2dbc3938cba805b176c2ba802d002e02342ed8ae320be008657180208037006c022401d802e047400e4045800200fc021d03f185d00fe00b8fb6803f07e4050401b8036007c000803900222b8c06e4039802e3e9a00fc01b0bb6000400f801115c6135c010c2ab1531007e00d8001002e047400884d7013d006e00d8d00803b04ec58984bd2232180200dcd110bb6005c3b5801b0a521be43d08419003a000400f8057089a443c008401f8a5214ec2e08357075a1e542b181290c5a16b200ec53b0bb6283c58a82c70041006e00b8ce115c6348a00bc017008600fc01c801d003e15cc00d401f807e005c0218039003a007c297801b0ae226bc00f852f1c361a34709401b803a006c00f852f0bce23444d6881d046e23a40018ba4802f011c021803f0072005c0228dc916ae3552023c01d0e2a011c01f804300720134001801d003e14bc4d68a43046e2e92026c01b003e0074576804d003e14bc086868d1b01013600f852f11a235ea023c03f008600e400d801f003a2bb40898017008e000c5218b94808f005c02288d91add011600b8dd28087001c01c803f008a)) (q (ReplayFast.packedGroup 6 0xce04480011486112a014c01b0046006473440238032005c08e808d00463e9c04f8571010a149c27b85d51f66203c7d44023802e023401280191f62008c07c87650bd23ed424183831f5a1a540bc86f48047005c7d38019807e00cc00d8019004600e42eb80290eba43ac6a78b8f1b1e04ec0258003010a36346b48d93035e236419f84bd1b2d00e62eb801701f219b4014875d007201040258d61171635741948003045a35340fb88d900863592025c40921d60c742f2838502760cfc02584bd174a000c6bf404b83fe2e72020c5d7173601c440188fd01dd00e62b880851aba02cc6fa40238032006c01f80330046175c014875d000200e40208045177a0674194822d03ee0a2c0be81851775011620490eb063a1fbc2f283eb070a04ec19f851f0a360ccc022819d0b26001c5e8404598b612f46354041800201746288c55033a245c55a40398bae15c41d9808500c6250455140238bae005c07c90c9035e19b401180530002005c07c899d17da01140ce8bf1122e001c5e140238cda175c01c804b002e03e46698ccf033a011466b8917000e32a200cc01b007e00cc011801900c201042918072808301d46c6801701f2010400186170bca35a203ac57100e70c5403c8d8c80c3006400b80f90bc60ab4116812702ee353c8bb8d9480330c5433680770a42148c28e85dd019e207406b834101360064402807500e5006600b80f91006049c0308018813720740678315013626940508075800601d2050c81d00e5026e5cd806180c237f407980ee80ef19b400b80f90556185c34285e500e6000c0658d4d039635f2039c01701f22e2c5d1806f174d018600b80f91c0a35746fa806f1c11008e00d803f004600ca020c01705562f9c13f822d065231a4636806f1779008e020801701f2000401180610a46177440e807301ae0d0440e801701f200644028007002e03e45eb8ba900de2f6a00ccc57176e27bc629801918aa219c4069177041e10442fa819d0d6a08ec0c180da80c3005c07c80410002008c155806100e70ca46348c6d177a01bc628406185561d7400b80f900820004011822d03e62c540fc822b02120a0c0c2800700c201ca03acac30fdd01ce6318bd311b2319a030c01701f20c54263851f0a6e035c62e8bb9189a01bc5244023862a15c41d985e9103a0e0c18f87db030a25cc01181090bde25045df4041802e03e42f190c90cda0ab41168329024e065c020800117da15c43b283b30bd220e424b80e90706018418f8a1d07fa084c17e4041802e178c07c866d055a08b409381970652432418a8aff0002005c07c8b83076601cc074855d008101ce2b883b30a7603a410085aa80e3200c093882f045a01dc6fa40638bd202141c189791899017600b80f918a231340ce884880ab281c476405394a2013a022c527062a16941fe84170836235c022404b807202146674045875623c418f403f802e00cc00d811d011a15c41548025011a17a41c18571103a0094000831f180610445d64033803600cc044803f0096175c4a383c710120112025c08905561d74022d0eb027609ac2048385063a082c19f8233008a000443e84bd189101166f484bd1be100fe00d8033007e3a2c03a8164807f02242f18039219206bc306833f02762534135803f097a149c0228001000635cc6f880f311b214d46f640458a4e178c00b811d18922e640038f5b01e6110c11e85351ea100fe32880011bde219c6f5403982861832019c017003600cc4378017011a009408e82a904c643ba019c017003600cc7e28ac7158a3f3420380390cd207c201cc0171f9a101c1058e488067006c00b80250bc64324877401b803600cc6e28033003600e46e68017004a151c81f814318f62e543b88dca8073006c6e38033803600cc01c8ddd002e00940c2803f1bb6005c0128d57021245dc0fc8de10bae192c042822d0652377a01fc0170f86009201cc033003600e4025803f008a148429185d7012614a400b802516c624744b3807306be27fc4c44045807e012c00b8025055601146428771173d011600b8025030a151c08481f903e608b41948c870ee214ca01fc03f0bba175c029403f802e00940228547007e1d74185851b1bea000c4038d768097005c012804b0a4214742ee85d700a609ec5b18105123a04ec4b3835f13122adc23d8a6e80a7014c6fa8d5d1c0e1cdc7024053802e2b8c012404b8ae2192401f8045802e00943ae8e00807f005c012854715c60c2c6fa8003100a35da01cc039007e399c642403f8bc6005c01280890ae219240c38ea91c021e141564039802e00940c28ae3021207e4507822d065200e47338c868073178c2b886491d52363a019c01b1bae007600b801b004a00745718de71bd214a401985dd02b500ce00b802515c637a42948017004a0aac4038690803b005c10680248037006c00e80390066226c000803f000e011481f8ae31792308c5bb87ad0a5228ca022d06d0e4e308201fcb5d000e340c4d28cae8073007400b8fa5011a3ce400b8fa7003b006c00e803f0071010e29b8b3e807f00fc02580430002001c0228a9102822f2c46c8c3a808b429477e87cf186d010e02180070bd20e0c0448045134a175c7818efb09de3bfa025c03f0096014c00380010bba015415589e113ca2f2c61b86bb08761ff43d685e507de0e941d18469090a) (q (ReplayFast.packedGroup 6 0xe8422a8dbc814b361403a8dc100ce370c6dd8db51682129455e80a50a4a0fec2b8842f1b7a06143a9822d008a042457c8db0814b36d455e84a5168201d46e080671b8636ec29185e30baa0cdc4438db11b7e013c1c182050d3a15fc28b8b0f13aa16cc1fe86431b7231e41fa856308e60ac203ac0751b6602866c28db513ba31e203ac0751726027e2ed90c880eb027c63c80751b6636ec2ed80671b86000c6b680a1004a28fc4d385bb03f205fc6da85710c9e36fc28b8695062e06ba050cdbb030a176c033807f1b0a2d846a991771b7e36d42cb80850a4e169420b84a503ca113402b837b06c2241204fc0751b6636e4041c5db15d101e61fe87d880eb1dac6df85db00ea009429887a107fa36ec2988d5300ce370c4958db1064a07e428b40758ed636fc6dd88531aa5019e033807500b614ac29887150bbe375c5748de880cf01e403a805b013e14fc38a85df000a37ac5cc80a1013602946eb80830b6e021c2368a2d00ce37a436e863d085e236a052c71500ea00145cc85df219101e603c87151bd9028602d8157014a37a204fc7151be201d42ef80a12282371c0028b99013e02a63b590c91bad029602d813b02aa24b41a78b9881431c546f8807500b6188c6e3809f00461c5463f409f8e2a356403a8def040e168c409409b94ee09544e6826f06d21f7c096912d0d7d020e38a8dd70dda004203cc07900ea016c2ef856f11ce1c546f4407980f2177c574407980ea016c46485310e2a375a03bc56f01061a8203ac0730e2a36d2039c01701120092038c1550231013600d88e480970a041428118804714bc4588fdf11c1007629b869e803714d429d804d0036012c00e802300e201ca011c53b0046186429a804d0036012c00e807121ea34f2039cae3217901c610189de803b013400b801d0a6a0094038843900e63f1c484876480e70134025807111ee0072038c04d002e008c29d8fcf0c3233b2025c0190099006e011804d062a006c011804b0c32013429d853500e201cc5718ea280e72a240a18c9e80e3013400b804b003a14ec01280331ca9012e026853b00963a42037c00700490136026801d00de147c407406f8a7614f4011804d0c3233ea031c007100e3b9a030c0011825013629e8023003a14ec0269022809f0ebc24f8454809b14640404047800e2f1a013c2391275007629e8023003a33d430c9018803b009c00b801d01f2008c29d8521008e3f6c5f78fdc804f006429a8023003a1864696853b0046007430c80271a69007629d90b50a6a00740268061004f08dc884401d8a6a008c01383150039009e00b906915c63ea2011c53b004e008c031804f002e2b8c7e040638046009c00b853b0a6a42647dd808900b2426a030c089218e01665f780188047013c013853b0a6a147c01180171fca005c0678fce8047013c01380230a7614d4290851900b2018402ece07207e2cba02cd0bd068a0162027c0270097006411b898b220100ce3728764804f012c29d853d004e405421c8535201a2b74570858700660d2c1a4838507de0cf426a84b30eb61d2c1d34033809614ec29e802713364052013c04b0a6a14f428f85870066013c21c8b57070a100c1ff83ef0906121c730834512f2009c1c183a1077a27e41bc874915ca2b9c39c404f8a7614f429a9039068a26e418e4033809600cc027853b0a6a14f402e903900c3147c067405d8ffe14d429e85870de221d46dc404f8a6a14f481d853b0ffe412a019c04b0a7614f40199022809714f4805804b0a6a409c3778db6809714f480c40238a7614d429e804b009e008c030805d1d4610a4749405d802e21c402e4023802e14ec29a851f0046018c3d780711fb1018e86b80632189008e29a8411160a008c107857d21861044107857d0a7614d428f806f13464342037c0890a6a01bc85f4023802e14d40128fd300463f1a027c5350a7a14ec0258017009e3ee484480711cfd013e29a853b0a7a012c0278017070a1cc40398e8711fe0062039c5350816425c038d0f50031013e00b8e891f8242a4027909880972884025807100e6265c5828737207101ce1e38e6080e30f1c8134063934642ea030cea11d621ffc74c405d9c963a6c0a18645068a154a027c1431019012e80990151cb61cdc80540398fd23e72010c021000e0112010c039009600840278c131cc6103402e84d72065013e0c2804f09ae1dac4b6402180c200848148ee30a064072010c84d1122387c72f80211cc101866078bc70ffa201c1d0851b0c0e303201cc04b0072176c01c866b1cb643245d7405d9e9e013e4268e348073013c8148039201d013e4268e5b175e387c3af8e5e80970004022cd53109a36ea01ccc130072398a020c8911b7500fe2ed83f88073080c204886306060c72019ce5d16ae4022014c0170589008e20387f68033006c00c8023005200cc01c903f1b922b8c0258d5480730004571903f007230845d880450812066201cc89b1b8d00ce00d8029003200cc01c8d870baa12942cf83d707f500e601980230052022400c903f007200fc81f822e807f05c4003804f0002309c5e488d9185500e600d8023006640fc01485d500320c5457190eb198e2b3c09d89bd0d2e06ba019c0191b8e008c00c889a8053008c00c801b005200cc09f81851b9900ce044803313b2202400089d918422ec461681cb1851) (ReplayFast.packedGroup 6 0x145409d802f0232001c0fc80e5917a3b7a05cc0031819024e000802e80ff1fd472e4045a0160d148134015808a016c00a813d00fe37f422180051736039c0ab888b0b6e376203fc045002a001402d83690876016c50180b700b60fac3c483fd06760cfc1e18092802b0014022805b14ee087410c80b7002a093412a805100fe0394073407f8a72057a00ac05b043a0014022807f13ea02b422d80ef1736356c6fe80e7013a110c03481570f1e1e9400a833a815b086410e85dd01721afc05681f681df039405b40e98a1a198c18740e58876016c07283eb0f1214c42058d5681cf2e6c6fa8b251bf9039643f88070dd2355a022c00500160114126805b1aea2e3407480e4808b016c02280e7001635d45c680e98f9a002c02d80b91aee35342ee853f14ee02dc22c840b106a04b4323842f04de35c431e85770685039e022800b01cb016c6ba8b8d1afe10e40738a7302ae073c6bb404580b609541298d75171a35fc21c804501ca039e10e80b7106a3532072c25300b61cf463940458a6214ac02240e18c2e0c7205dc5310bd902e653b82550bba2a1489681f6815735947038b051bc5028627c809381722e5a040cddb1aee381c27c879a808b02e44cd4041803624ba017cdb5014236dc0208db30126370c6dd8045005e02dc203851703f2354c43387ef004a146c2cd80bb1b81010602080b7010237040508db70126370c05588071ada36ec070851703f21e646d883e71aa503861fe911118f102ae0508db70126370c02080b70a6236ec0128d53014b102c3ec4041814236dc29688071ada354c00180811b82024c0528db91726010401280ab18f102960408dc10a5a256c2f380931b861bcc2d78dbb067e354c0708db106761c24426842f03f224340124081814a14b405080811b6d02ee05083851b6d029630a80a5016d024e049866918f21fec6d9802f0175024e63c80e71b6200940228db3004237040508db70ae603940498b93039e36e2073c0951b0903966e080a11b6e039400d8e2f0872039a072c0e51b8202846db84390a8238bc073c0b7106a354a072c0030a5202846db88071ad9038663c83150f0202dc0508db71b6a256c88889e30c3213ec19f87ad1ada1e6430184ac818b1744351896f0e5a1d8c35740a5814236dc6a9840b070a3702017c0a11b6e01140628dc1005e36e405283c6818b02846db8b571aa502ee6e180b7014236dc20380a98ae61fba017c0a91b6a149c32985370bae02846db802f11be12b42f28d6c815302846db80a58812354a022c0a11b6e36c40548045004a14bc05285230ae615c46e18dbb1b7a1c240fc8767023604ec3e08b2b0c8636e444c86531b8102960508db71aa610240524045808a36c2054c0b7014236dc2038db107da120c6a982070dce3612052c0a10fde36da02ac0550a4602a202ac055014a02dc2ea80a981522e62052c05500ce37cc02a829321fa356202ac09b014a015405b80c50a6202bc05d40558136039402a40c5818a038440e8b8e81c3221c5218383140a2e2a062c29321fa355a052c09b00ce36645d38abd0f9202bc1d0858f1bc9026e05280c501c2016c0ab809a818b031400280e0818b038405285e300b629dc062853902ae239c29588f501c60c3c88c83df06ce280c0dc8a5d043210b44dd40e39216299c33140a5814a038606e80a0814b0294033805b0846031429883250432038429f809b0d7e095426386d1219d0386002805b014a14c419285e30f420ff40fc80c5016e019c1da85171c02230c5d28d65117a1c92052c0dd0142031405b8005014a13e42f190c9063a10445c540a581ba028402d80050846376c5cb88db0512029206ec1dd003103160ee80c500320282062c36900b502e61a3834f1bb5015600b80a1000a1dac02a8d890baa2a9a02ac0b900ce005c05080051b0e01540628d671c362e9c6c080db8886009a062c067002e028402a8d690e3e365a02ac00502ae1dac2ea89b300aa02142e340b9802e002c05040b79bde382c05b805b004a36fc6b1884d003102de00b8dbf001602c42988e0b016e37ec6be80b91c0a03143cd8e171502384449980171b7e019c70c80b10b6e026c0fc87091ba1031600b8dbf069e00145d140b99afa005c6df80b71bf602c404380b91c2d021e0ab809b010d02e605880171b7e055c2db81f908d614e405b8dfb0a6218542d18dd10bc629dc017815f1cce0af205bc0b91c3201cc6df80b71afa02c409a805a816f01cc05b40b9818a35f405c81fd1b7e358c0128857003103160628025026a02c2062c0b1009236fc00c8ae3126e3814708827b191102c66f080b11bf603146df800517460d1c3d68222818b005c01280731c3200640ee8ac8816302c40628d7d00b636fc069c995003103160588d7d1bc2005c6df800517460d1c3cd809f1c2d02c605880b9802e02de0058dbe8163016c6df80671c32378402c8e170bb6000c8648ba2815b04b416f90cf04dd02966f18ddb069e1e6c48340a180ce370c03a8dc1014a009405685e31b7602846d990c917260da46df869d000635b422186c11b72269c0fc82d51aa502b60568db0815f1dac4ee8582815b36d403a8dc100ce370c6c284a5015a35b405783a118f2000c4ee8b930b1e36ca057c0671b8601d46e08db51b0a12940568d6d0e0e0dec224844f056231e2056c70d0d72)))) (q (q (ReplayFast.packedGroup 6 0x340eb871502ea00840468e4300a624ac07b402183c2075c0f281d7039207743b580e713ba008448f8f5483cb1c540ba8a4310ae396a0f0c1c903ae003438a817505262ebc49580f717be05c450d8c1883bf14c40bd41d7809a075606981c9839207545e681d702ca013481f8eca83af07540048d7283ab07240ea81d714862e320edc02503b3005c01741d783ae07540e4800c83af075c0ea8d7083af07740fe81d5015e35a20eac00903b6005c0e481d50e2a075c2b883b30f92076476181df1dfe43fc76441df83b6005c0eb8765092e15c41d987c90bd22d7458386f9196e2b8c66141db8392075c2b883b30f92076476e8b5d195907665218bc283af1c540ea81c903ae076400b808d14862f6c4108bd683b3290c5e341d783aa1c540eb8ee91dba03dc14990ff011a14c40bd8cac83af1c540e48017011a075c5ed87271e55075e0ea829315c643fc4238eff02f632f20eac1c90ed607540eb8edd1796005c81f808c83af07542ea81c90e2a075c00b808d03b240fc5ed41d9802e02340e490c917aa24d48758293033a04040be41d78baa07248648bc683ab175438a8571010a17a41d9805307061f2465b85d50ed60c6475d41cb8a5e031a0e4c001039600040e4802483a701340e7c71502e9072e00b8005005d072649a82031a9907160fe81c381ba01320dfc0191ff506f600c8f908377055c29789b30b4a11e425e416d8376013406981bb009a015400c8ecb02da3c4471d8708837707f402ac3690376371c0b2800500a906ee004816483730bfc15a82bb0d461da20dac09b1b8906ce08485ef0b0906be11b81d8835b0c3c4da85648357092412c8050833713fc286877e83330f7c2e541979dda307c82f8b2520cd03a60c9852b02ae14e447a89b501d226ea0cac50d0cc5064e295811d0b1226d4187418fa1923fea0c3c6b50ce9060e09d80ba823b054c29c811c82f3381c5308e1282ef1fd46ae4175809a33f40ba815d82ba40c20bac177202e024c0ba417782ee00ba0aec15d202e00bc000817882bb0574017417782ba05dc818417998361fd4735417793ba3d5a0baca43183502be55e80ae8087174402140f585ee03d20b9c5290bd505b60b28d4482d71dac15340418ed601020b2c0170099005604d801482bf0064678415d800e3ba40af80f7087605720afc52d100d057641a8e6a82b7183c20981c30d5d055642b8c94829306c4545815114b9037e00c8eda817b405435a8669201e0da407b869d005e3d1c33a86730516120c05f80bd0eea187406f84d11dba1cec805843d08b626da03cc04d005e01e47a38475201620140038edc80f300bc00780ff0ae615c480b8cf31e8e396c448900d02921efc76e8079201602943d6830d01ed01e62528171147601e407b414b87d610ec0788edc8293148c28d851f060e091c381865b03e618e448d89cb052d051e27e836d156d050687e8e5a827f11b4094411582a20452098c53902ae1bdc58e8564825b1bdc23f85648253002408c81b105ee089207ac5d90a7e096c07a404b809644da07dce630ed603ec298801f1cd6049e38a804c824b110c104411d8b12159208bc0091b8d044e783834f1799043e28b80f6821b0e5c01d83e10fb9040e448902681fb141427e84ab159901f6204807c80f701ec32640f7809a03dc82180fb205a00bc00387651dca120c3e540fb9ea603c477280f7208601344888abd0f922a041d0870d209103e654b804c80ef129c03b40f7809a03dc8098f5319f2161c07c902d1486064c60b40f981ee404c0788ee5005e00043af8c1681ef01340788ee501ce140c81640f384c611d2073ccf913ba3d4a05cc18519ed013602680e7203101fe87f817922ed013602680f71ff9013603f900901723e5406c8531009a201c76f40b980fe402407c80b920363974810840b041e0e1481185370bba17d41f58643085e10ec31e82571dbd02e672e80f32042102c10783eb08762b2c05c8ede81e701fc07c900881b303ec80e80d9203214ac079407f812601fa073c0e701f703bc80440f981ce406429680f281ef03dc80e884d1cb903de7ca809300fe402429880f3900e3b7c078c007005d03be04980ef00fe4062077cc0d01de07ec810407f80fe3032077cc0d10023972026c0ef00060132077c0ef06d24082077d00920360d14722404d83ba0132073c0d9203903962ee848e81b3039481280d901ce14c41b4801f2041039e7ca876b204206148bb8e5c81b303948128ffd01b203bc7ca40d981ce408c2ed8ffd01ca40942988e5d01b21dac810851707fa1e8206cc53103f2081c810841d01b212e2073cffd01e23e5429880e681e303948128ffd01df362c38440e781ce1dac81040e781ca409407383fd1eea145a073c69d065e0cc419f83830d2a05fc08d81f90676186c0f1401f8bc60c9400f87a081cb3974008876b01222aa401790211ffa0ff40008007040e0394606404d9ffa406c1b49021009a039c80f404d9ffa40741b490210a62406c07790250bc201340a783250fca408a077cffd06d2408480d8531181a02ec09d80ef02fe29a434a83830fba166c19f8ad3204503be34e8531023607e428b89d51cba102c8118ad920320d8c76f40e7a03a16d407390250d3a2ccc467858081cf407460680e716924062073ce5d0a62102c0738a6d069e15aa073c5311cba) (q (ReplayFast.packedGroup 6 0xa6010852b1389008e010802903fa008c02e85db010e020c187839d00fe11e41fb40838bb6090432c82f080ff0014187808306cd008e0fe80210566008c4d984f30375008e01081fd004611ac010802903fa055c29581930016099408c82f90579008e3b5802103fa055c295853900460be42358119035a01fc2e5808e80530624014406b80d62ab2047c157000a14ac29c812c8107055c295853910360c3a03fc5d50442180c0d5817107ed01760fe81570a5614e40748115030209dc47a805d032a172a035c5cb223215b2014c243005207f2032d0e9012215d202ec8f5033215a2014c0210a7214ac002815706d223d407180e9061e29741ef8028806307f410a912c805344641b34021804200a402e80310baa176c2ef806a80630174033803100ba016c010807f031214fc041876b0a62001403285250aea02bc63a4083801600340c48dc480ff00c402e802100fe1dac04181b480ff0174014802100d701ac0da80b7015637740948de480d70174035809b00620174005805b000a0484040406b8062017402d809b00d601fc0068081015e361a03fc00b006101ae298876b104e1d04038405d801200c601480210062017403f808f013e01ac8068ffb03a6403c2da80bd0d3a0b7451b8b3302fe0e0c6798f4701ca199a035c09f011e01fc02e80310bce14c40779003009a074c000817b017602d403540ef80fe14c404f805d0062178c19287a103f203ec1fe812702ea007c81988c3208223ac77188bd00c1027e02e802e811f0174079407f80ba00bc095805d009a0084014803100ba00bc04681d300fe02e48bb808f0c7e398a047d00d200243a47a6407f804200c402e802f011a0004047818500fd023e8078e67200501fe8bb8e6110962eba02ec0310052005c06e8019033a02340958123011243fc0a1876e806300c4046801701ee00bc3b5801700420da40958ffa8063008401880f70ed6403480788910126302a018c021003204ac0188ae31bb500c63b580b6805301743b5808f0062434c07b8ae3005100c602e808f00fe03bc04680170a6240d4732809f020a41142ed87a107fa145c823803102c904163448104813f07e41038325013d0416298801707861e8419f85df15a6060c0ba40ef811e01fc0c291771cca3a7c380801880ff40f400b8019011a01fc753408f836e00240418dce80bb008484a805d0012377a02ecb192022005c00c808d02560412010c0ef001a002c077800d03ba00840d7808d038a1c54001814102561dbc047805c838b03bc010812b1bd105060a0903a835f03bc0068187802e03c2077c0190042061c0778a43012630420c3c021001206dc6e541298d3a0a4c0c3409f80324012010c129013e02340fe81af004201320d7c1430af50126024802e813f027c0d781c50016003401084ed1b8d07160d7809f000a00845cc41af83b2027e00b8009000e000400685111db63024592809f200d04a60948511025206bc00b9033036f002404d4129835e04a404180091b9904a600b8129200506be04681af03fa06dc57180f3200506de839812b1c0106be0ee81c5035e00648198005148631620d7c1c9068a06dc0ee81ae83930d140db800514862faa0dbc4a522c228ea0d7c0191e9d068e0008c1883430bdc17f82a50e05065e4f3828f0a01062612a89cd015a07f202ed10100b904160a19109024608c45a58345078e1b0442c81050aa6118c0db81ae82830a4c87f80f70baa43243848203028200ba0b8c4ff09bd05b61158768810302040cb414180022eba098c0f71ff639644008c08824b290c6044059801a001c0928017011a24d4102866b0112003405b86351aca08dc02c83291c2904ae003800c8253005c092c08301e703c40064083801600360ee800d03fa050404080830a56055c235801d1d7e11b40c48ad111c207ac0e681a50251035e29589bf02610346528816c80cb176c29f852500ca00243d08121082a15d42dc80f5072e1cf43ee8a2d07c206c41b5861321f5020e041800d0102176c0fe800900ce03446ed8de51bba1c246c481f9000a375c55e825f023202844998dde81a300340ee81fd0282002403380810a7e176c3b58531000a1494090857504da1cf40fc81a28107034400680091bd2020c04040d18102176c0068009000a2ba4047cd8f01e62e72040c1c9001a07f40a080d70472110c04085a303f21cf408c812f025618940f386b30516023c06882ec81af020400681fd01ae055c235811902e2177c0924171801a07f404080d702ae04640fc80090e12386a092c1570a72068407481ad0c06197c1fc83f70932117206bc1dd001a07f40a080050012035c0908df081af00340048e071bc604941a2852301ae37c2040c00d03fa001400481c90a3a14c42958081024b381c5748de2810307f429585310a5e02c4092808082ab08e40fe852b02ae26a20a0c1dd001a07f4002800918fe31d45b580af148631f2090c0af0726248c3ee812107c20f4c39786fe81cf1dac04380e908d5033e0128765011900360ea800d019e336c0aa81d2819f00340e481d703ba033c0578cc4819f073c67980cf0bb600bc864800116e9033e8a4823919f50036049800c8043033c2918ae8801b075c38a817503920784010800d03be039c07b829314860502073ca430e2a077c0ba829314363d1c0b890148043) (ReplayFast.packedGroup 6 0x1241d880010d7a303c1ab81028087010c029802f00022ebc1a387ad00a1014e02184090bca20240248001008d010e00680531ffe00340214053801a01347a58049012a397c00081750ce2303c07b881d068e163c1f4857106760e841c1842f06f6224481384cd01e22842028c0071c3d013e4268e5a8087213472f403f8002009201ec00d0bb207f4298814f000a00f412d80f50d9204dc16d86410caa2c2c1b68729078617f4349403d955e07f429890cf0362052418388e080532d74678402183fa055c00581cd0496096c5018221164611aa00fc1fd04aa02b409e401d83fa07ac009c1a5003d0036009801d007a0064014800d030a0084039891d00062e9a00ec021002601cc01e801d013637347078f1d21fe2b8c05b8e010baa02146f5401380260084017403d802600840ed4029830a167400c4023823e05f2010c029004204ac0118013003a01340668cc4806307e40874023802633c2010c021003a1c540298b5d0002004c003800d004600640984023800e007438a80530eca129424b8839076615c401180130bc606843b4803104321a6417c81a9143a15742ac87de8063178c0d0801304fe01741344023803a00842f4818d10720e0c50683fd004600a40098007001a0c7c7fd402982560062011c01d00421d940c68839141a0ff42f48383094a0374009831f1e8d00860038013009a003400c40138012002c00681b71b0e004c00e800b004203442ed81b70a7a001401183f70012016c018802904da00f401f863d0eaa1c2c2db82f0807f092c56888be8047002401183f1085e016c2aa8013001600840db85db003a034402d80290086003412f803e80870014009800b001a06dc2ed8c2315d2307201fc8db20bd00c6180818b006100f602d815302a2433c30980318192028a014c52b02ae239c75f88dc8047004c422801d001600840688077000a176c0db803f00122d8436184d704da03b415040218012002c00681b718f5004e0fe80210a56055c0094021800a002c00481b7001a35bc5ca8dd3164a372a009c1190016004c0db8005010200c42918029003a00240db81fd0042008c443804f094a2b3415f871d0a120892011c1b7001a00246c34013803a008c00481b703fa00a400680310a4607ac23581a5002604742d0803d0f92361a01ec00d036e045a018c1b703fa0074014853d000a008c29280c7001602040f5846b034a166408e8012805300240fe80210a3a14c4002800b033600a463f81fd003a0024002853100421474005819b0052097c63a4029804206dc516806d0222147400e80a306de00f43be84cf04be44e2011c1b703fa0084005819e804300742ea81cb00a9007e004805b0a7a433c37d8050803b008400e80230fbe283c01880590046037400f903d005203dc0e7801d0046283c0fc87df0516178c28b8a8d0de900a600f903d003a008c50781f900c9007e00e8023141e07e4021801f0ed6087402f900e803f00bc0218715003a008c50781f90bc603dc00f808d005243a413f40298f06403a00fc02f00861c540ba801d0046283c0fc87df0042007c80780290179007e01180210a561c540ba817b003e33da021c02f0e2a05d400e8023141e07e43ef828b1486018402186b50cea1a7407b8065843a017e3c1808c808700740118a0f03f21f7c01081a3005305d429b84c70086190c51a80f68047008c033802300521c54004804c80b300a402640238052008c0028092804700a402c80230aea013401081fd056611ac51f80e880b300a40108059181200245ca4023948600a4010805900463fec00481b48047008401180e703f9008e010852900520164017817b02bd0076010805900320074011802100b233c402f80230042016400e8ffb005e14a40bd804c80bf008c014804d00420164014801d00460494001800100ea099a014c02100b2006200ec0dd01360004011805f003a00a43368bde805313b400ec01d00520234011805f0bc608b4808900f181601e480a81cf0ea610bc1fd84a51e8d017e01181c2803b178c01480230ed6017406e801c80bb0bd417b824f04a205b200ec02303a600a4046876b004603dc01085290cd20174035801d0aea399c05c805f22ee324202fc923004205cc294801d048e14dc422806500f6129402b80ed0c5e017c1ab810680d7017433480210a52178c011873b04d2065c78b827d034201ac4918b41157201ec25291170ad101ae011804c80bb008c0784029804601ac010852b0052005c02e876b01ee33dc00f817501223312035c0210a5600a400b802300ba0c9410c81e903f2178c3d083fd029a1dac07b86f902d608b44ae8491049e0944172806b02ea145c771904108861d4c81e406b81861a4a02ec021002e008c06c802906d200a4010808302ce0174295815901c601fc2f1802300061d84134819b05f201aa041c0870046005c04180291682129403f824102dd021e01485e300423c5c0b08087013212940288a1500bd021e0118017010703dc71a8bdf10023d1a02ec0210a5600a40118537048e094447588ef00ba020c03f816100a208642cd407f804214ac2b485650f7244641ef85bb06cd01762f1821d018a1f540dc82a48053005c011802100b200a40b38c0900ba176c0c7802100b2005c06c80af1e890176011818704cd00a60118021002e00a40b180f104cd))) (q (ReplayFast.packedGroup 6 0x5600b8005034e03e400b800519f500460098005003206f4017802902c9002e0068017000a397a004c013011a00342988017000a00247ff802f02ca33c400389e3051a037a004c00d002e001400481f90b6e002c72f8c0f005e001c508826708b63b842af8b270f65002e00481f9114e005c0058011087214c400b80050ef60594003839316ea32b40138c94802300342988017000a001c50888c103a21c7467d81c102c9002e002802e8013005c0028009005e00342988017000a002c0038a11118233ec1c98164801714c400b80050ef605940f18007072608e46564009801a005c002902f005e001c2d18ee0800b00340fe8531000a002c0048a5d005600540088c80802b003400d8015003a07f429885d1014d006e00581fd000a11ac2988827114e15dc385876d07860e341b6400b801a07f40058009000a11ac29888270076379a008c0150f62322a002c009000a007c008813503f90046006800500123202002c17f03fa0054458801d0a620024309802d03f2042c010833f0fba0f0c4f180050c060c3c00d80110271006e00681fd002a0da4005833f0fba0e0c00d853f022600d42d181788043002c01081fd005a042c00480151162184c00e803d02722c5c5a282e70f5a0112008c0370726136c0084045801a00240fe8015003a14c46b48d73017e0e4c8888b090e521dec2fd86411afd00f629f899b0f5a35fa010c1fd005a042c0fc8009001a07f400a8369003a37246ba85a31bfa14fc0108139007a1c246ff402d801a07f400a80090a6216dc5278071027600b41fe841f008e1f7419f8a9b009201146fa892d1bed01160058045131a0dea024c1fd001600240248a9700a21eb46bd4051801a37e2024c00d001600246f3804583fa14c40388015149e0112023c00d03fa14c40388015149e00241c9800b1bce0116004803b973237a458d8d72805b07f42988071002a293c2db818b0eda0f0c44e839702660db42bb815a802b002400a81fd001600b400480450ff600ea022c00d03fa00b40048005008a24e42db8157008e229c005853100920c8c04b8393072e1c7407e8056809300342988a1f12d20042023c00d0a6213fc0a3404583fa002400e8153008e04e430c8044808f07f418382f7001206c454b8045801600ee00685311bce201c6b9402d805a00340fe85310012201c640402d8012007e0058c72803b002400a800d001600740fe85311b92201c6b7401d83fa08b409780ea8027011402380490026001400a801d045a007c18d8383005a35546ac91491a9e22d46b3402d801a0c6c1c187f31b9236346f39149116a37fa00fc00d09f20d1c0108b9b17162d5c5d2401d801a08b400280b10c2e0c744cf834711562e2a009c045001600b402280470092004c0ab813b000a0034050801d1ab62e6c1e58d74803b00740bb8b9c803b1fac3f98d4c8027004c295846b08da00ec53b801f0f9a0074074403b801a004c295811903f211ac0f581c708da064400580690a72001402880d7035a04fc01d86530182014c03e8b9b1b9235d406d8dfc80a735546a681551ac90146009852b08da00742c488b1061e0cfc00680e080270034002805300b2006c09c801308da14bc0284059800a0144050800d00b2016c5ce81771be9016e006852f12f20c741c183fd00b62e6c4e8858f0a9a379c1d0864308da276c1bd85730b2a120202dc4090fd61f4a02cc00d1c062e846fc87d71ac10146006805080a7003400288b100a30284070404980120112023c045008e00340028009001602846ec87ad1ae1011e0238009120d011e02380090029011e02380091b89011e006800902aa378c6ec80210876355c41a80b0808b0114016801719e6003400b900b008e28840a54047802e03c400680171cb6402c0238c0b15c22b7476e843b013a236c8068145059210ec3fe87ad01160fbc2f2834d077e137406a84b3079901160168045001a005c0ae816500a202a42b9801708120122028c165001a005c0ae800d002e011c41d8c0e808f005c0494045805a011c006801700a23ffc1b48a2101ee397c18e804503f2145c8144045801a005c4008c0f134e0112028c00d002e397c38481f9040e03dc3b3813b005e03c40008ee1096e303a023c02d02ca0144023801701e2179470f4047802e1bac18f8483070600bc1bd8001074217942c7804680a300340168165002e0ff420489cf0a5e005c1b48e631cb21c248a481f901e2046408d8a2f027605fc2e8895b11e639942a78e60805b00b40fe8f93009a00340fe8271011a15c40598e42805b00340168fb9001a3f140068025011a15c4000881d17f500b60288fb7004a033c24187cb0059014600c87a9132a00fc0128007011a15c440e8bc4809f2ea40008d4c8087010c0264049900a207470f8003175d010e02780430092403c28180f11dc50126021804f0092000460987f51cc5013e00690290087003402780ff00a2010c7a3900b030a024c0268c0b1cb6025403c8175202a02942a380f7162604242eb8527010a07e480881f503e61ad4145822d0c42231c33a404f80a2010c02781be80a303c4026800d00a603dc02c805119e9016602980f70a5a201c02accad12d2263c8884053830a45dc0298e1f030a1ff42f2843b07420fbc241837b070606ca029c00d030a45dc72f4051801a14b44f191111e96) (q (ReplayFast.packedGroup 4 0x119a006c1010045002e00380890009002600c8007800e010c002400783fa03fc002c011002600140b28013000a004400b80930022005c0098005005e003400980110a62005c0048005002a1fec4f1911102ea0cfc1fe801b0f5a001c814859b06d200c2003c00d002a006c0098011000e14c4888804b13c611e419f8017000a1fec0ba8b5d0f5a3ffc8158c0f2052002c14990fd013a03dc7a5842107620eac02b86ff06ae04341ef902702d21c3a00dc00d002600442988017000a001c02a8ee0802b004c0028011000e005c656800d002600442988017000a201c67a4011802a01bc0098011011a00945ae80d3195500560378ecb01a600460068013000a390c138801101ee102c01285e5000e3b12008c013000a00e4004852d12b60132004c0130022002400b80050125004601f8009801203740098011002a069c298800500c600ba00ac00d000a40bc0068531000a059467a802f13c6001c19f879b1dc1004600480dd002600147d0804d001a0374138808d00660092004c0150012004400d801d001a004c7e28fcf1c9210e411b88351f9a01048a48fd0803b00340098015004a00245ae80cf090633b488e8ce28037004c0028015001201340128013000a2d7466d40158012004c0028017002a00bc0098005009a00340028b5d19e9) (ReplayFast.packedGroup 1 0x1a002c00280090002003c00380cb00060a4c35b804e800f034c003400d8012001400390eb207e034c00882930e1200348a440118016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39724 : (runProg 6 (evenMask 217) (s39724,get4 s39724 0) p39724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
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
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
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
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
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
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h35 h50 h51 h53 h57 h67 h74 h85 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u99 := (R u35 Z1765 35)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u5 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33) u129 129)
  have u6 := (R u21 (R u5 (R u1 Z200 1) 5) 21)
  have u7 := (R u21 (R u5 (R u1 Z206 1) 5) 21)
  have u13 := (R u21 (R u5 (R u1 Z211 1) 5) 21)
  have u37 := (R u21 (R u5 (R u1 Z213 1) 5) 21)
  have good : Claims4 f s39724 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z5359,Z7582,(R u67 (R u65 Z115 65) 67)⟩,⟨Z1314,Z6028,Z1314,Z1314⟩,⟨Z2139,Z6802,Z2139,Z2139⟩,⟨Z2987,(R (R Z7158 u7 7) u118 118),Z2987,Z2987⟩⟩,⟨⟨Z518,Z5508,(R (R Z7743 u37 37) u118 118),Z518⟩,⟨(R u96 Z1451 96),Z6252,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2287 112),(R (R Z6894 u6 6) u7 7),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3139,(R Z7251 u74 74),Z3139,Z3139⟩⟩,⟨⟨Z894,Z5659,Z894,Z894⟩,⟨(R u96 Z1649 96),Z6511,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2475 112),(R (R Z6984 u6 6) u37 37),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3395,Z7360,Z3395,Z3395⟩⟩,⟨⟨(R u21 Z1099 21),Z5809,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6726 u6 6) u118 118),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7067 u7 7),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨Z3874,(R (R Z7467 u13 13) u37 37),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z5405,(R Z7609 u37 37),(R u67 Z173 67)⟩,⟨Z1351,(R Z6088 u6 6),Z1351,Z1351⟩,⟨Z2179,Z6832,Z2179,Z2179⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7177 u74 74),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z590,Z5541,(R Z7762 u118 118),Z590⟩,⟨(R Z1514 u85 85),(R Z6312 u13 13),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2337,(R (R (R Z6912 u6 6) u74 74) u118 118),Z2337,Z2337⟩,⟨Z3167,(R Z7280 u74 74),Z3167,Z3167⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5695,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1749,Z6568,Z1749,Z1749⟩,⟨(R u113 Z2512 113),(R (R Z7009 u6 6) u37 37),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3512,Z7387,Z3512,Z3512⟩⟩,⟨⟨Z1181,Z5837,Z1181,Z1181⟩,⟨Z1977,(R Z6744 u7 7),Z1977,Z1977⟩,⟨Z2823,(R (R Z7087 u7 7) u37 37),Z2823,Z2823⟩,⟨Z4927,Z7499,Z4927,Z4927⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5439,(R Z7625 u118 118),(R Z299 u66 66)⟩,⟨Z1385,(R (R Z6138 u7 7) u37 37),Z1385,Z1385⟩,⟨(R u35 Z2207 35),(R Z6857 u37 37),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3051,(R (R Z7198 u13 13) u74 74),Z3051,Z3051⟩⟩,⟨⟨Z671,Z5574,(R Z7816 u37 37),Z671⟩,⟨(R u96 Z1558 96),Z6362,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2376 112),(R Z6931 u6 6),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3235,(R Z7305 u13 13),Z3235,Z3235⟩⟩,⟨⟨Z992,Z5730,Z992,Z992⟩,⟨(R u35 Z1819 35),Z6640,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R Z2626 u99 99),(R (R Z7028 u6 6) u118 118),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3660,(R Z7409 u13 13),Z3660,Z3660⟩⟩,⟨⟨(R u32 Z1218 32),Z5869,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),(R Z6763 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2872,(R Z7105 u7 7),Z2872,Z2872⟩,⟨Z5056,Z7529,Z5056,Z5056⟩⟩⟩,⟨⟨⟨Z382,Z5486,(R (R Z7707 u37 37) u118 118),Z382⟩,⟨Z1407,(R Z6166 u7 7),Z1407,Z1407⟩,⟨Z2242,Z6873,Z2242,Z2242⟩,⟨Z3094,(R Z7221 u74 74),Z3094,Z3094⟩⟩,⟨⟨Z765,Z5606,Z765,Z765⟩,⟨(R u96 Z1603 96),Z6411,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2428 112),(R (R Z6951 u6 6) u37 37),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7325,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1028,Z5771,Z1028,Z1028⟩,⟨Z1863,Z6700,Z1863,Z1863⟩,⟨Z2674,(R (R Z7049 u7 7) u74 74),Z2674,Z2674⟩,⟨Z3763,(R Z7440 u13 13),Z3763,Z3763⟩⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5989,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u112 Z2074 112),(R Z6782 u13 13),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2937 113),(R Z7134 u7 7),(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z5284,Z7553,Z5284,Z5284⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5371,(R Z7589 u37 37),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1322,(R (R Z6042 u6 6) u13 13),Z1322,Z1322⟩,⟨Z2145,Z6807,Z2145,Z2145⟩,⟨Z2993,(R Z7162 u7 7),Z2993,Z2993⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5526,Z7748,(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1458 96),Z6272,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2319 u13 13) u37 37),(R (R Z6898 u6 6) u7 7),(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,⟨Z3145,(R Z7255 u74 74),Z3145,Z3145⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5668,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1653 96),Z6524,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2479 112),(R Z6988 u6 6),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3434,(R (R Z7372 u37 37) u118 118),Z3434,Z3434⟩⟩,⟨⟨Z1133,Z5813,Z1133,Z1133⟩,⟨(R (R Z1948 u6 6) u37 37),(R Z6730 u6 6),(R (R Z1948 u6 6) u37 37),(R (R Z1948 u6 6) u37 37)⟩,⟨Z2795,(R (R Z7072 u7 7) u13 13),Z2795,Z2795⟩,⟨Z3881,(R Z7471 u13 13),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5411,(R Z7613 u118 118),(R u67 Z177 67)⟩,⟨(R Z1358 u74 74),(R (R Z6102 u7 7) u74 74),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2186 u74 74),Z6836,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3030,(R (R Z7183 u74 74) u118 118),Z3030,Z3030⟩⟩,⟨⟨(R Z614 u74 74),Z5550,Z7766,(R Z614 u74 74)⟩,⟨(R Z1518 u85 85),(R (R Z6320 u13 13) u37 37),(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2341,(R (R Z6917 u6 6) u13 13),Z2341,Z2341⟩,⟨Z3190,(R (R Z7284 u74 74) u118 118),Z3190,Z3190⟩⟩,⟨⟨Z967,Z5704,Z967,Z967⟩,⟨(R Z1759 u97 97),(R (R Z6610 u37 37) u118 118),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2551 113),(R (R Z7014 u6 6) u37 37),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3531,Z7393,Z3531,Z3531⟩⟩,⟨⟨Z1194,Z5849,Z1194,Z1194⟩,⟨Z2006,(R Z6748 u74 74),Z2006,Z2006⟩,⟨Z2835,(R Z7091 u7 7),Z2835,Z2835⟩,⟨Z4965,Z7515,Z4965,Z4965⟩⟩⟩,⟨⟨⟨Z336,Z5456,Z7630,Z336⟩,⟨Z1394,(R Z6142 u7 7),Z1394,Z1394⟩,⟨Z2219,(R Z6861 u37 37),Z2219,Z2219⟩,⟨Z3061,(R (R Z7207 u37 37) u74 74),Z3061,Z3061⟩⟩,⟨⟨Z705,Z5580,(R Z7824 u118 118),Z705⟩,⟨Z1572,(R Z6372 u37 37),Z1572,Z1572⟩,⟨(R u112 Z2386 112),(R (R Z6936 u6 6) u13 13),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3250,Z7310,Z3250,Z3250⟩⟩,⟨⟨Z1005,Z5743,Z1005,Z1005⟩,⟨(R u35 Z1824 35),Z6652,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2647,(R Z7032 u6 6),Z2647,Z2647⟩,⟨Z3680,(R (R Z7415 u13 13) u37 37),Z3680,Z3680⟩⟩,⟨⟨(R u96 Z1232 96),(R Z5934 u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),Z6768,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2888 u118 118),(R Z7121 u7 7),(R Z2888 u118 118),(R Z2888 u118 118)⟩,⟨Z5189,(R (R Z7541 u37 37) u118 118),Z5189,Z5189⟩⟩⟩,⟨⟨⟨Z401,Z5494,Z7712,Z401⟩,⟨Z1411,(R Z6182 u74 74),Z1411,Z1411⟩,⟨(R u48 Z2253 48),Z6878,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3105,(R Z7225 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z773,Z5634,Z773,Z773⟩,⟨(R u96 Z1607 96),(R Z6420 u37 37),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2432 112),(R Z6955 u6 6),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7331,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1036,Z5777,Z1036,Z1036⟩,⟨(R Z1867 u99 99),Z6712,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2678,(R (R Z7053 u7 7) u13 13),Z2678,Z2678⟩,⟨Z3828,(R Z7446 u13 13),Z3828,Z3828⟩⟩,⟨⟨Z1281,(R Z5997 u37 37),Z1281,Z1281⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6787 u13 13),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2958,(R (R Z7146 u7 7) u37 37),Z2958,Z2958⟩,⟨Z5310,(R Z7558 u118 118),Z5310,Z5310⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z5378,Z7593,Z158⟩,⟨Z1329,(R Z6062 u6 6),Z1329,Z1329⟩,⟨Z2156,Z6812,Z2156,Z2156⟩,⟨Z2997,(R Z7167 u7 7),Z2997,Z2997⟩⟩,⟨⟨(R u67 Z543 67),Z5532,Z7752,(R u67 Z543 67)⟩,⟨(R u21 Z1481 21),Z6284,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2329,(R (R (R Z6902 u6 6) u13 13) u74 74),Z2329,Z2329⟩,⟨Z3153,(R (R Z7270 u37 37) u74 74),Z3153,Z3153⟩⟩,⟨⟨Z927,Z5679,Z927,Z927⟩,⟨(R u96 Z1657 96),(R Z6540 u37 37),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2483 112),(R (R Z6993 u6 6) u37 37),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3452,(R Z7376 u37 37),Z3452,Z3452⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5825,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1955,(R Z6734 u7 7),Z1955,Z1955⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z7077 u7 7) u13 13) u118 118),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,⟨Z4777,Z7490,Z4777,Z4777⟩⟩⟩,⟨⟨⟨Z287,Z5416,Z7617,Z287⟩,⟨Z1371,(R (R Z6112 u7 7) u13 13),Z1371,Z1371⟩,⟨(R u35 Z2191 35),Z6841,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3041,(R Z7187 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z648,Z5563,(R Z7799 u37 37),Z648⟩,⟨(R u32 Z1534 32),(R Z6328 u13 13),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2345,(R Z6922 u6 6),Z2345,Z2345⟩,⟨(R Z3210 u118 118),(R Z7290 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z971,Z5712,Z971,Z971⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6620 u37 37),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2558 113),(R Z7018 u6 6),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3578,(R Z7400 u13 13),Z3578,Z3578⟩⟩,⟨⟨(R Z1198 u85 85),Z5859,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2018,(R Z6753 u74 74),Z2018,Z2018⟩,⟨Z2839,(R Z7096 u7 7),Z2839,Z2839⟩,⟨Z4985,Z7519,Z4985,Z4985⟩⟩⟩,⟨⟨⟨Z346,Z5462,Z7691,Z346⟩,⟨Z1399,(R (R Z6149 u7 7) u118 118),Z1399,Z1399⟩,⟨Z2231,Z6865,Z2231,Z2231⟩,⟨Z3078,(R Z7211 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z724,Z5584,(R Z7835 u118 118),Z724⟩,⟨(R u32 Z1579 32),Z6388,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2390 112),(R (R (R Z6941 u6 6) u13 13) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3255,(R Z7315 u118 118),Z3255,Z3255⟩⟩,⟨⟨Z1016,Z5748,Z1016,Z1016⟩,⟨Z1832,Z6668,Z1832,Z1832⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z7039 u7 7) u74 74),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3719,(R Z7419 u13 13),Z3719,Z3719⟩⟩,⟨⟨(R u96 Z1241 96),(R Z5960 u7 7),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),Z6773,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2921 113),(R Z7125 u7 7),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z5221,(R Z7545 u37 37),Z5221,Z5221⟩⟩⟩,⟨⟨⟨Z471,Z5498,Z7716,Z471⟩,⟨(R u32 Z1426 32),(R Z6212 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),(R (R (R Z6884 u6 6) u7 7) u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3121,(R Z7241 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5641,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1633 32),Z6436,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2436 112),(R Z6960 u6 6),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3331,Z7347,Z3331,Z3331⟩⟩,⟨⟨Z1040,Z5784,Z1040,Z1040⟩,⟨Z1899,(R (R Z6716 u6 6) u13 13),Z1899,Z1899⟩,⟨(R u113 Z2719 113),(R Z7058 u7 7),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3832,(R Z7450 u13 13),Z3832,Z3832⟩⟩,⟨⟨(R Z1302 u81 81),Z6003,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2110,(R Z6791 u13 13),Z2110,Z2110⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z7150 u7 7) u37 37),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨Z5330,Z7562,Z5330,Z5330⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5388,(R Z7605 u37 37),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1338,(R Z6074 u6 6),Z1338,Z1338⟩,⟨Z2167,Z6816,Z2167,Z2167⟩,⟨Z3006,(R Z7171 u7 7),Z3006,Z3006⟩⟩,⟨⟨(R u67 Z558 67),Z5537,Z7757,(R u67 Z558 67)⟩,⟨Z1504,(R Z6296 u13 13),Z1504,Z1504⟩,⟨Z2333,(R (R Z6907 u6 6) u74 74),Z2333,Z2333⟩,⟨Z3157,(R Z7275 u74 74),Z3157,Z3157⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5686,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z6553,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u113 Z2506 113),(R Z6997 u6 6),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3464,Z7382,Z3464,Z3464⟩⟩,⟨⟨(R u21 Z1149 21),Z5832,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1968,(R (R Z6740 u7 7) u37 37),Z1968,Z1968⟩,⟨Z2817,(R (R Z7081 u7 7) u13 13),Z2817,Z2817⟩,⟨Z4875,Z7495,Z4875,Z4875⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5427,Z7621,(R (R Z294 u66 66) u69 69)⟩,⟨Z1376,(R Z6128 u7 7),Z1376,Z1376⟩,⟨(R u35 Z2203 35),Z6845,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3047,(R (R Z7192 u13 13) u74 74),Z3047,Z3047⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5569,(R Z7804 u37 37),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1548 96),(R Z6344 u13 13),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),(R (R Z6927 u6 6) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3224,(R Z7296 u13 13),Z3224,Z3224⟩⟩,⟨⟨(R Z984 u81 81),Z5723,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R Z6627 u37 37),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u113 Z2605 113),(R (R Z7022 u6 6) u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3618,(R Z7405 u13 13),Z3618,Z3618⟩⟩,⟨⟨(R u32 Z1209 32),Z5864,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2025 u99 99),(R Z6758 u74 74),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2853,(R Z7101 u7 7),Z2853,Z2853⟩,⟨Z5015,Z7524,Z5015,Z5015⟩⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u7 7),Z5476,Z7695,(R (R Z377 u6 6) u7 7)⟩,⟨Z1403,(R Z6156 u7 7),Z1403,Z1403⟩,⟨Z2238,(R Z6869 u118 118),Z2238,Z2238⟩,⟨Z3086,(R Z7216 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z761,Z5592,(R Z7844 u118 118),Z761⟩,⟨(R u96 Z1599 96),Z6400,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2406 48),(R (R Z6945 u6 6) u13 13),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3260,Z7319,Z3260,Z3260⟩⟩,⟨⟨Z1022,Z5764,Z1022,Z1022⟩,⟨Z1857,(R Z6684 u118 118),Z1857,Z1857⟩,⟨Z2666,(R (R (R Z7045 u7 7) u37 37) u74 74),Z2666,Z2666⟩,⟨Z3759,(R Z7434 u13 13),Z3759,Z3759⟩⟩,⟨⟨(R u96 Z1247 96),(R Z5972 u13 13),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),Z6777,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2930 113),(R Z7130 u7 7),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z5240,Z7549,Z5240,Z5240⟩⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5503,Z7721,(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1444 96),(R Z6224 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2279 112),(R (R Z6888 u6 6) u7 7),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7245 u74 74),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5650,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),Z6448,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),(R Z6968 u6 6),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3339,Z7356,Z3339,Z3339⟩⟩,⟨⟨(R u21 (R u5 Z1050 5) 21),Z5788,(R u21 (R u5 Z1050 5) 21),(R u21 (R u5 Z1050 5) 21)⟩,⟨(R Z1918 u97 97),(R Z6721 u6 6),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2749,(R (R Z7063 u7 7) u118 118),Z2749,Z2749⟩,⟨Z3861,(R (R (R Z7463 u13 13) u37 37) u118 118),Z3861,Z3861⟩⟩,⟨⟨Z1307,(R Z6012 u118 118),Z1307,Z1307⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6798 u37 37),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2976,(R Z7154 u7 7),Z2976,Z2976⟩,⟨Z5337,Z7566,Z5337,Z5337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z5360,(R Z7583 u118 118),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1315,(R (R Z6030 u6 6) u7 7),Z1315,Z1315⟩,⟨Z2141,Z6803,Z2141,Z2141⟩,⟨Z2988,(R Z7159 u7 7),Z2988,Z2988⟩⟩,⟨⟨Z519,Z5514,(R Z7744 u37 37),Z519⟩,⟨(R u96 Z1452 96),Z6254,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2295,(R (R Z6895 u6 6) u7 7),Z2295,Z2295⟩,⟨Z3141,(R (R Z7252 u74 74) u118 118),Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5660,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1650 96),Z6512,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2476 112),(R Z6985 u6 6),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3397,Z7361,Z3397,Z3397⟩⟩,⟨⟨(R u21 Z1100 21),Z5810,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1924,(R Z6727 u6 6),Z1924,Z1924⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R Z7068 u7 7) u13 13),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨Z3875,(R Z7468 u13 13),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z5406,(R Z7610 u37 37),(R u67 Z174 67)⟩,⟨Z1355,(R Z6092 u6 6),Z1355,Z1355⟩,⟨Z2183,Z6833,Z2183,Z2183⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7178 u74 74),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z591,Z5543,Z7763,Z591⟩,⟨Z1515,(R (R Z6317 u13 13) u37 37),Z1515,Z1515⟩,⟨Z2338,(R (R Z6913 u6 6) u74 74),Z2338,Z2338⟩,⟨Z3176,(R Z7281 u74 74),Z3176,Z3176⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5696,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1750,(R Z6602 u37 37),Z1750,Z1750⟩,⟨(R u113 Z2515 113),(R (R Z7010 u6 6) u37 37),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3515,(R Z7388 u118 118),Z3515,Z3515⟩⟩,⟨⟨Z1184,Z5841,Z1184,Z1184⟩,⟨(R u35 Z1983 35),(R Z6745 u7 7),(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨Z2828,(R Z7088 u7 7),Z2828,Z2828⟩,⟨Z4942,Z7500,Z4942,Z4942⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z5440,Z7627,(R u67 Z331 67)⟩,⟨Z1388,(R (R Z6139 u7 7) u37 37),Z1388,Z1388⟩,⟨(R u35 Z2209 35),(R (R Z6858 u37 37) u118 118),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3052,(R Z7202 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R Z694 u13 13),Z5576,(R Z7818 u118 118),(R Z694 u13 13)⟩,⟨(R u96 Z1559 96),Z6364,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2377 112),(R (R Z6932 u6 6) u13 13),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3236,(R Z7306 u13 13),Z3236,Z3236⟩⟩,⟨⟨Z993,Z5731,Z993,Z993⟩,⟨(R u35 Z1820 35),Z6643,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨Z2628,(R (R Z7029 u6 6) u118 118),Z2628,Z2628⟩,⟨Z3672,(R Z7410 u13 13),Z3672,Z3672⟩⟩,⟨⟨(R u32 Z1219 32),Z5870,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),(R Z6764 u13 13),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2873,(R Z7106 u7 7),Z2873,Z2873⟩,⟨Z5137,Z7530,Z5137,Z5137⟩⟩⟩,⟨⟨⟨Z383,Z5487,(R Z7708 u37 37),Z383⟩,⟨Z1408,(R Z6168 u7 7),Z1408,Z1408⟩,⟨(R u48 Z2243 48),(R Z6874 u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3101,(R (R Z7222 u74 74) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z770,Z5607,Z770,Z770⟩,⟨(R u96 Z1604 96),Z6412,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2429 112),(R Z6952 u6 6),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7327 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1029,Z5772,Z1029,Z1029⟩,⟨Z1864,Z6702,Z1864,Z1864⟩,⟨Z2675,(R (R Z7050 u7 7) u74 74),Z2675,Z2675⟩,⟨Z3764,(R Z7441 u13 13),Z3764,Z3764⟩⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5990,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2076 112),(R Z6783 u13 13),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2939 113),(R Z7135 u7 7),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z5303,Z7554,Z5303,Z5303⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5372,Z7590,(R u67 (R u65 Z128 65) 67)⟩,⟨Z1323,(R (R Z6044 u6 6) u13 13),Z1323,Z1323⟩,⟨Z2146,Z6808,Z2146,Z2146⟩,⟨Z2994,(R (R Z7164 u7 7) u118 118),Z2994,Z2994⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5528,(R Z7749 u118 118),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1466,(R Z6276 u118 118),Z1466,Z1466⟩,⟨Z2326,(R (R Z6899 u6 6) u7 7),Z2326,Z2326⟩,⟨Z3146,(R (R Z7265 u37 37) u74 74),Z3146,Z3146⟩⟩,⟨⟨Z920,Z5669,Z920,Z920⟩,⟨(R u96 Z1654 96),Z6528,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2480 112),(R Z6989 u6 6),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3436,(R Z7373 u37 37),Z3436,Z3436⟩⟩,⟨⟨Z1138,Z5814,Z1138,Z1138⟩,⟨(R Z1950 u6 6),(R (R Z6731 u7 7) u74 74),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2796,(R (R (R Z7074 u7 7) u13 13) u37 37),Z2796,Z2796⟩,⟨Z3883,(R Z7472 u13 13),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z186,Z5413,Z7614,Z186⟩,⟨(R Z1359 u74 74),(R (R Z6104 u7 7) u74 74),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2187 u74 74),Z6837,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3031,(R Z7184 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z616,Z5555,Z7767,Z616⟩,⟨(R u32 Z1523 32),(R Z6322 u13 13),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2342,(R Z6918 u6 6),Z2342,Z2342⟩,⟨(R Z3205 u118 118),(R (R Z7285 u74 74) u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u67 Z968 67),Z5705,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6612 u37 37) u118 118),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2552 113),(R (R Z7015 u6 6) u37 37),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3533,Z7394,Z3533,Z3533⟩⟩,⟨⟨(R Z1195 u85 85),Z5850,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2007,(R (R Z6749 u13 13) u74 74),Z2007,Z2007⟩,⟨Z2836,(R Z7092 u7 7),Z2836,Z2836⟩,⟨Z4968,Z7516,Z4968,Z4968⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z5459,Z7632,(R u67 Z343 67)⟩,⟨Z1395,(R Z6144 u7 7),Z1395,Z1395⟩,⟨Z2225,(R Z6862 u37 37),Z2225,Z2225⟩,⟨Z3066,(R Z7208 u74 74),Z3066,Z3066⟩⟩,⟨⟨Z706,Z5581,Z7827,Z706⟩,⟨(R u32 Z1575 32),Z6376,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z6938 u6 6) u13 13) u37 37),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3252,(R Z7312 u37 37),Z3252,Z3252⟩⟩,⟨⟨Z1008,Z5744,Z1008,Z1008⟩,⟨(R u35 Z1826 35),(R Z6656 u118 118),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2648,(R Z7035 u6 6),Z2648,Z2648⟩,⟨Z3684,(R Z7416 u13 13),Z3684,Z3684⟩⟩,⟨⟨(R u96 Z1235 96),Z5938,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z6769,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2890 u118 118),(R Z7122 u7 7),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z5192,(R Z7542 u37 37),Z5192,Z5192⟩⟩⟩,⟨⟨⟨Z403,Z5495,(R Z7713 u118 118),Z403⟩,⟨Z1412,(R Z6184 u74 74),Z1412,Z1412⟩,⟨(R u48 Z2254 48),Z6879,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3108,(R Z7226 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z774,Z5635,Z774,Z774⟩,⟨(R u96 Z1608 96),Z6424,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2433 112),(R Z6956 u6 6),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7343,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1037,Z5778,Z1037,Z1037⟩,⟨(R Z1868 u99 99),(R (R Z6713 u6 6) u7 7),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2679,(R Z7054 u7 7),Z2679,Z2679⟩,⟨Z3829,(R Z7447 u13 13),Z3829,Z3829⟩⟩,⟨⟨Z1284,(R Z5999 u37 37),Z1284,Z1284⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z6788 u13 13) u118 118),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2959,(R (R (R Z7147 u7 7) u37 37) u118 118),Z2959,Z2959⟩,⟨Z5312,(R Z7559 u118 118),Z5312,Z5312⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z5380,Z7594,Z159⟩,⟨Z1333,(R (R Z6069 u6 6) u37 37),Z1333,Z1333⟩,⟨Z2162,(R Z6813 u118 118),Z2162,Z2162⟩,⟨Z2998,(R Z7168 u7 7),Z2998,Z2998⟩⟩,⟨⟨Z548,Z5533,Z7753,Z548⟩,⟨(R u21 Z1484 21),Z6286,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2330,(R (R Z6903 u6 6) u74 74),Z2330,Z2330⟩,⟨Z3154,(R Z7272 u74 74),Z3154,Z3154⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5681,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1658 96),Z6544,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2484 112),(R Z6994 u6 6),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3454,Z7379,Z3454,Z3454⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5827,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1957,(R Z6735 u7 7),Z1957,Z1957⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z7078 u7 7) u13 13),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨Z4848,Z7491,Z4848,Z4848⟩⟩⟩,⟨⟨⟨Z288,Z5417,(R Z7618 u118 118),Z288⟩,⟨Z1373,(R Z6114 u7 7),Z1373,Z1373⟩,⟨(R u35 Z2197 35),Z6842,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z3044,(R (R Z7188 u13 13) u74 74),Z3044,Z3044⟩⟩,⟨⟨Z654,Z5564,(R Z7800 u37 37),Z654⟩,⟨(R u32 Z1535 32),(R (R Z6332 u13 13) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),(R (R Z6924 u6 6) u37 37),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3211,(R Z7292 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u67 Z972 67),Z5713,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R u35 Z1770 35),(R Z6624 u37 37),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R Z2574 u118 118),(R Z7019 u6 6),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3579,(R Z7401 u13 13),Z3579,Z3579⟩⟩,⟨⟨Z1199,Z5860,Z1199,Z1199⟩,⟨Z2019,(R Z6754 u74 74),Z2019,Z2019⟩,⟨Z2840,(R Z7097 u7 7),Z2840,Z2840⟩,⟨Z4996,Z7520,Z4996,Z4996⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5463,(R Z7692 u118 118),(R Z350 u69 69)⟩,⟨Z1400,(R (R Z6150 u7 7) u118 118),Z1400,Z1400⟩,⟨Z2234,Z6866,Z2234,Z2234⟩,⟨Z3080,(R Z7212 u74 74),Z3080,Z3080⟩⟩,⟨⟨(R (R Z746 u7 7) u13 13),Z5585,Z7837,(R (R Z746 u7 7) u13 13)⟩,⟨(R u32 Z1580 32),Z6392,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),(R (R Z6942 u6 6) u13 13),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3257,Z7316,Z3257,Z3257⟩⟩,⟨⟨Z1017,Z5750,Z1017,Z1017⟩,⟨Z1834,Z6672,Z1834,Z1834⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z7040 u7 7) u74 74),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3733,(R Z7420 u13 13),Z3733,Z3733⟩⟩,⟨⟨(R u96 Z1242 96),(R Z5964 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),(R Z6774 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2924 113),(R Z7126 u7 7),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z5231,Z7546,Z5231,Z5231⟩⟩⟩,⟨⟨⟨Z472,Z5499,(R Z7718 u118 118),Z472⟩,⟨(R u32 Z1431 32),(R (R Z6216 u74 74) u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2273 112),(R (R Z6885 u6 6) u7 7),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z7242 u74 74),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5647,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z6438,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2437 112),(R Z6961 u6 6),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3333,Z7349,Z3333,Z3333⟩⟩,⟨⟨Z1041,Z5785,Z1041,Z1041⟩,⟨Z1900,(R Z6717 u6 6),Z1900,Z1900⟩,⟨(R u113 Z2724 113),(R (R Z7060 u7 7) u37 37),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3858,(R Z7452 u13 13),Z3858,Z3858⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z6004,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R Z2130 u97 97),Z6793,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z7151 u7 7) u37 37),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨Z5332,Z7563,Z5332,Z5332⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5389,(R Z7606 u37 37),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1340,(R Z6076 u6 6),Z1340,Z1340⟩,⟨Z2168,Z6817,Z2168,Z2168⟩,⟨Z3009,(R Z7172 u7 7),Z3009,Z3009⟩⟩,⟨⟨(R Z561 u73 73),Z5538,Z7758,(R Z561 u73 73)⟩,⟨Z1505,(R Z6300 u13 13),Z1505,Z1505⟩,⟨Z2334,(R (R (R Z6909 u6 6) u37 37) u74 74),Z2334,Z2334⟩,⟨Z3158,(R Z7276 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5692,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6556,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2507 113),(R Z6998 u6 6),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3465,Z7384,Z3465,Z3465⟩⟩,⟨⟨(R u21 Z1159 21),Z5833,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R Z1971 u118 118),(R Z6741 u7 7),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2820,(R Z7082 u7 7),Z2820,Z2820⟩,⟨Z4900,(R Z7496 u118 118),Z4900,Z4900⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5429,Z7622,(R (R Z295 u66 66) u69 69)⟩,⟨Z1378,(R Z6130 u7 7),Z1378,Z1378⟩,⟨(R u35 Z2204 35),Z6846,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3048,(R (R (R Z7194 u13 13) u37 37) u74 74),Z3048,Z3048⟩⟩,⟨⟨(R Z668 u69 69),Z5570,(R Z7805 u37 37),(R Z668 u69 69)⟩,⟨(R u96 Z1549 96),(R Z6348 u13 13),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2362 48),(R Z6928 u6 6),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3225,(R Z7297 u13 13),Z3225,Z3225⟩⟩,⟨⟨Z989,Z5724,Z989,Z989⟩,⟨(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R Z6628 u37 37),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u113 Z2612 113),(R Z7023 u6 6),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3619,(R (R Z7406 u13 13) u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u32 Z1210 32),Z5865,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2028 u99 99),(R (R Z6759 u74 74) u118 118),(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2862,(R (R Z7102 u7 7) u118 118),Z2862,Z2862⟩,⟨Z5028,Z7525,Z5028,Z5028⟩⟩⟩,⟨⟨⟨(R Z378 u7 7),Z5478,Z7696,(R Z378 u7 7)⟩,⟨Z1404,(R Z6158 u7 7),Z1404,Z1404⟩,⟨(R Z2239 u99 99),Z6870,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3087,(R Z7217 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z762,Z5597,Z7850,Z762⟩,⟨(R u96 Z1600 96),Z6408,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2407 48),(R Z6946 u6 6),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3261,Z7321,Z3261,Z3261⟩⟩,⟨⟨Z1024,Z5767,Z1024,Z1024⟩,⟨Z1858,(R Z6688 u118 118),Z1858,Z1858⟩,⟨Z2669,(R (R Z7046 u7 7) u74 74),Z2669,Z2669⟩,⟨Z3760,(R (R Z7436 u13 13) u37 37),Z3760,Z3760⟩⟩,⟨⟨Z1250,Z5978,Z1250,Z1250⟩,⟨(R u112 Z2070 112),Z6778,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2933 113),(R Z7131 u7 7),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z5241,Z7550,Z5241,Z5241⟩⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5504,Z7728,(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1445 96),(R Z6228 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2280 112),(R (R Z6890 u6 6) u7 7),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3132,(R Z7246 u74 74),Z3132,Z3132⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5652,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z6496,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2472 112),(R Z6969 u6 6),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3341,(R Z7357 u118 118),Z3341,Z3341⟩⟩,⟨⟨(R u21 (R u5 Z1056 5) 21),Z5801,(R u21 (R u5 Z1056 5) 21),(R u21 (R u5 Z1056 5) 21)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6723 u6 6) u37 37),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2750,(R Z7064 u7 7),Z2750,Z2750⟩,⟨Z3862,(R (R Z7464 u13 13) u37 37),Z3862,Z3862⟩⟩,⟨⟨Z1311,Z6014,Z1311,Z1311⟩,⟨(R (R Z2135 u73 73) u97 97),Z6799,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2982,(R Z7155 u7 7),Z2982,Z2982⟩,⟨Z5339,Z7578,Z5339,Z5339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z5362,Z7584,(R u67 (R u65 Z117 65) 67)⟩,⟨Z1316,(R (R Z6036 u6 6) u74 74),Z1316,Z1316⟩,⟨Z2142,Z6804,Z2142,Z2142⟩,⟨Z2991,(R Z7160 u7 7),Z2991,Z2991⟩⟩,⟨⟨Z522,Z5519,(R Z7745 u37 37),Z522⟩,⟨(R u96 Z1456 96),(R Z6262 u37 37),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2301,(R (R (R Z6896 u6 6) u7 7) u118 118),Z2301,Z2301⟩,⟨Z3143,(R Z7253 u74 74),Z3143,Z3143⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5661,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1651 96),(R Z6516 u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2477 112),(R Z6986 u6 6),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3399,(R Z7370 u37 37),Z3399,Z3399⟩⟩,⟨⟨(R u21 Z1102 21),Z5811,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1936,(R Z6728 u6 6),Z1936,Z1936⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R Z7069 u7 7) u13 13),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨Z3877,(R (R Z7469 u13 13) u118 118),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z5407,(R Z7611 u37 37),(R u67 Z175 67)⟩,⟨(R Z1356 u74 74),(R Z6096 u6 6),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2184 u74 74),(R Z6834 u118 118),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R Z7180 u37 37) u74 74),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z612 u74 74),Z5547,Z7764,(R Z612 u74 74)⟩,⟨(R Z1516 u85 85),(R (R Z6318 u13 13) u37 37),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2339,(R (R Z6914 u6 6) u74 74),Z2339,Z2339⟩,⟨Z3181,(R Z7282 u74 74),Z3181,Z3181⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5702,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1752,(R Z6604 u37 37),Z1752,Z1752⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R Z7011 u6 6) u37 37) u118 118),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3527,(R Z7390 u118 118),Z3527,Z3527⟩⟩,⟨⟨Z1192,Z5847,Z1192,Z1192⟩,⟨(R u35 Z1994 35),(R Z6746 u7 7),(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨Z2833,(R Z7089 u7 7),Z2833,Z2833⟩,⟨Z4946,Z7512,Z4946,Z4946⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5441,Z7628,(R u67 Z332 67)⟩,⟨Z1389,(R (R Z6140 u7 7) u37 37),Z1389,Z1389⟩,⟨Z2212,(R Z6859 u37 37),Z2212,Z2212⟩,⟨Z3054,(R Z7204 u74 74),Z3054,Z3054⟩⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z5577,Z7820,(R (R Z695 u6 6) u13 13)⟩,⟨(R u96 Z1560 96),(R Z6369 u37 37),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),(R (R Z6933 u6 6) u13 13),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3248,Z7307,Z3248,Z3248⟩⟩,⟨⟨Z995,Z5737,Z995,Z995⟩,⟨(R u35 Z1821 35),Z6644,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2645,(R (R Z7030 u6 6) u118 118),Z2645,Z2645⟩,⟨Z3675,(R Z7412 u13 13),Z3675,Z3675⟩⟩,⟨⟨(R u32 Z1221 32),Z5871,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),Z6765,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2876,(R Z7118 u7 7),Z2876,Z2876⟩,⟨Z5147,(R Z7539 u37 37),Z5147,Z5147⟩⟩⟩,⟨⟨⟨Z391,Z5490,(R Z7709 u37 37),Z391⟩,⟨Z1409,(R Z6172 u74 74),Z1409,Z1409⟩,⟨(R u48 Z2247 48),(R Z6875 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3103,(R Z7223 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z771,Z5623,Z771,Z771⟩,⟨(R u96 Z1605 96),(R Z6417 u37 37),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2430 112),(R Z6953 u6 6),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7329,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1030,Z5775,Z1030,Z1030⟩,⟨(R Z1865 u99 99),Z6704,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2676,(R (R Z7051 u7 7) u74 74),Z2676,Z2676⟩,⟨Z3826,(R Z7442 u13 13),Z3826,Z3826⟩⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5991,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2083,(R (R Z6785 u13 13) u37 37),Z2083,Z2083⟩,⟨Z2942,(R Z7136 u7 7),Z2942,Z2942⟩,⟨Z5308,Z7555,Z5308,Z5308⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z5375,Z7591,(R (R u67 Z139 67) u99 99)⟩,⟨Z1325,(R Z6048 u6 6),Z1325,Z1325⟩,⟨Z2151,(R Z6810 u37 37),Z2151,Z2151⟩,⟨Z2995,(R (R Z7165 u7 7) u118 118),Z2995,Z2995⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5529,Z7750,(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u21 Z1475 21),Z6280,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2327,(R (R Z6900 u6 6) u7 7),Z2327,Z2327⟩,⟨Z3147,(R (R Z7268 u37 37) u74 74),Z3147,Z3147⟩⟩,⟨⟨Z922,Z5670,Z922,Z922⟩,⟨(R u96 Z1655 96),Z6532,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2481 112),(R Z6990 u6 6),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3437,(R Z7374 u37 37),Z3437,Z3437⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5815,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1951,(R Z6732 u7 7),Z1951,Z1951⟩,⟨Z2797,(R (R Z7075 u7 7) u13 13),Z2797,Z2797⟩,⟨Z3885,(R Z7475 u13 13),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z187,Z5414,Z7615,Z187⟩,⟨Z1360,(R Z6108 u7 7),Z1360,Z1360⟩,⟨(R Z2188 u74 74),Z6838,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3032,(R Z7185 u74 74),Z3032,Z3032⟩⟩,⟨⟨(R Z617 u74 74),Z5557,(R Z7797 u37 37),(R Z617 u74 74)⟩,⟨(R u32 Z1530 32),(R Z6324 u13 13),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2343,(R Z6919 u6 6),Z2343,Z2343⟩,⟨(R Z3206 u118 118),(R Z7287 u74 74),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z969,Z5706,Z969,Z969⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6616 u37 37),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2556 113),(R Z7016 u6 6),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3564,Z7397,Z3564,Z3564⟩⟩,⟨⟨(R Z1196 u85 85),Z5852,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2013,(R Z6750 u74 74),Z2013,Z2013⟩,⟨Z2837,(R Z7093 u7 7),Z2837,Z2837⟩,⟨Z4979,(R Z7517 u118 118),Z4979,Z4979⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5460,(R Z7689 u37 37),(R u67 Z344 67)⟩,⟨Z1397,(R Z6146 u7 7),Z1397,Z1397⟩,⟨Z2227,Z6863,Z2227,Z2227⟩,⟨Z3075,(R Z7209 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R Z720 u74 74),Z5582,Z7831,(R Z720 u74 74)⟩,⟨(R u32 Z1577 32),Z6380,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2388 112),(R (R Z6939 u6 6) u13 13),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3253,Z7313,Z3253,Z3253⟩⟩,⟨⟨Z1014,Z5745,Z1014,Z1014⟩,⟨(R u35 Z1827 35),Z6660,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7037 u7 7) u74 74),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3688,(R Z7417 u13 13),Z3688,Z3688⟩⟩,⟨⟨(R u96 Z1236 96),(R Z5954 u6 6),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),(R Z6771 u37 37),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2891,(R (R Z7123 u7 7) u118 118),Z2891,Z2891⟩,⟨Z5208,(R Z7543 u37 37),Z5208,Z5208⟩⟩⟩,⟨⟨⟨Z404,Z5496,Z7714,Z404⟩,⟨(R u32 Z1420 32),(R Z6196 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2259 48),Z6880,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3109,(R Z7238 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z775,Z5636,Z775,Z775⟩,⟨Z1624,Z6428,Z1624,Z1624⟩,⟨(R u112 Z2434 112),(R Z6957 u6 6),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7345 u37 37),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1038,Z5781,Z1038,Z1038⟩,⟨(R Z1869 u99 99),(R (R Z6714 u6 6) u74 74),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2680,(R Z7055 u7 7),Z2680,Z2680⟩,⟨Z3830,(R (R Z7448 u13 13) u118 118),Z3830,Z3830⟩⟩,⟨⟨Z1287,(R Z6000 u37 37),Z1287,Z1287⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6789 u13 13),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2962,(R (R Z7148 u7 7) u37 37),Z2962,Z2962⟩,⟨Z5323,(R Z7560 u118 118),Z5323,Z5323⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z5381,Z7595,Z160⟩,⟨Z1335,(R (R Z6070 u6 6) u37 37),Z1335,Z1335⟩,⟨Z2164,Z6814,Z2164,Z2164⟩,⟨Z2999,(R Z7169 u7 7),Z2999,Z2999⟩⟩,⟨⟨(R u67 Z555 67),Z5534,Z7755,(R u67 Z555 67)⟩,⟨Z1498,Z6288,Z1498,Z1498⟩,⟨Z2331,(R (R Z6904 u6 6) u74 74),Z2331,Z2331⟩,⟨Z3155,(R (R Z7273 u74 74) u118 118),Z3155,Z3155⟩⟩,⟨⟨(R Z931 u81 81),Z5683,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1712,Z6548,Z1712,Z1712⟩,⟨(R u112 Z2485 112),(R Z6995 u6 6),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3455,Z7380,Z3455,Z3455⟩⟩,⟨⟨(R Z1147 u118 118),Z5830,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1959,(R Z6737 u7 7),Z1959,Z1959⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z7079 u7 7) u13 13),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨Z4858,(R Z7493 u37 37),Z4858,Z4858⟩⟩⟩,⟨⟨⟨Z289,Z5423,Z7619,Z289⟩,⟨Z1374,(R Z6116 u7 7),Z1374,Z1374⟩,⟨(R u35 Z2198 35),(R Z6843 u118 118),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3045,(R (R Z7189 u13 13) u74 74),Z3045,Z3045⟩⟩,⟨⟨Z660,Z5565,(R Z7801 u37 37),Z660⟩,⟨(R u96 Z1546 96),(R Z6336 u13 13),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),(R Z6925 u6 6),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3222,(R Z7293 u13 13),Z3222,Z3222⟩⟩,⟨⟨(R u67 Z979 67),Z5715,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R Z6625 u37 37),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163)⟩,⟨(R u113 Z2602 113),(R Z7020 u6 6),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3616,(R (R Z7403 u13 13) u37 37),Z3616,Z3616⟩⟩,⟨⟨(R Z1200 u85 85),Z5861,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2023,(R (R Z6756 u37 37) u74 74),Z2023,Z2023⟩,⟨Z2841,(R (R Z7099 u7 7) u37 37),Z2841,Z2841⟩,⟨Z5001,Z7521,Z5001,Z5001⟩⟩⟩,⟨⟨⟨Z353,Z5467,Z7693,Z353⟩,⟨Z1401,(R (R Z6151 u7 7) u118 118),Z1401,Z1401⟩,⟨(R Z2236 u99 99),Z6867,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3081,(R Z7213 u74 74),Z3081,Z3081⟩⟩,⟨⟨(R (R Z748 u7 7) u13 13),Z5586,Z7839,(R (R Z748 u7 7) u13 13)⟩,⟨(R u32 Z1581 32),Z6396,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),(R (R Z6943 u6 6) u13 13),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3258,Z7317,Z3258,Z3258⟩⟩,⟨⟨Z1018,Z5751,Z1018,Z1018⟩,⟨Z1844,(R Z6676 u118 118),Z1844,Z1844⟩,⟨Z2660,(R (R Z7042 u7 7) u74 74),Z2660,Z2660⟩,⟨Z3735,(R Z7421 u13 13),Z3735,Z3735⟩⟩,⟨⟨(R u96 Z1244 96),Z5968,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),Z6775,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2927 113),(R Z7127 u7 7),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z5233,(R Z7547 u118 118),Z5233,Z5233⟩⟩⟩,⟨⟨⟨Z475,Z5501,Z7719,Z475⟩,⟨(R u32 Z1432 32),(R Z6218 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2274 112),(R (R (R Z6886 u6 6) u7 7) u13 13),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R Z7243 u74 74) u118 118),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5648,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),Z6440,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2456 48),(R Z6964 u6 6),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3335,(R Z7354 u37 37),Z3335,Z3335⟩⟩,⟨⟨(R u21 Z1044 21),Z5786,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1905,(R Z6718 u6 6),Z1905,Z1905⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7061 u7 7),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3859,(R (R Z7461 u13 13) u37 37),Z3859,Z3859⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z6006,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6795,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7152 u7 7),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨Z5334,Z7564,Z5334,Z5334⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5401,(R (R Z7607 u37 37) u118 118),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1342,(R Z6078 u6 6),Z1342,Z1342⟩,⟨Z2170,Z6829,Z2170,Z2170⟩,⟨Z3018,(R Z7174 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z567,Z5539,(R Z7759 u118 118),Z567⟩,⟨Z1511,(R Z6308 u13 13),Z1511,Z1511⟩,⟨Z2335,(R (R Z6910 u6 6) u74 74),Z2335,Z2335⟩,⟨Z3163,(R Z7277 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z936,Z5693,Z936,Z936⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6560,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2508 113),(R Z6999 u6 6),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3467,Z7385,Z3467,Z3467⟩⟩,⟨⟨(R u21 Z1161 21),Z5834,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z1974 u118 118),(R Z6742 u7 7),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2821,(R Z7084 u7 7),Z2821,Z2821⟩,⟨Z4903,Z7497,Z4903,Z4903⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5430,(R Z7623 u118 118),(R (R Z296 u66 66) u69 69)⟩,⟨Z1380,(R Z6132 u7 7),Z1380,Z1380⟩,⟨Z2205,Z6847,Z2205,Z2205⟩,⟨Z3049,(R (R Z7196 u13 13) u74 74),Z3049,Z3049⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5571,(R Z7806 u37 37),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),Z6352,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),(R Z6929 u6 6),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3226,(R (R Z7299 u13 13) u37 37),Z3226,Z3226⟩⟩,⟨⟨Z990,Z5727,Z990,Z990⟩,⟨(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),Z6632,(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u113 Z2614 113),(R Z7025 u6 6),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3620,(R Z7407 u13 13),Z3620,Z3620⟩⟩,⟨⟨(R u32 Z1215 32),Z5866,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2032 48),(R Z6760 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2865,(R Z7103 u7 7),Z2865,Z2865⟩,⟨Z5053,Z7527,Z5053,Z5053⟩⟩⟩,⟨⟨⟨(R Z379 u6 6),Z5480,(R Z7705 u37 37),(R Z379 u6 6)⟩,⟨Z1405,(R Z6160 u7 7),Z1405,Z1405⟩,⟨(R Z2240 u99 99),Z6871,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3088,(R (R Z7219 u37 37) u74 74),Z3088,Z3088⟩⟩,⟨⟨Z763,Z5601,Z763,Z763⟩,⟨(R u96 Z1601 96),Z6409,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2410 48),(R Z6948 u6 6),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3262,Z7322,Z3262,Z3262⟩⟩,⟨⟨Z1025,Z5768,Z1025,Z1025⟩,⟨Z1859,Z6692,Z1859,Z1859⟩,⟨Z2670,(R (R Z7047 u7 7) u74 74),Z2670,Z2670⟩,⟨Z3761,(R Z7437 u13 13),Z3761,Z3761⟩⟩,⟨⟨Z1254,Z5980,Z1254,Z1254⟩,⟨(R u112 Z2071 112),(R Z6779 u13 13),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2934 113),(R (R Z7132 u7 7) u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z5264,Z7551,Z5264,Z5264⟩⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5505,(R Z7741 u37 37),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1446 96),(R Z6232 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2281 112),(R (R Z6891 u6 6) u7 7),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3133,(R (R Z7249 u37 37) u74 74),Z3133,Z3133⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5655,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),(R Z6504 u37 37),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2473 112),(R Z6970 u6 6),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3393,Z7358,Z3393,Z3393⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5803,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6724 u6 6),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2754,(R Z7065 u7 7),Z2754,Z2754⟩,⟨Z3863,(R (R Z7465 u13 13) u37 37),Z3863,Z3863⟩⟩,⟨⟨Z1312,Z6016,Z1312,Z1312⟩,⟨Z2136,Z6800,Z2136,Z2136⟩,⟨Z2984,(R Z7156 u7 7),Z2984,Z2984⟩,⟨Z5352,(R Z7580 u37 37),Z5352,Z5352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5368,Z7586,(R u67 (R u65 Z125 65) 67)⟩,⟨Z1317,(R Z6038 u6 6),Z1317,Z1317⟩,⟨Z2144,Z6805,Z2144,Z2144⟩,⟨Z2992,(R Z7161 u7 7),Z2992,Z2992⟩⟩,⟨⟨Z531,Z5521,(R Z7746 u37 37),Z531⟩,⟨(R u96 Z1457 96),Z6268,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2307,(R (R Z6897 u6 6) u7 7),Z2307,Z2307⟩,⟨Z3144,(R Z7254 u74 74),Z3144,Z3144⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5666,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1652 96),Z6520,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2478 112),(R (R Z6987 u6 6) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3433,(R Z7371 u37 37),Z3433,Z3433⟩⟩,⟨⟨(R Z1121 u6 6),Z5812,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1941,(R Z6729 u6 6),Z1941,Z1941⟩,⟨Z2787,(R (R Z7071 u7 7) u13 13),Z2787,Z2787⟩,⟨Z3880,(R Z7470 u13 13),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z5410,Z7612,(R u67 Z176 67)⟩,⟨(R Z1357 u74 74),(R Z6100 u6 6),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2185 u74 74),Z6835,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3029,(R Z7181 u74 74),Z3029,Z3029⟩⟩,⟨⟨(R Z613 u74 74),Z5548,Z7765,(R Z613 u74 74)⟩,⟨(R Z1517 u85 85),(R (R Z6319 u13 13) u37 37),(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2340,(R (R Z6916 u6 6) u74 74),Z2340,Z2340⟩,⟨Z3184,(R (R Z7283 u74 74) u118 118),Z3184,Z3184⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5703,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1755,(R Z6608 u37 37),Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R (R Z7013 u6 6) u37 37),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3528,Z7392,Z3528,Z3528⟩⟩,⟨⟨Z1193,Z5848,Z1193,Z1193⟩,⟨(R (R Z2001 u7 7) u37 37),(R Z6747 u7 7),(R (R Z2001 u7 7) u37 37),(R (R Z2001 u7 7) u37 37)⟩,⟨Z2834,(R (R Z7090 u7 7) u118 118),Z2834,Z2834⟩,⟨Z4952,(R Z7514 u37 37),Z4952,Z4952⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5453,Z7629,(R u67 Z333 67)⟩,⟨Z1390,(R Z6141 u7 7),Z1390,Z1390⟩,⟨Z2218,(R Z6860 u37 37),Z2218,Z2218⟩,⟨Z3060,(R Z7205 u74 74),Z3060,Z3060⟩⟩,⟨⟨(R Z697 u6 6),Z5579,Z7822,(R Z697 u6 6)⟩,⟨(R u96 Z1561 96),(R Z6371 u37 37),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),(R (R Z6935 u6 6) u13 13),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3249,Z7309,Z3249,Z3249⟩⟩,⟨⟨Z999,Z5741,Z999,Z999⟩,⟨(R u35 Z1822 35),Z6648,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2646,(R Z7031 u6 6),Z2646,Z2646⟩,⟨Z3677,(R Z7413 u13 13),Z3677,Z3677⟩⟩,⟨⟨(R u96 Z1229 96),Z5872,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),Z6766,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2885,(R (R Z7120 u7 7) u37 37),Z2885,Z2885⟩,⟨Z5164,(R Z7540 u37 37),Z5164,Z5164⟩⟩⟩,⟨⟨⟨Z392,Z5492,(R Z7710 u37 37),Z392⟩,⟨Z1410,(R (R Z6176 u13 13) u74 74),Z1410,Z1410⟩,⟨(R u48 Z2248 48),(R Z6876 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3104,(R Z7224 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z772,Z5624,Z772,Z772⟩,⟨(R u96 Z1606 96),(R Z6419 u37 37),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2431 112),(R (R Z6954 u6 6) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7330,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1031,Z5776,Z1031,Z1031⟩,⟨(R Z1866 u99 99),Z6708,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2677,(R (R Z7052 u7 7) u74 74),Z2677,Z2677⟩,⟨Z3827,(R (R Z7445 u13 13) u37 37),Z3827,Z3827⟩⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5992,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2084,(R Z6786 u13 13),Z2084,Z2084⟩,⟨Z2946,(R (R Z7145 u7 7) u37 37),Z2946,Z2946⟩,⟨Z5309,Z7556,Z5309,Z5309⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z5376,(R Z7592 u118 118),Z141⟩,⟨Z1327,(R Z6060 u6 6),Z1327,Z1327⟩,⟨Z2154,Z6811,Z2154,Z2154⟩,⟨Z2996,(R (R Z7166 u7 7) u118 118),Z2996,Z2996⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5531,Z7751,(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1479,Z6282,Z1479,Z1479⟩,⟨Z2328,(R (R Z6901 u6 6) u74 74),Z2328,Z2328⟩,⟨Z3152,(R (R Z7269 u37 37) u74 74),Z3152,Z3152⟩⟩,⟨⟨Z924,Z5671,Z924,Z924⟩,⟨(R u96 Z1656 96),(R Z6538 u37 37),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2482 112),(R Z6991 u6 6),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3451,(R Z7375 u37 37),Z3451,Z3451⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5816,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1954,(R (R Z6733 u7 7) u13 13),Z1954,Z1954⟩,⟨Z2807,(R (R Z7076 u7 7) u13 13),Z2807,Z2807⟩,⟨Z4745,(R Z7484 u13 13),Z4745,Z4745⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5415,Z7616,(R Z193 u66 66)⟩,⟨Z1362,(R (R Z6110 u7 7) u13 13),Z1362,Z1362⟩,⟨Z2189,(R Z6840 u37 37),Z2189,Z2189⟩,⟨Z3035,(R Z7186 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z647,Z5558,(R (R Z7798 u37 37) u118 118),Z647⟩,⟨(R u32 Z1532 32),(R Z6326 u13 13),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2344,(R Z6921 u6 6),Z2344,Z2344⟩,⟨(R Z3208 u118 118),(R Z7289 u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u67 Z970 67),Z5707,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6618 u37 37),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2557 113),(R (R Z7017 u6 6) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3566,(R Z7398 u13 13),Z3566,Z3566⟩⟩,⟨⟨(R Z1197 u85 85),Z5857,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2017,(R Z6751 u74 74),Z2017,Z2017⟩,⟨Z2838,(R Z7094 u7 7),Z2838,Z2838⟩,⟨Z4984,Z7518,Z4984,Z4984⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z5461,Z7690,(R u67 Z345 67)⟩,⟨Z1398,(R Z6148 u7 7),Z1398,Z1398⟩,⟨Z2228,(R Z6864 u118 118),Z2228,Z2228⟩,⟨Z3077,(R (R Z7210 u74 74) u118 118),Z3077,Z3077⟩⟩,⟨⟨(R Z723 u74 74),Z5583,(R Z7834 u118 118),(R Z723 u74 74)⟩,⟨(R u32 Z1578 32),(R Z6384 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),(R (R Z6940 u6 6) u13 13),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3254,Z7314,Z3254,Z3254⟩⟩,⟨⟨Z1015,Z5746,Z1015,Z1015⟩,⟨(R u35 Z1828 35),Z6664,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z7038 u7 7) u13 13) u74 74),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3708,(R (R Z7418 u13 13) u118 118),Z3708,Z3708⟩⟩,⟨⟨(R u96 Z1238 96),(R Z5956 u6 6),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),Z6772,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2892 u118 118),(R Z7124 u7 7),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z5220,(R Z7544 u37 37),Z5220,Z5220⟩⟩⟩,⟨⟨⟨Z405,Z5497,Z7715,Z405⟩,⟨(R u32 Z1425 32),(R Z6208 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),Z6881,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3115,(R (R Z7240 u37 37) u74 74),Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5637,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1629 32),(R Z6432 u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2435 112),(R Z6958 u6 6),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7346,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1039,Z5782,Z1039,Z1039⟩,⟨Z1870,(R Z6715 u6 6),Z1870,Z1870⟩,⟨(R u113 Z2718 113),(R Z7057 u7 7),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3831,(R Z7449 u13 13),Z3831,Z3831⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z6001,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6790 u13 13),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2965,(R (R Z7149 u7 7) u37 37),Z2965,Z2965⟩,⟨Z5329,Z7561,Z5329,Z5329⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z5386,Z7596,Z161⟩,⟨Z1337,(R (R Z6071 u6 6) u37 37),Z1337,Z1337⟩,⟨Z2165,Z6815,Z2165,Z2165⟩,⟨Z3005,(R Z7170 u7 7),Z3005,Z3005⟩⟩,⟨⟨Z557,Z5535,Z7756,Z557⟩,⟨Z1499,Z6292,Z1499,Z1499⟩,⟨Z2332,(R (R Z6906 u6 6) u74 74),Z2332,Z2332⟩,⟨Z3156,(R Z7274 u74 74),Z3156,Z3156⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5684,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1723,(R Z6552 u118 118),Z1723,Z1723⟩,⟨(R u112 Z2487 112),(R (R Z6996 u6 6) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3460,Z7381,Z3460,Z3460⟩⟩,⟨⟨Z1148,Z5831,Z1148,Z1148⟩,⟨Z1963,(R Z6738 u7 7),Z1963,Z1963⟩,⟨Z2815,(R (R Z7080 u7 7) u13 13),Z2815,Z2815⟩,⟨Z4862,Z7494,Z4862,Z4862⟩⟩⟩,⟨⟨⟨Z293,Z5424,Z7620,Z293⟩,⟨Z1375,(R Z6120 u7 7),Z1375,Z1375⟩,⟨(R u35 Z2200 35),Z6844,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3046,(R (R Z7191 u13 13) u74 74),Z3046,Z3046⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5568,(R Z7802 u37 37),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),(R Z6340 u13 13),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),(R Z6926 u6 6),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3223,(R Z7294 u13 13),Z3223,Z3223⟩⟩,⟨⟨Z980,Z5721,Z980,Z980⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R Z6626 u37 37),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163)⟩,⟨(R u113 Z2603 113),(R Z7021 u6 6),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3617,(R Z7404 u13 13),Z3617,Z3617⟩⟩,⟨⟨(R u32 Z1203 32),Z5862,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2024 u99 99),(R Z6757 u74 74),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2852,(R Z7100 u7 7),Z2852,Z2852⟩,⟨Z5008,(R Z7523 u37 37),Z5008,Z5008⟩⟩⟩,⟨⟨⟨(R (R Z374 u6 6) u7 7),Z5475,Z7694,(R (R Z374 u6 6) u7 7)⟩,⟨Z1402,(R (R Z6152 u7 7) u118 118),Z1402,Z1402⟩,⟨(R Z2237 u99 99),Z6868,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3082,(R Z7214 u74 74),Z3082,Z3082⟩⟩,⟨⟨(R Z749 u7 7),Z5591,Z7840,(R Z749 u7 7)⟩,⟨(R u32 Z1582 32),Z6398,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),(R (R Z6944 u6 6) u13 13),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3259,Z7318,Z3259,Z3259⟩⟩,⟨⟨Z1019,Z5760,Z1019,Z1019⟩,⟨Z1856,(R Z6680 u118 118),Z1856,Z1856⟩,⟨Z2664,(R (R Z7043 u7 7) u74 74),Z2664,Z2664⟩,⟨Z3758,(R Z7422 u13 13),Z3758,Z3758⟩⟩,⟨⟨(R u96 Z1245 96),(R Z5970 u13 13),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),Z6776,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2928 113),(R (R Z7129 u7 7) u37 37),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z5235,Z7548,Z5235,Z5235⟩⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5502,Z7720,(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1440 96),(R Z6220 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2275 112),(R (R Z6887 u6 6) u7 7),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7244 u74 74),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5649,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),Z6444,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),(R (R Z6966 u6 6) u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3337,Z7355,Z3337,Z3337⟩⟩,⟨⟨(R u21 (R u5 Z1045 5) 21),Z5787,(R u21 (R u5 Z1045 5) 21),(R u21 (R u5 Z1045 5) 21)⟩,⟨Z1911,(R Z6720 u6 6),Z1911,Z1911⟩,⟨Z2748,(R Z7062 u7 7),Z2748,Z2748⟩,⟨Z3860,(R (R Z7462 u13 13) u37 37),Z3860,Z3860⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z6008,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6796,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R Z7153 u7 7) u118 118),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨Z5336,Z7565,Z5336,Z5336⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5404,(R Z7608 u37 37),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1348,(R (R Z6084 u6 6) u118 118),Z1348,Z1348⟩,⟨Z2176,(R Z6831 u37 37),Z2176,Z2176⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7175 u74 74),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z588,Z5540,(R Z7760 u118 118),Z588⟩,⟨(R Z1513 u85 85),(R Z6310 u13 13),(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2336,(R (R Z6911 u6 6) u74 74),Z2336,Z2336⟩,⟨Z3166,(R Z7279 u74 74),Z3166,Z3166⟩⟩,⟨⟨Z941,Z5694,Z941,Z941⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6564,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2511 113),(R Z7000 u6 6),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3510,Z7386,Z3510,Z3510⟩⟩,⟨⟨Z1180,Z5836,Z1180,Z1180⟩,⟨(R Z1976 u118 118),(R (R Z6743 u7 7) u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2822,(R Z7085 u7 7),Z2822,Z2822⟩,⟨Z4924,Z7498,Z4924,Z4924⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5432,(R Z7624 u118 118),(R (R Z298 u66 66) u69 69)⟩,⟨Z1383,(R (R Z6137 u7 7) u37 37),Z1383,Z1383⟩,⟨(R u35 Z2206 35),(R Z6856 u37 37),(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z3050,(R (R (R Z7197 u13 13) u74 74) u118 118),Z3050,Z3050⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5573,(R Z7807 u37 37),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1557 96),Z6360,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2375 112),(R Z6930 u6 6),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3234,(R Z7303 u13 13),Z3234,Z3234⟩⟩,⟨⟨Z991,Z5728,Z991,Z991⟩,⟨Z1818,(R Z6636 u118 118),Z1818,Z1818⟩,⟨(R u113 Z2616 113),(R (R Z7027 u6 6) u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3656,(R Z7408 u13 13),Z3656,Z3656⟩⟩,⟨⟨(R u32 Z1216 32),Z5867,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2035 48),(R Z6761 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2866,(R Z7104 u7 7),Z2866,Z2866⟩,⟨Z5054,Z7528,Z5054,Z5054⟩⟩⟩,⟨⟨⟨Z380,Z5484,(R Z7706 u37 37),Z380⟩,⟨Z1406,(R Z6164 u7 7),Z1406,Z1406⟩,⟨(R Z2241 u99 99),Z6872,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3092,(R Z7220 u74 74),Z3092,Z3092⟩⟩,⟨⟨Z764,Z5605,Z764,Z764⟩,⟨(R u96 Z1602 96),Z6410,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2411 48),(R Z6949 u6 6),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3264,(R Z7324 u37 37),Z3264,Z3264⟩⟩,⟨⟨Z1027,Z5770,Z1027,Z1027⟩,⟨Z1860,Z6696,Z1860,Z1860⟩,⟨Z2672,(R (R (R Z7048 u7 7) u74 74) u118 118),Z2672,Z2672⟩,⟨Z3762,(R Z7438 u13 13),Z3762,Z3762⟩⟩,⟨⟨Z1255,Z5988,Z1255,Z1255⟩,⟨(R u112 Z2073 112),(R Z6780 u13 13),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2936 113),(R Z7133 u7 7),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z5266,(R Z7552 u118 118),Z5266,Z5266⟩⟩⟩,⟨⟨⟨Z512,Z5506,(R Z7742 u37 37),Z512⟩,⟨(R u96 Z1450 96),Z6244,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2285 112),(R (R (R Z6893 u6 6) u7 7) u37 37),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3134,(R Z7250 u74 74),Z3134,Z3134⟩⟩,⟨⟨Z883,Z5657,Z883,Z883⟩,⟨(R u96 Z1648 96),Z6508,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2474 112),(R Z6982 u6 6),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3394,Z7359,Z3394,Z3394⟩⟩,⟨⟨Z1095,Z5807,Z1095,Z1095⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6725 u6 6),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z7066 u7 7),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨Z3873,(R (R Z7466 u13 13) u37 37),Z3873,Z3873⟩⟩,⟨⟨Z1313,Z6020,Z1313,Z1313⟩,⟨Z2138,(R Z6801 u118 118),Z2138,Z2138⟩,⟨Z2985,(R Z7157 u7 7),Z2985,Z2985⟩,⟨Z5353,Z7581,Z5353,Z5353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39724 ok39724)
