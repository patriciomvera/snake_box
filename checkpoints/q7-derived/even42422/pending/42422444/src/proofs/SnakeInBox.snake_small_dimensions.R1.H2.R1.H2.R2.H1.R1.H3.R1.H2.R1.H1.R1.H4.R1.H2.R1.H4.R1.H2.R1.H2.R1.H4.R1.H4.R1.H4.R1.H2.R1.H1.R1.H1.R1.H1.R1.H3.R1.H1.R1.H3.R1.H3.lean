import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s17332 : Store4 := (node (node (node (node (node (node (lf 172045) (lf 1157560358258262098) (lf 172045) (lf 172045)) (lf 57730333745221) (lf 62129856946281) (lf 8855364983772758523934)) (node (node (lf 990895282853224602) (lf 16778215438) (lf 990895282853224602) (lf 990895282853224602)) (lf 7583965257) (lf 69827377979451) (lf 9372080992216517935150)) (node (node (lf 3288719401) (lf 127554355527716) (lf 3288719401) (lf 3288719401)) (lf 14564384921) (lf 3326231) (lf 9372081013107238862932)) (node (node (lf 105015911276699) (lf 129756465823826) (lf 105015911276699) (lf 105015911276699)) (lf 1810641) (lf 3228003) (lf 17248321572))) (node (node (node (lf 24740957921293) (lf 9395355660) (lf 24740957921293) (lf 24740957921293)) (lf 119860593524939) (lf 16309182643) (lf 9371846801737359360040)) (node (node (lf 1319069) (lf 14093533204) (lf 1319069) (lf 1319069)) (lf 185823505596499) (lf 68727732019293) (lf 9298276005921082507318)) (node (node (lf 102816619602099) (lf 14093533222) (lf 102816619602099) (lf 102816619602099)) (lf 138003676356819) (lf 3408169) (lf 9372081028500401651824)) (node (node (lf 16980091061) (lf 16778215534) (lf 16980091061) (lf 16980091061)) (lf 66528037642281) (lf 3277173) (lf 141303619682342))) (node (node (node (lf 10035389090458612408334) (lf 127552744914956) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 121509793849541) (lf 69827109511255) (lf 9371927868729675431980)) (node (node (lf 1384489) (lf 11006148630) (lf 1384489) (lf 1384489)) (lf 102762974726248130400632852) (lf 115457138711704186634616894) (lf 8855355999663247949896)) (node (node (lf 134702591025317) (lf 111062620389426) (lf 134702591025317) (lf 134702591025317)) (lf 6241755165) (lf 3178821) (lf 141300800765966)) (node (lf 1564849) (lf 8255283307) (lf 3416479) (lf 17248911468))) (node (node (node (lf 1269787) (lf 7382138894) (lf 1269787) (lf 1269787)) (lf 61028331806795) (lf 9372058511608756486326) (lf 9150485876150976970798)) (node (node (lf 103915460010125) (lf 10335338522) (lf 103915460010125) (lf 103915460010125)) (lf 65426781003799) (lf 3318163) (lf 8855419052257054507084)) (node (node (lf 8120639541) (lf 13556596806) (lf 8120639541) (lf 8120639541)) (lf 14967070927) (lf 3195219) (lf 17247879188)) (node (lf 5704851525) (lf 13429734148749316948012) (lf 9372026936926361485336) (lf 141300800766022)))) (node (node (node (node (lf 565269) (lf 1157559260223012968) (lf 565269) (lf 565269)) (lf 128107668906181) (lf 1153054011597586608) (lf 9372080983420424912926)) (node (node (lf 52228882915343) (lf 10334978068) (lf 52228882915343) (lf 52228882915343)) (lf 14027448521) (lf 13946306040904549089338) (lf 8855364995867386429492)) (node (node (lf 3288670225) (lf 135250937036836) (lf 3288670225) (lf 3288670225)) (lf 16711885001) (lf 3490073) (lf 9150666042126304673878)) (node (node (lf 1126004373065261234) (lf 137453047332946) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 2105553) (lf 3178857) (lf 141298250924068))) (node (node (node (lf 112711552868493) (lf 84671790792716) (lf 112711552868493) (lf 112711552868493)) (lf 1679437) (lf 66528305913909) (lf 8855419032465845207080)) (node (node (lf 3557105701) (lf 16375513108) (lf 3557105701) (lf 3557105701)) (lf 119861130461395) (lf 114852675792886373586534460) (lf 9371864826031473524794)) (node (node (lf 133053122248883) (lf 16375513126) (lf 133053122248883) (lf 133053122248883)) (lf 120410684874907) (lf 3391789) (lf 141300800765985)) (node (node (lf 8523341855) (lf 1062947375977168946) (lf 8523341855) (lf 8523341855)) (lf 1621361844068098088) (lf 3277175) (lf 17248436274))) (node (node (node (lf 936845490254913676) (lf 135249326424076) (lf 936845490254913676) (lf 936845490254913676)) (lf 130305886871693) (lf 1684412239320891446) (lf 9372080991117006307372)) (node (node (lf 128104984289445) (lf 13153894422) (lf 128104984289445) (lf 128104984289445)) (lf 134704470319301) (lf 1153061708849987774) (lf 8855365006862502707272)) (node (node (lf 1098981675520925860) (lf 134152364916786) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16980353243) (lf 3260743) (lf 141304022384654)) (node (lf 1548465) (lf 8255266891) (lf 3383707) (lf 17248993398))) (node (node (node (lf 120409073885339) (lf 10334978062) (lf 120409073885339) (lf 120409073885339)) (lf 61029271330887) (lf 113643749955258445950943288) (lf 8855364992568851546158)) (node (node (lf 1062952877965025444) (lf 129752707727386) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 135804653068499) (lf 3482023) (lf 9298276018015710412876)) (node (node (lf 12416639145) (lf 901190) (lf 12416639145) (lf 12416639145)) (lf 14967038111) (lf 3342675) (lf 17247551510)) (node (lf 14228717765) (lf 1135039063399415980) (lf 9371864809538799108124) (lf 141303753916486)))) (node (node (node (node (lf 1646737) (lf 1157559260491448428) (lf 1646737) (lf 1646737)) (lf 1663051) (lf 16846332147) (lf 8855220874082240544808)) (node (node (lf 999903581619609754) (lf 311316) (lf 999903581619609754) (lf 999903581619609754)) (lf 16174948553) (lf 9372081034555501134042) (lf 9371864823832450269238)) (node (node (lf 11879686289) (lf 9224281854147646013476) (lf 11879686289) (lf 11879686289)) (lf 50033349713947) (lf 3359007) (lf 9372081014206750490710)) (node (node (lf 8389107757) (lf 135255500439656) (lf 8389107757) (lf 8389107757)) (lf 1925351) (lf 3244399) (lf 1157562554194542628))) (node (node (node (lf 112161729937549) (lf 9395552268) (lf 112161729937549) (lf 112161729937549)) (lf 42336231399437) (lf 1675407238955171892) (lf 7600842279266732589100)) (node (node (lf 11544101029) (lf 1126007667169984532) (lf 11544101029) (lf 11544101029)) (lf 1744981) (lf 139105067180221) (lf 9298122885732774887482)) (node (node (lf 29140480991253) (lf 107759522054182) (lf 29140480991253) (lf 29140480991253)) (lf 8191345281055680184474) (lf 3309875) (lf 17248124940)) (node (node (lf 12819292319) (lf 1062960570116702282) (lf 12819292319) (lf 12819292319)) (lf 136904835670185) (lf 3449251) (lf 573473))) (node (node (node (lf 30238650343447) (lf 163854) (lf 30238650343447) (lf 30238650343447)) (lf 130306960629957) (lf 135805995245751) (lf 7896026214343152943150)) (node (node (lf 1044936280432255140) (lf 15838576662) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 990910679573217476) (lf 1056881) (lf 9372026963314640552008)) (node (node (lf 65424633159703) (lf 111063828348996) (lf 65424633159703) (lf 65424633159703)) (lf 14832803997) (lf 3457353) (lf 270356)) (node (lf 1515681) (lf 137454793089226) (lf 9371765723749927010320) (lf 141300398080068))) (node (node (node (lf 119859250954395) (lf 13153894414) (lf 119859250954395) (lf 119859250954395)) (lf 122059751022794) (lf 136905775554793) (lf 8855401021365870575662)) (node (node (lf 61026049777679) (lf 11006165028) (lf 61026049777679) (lf 61026049777679)) (lf 135254830153943) (lf 3293455) (lf 8855401038958056620110)) (node (node (lf 12416622745) (lf 115462277578826) (lf 12416622745) (lf 12416622745)) (lf 761937) (lf 3408225) (lf 17248239642)) (node (lf 1468220762757857351) (lf 69826572574827) (lf 9372026939125384740892) (lf 1157554860163170378)))) (node (node (node (node (lf 13490266257) (lf 141303753916526) (lf 13490266257) (lf 13490266257)) (lf 1486246157188972619) (lf 16577880275) (lf 7600959370658021179432)) (node (node (lf 270365) (lf 11945787412) (lf 270365) (lf 270365)) (lf 1522266157846528083) (lf 9298289549712696230074) (lf 9371900852629469298742)) (node (node (lf 32439284441139) (lf 11945787430) (lf 32439284441139) (lf 32439284441139)) (lf 138003542139091) (lf 3227943) (lf 9298276025712291807322)) (node (node (lf 12685107357) (lf 135255768875116) (lf 12685107357) (lf 12685107357)) (lf 16577798375) (lf 3441009) (lf 17247551526))) (node (node (node (lf 43433863553039) (lf 107761535320076) (lf 43433863553039) (lf 43433863553039)) (lf 59928551661581) (lf 1135043461982863540) (lf 9371864818334892130348)) (node (node (lf 1324087980348211239) (lf 1062960569982205972) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 51132995510293) (lf 9445872510601273245884) (lf 9150666026733141884986)) (node (node (lf 93091568025198314593222676) (lf 1126029657402867750) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8389369947) (lf 3440961) (lf 17247158286)) (node (lf 466993) (lf 1117020816129196200) (lf 3195259) (lf 17248632906))) (node (node (node (lf 1252047979033116695) (lf 111055640625166) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 8117504253868195217548) (lf 9372063017957968363702) (lf 9297996778346138517550)) (node (node (lf 11068532865974057410572) (lf 16778215446) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 48934106587159) (lf 2105585) (lf 9371873843126332932172)) (node (node (lf 1107989974287311026) (lf 13154238532) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 8523604055) (lf 3244363) (lf 17247551508)) (node (lf 2105505) (lf 68727060930605) (lf 7600842268271616311320) (lf 141300398407748))) (node (node (node (lf 85837127663781805736280084) (lf 15570108430) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7583965263) (lf 9445854497302812229816) (lf 9150666020136072118318)) (node (node (lf 1441967) (lf 107763145932836) (lf 1441967) (lf 1441967)) (lf 8120901657) (lf 3490065) (lf 9372026966613175435342)) (node (node (lf 1531963) (lf 134153975529546) (lf 1531963) (lf 1531963)) (lf 1827025) (lf 3514795) (lf 1157552657918656538)) (node (lf 1646665) (lf 69826438094895) (lf 8855220868584682405918) (lf 1157562556744679498))))) (node (node (node (node (node (lf 303117) (lf 1157562557281550418) (lf 303117) (lf 303117)) (lf 12101532535098593321028) (lf 111225898279995991998988336) (lf 9371873817837565493278)) (node (node (lf 990895282853224588) (lf 2550317076) (lf 990895282853224588) (lf 990895282853224588)) (lf 5436416017) (lf 68727731871803) (lf 9371765743541136310324)) (node (node (lf 3288719377) (lf 129753378816036) (lf 3288719377) (lf 3288719377)) (lf 14564368585) (lf 3408153) (lf 8855419057754612645974)) (node (node (lf 138001528610995) (lf 14093762642) (lf 138001528610995) (lf 138001528610995)) (lf 2105565) (lf 3260771) (lf 141298250596388))) (node (node (node (lf 42333143965709) (lf 76968364245004) (lf 42333143965709) (lf 42333143965709)) (lf 128656686547147) (lf 2007157) (lf 9371864816135868874792)) (node (node (lf 1319065) (lf 15570108436) (lf 1319065) (lf 1319065)) (lf 120410953392339) (lf 68727732019261) (lf 9372062982216054931510)) (node (node (lf 133602945179827) (lf 15570108454) (lf 133602945179827) (lf 133602945179827)) (lf 122610245066907) (lf 3424553) (lf 9372081032898448162936)) (node (node (lf 12684992669) (lf 135256305746036) (lf 12684992669) (lf 12684992669)) (lf 62129453998121) (lf 3309941) (lf 141303753916454))) (node (node (node (lf 10035389090458612408332) (lf 129751768203276) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 130305886871749) (lf 69827109511223) (lf 9150666019036560490540)) (node (node (lf 57727112241189) (lf 311318) (lf 57727112241189) (lf 57727112241189)) (lf 102762974726248130400518164) (lf 140204578889919) (lf 9150503904843137646664)) (node (node (lf 134702859460773) (lf 127555295051826) (lf 134702859460773) (lf 134702859460773)) (lf 8389369885) (lf 3293509) (lf 141302814277646)) (node (lf 1564833) (lf 7315742795) (lf 3441021) (lf 1319022))) (node (node (node (lf 32437673631771) (lf 134148203380750) (lf 32437673631771) (lf 32437673631771)) (lf 61028197556295) (lf 66528440393833) (lf 9371846805035894243374)) (node (node (lf 130304812884133) (lf 111061009776666) (lf 130304812884133) (lf 130304812884133)) (lf 65427317907479) (lf 3350935) (lf 9371927886321861476428)) (node (node (lf 8120639529) (lf 14093533254) (lf 8120639529) (lf 8120639529)) (lf 17114587355) (lf 3227987) (lf 141303619682324)) (node (lf 1459212463857270853) (lf 13429788191944845393964) (lf 9372080980121890029592) (lf 141302814277702)))) (node (node (node (node (lf 565285) (lf 1157560359734657128) (lf 565285) (lf 565285)) (lf 14564270277) (lf 1153054011597390000) (lf 7379481348182792060968)) (node (node (lf 52228882882575) (lf 11006148628) (lf 52228882882575) (lf 52228882882575)) (lf 14027432137) (lf 140204578791611) (lf 8855419039062914973748)) (node (node (lf 7583703081) (lf 137449960325156) (lf 7583703081) (lf 7583703081)) (lf 16711884953) (lf 3375389) (lf 9298239994716249522262)) (node (node (lf 9224227824150620029082) (lf 129757942218856) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1712289) (lf 3211625) (lf 1157559255659610148))) (node (node (node (lf 112711552966797) (lf 90169349013516) (lf 112711552966797) (lf 112711552966797)) (lf 59928820162635) (lf 68727329169461) (lf 9150566937645734903848)) (node (node (lf 1315079681447624741) (lf 16509747220) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 133055269994707) (lf 139105067245805) (lf 8855392020763685584954)) (node (node (lf 133053390684339) (lf 16509747238) (lf 133053390684339) (lf 133053390684339)) (lf 138003407855771) (lf 3457325) (lf 141303082745889)) (node (node (lf 12819325111) (lf 1062960569982206022) (lf 12819325111) (lf 12819325111)) (lf 1621357445551554600) (lf 3342711) (lf 13153894433))) (node (node (node (lf 1946361877) (lf 137448349712396) (lf 1946361877) (lf 1946361877)) (lf 130306155323589) (lf 1684415537855774774) (lf 7600869301964008489006)) (node (node (lf 12416524453) (lf 573462) (lf 12416524453) (lf 12416524453)) (lf 134704738771141) (lf 2105473) (lf 9150512912042392404040)) (node (node (lf 1499191) (lf 135251876560946) (lf 1499191) (lf 1499191)) (lf 14832853149) (lf 3293511) (lf 141297579147284)) (node (lf 1548449) (lf 16846266603) (lf 3506559) (lf 17249026170))) (node (node (node (lf 120409073901723) (lf 11006148622) (lf 120409073901723) (lf 120409073901723)) (lf 61028197523471) (lf 113643749955258445950812216) (lf 9150512897748741242926)) (node (node (lf 1062952877965025420) (lf 10335666202) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 1108007568621101266) (lf 3514795) (lf 9372062994310682837068)) (node (node (lf 12416639129) (lf 16375513158) (lf 12416639129) (lf 12416639129)) (lf 17114587343) (lf 3391829) (lf 141302814277654)) (node (lf 14228750533) (lf 1080994218401956012) (lf 8855401011470265925660) (lf 141304022384710)))) (node (node (node (node (lf 1384601) (lf 1157560360003092588) (lf 1384601) (lf 1384601)) (lf 50033081294923) (lf 16443662547) (lf 9150368779262130241576)) (node (node (lf 999903581619609754) (lf 4697931796) (lf 999903581619609754) (lf 999903581619609754)) (lf 14027399313) (lf 9372081034555501134010) (lf 7822347328837284118582)) (node (node (lf 16174686381) (lf 1062939679395774500) (lf 16174686381) (lf 16174686381)) (lf 67626072694811) (lf 3178789) (lf 9150666044325327929434)) (node (node (lf 8389107741) (lf 137454523727976) (lf 8389107741) (lf 8389107741)) (lf 1990887) (lf 3285391) (lf 1318950))) (node (node (node (lf 918828892453732493) (lf 76970511876108) (lf 918828892453732493) (lf 918828892453732493)) (lf 59929625469003) (lf 136905641074869) (lf 9371765739143089799212)) (node (node (lf 12080971941) (lf 115454224416788) (lf 12080971941) (lf 12080971941)) (lf 64327135158341) (lf 9445872513900345131228) (lf 9371909862027747311674)) (node (node (lf 64324987412517) (lf 1126007667169984550) (lf 64324987412517) (lf 64324987412517)) (lf 9224371956933029675162) (lf 3326259) (lf 1157552656979132428)) (node (node (lf 17114325175) (lf 9224434997425697816650) (lf 17114325175) (lf 17114325175)) (lf 1117024664621465800) (lf 3473785) (lf 1318982))) (node (node (node (lf 47830836387863) (lf 97859890479118) (lf 47830836387863) (lf 47830836387863)) (lf 121509793800333) (lf 140204310192311) (lf 9150404811357684154414)) (node (node (lf 1417261) (lf 901142) (lf 1417261) (lf 1417261)) (lf 1098999269854716114) (lf 2105599) (lf 9298276015816687157320)) (node (node (lf 135802102669491) (lf 115461874925636) (lf 135802102669491) (lf 135802102669491)) (lf 14832738461) (lf 3539273) (lf 1318932)) (node (lf 2105529) (lf 1941613) (lf 9371864802941729341456) (lf 1157536168062566468))) (node (node (node (lf 119859250970779) (lf 573454) (lf 119859250970779) (lf 119859250970779)) (lf 14899871951) (lf 136905775554777) (lf 9150548926545760272430)) (node (node (lf 61027123585039) (lf 90164651409444) (lf 61027123585039) (lf 61027123585039)) (lf 5973401685) (lf 3408145) (lf 9371927887421373104206)) (node (node (lf 16711622837) (lf 127556905664586) (lf 16711622837) (lf 16711622837)) (lf 106390194915959185433296928) (lf 3440993) (lf 1157532866709061658)) (node (lf 179225630408775) (lf 69826572574799) (lf 9372080982320913285148) (lf 141300801060938)))) (node (node (node (node (lf 13490266265) (lf 141304022384750) (lf 13490266265) (lf 13490266265)) (lf 120410416455883) (lf 16577880243) (lf 8043681228427855724584)) (node (node (lf 270361) (lf 13153894420) (lf 270361) (lf 270361)) (lf 1522266157846528083) (lf 9372076526007534436538) (lf 8855419040162426601526)) (node (node (lf 168228903354419) (lf 13153894438) (lf 168228903354419) (lf 168228903354419)) (lf 121510733439131) (lf 3260711) (lf 9372063002007264231514)) (node (node (lf 16980091067) (lf 137454792163436) (lf 16980091067) (lf 16980091067)) (lf 16510681319) (lf 3482023) (lf 141301337702438))) (node (node (node (lf 43433863667727) (lf 9395814412) (lf 43433863667727) (lf 43433863667727)) (lf 100344827939109294114897932) (lf 1135041812513849524) (lf 8855364991469339918380)) (node (node (lf 161631296618535) (lf 111058056986644) (lf 161631296618535) (lf 161631296618535)) (lf 64327672045589) (lf 2089087) (lf 9298239979323086733370)) (node (node (lf 101716973740197) (lf 137447141654566) (lf 101716973740197) (lf 101716973740197)) (lf 6241820749) (lf 3473729) (lf 1318926)) (node (lf 96718788214909369626001440) (lf 1117024664621220008) (lf 3219847) (lf 14093533217))) (node (node (node (lf 10330573028833030774806) (lf 115454224007182) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 8707854109071898132620) (lf 9372063017957968232630) (lf 7600959373956556062766)) (node (node (lf 90673421238059478307602444) (lf 90170288537626) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 52232641470487) (lf 3219847) (lf 9371900864724097204300)) (node (node (lf 1107989974287311026) (lf 134153572876356) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 8523604047) (lf 3293515) (lf 141301337702420)) (node (lf 9445588753034933305504) (lf 62129722466349) (lf 9371765728147973521432) (lf 1157559257807093828))) (node (node (node (lf 85837127663781805736280076) (lf 15838576654) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 5436465169) (lf 9445854496202495295672) (lf 9298239972726016966702)) (node (node (lf 12752126127) (lf 11006427172) (lf 12752126127) (lf 12752126127)) (lf 14564384981) (lf 3522833) (lf 9372062995410194464846)) (node (node (lf 67623924949019) (lf 135253487173706) (lf 67623924949019) (lf 67623924949019)) (lf 2105567) (lf 3539297) (lf 141297579835418)) (node (lf 48933166964805) (lf 13503584177088541573198) (lf 9297942726354516951070) (lf 1157552661676752978))))) (node (node (node (node (node (lf 565261) (lf 1157554862176436328) (lf 565261) (lf 565261)) (lf 128107132035269) (lf 111225898279995991730552880) (lf 9150666011339979096094)) (node (node (lf 17044242358287) (lf 180244) (lf 17044242358287) (lf 17044242358287)) (lf 7583965201) (lf 69827243499579) (lf 7527172400960118521908)) (node (node (lf 3288702993) (lf 11006754852) (lf 3288702993) (lf 3288702993)) (lf 16711885013) (lf 3424537) (lf 9298140915524447191126)) (node (node (lf 138001260109979) (lf 134154512400466) (lf 138001260109979) (lf 138001260109979)) (lf 1777873) (lf 3309923) (lf 1157552658589745188))) (node (node (node (lf 42334217805837) (lf 9395404812) (lf 42334217805837) (lf 42334217805837)) (lf 128657491853515) (lf 68727597867093) (lf 8855364989270316662824)) (node (node (lf 1319057) (lf 15838576660) (lf 1319057) (lf 1319057)) (lf 133605361361107) (lf 68727329366077) (lf 9372080996614564446262)) (node (node (lf 102266796671155) (lf 15838576678) (lf 102266796671155) (lf 102266796671155)) (lf 138003676356811) (lf 3457321) (lf 2105377)) (node (node (lf 16980091053) (lf 137455329034356) (lf 16980091053) (lf 16980091053)) (lf 66527500509225) (lf 3211639) (lf 141304022384678))) (node (node (node (lf 11879456909) (lf 9396142092) (lf 11879456909) (lf 11879456909)) (lf 112713566560397) (lf 66528440148023) (lf 9372026947921477763116)) (node (node (lf 10920940896786848227364) (lf 107756703236118) (lf 10920940896786848227364) (lf 10920940896786848227364)) (lf 119311307530437) (lf 140204310257855) (lf 9298077857433082495048)) (node (node (lf 846777897163571364) (lf 129754318340146) (lf 846777897163571364) (lf 846777897163571364)) (lf 14832853205) (lf 3211591) (lf 141303082745870)) (node (lf 2105535) (lf 8255299691) (lf 3473789) (lf 2105454))) (node (node (node (lf 50029859676187) (lf 180238) (lf 50029859676187) (lf 50029859676187)) (lf 43435743043599) (lf 66528306077785) (lf 9371864819434403758126)) (node (node (lf 130303739076749) (lf 115459056353306) (lf 130303739076749) (lf 130303739076749)) (lf 65426780905495) (lf 3416479) (lf 9150666036628746534988)) (node (node (lf 8120639513) (lf 15570108486) (lf 8120639513) (lf 8120639513)) (lf 14967038159) (lf 3277139) (lf 17247289366)) (node (lf 117111747322053) (lf 132507057627309) (lf 7600842270470639566876) (lf 141303082745926)))) (node (node (node (node (lf 1253521) (lf 1157562558757945448) (lf 1253521) (lf 1253521)) (lf 15638012101) (lf 1153054011328954544) (lf 7600842277067709333544)) (node (node (lf 52231030431767) (lf 90167335747604) (lf 52231030431767) (lf 52231030431767)) (lf 16174948557) (lf 140204578660539) (lf 9372026952319524274228)) (node (node (lf 7583703057) (lf 90167336026148) (lf 7583703057) (lf 7583703057)) (lf 1794139) (lf 3391773) (lf 9372026971011221946454)) (node (node (lf 1126004373065261210) (lf 15570157672) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 9445732885817342951584) (lf 3178861) (lf 1157560355171254308))) (node (node (node (lf 94568470151309) (lf 738667312084975628) (lf 94568470151309) (lf 94568470151309)) (lf 51132458688581) (lf 1675407239156768852) (lf 9372026945722454507560)) (node (node (lf 99517413531813) (lf 16778215444) (lf 99517413531813) (lf 99517413531813)) (lf 133055538430163) (lf 139105067245757) (lf 8043744288718243676218)) (node (node (lf 133053390700723) (lf 16778215462) (lf 133053390700723) (lf 133053390700723)) (lf 138003407790235) (lf 3195187) (lf 141303753916449)) (node (node (lf 12819325087) (lf 111058056986694) (lf 12819325087) (lf 12819325087)) (lf 132506789404873) (lf 3408249) (lf 13154656324))) (node (node (node (lf 29139004497941) (lf 1476558862) (lf 29139004497941) (lf 29139004497941)) (lf 114912724033677) (lf 140204444672231) (lf 7600878309163263246382)) (node (node (lf 128105521160357) (lf 13556596758) (lf 128105521160357) (lf 128105521160357)) (lf 134705007206597) (lf 1056895) (lf 9371873840927309676616)) (node (node (lf 30239992635415) (lf 137450899849266) (lf 30239992635415) (lf 30239992635415)) (lf 14832804045) (lf 3342663) (lf 10804838420)) (node (lf 2105533) (lf 15906726091) (lf 7895990169053459496976) (lf 1157559256599134258))) (node (node (node (lf 102265185861787) (lf 311310) (lf 102265185861787) (lf 102265185861787)) (lf 122059751022794) (lf 113643749955258445145505848) (lf 9298086850338686091310)) (node (node (lf 8707709976289488437388) (lf 134150754304026) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 122060287959250) (lf 3547567) (lf 9372081008709192351820)) (node (node (lf 16711622839) (lf 16509747270) (lf 16711622839) (lf 16711622839)) (lf 14966972575) (lf 3424597) (lf 17247879190)) (node (lf 47834058006599) (lf 1135037413930401964) (lf 8855419025868775440412) (lf 1157540566511796298)))) (node (node (node (node (lf 1646761) (lf 1157562559026380908) (lf 1646761) (lf 1646761)) (lf 1486246156383649867) (lf 16443662515) (lf 9371765736944066543656)) (node (node (lf 122058542678175) (lf 7382286356) (lf 122058542678175) (lf 122058542678175)) (lf 1728595) (lf 9372081034555501002938) (lf 9371873831031705026614)) (node (node (lf 16174686377) (lf 9224434976534976888868) (lf 16174686377) (lf 16174686377)) (lf 67626072629275) (lf 3162407) (lf 9298239996915272777818)) (node (node (lf 12685107381) (lf 15838593132) (lf 12685107381) (lf 12685107381)) (lf 1990891) (lf 3309935) (lf 2105382))) (node (node (node (lf 25840603766799) (lf 1125976880844161036) (lf 25840603766799) (lf 25840603766799)) (lf 59928551710733) (lf 139104664330421) (lf 7527172396562072010796)) (node (node (lf 12081004709) (lf 127550328717332) (lf 12081004709) (lf 12081004709)) (lf 46734814781461) (lf 9445872513900345131196) (lf 8855419042361449857082)) (node (node (lf 64324987412501) (lf 137447141326886) (lf 64324987412501) (lf 64324987412501)) (lf 9224371956933029609626) (lf 3391797) (lf 1157554856002420748)) (node (node (lf 17114325151) (lf 1062964968163213394) (lf 17114325151) (lf 17114325151)) (lf 1117024664621465768) (lf 3506553) (lf 2105414))) (node (node (node (lf 47832447000599) (lf 107756703088654) (lf 47832447000599) (lf 47832447000599)) (lf 130305886822541) (lf 135805189939383) (lf 9371765740242601426990)) (node (node (lf 59926403915789) (lf 16375513110) (lf 59926403915789) (lf 59926403915789)) (lf 1098999269854716100) (lf 2105597) (lf 9372081006510169096264)) (node (node (lf 135802505322675) (lf 127556503011396) (lf 135802505322675) (lf 135802505322675)) (lf 6376087639) (lf 3162443) (lf 1056788)) (node (lf 1450145) (lf 68727060930667) (lf 9372026932528314974224) (lf 1157552660737228868))) (node (node (node (lf 1286173) (lf 13556596750) (lf 1286173) (lf 1286173)) (lf 5436465229) (lf 136905775456473) (lf 9298122879135705120814)) (node (node (lf 12752126127) (lf 1125990074983694372) (lf 12752126127) (lf 12752126127)) (lf 8120901717) (lf 3440913) (lf 9150666037728258162766)) (node (node (lf 16711622825) (lf 129755928952906) (lf 16711622825) (lf 16711622825)) (lf 1827037) (lf 3473761) (lf 141297579507738)) (node (lf 179226167279687) (lf 69826572574767) (lf 7600842271570151194654) (lf 1157559258209747018)))) (node (node (node (node (lf 109962438312080) (lf 1157560360539963508) (lf 109962438312080) (lf 109962438312080)) (lf 129207314784459) (lf 16846315731) (lf 8855337967672552390696)) (node (node (lf 270353) (lf 573460) (lf 270353) (lf 270353)) (lf 185823237144659) (lf 2072701) (lf 9150666024534118629430)) (node (node (lf 168229171789875) (lf 573478) (lf 168229171789875) (lf 168229171789875)) (lf 138003542139083) (lf 3309863) (lf 9298276037806919712880)) (node (node (lf 12685058221) (lf 16375513198) (lf 12685058221) (lf 12685058221)) (lf 1908841) (lf 3506545) (lf 141302814277670))) (node (node (node (lf 1216014783430770703) (lf 111060070252556) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 114912724082885) (lf 1135043461982617780) (lf 8855419034664868462636)) (node (node (lf 161631833489447) (lf 1126010965704917012) (lf 161631833489447) (lf 161631833489447)) (lf 64327135043605) (lf 69827243729007) (lf 9372026955618059157562)) (node (node (lf 103915996995749) (lf 107764085456946) (lf 103915996995749) (lf 103915996995749)) (lf 8389369941) (lf 3522881) (lf 2105358)) (node (lf 1564861) (lf 1925227) (lf 3244411) (lf 17248698450))) (node (node (node (lf 10330573028833030774804) (lf 127550328307726) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 8707854109071898083468) (lf 9150697582724241866934) (lf 7896107279136445759534)) (node (node (lf 97318390243469) (lf 10335076378) (lf 97318390243469) (lf 97318390243469)) (lf 65426781003847) (lf 3252619) (lf 8855401037858544992332)) (node (node (lf 135252682408119) (lf 135253084520516) (lf 135252682408119) (lf 135252682408119)) (lf 8523603999) (lf 3391821) (lf 141302814277652)) (node (lf 1613893) (lf 68726792233005) (lf 9371864807339775852568) (lf 1157560357318737988))) (node (node (node (lf 85837127663781805736230924) (lf 16375513102) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 5436448841) (lf 2056315) (lf 9372026949020989390894)) (node (node (lf 12752126127) (lf 111061680865316) (lf 12752126127) (lf 12752126127)) (lf 14564384969) (lf 3211543) (lf 9372081009808703979598)) (node (node (lf 103916399648923) (lf 137452510462026) (lf 103916399648923) (lf 103916399648923)) (lf 1826977) (lf 3162467) (lf 1157562553523453978)) (node (lf 57729259987013) (lf 13503521126143666798638) (lf 9371729702649489375262) (lf 1157554860700041298))))) (node (node (node (node (node (lf 303125) (lf 141302814326888) (lf 303125) (lf 303125)) (lf 14027399365) (lf 111225898279994892218925104) (lf 9372026940224896368670)) (node (node (lf 52228882915351) (lf 4697800724) (lf 52228882915351) (lf 52228882915351)) (lf 14027448525) (lf 13946297033705294348346) (lf 9371864822732938641460)) (node (node (lf 7583703085) (lf 134151425392676) (lf 7583703085) (lf 7583703085)) (lf 14564368537) (lf 3473689) (lf 9371927891819419615318)) (node (node (lf 855787295844221082) (lf 135254024044626) (lf 855787295844221082) (lf 855787295844221082)) (lf 2105561) (lf 3342691) (lf 1157554857613033508))) (node (node (node (lf 95118293082253) (lf 9395421196) (lf 95118293082253) (lf 95118293082253)) (lf 128657491869899) (lf 68727597867061) (lf 9150512894450206359592)) (node (node (lf 1351717) (lf 901140) (lf 1351717) (lf 1351717)) (lf 133605361377491) (lf 114852675792889672658288700) (lf 9150503897146556252218)) (node (node (lf 1089973376620331187) (lf 901158) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 138003407855819) (lf 3522857) (lf 141300398063649)) (node (node (lf 8523341871) (lf 137455463252086) (lf 8523341871) (lf 8523341871)) (lf 1621361844068098120) (lf 3252619) (lf 11946696754))) (node (node (node (lf 14026940557) (lf 134149814779916) (lf 14026940557) (lf 14026940557)) (lf 121509793849485) (lf 69826975031351) (lf 9372062976718496792620)) (node (node (lf 11879653541) (lf 11945787414) (lf 11879653541) (lf 11879653541)) (lf 121510330785989) (lf 1153061709118423230) (lf 9371864833728054919240)) (node (node (lf 1098981675520925874) (lf 11946278962) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 14832853197) (lf 3227975) (lf 17247879182)) (node (lf 1548473) (lf 7449960523) (lf 3506557) (lf 17248977012))) (node (node (node (lf 50031738724379) (lf 137447140933646) (lf 50031738724379) (lf 50031738724379)) (lf 61028197556239) (lf 66528306077753) (lf 7896134300734210031662)) (node (node (lf 846773498580074636) (lf 127553684439066) (lf 846773498580074636) (lf 846773498580074636)) (lf 135804250415315) (lf 3449251) (lf 9372026965513663807564)) (node (node (lf 12416639157) (lf 15838576710) (lf 12416639157) (lf 12416639157)) (lf 17114587351) (lf 3293523) (lf 270358)) (node (lf 13691846853) (lf 1135039063399416012) (lf 9371765730346996776988) (lf 17247879238)))) (node (node (node (node (lf 1384593) (lf 141303082762348) (lf 1384593) (lf 1384593)) (lf 1044953874766045380) (lf 16577896691) (lf 7895990182247599030312)) (node (node (lf 86441664369572614550798358) (lf 1107975676205760532) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 14027432081) (lf 138004481663163) (lf 9371846809433940754486)) (node (node (lf 11879686313) (lf 909817292064899108) (lf 11879686313) (lf 11879686313)) (lf 67626072694859) (lf 3490077) (lf 9298276023513268551766)) (node (node (lf 8389107765) (lf 134155988795496) (lf 8389107765) (lf 8389107765)) (lf 2900074) (lf 3211631) (lf 1125990077601628196))) (node (node (node (lf 112160656195725) (lf 9076536751577721241612) (lf 112160656195725) (lf 112160656195725)) (lf 59928551710789) (lf 1675405039931916340) (lf 9372080988917983051816)) (node (node (lf 98967590600869) (lf 882803388063301652) (lf 98967590600869) (lf 98967590600869)) (lf 133055538446547) (lf 139105067180253) (lf 8855401027962940342330)) (node (node (lf 1482805) (lf 107756837699622) (lf 1482805) (lf 1482805)) (lf 9224371956933029675210) (lf 3277107) (lf 10805673996)) (node (node (lf 17114325179) (lf 129749754937414) (lf 17114325179) (lf 17114325179)) (lf 132506789159081) (lf 3424633) (lf 17248583748))) (node (node (node (lf 46731190542357) (lf 90162369560590) (lf 46731190542357) (lf 46731190542357)) (lf 130306155323533) (lf 140204444672183) (lf 7822239238048180518958)) (node (node (lf 15637749925) (lf 15570108438) (lf 15637749925) (lf 15637749925)) (lf 9003002018649834406084) (lf 1056889) (lf 8855419050058031251528)) (node (node (lf 65424633258023) (lf 13153910852) (lf 65424633258023) (lf 65424633258023)) (lf 16980353237) (lf 3424585) (lf 17247289364)) (node (lf 1515697) (lf 16846250187) (lf 8855220860888101011472) (lf 1157562555134066738))) (node (node (node (lf 119857371906203) (lf 11945787406) (lf 119857371906203) (lf 119857371906203)) (lf 122059751022794) (lf 113643749955257345633878072) (lf 9371873826633658515502)) (node (node (lf 61026184060967) (lf 135250265948186) (lf 61026184060967) (lf 61026184060967)) (lf 1108007568621101266) (lf 3244303) (lf 8855392031758801862734)) (node (node (lf 12416622761) (lf 16778215494) (lf 12416622761) (lf 12416622761)) (lf 17114587295) (lf 3318163) (lf 141304022384662)) (node (lf 1468220762757857351) (lf 1135039063399170220) (lf 9150666010240467468316) (lf 1157552661139882058)))) (node (node (node (node (lf 13490135185) (lf 141303619682414) (lf 13490135185) (lf 13490135185)) (lf 1486246157188956235) (lf 16846348531) (lf 7527172394363048755240)) (node (node (lf 270367) (lf 137447141064724) (lf 270367) (lf 270367)) (lf 50033618231379) (lf 9372081034554964132026) (lf 8855392018564662329398)) (node (node (lf 1466419) (lf 1125990074984284196) (lf 1466419) (lf 1466419)) (lf 121510733439179) (lf 3211559) (lf 9372026973210245202010)) (node (node (lf 12685107373) (lf 134156257230956) (lf 12685107373) (lf 12685107373)) (lf 16242262246) (lf 3408241) (lf 141300398063654))) (node (node (node (lf 43432789811215) (lf 97865930522636) (lf 43432789811215) (lf 43432789811215)) (lf 44535388872717) (lf 1135043461982863572) (lf 9150503889449974857772)) (node (node (lf 30239724216359) (lf 134148203790356) (lf 30239724216359) (lf 30239724216359)) (lf 64327135158293) (lf 9445872513900345000124) (lf 9150566947541339553850)) (node (node (lf 93091568025198314593337380) (lf 129749754937382) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6241869909) (lf 3350935) (lf 1157559254048997388)) (node (node (lf 9371806279240076607646) (lf 1126029657402884204) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1080992019110232232) (lf 3187075) (lf 13557309514))) (node (node (node (lf 1252047977422454807) (lf 4697784334) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 8707854109071898132676) (lf 9372063017957968363734) (lf 7600896323561772761134)) (node (node (lf 11068316686594672459788) (lf 16509747222) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 1761367) (lf 2105593) (lf 8855365009061525962828)) (node (node (lf 104465954169010) (lf 129755526299716) (lf 104465954169010) (lf 104465954169010)) (lf 8523604059) (lf 3195211) (lf 2105364)) (node (lf 2105521) (lf 68727060930637) (lf 9372080975723843518480) (lf 1157554859760517188))) (node (node (node (lf 15944730714125) (lf 14093533198) (lf 15944730714125) (lf 15944730714125)) (lf 5436465225) (lf 136905775456441) (lf 9371909855430677545006)) (node (node (lf 12752126127) (lf 97867541135396) (lf 12752126127) (lf 12752126127)) (lf 8120901705) (lf 3457297) (lf 9298239990318203011150)) (node (node (lf 16711622809) (lf 13556891722) (lf 16711622809) (lf 16711622809)) (lf 1827033) (lf 3490145) (lf 1157536165243994138)) (node (lf 179226167328839) (lf 62129856700463) (lf 7895990176750040891422) (lf 1157560357721391178)))) (node (node (node (node (lf 1155085) (lf 1157562559697469558) (lf 1155085) (lf 1155085)) (lf 1053962173398221003) (lf 16846315699) (lf 9298059825442386935848)) (node (node (lf 1319071) (lf 13556596756) (lf 1319071) (lf 1319071)) (lf 185823505580115) (lf 68727732084845) (lf 9372026953419035902006)) (node (node (lf 168229171806259) (lf 13556596774) (lf 168229171806259) (lf 168229171806259)) (lf 122610245066955) (lf 3326247) (lf 9372063014101892137072)) (node (node (lf 12685058205) (lf 16509747310) (lf 12685058205) (lf 12685058205)) (lf 66528037642313) (lf 3178869) (lf 17247879206))) (node (node (node (lf 82209907429036952849072140) (lf 115458116829196) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 114912724082829) (lf 2023543) (lf 9150566939844758159404)) (node (node (lf 161631833538599) (lf 137447141654548) (lf 161631833538599) (lf 161631833538599)) (lf 102762089264516544363790356) (lf 69827243728991) (lf 9372062984415078187066)) (node (node (lf 134702322573477) (lf 11945951282) (lf 134702322573477) (lf 134702322573477)) (lf 8389369933) (lf 3547567) (lf 17247551502)) (node (lf 1564857) (lf 7449976939) (lf 3391869) (lf 17248878696))) (node (node (node (lf 118759605141657) (lf 129749619998734) (lf 118759605141657) (lf 118759605141657)) (lf 1695823) (lf 9372063017957162926262) (lf 8855337970971087274030)) (node (node (lf 130304007577765) (lf 107762474844186) (lf 130304007577765) (lf 130304007577765)) (lf 47834326425623) (lf 3285391) (lf 9298122895628379537484)) (node (node (lf 8120639543) (lf 137452107808836) (lf 8120639543) (lf 8120639543)) (lf 14967070935) (lf 3490125) (lf 141303082745876)) (node (lf 46734412161093) (lf 13429788193594314408012) (lf 9150666008041444212760) (lf 1157562556342026308))) (node (node (node (lf 121506572230797) (lf 16509747214) (lf 121506572230797) (lf 121506572230797)) (lf 7583965261) (lf 69827377979483) (lf 9372062977818008420398)) (node (node (lf 1556655) (lf 115459727441956) (lf 1556655) (lf 1556655)) (lf 16711885015) (lf 3277079) (lf 9372026969911710318676)) (node (node (lf 138001394393267) (lf 127557442535506) (lf 138001394393267) (lf 138001394393267)) (lf 1810649) (lf 3195235) (lf 141298250334244)) (node (lf 57729796874311) (lf 13503584176538449985582) (lf 9371765731446508404766) (lf 141301337931858))))))
set_option maxRecDepth 524288 in
private def p17332 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbdc26c869f050213543b183d30d4a132c0eb81c5084e058423785af0f42205c2738599080e03bc07b86548f17109c3e3476389a6136434f84d70d460e7c34783a1002a18522e2c4d509a61a9426b86a30d32109451e452b815a052219ec0ad0289096626984d70d46136434f81d703a6096419e839d0742034430a433d89ae0e441e684d90ec60ed400a83b284b3134c26b83cd0d461354352878b0a56108c212833d0d32171412c8763947e201a12cc4d309aa1a9426b86a30a56109434c8423067a1e2c1e684d90d3e0e241d0839f0c2a096434745c5879a0e4426c84d709aa0e241da83b304b302b412c83ee8a571d8c05383cd07a6134c26c869f09aa1a94265801f01ca18cc083819101b614a429584e509d2165c2e284a906e229023b1c78b079a0e541c883d309a6135c35184d90d3e135435284cb07120e0c0ec81cd0106179c1a18193095216fc2728597147a10dc3b1825907de1a44056827f0c2a042c1d084068f170e5426984d70d46135435286830872109c19e8a3c8ec7134c26b86a309b21a7c34783b3073e1efa19ec395003e0f4c26984d70d46136434f84d50d4a132c1c383830ec6029c072863307de041c0c880db04aa14ac16a84e90d321714212833d09511d8e26984d70d46135435281d3039a052434184270f161d8c09881290f99290651f84028a830e3c2a085b70af928fe26984d90d3e0e241bd81d7038a03ec138865507ee1a5251ec76300021cda51dc38703b2074c02f4a39870607640e68082946f020c2f342cf883a0b3a51ac41f030a04b24f6c41513d928ce50580be859f1354269849106560b3a518c37b04e5024e0e2837b012528be0508080945b02840cc81ab03b528ae208839694530c0c169426f85120d8422f826f071a086c513c30303d5056e20b815a84b307941a6825888bf0d141a381ea88b710041fe426f851209ba1aac3d1072d0cde22d839308bd0bce276857a857f139c2d74297866e0d54179829706e60afc2b885c10ad515de275857706e5157e2bc855e89fb16ec27e4a258b8214d2511c3cb07d90ec61d8847a94430f2c1f54791821e067405680e68f1f1e3c3c881da943f105c1cb474f87960e5a3a6c74d0e9e076a3d3c7a90f4e076a3c9c7930f2a076a3abc3c31149158e3a9875703b513be2ac856285b700f428c85a709dd0b6616d82d906e528762e0850c943717042cb4a198b4e16f22d1c41b072d138614f8567086213842d1458d8b6e163250bca0b017515fe2bf838e89ff164c27f4a1589b2135426986fd07ea1bda507c4d909aa134c340867d07ae19924ffc1d7038a03da2a5c41913fd147e50781f28a2b15bc2a545138a261452271c4e30a3d284e28f81f709c6153234ec2650d39284626c84d707660ed40fc80c103e602ec507c54b0ade1472506c1f903fa079c3ee4a078a8a16ec2b0469d878627822acc5a70ab10b3e26a84d3039a071434e82cf092e124420f818694070efc1c744dd85a61a62167c4dd059e1a741cb841f0f51159620f839689bb13742b287bc93bb136426a8a068b0709140f545658d3a0e4c501838306f6137419889dd0f8a1f1c1868a0d137a0e3c2c184df0aca0a7c15b8756941b136426a8a0987ce092412187af000a1cc2501c69d0726280a502c56f0acd193e327838e8d2f0e3c14f864f8b0614be2c98564859f137434e8a050822105c3de87c707060dec1988a09022e07140e981590f8a0c3429784df0b060e3c26c84d5070e0e0c0eb81c501ee26f41f3821b04860b3c3d782b30c9d14be26b84d50a5e159408d8697053d282e1c785170b7615fa504c14f0f91281e12183e6940b045c34e8a0389aa134c0e681c5030e124a298c5670ade14c2500c0f1017d137634e832709b927be40c82630fd1047e1c789ef023d27fe26b84d303a607140ab84588d43098c20086d68d2f10a421586a08d2708d44fa464f8d26193c1fb86968a5b271429649fd823614b426d8517017927ee0a7811e93f3160c1c745138b6e144a4fbc9ef071d27d61e189e693e727342ac49f1826a0e3c08e89ef8b0627a62c9852e89bb13743e249e58452279a26ec30d09b2135426e83e713ca0f1c3dc49e584520c344f24447888e19fa4f2c9d30ab2085c3dc44dd937a27a42c084dd0ab227943dc49ed89ae135409f843893c3278410c49eb871e098c2c282190ab715bc2ad49e9937a0e3a4f3c21713c3274c2ac469d89aa134c1ca83cf0d3a12543dc83bd13c2160426e8559061a1f144f2c9e30431277e0fb89cb93aa155a34ec3cf0796272c4ef869c93c30ef41c7469d872a0e4426984d708b207140eb80f7077a1f1c3e487c50f820e3c2bf84db0a2e1a744f049e384c61ed234ec4d909ae03041da87bf0802118c34e80b70cf127863e289db0175277e1ca81cd038a061c4eec4d709aa10e409f8781000e1d5a4e5c1cd038a061c1ca83910242134c26b81d3038a057422b82d70296272a4edc0f10e79272e26c84d71396138428e80bd01820ed405989be93b30e3c0fb89d78afe27562dd854493a713744e8c581071d192e26b84d50c9619ac213866c939f0bb422b49cd8b4e16024e5c7b50a9607dc4e387f3139309943a349c784c61ee24e2c5bb0a2d270e13181f693830a843de49bf8f7e030c3c049bd877e1f024ddc4d709aa134c22d8121087126e61c48387041d) (ReplayFast.packedGroup 6 0xae269801309b21a7c26b86a300ee1a3c1cf80ab09aa1a940e981cd0112109c341802b0d220f5c402814909b2135c05683ba811b077416a402b89a6135c3518a3b0bb6059404d80770d1e0bdc26c869f0502136c00f802b0052179c2e8810d037213cc27a84f709ca139c274850d0a0a14ec2ba808d00b5136e26984d70d4613543528089084e1a0c51d85db02ca136434f80770d1e0e7c17b828101560e241c181d7039a097407681dd014e02b410186150aa6042c06284ed0a4d022626984d70d4628ec2ed81650026136434f80770d1e0e7c17b82810156135435284cb07120e0c408846f07ae16cc34884e90aa2080c04481dd04b9122606780b08027134c26c869f09ae1a8c03b868f073e0bdc14084d50d4a132c1c381d903a6108c0098633020e0f64203859909ce16bc23781650911004e00984d709aa136403b83b3072610e41dd80ab03ae07340a2c0ad01d1022600f84d309b21a7c26b86a300ee1a3c1cf82f70502132c0b2846f0b5e139c044809b09ea179c01385d1021a010a044c01f09a6136434f84d70d4601dc347839f05ee135435284cb028a02241eb85d100521a42009c4d309b21a7c26a86a50156135c35180770d1e0e7c40283d70d220f64319842305ee136c00f8029005617442f380130111136e26984d90d3e135c35180770d1e0e7c26a86a5015620141ec863303ae0734075427980ee07a426a84d30d4a135c3518699084a136434f80770d1e0e7c05583890706074c0e685130d22097400f85430a5620441ec8633005200ac2e885e704f2058c0b084db0c29150e1c183890156134c26a86a509b21a7c03b868f0a261a4412e801f09ae1a8c1cf880507b218cc014802b0ba2179c13c801382c6059430a80130bb514ae26c84d709aa10dc1c983b28a270f5c0ef87d689bb079416a408989aa134c35281930686136434f8285021a027426b86a309960764044427989aa134c35281930686136434f8285021a027426b86a30996076421282f5011311bc2d685af09ca139c28684f50ae601ec01f837300c2022404985fe81b3100440b407789a6136434f84d70d4601dc1d08615073a1354352852b003600642ed85d101360a1406c8691067e0f5c13c801f008613cc272855d047607744dc427989a6136434f84d50d4a0f5c05587350046144a06cc4d309b21a7c26b86a300ee0e8430a80190ba2006c2ed85970a5602ac1c4838301b209740f2827909ba18cc01085139472179a26ec4d309b21a7c26b86a30742185405584d503ae073407685c5015a10f213cc4d509a61a9426b86a30d32109405584d90d3e075c0e687350e6e0f6421e8633015a03b206cc4d309b21a7c14284d70d460be404d84d50d4a007c02184f309ea13dc27284e709d2143429485050a7615d402d808d0bce00ac31983d903220362046c4d509a61a94265837b03b207141a1819306e601ec0dd808d00c202442ff40778156134c26b86a309b21a7c26a86a507120e1c1c181d903a609e41ec83d70c661a442dc854309ba097400f8029005617442f3809d021a0d0c0c981b909e61394286807b00fa144c03b45b989a6135c2cb86a28a87134c26b86a30d320bd426a86a5084a132c23785b309d214942d784e709ea136434f827907ae1a441ec863301560e241c181d7039a14ac0dc825d01da08340538809018a10f405686148373007c01485d1013a06e213cc4d309ae1a8c26c869f09aa1a94265852b04f2166427385af0b2e150c34c842505ea11ba2a1c4d309ae1a8c0558597100a083426c869f0a5609e42cc84e70a461f5c2a182f90bb6006c30a800b0189165e0b181650c2a006c2ed45438156201410684d309b21a7c29582790b32139c2d784d70d46132c1c3838308de108c16a427989a6136434f84cb07120dec203827904e61a52295c10b021a185400c85d089bb02ac26984d90d3e135435281e50d220f5c106880480ef018405584d309ae1a8c26c869f09aa1a942658389070e0e0c0ec81cd05aa020421185e708de051403b85af07b20f5c27386330d2213d412e80290ba2096608681b9850a010a055c25909a6135c35184d909aa0e1c1c183e7015606e417a82f70d321a3c0f282d086e3063c25441b98156136426a825907ce0fa4269838303b207341b881b90bce00ac04141b98ec60f4c26984d70d46136434f84d50d4a132c1a18193095205142df81b902c6059427286150bb6165c203801b05021a3a1b8c4d309ae1a8c26a86a5070e0e0c211842509b905160c9834308de12a42d685c10b7d02ae26c84d504b20f9c1f4876307a6134c26b86a30d3e1a94265838303b20734055861502c6042c0a2852b08de16b42d784e509ce16fc2cc840706e20a1425485d1032600a451b452b89a6135c351838703b2074c289c2f90913017c2ed41458156096426c84d507ce1d8c26984d70d461a941c383830846109434c82d503ca03be1dd87be8157136426a825907d2034c3b184d703ae074c0e681c5018203bc2098439072e04bc0568145025a05e429583990912001c3a680ab0a2602f2244c1d703a607340e2877f0f1a1e2416784890f1d14ae3c280070eb9137e2b7854281df134c00a84d909aa09641f481d3039a03bc26dc52b0d05122605e83c50a2e146c26d84df0b7216a4244844b0cab0c3416b82ae81df134c26b86a30d1e)) (q (ReplayFast.packedGroup 6 0x64c1a184d70e3e132c0e981cd01de13942df8021004a0f4c0c784a9011a1a32012c0350e62009426984d9006a07340eb802101da191406a8780804b134c26c802101de13942df84d50e42064c1a184d70e3e132c0c784a901561a32010c0ef09ca16fc2ae84d509a613643908193068600d426b871f09960e241c3838306f607640eb802507a612a421184250dfe008403383e7079a0b540ee826d03de08ec01180490ba9008626c84d309aa1c8426b871f032603bc27285bf0686132c01283d30952109437f842300420e1c1c184dc804b008407784e50ad6135426984d90e420d0c01a84d70e3e0e241c181d7039a009412e81dd03ca1bfc21282f50586013c2f0801b01d602c2012c067006a075c0e6802500ee1cd2012c03509b2134c0eb81cd004a041203bc0eb00ed008626984d90206035c010868d009a28ec2f0410581d6191206bc4d909a6135c38f813707761daa010c0a701de139429484d309b202b432284d509a613643908193006a0e240ec81d700921754010810501ad040e0eb81d3039a07142b140ef89a6136404c84d70e3e140c51d85e105f2059402d405589ae1354164803f882610da01ac03509a6135c26c871f0022003c09b80ee806b134c26c81d7038a175408480150da20a0c01f839d006a03f433e403589a613641bd81c503b2025430384d70e3e28ec2f0816505f2026c00f84cb020600d4021873909ea0154273843f0b5e11b201fc4d909a6175408480150da20a0c1c48a3103f6134c26c85d509ae1c7c51d85e105f2026c00f84d50e42132c37c89ff0cfa00e408187470e7e00fc134826309ee1d0427482450aea019c19f83728213134c26c85d50c5a042451d85e109ae1c7c0b282f90136007c26a872109960e241c3838306f607640e981cd038a007404a860704ea010c27a84e70a0a16bc02d805500a6014421f870d002611b423582ed02ae0e742128427041e1bfc34681e5054604840178073010109d626984d907120dec13d82730df1015626c84d3070e0dec0e981c505e205743868055002507ee3d787b503fa1efa03ec19300f907be26c84d304fe09d437c418f884e0dc209bc4d909a604dc1cf818e826f136426981370da106e62e48510832316ec2d2408989ae1354269840f08ae116421c82d7029604bc14e8531023501de26c84d509a601dc0448720831f0e9431641398fba08bc3fb413787421882085c4d509a60dec0e281d9012a182426b872309960e241c3820f0e861f543f1876b0daa022c0fd837308de0afc2b9408987b6192203bc4d909a60f5c1ee864480cf01dc03384d309b21b9c26a86ed02160f6404486388217019c03b8787000e1d7a06dc20d03cd02de1518072813b01dc03384d909a61b9c26a86ed039a075c076863907b21f0203bc4d300ee188c03384d70dd6135437684d90dce075c0e981c5013a27b406d83bb076a07e41cc80f702b2199400987c1016e0f543cf87a30f320fdc22281ef01e7275c1c740db89ae134c37584d90dce01dc0dc409d89ae134c37584d90dce01dc31183a10f7e134c26b86eb09aa1bb43e384250db6136426b807707760e1c1c1810a80ef01dc00f80a709a6135c37584d50dda136437384cb002a1b1c17b8281073e027431c80ad0d0e079c213818f02c211bc2d684e50a6a04dc062880909da0eca062c4d709aa0e1c1c18439087a104c168409d820e0f640c880db080e286c2944077814e135c26986eb09aa1bb426c86e7070607640e680c5073e0e8436386230032174c03b809d01e602b4343818f010617a40b0801b0bba0be4026805d0272289428140f389a6135c37584d90dce03141cf86c70742188c00c85d300ce1354376838303b2073431c83d90e6a0084079407789a6135c37584d90dce03141cf86c70742188c00c85d300ce1354376838303b207342138687015a18e403b80f2818b13cc06240f3810617a2062c0f304f2134c26b86eb09aa1bb426c838707060eec06284250db6042e10682d4818b09e426c84d709a61bac31181630776029c06240f384f2134c05384d70dd6136421184f30c460eec0b180c589a6135437681cd0706076404185e903260d0c04c84f90ba6136426986e7050a042c26a86ed0996075c0e280c50a42148c27284e70b7e13d429c8599095201040dd840501e603f450744f989b2134c373810b09ae1bac2658017018a177429282f909d216cc23744f3819e09e2276c11703a607141cc87a1103a136e0ac814f002509e639980010eb909c62be838e81f70e3c4f9821480cf135c26986eb09b21b9c26a83ef00ce03ec1f383910f220ed40dcc62307421efa07dc4d509a6135c37586ed0d0e1e2c26c84d709aa10e41ca83e680cf007c26a84d907de03940dc83d309a61b9c265838906f6075c0e283e707960f3403385e9004e174c04e810d050a010c27c80fb04e213ac33286d90b3a0fdc20141b989ae134c37584d50dda074c0e68423084e0524343406789a6135437684cb07060dec0e681c501320d0c0c984a90b8e13ac287807b00c2063419a86a900ce1b8a055c1d3039a023621181488113075c0e680e880ef01d406983d9004200cc39a402b88de080c2d9859b0aa1004e26c84d709aa134c265838707061a9434f86a300ee1a3c14082f7073e09e4009802b0c66041c1ec84070b32139c2a7808d0405) (ReplayFast.packedGroup 6 0x1d9416f879a823f136426b811e82af0e841d18660826f19e430883a50cbd047e339860f074219c2086c14b023d042e32782a08213282c05e41058f92075c0e281d3039a1e4c26d87a682071894313839f0c3103be0a6811e81db12f41ff401389ae134c009405189b2135c3358669073e196a009c0510026110c22086508027134c26b80510026111433b40d78aae0ffc06ac5bb0b1d031650980be816f207440080550fb902ae38284810e0d02762c3838e81231214241800c811b203c13187e4811708bc3b9408787e6173c01b85f8810708a407d408187f20fdc010407d862a1a7203cc4d909a6180c30083f50be901de3b887b909a60e0c1bd87cb066a0c5425e86f280eb0e3c4eb81f280cb196c36683f50d9101761e383fd042a156c2ca405b86c61322028c653088e19ca027c28b068e0e32021c435069e12da020c0a1010500ee20d82ae80730dd41bc825a80570bf41b282890719008e0ef827d0475005e122802e801b005c26a84d309ae1c8c01081d907120dec0e280230daa0e7c04a8609005620243a1876b011600e42f1800d0bae00dc13986fc8073025c26a84d309ae1c8c17b8021073e0a0400b84cb070e0e0c1bd816500a61c44178843f08da16bc2d985b50b62166c2bc85730aa214241b9820300ba0aec0ee82d50e0100ae26a84d306f607141c481d70076175c13980fd09aa134c37e80210d020fdc01540238082008a015c4d509a61bf434080390e8d008e26a84d30dfa008c00885d703b20dec0e280950c1200dc3a3402389aa134c01081d7038a0fdc07e8680802f135426984d70e4600842658423002e0e7451d85e30136059417c846f0b5e16c427a802b003e00ec0114041871228c201dc4d909ae004400783ba80571354269802b0bae008408684cb09aa134c26b8723084628ec2f18165002e0e7417c846f0b5e16c414284f5013607641c4837b03ae0714020809504e603f430486fd00761a02015c1d90712075c024402384b2175a00dc40f08ad005e0e6838303b2005c040842309aa134c26b87230042132c1bd81d3038a28ec2f1809b02ca025430480230daa0a041cf802b0eba1dac0ee805300a20314085801b0e221a9415c81570e02048405b402389aa134c26b872300420e241c3837b041e005402a862f05da0e84032401789aa134c26b87231476178c0b285f30846008426581d906f6071404a8609002e1b541cf802b0eba1dac3a181dd009e014c042801b0e021c443bc82a300dd005e1c48387002e083a00dc4d509a60e1c1c182d100ea1c0200bc4d509a6135c391801702c60594317801b0bc5005e02a842309aa134c26b87230042132c1c3837b002e178c17c8079074218bc00c85d7021a0a1403e846b087e0bac38880230dda0794380804f0eb601dc3ac402381320d04011804309f613dc29f859b0af6141c1b982e300b501f60108285021a135426984d70e460be404c85af0b6a16c42bc84f50a12010c02e8023009e1bb40f2870080f3135426984d70e46005c2f182f900aa0264211802109960e1c1bd875d0ff611bc02785af0b6a1c042d8857903ca15cc28486ed00b609fc1a082d905da1c4200bc0550132108c26a84d309ae1c8c01084cb002e006c2eb862f021a0a141d087fb0fc601dc4058469081e16bc21b85b103ca13d43768023008501de26a84d3070e0dec21f82dd05d61c42015c281073e0bdc01540758eba1f5415a87fa80cb1f8c3fd876b05be1c42031c40f006b0e641cb40258ee21f2c0bd87a880431364269838303b2073401a8021010617c2010c4d309b2009437f8a3b0bc2135439083430326008426b871f05f2059402580788043008426c84d3070e0e0c1bd81d903a6071403080910c0e018c03286bd0e2e0cd4247809c804b008426a84d309b21c840c9834309ae1c7c265838707060dec0ec81d3038a109417a802500c2024430380650e2e0cd4198847d052a129c2e184e70ada0b04027808c804b134c26b84d90e3e1354390819306860e1c0ec81d3011a0bd404c8165009e01da010c02509b2134c03a87170652008426c84d3070e0dec0ec81d3038a025417686070e1a014c0464075861a009403a837b03b2071404a806e809b074c0e28156804b008426c84d509a60dec0ec81d3038a024430380250e2e019451d85e100a2004c03e804d0d1a021c3be83cf092e1244090815a810f135426984d90e4207340e2847d09061af4090818a80fb134c26b84d90e3e059417c84d50e42064c1a18079813201de03c850d09ca140c02e402589a613641c381d903a6023403e84d309b207141bd802103b2024430384d5070e0e0c02980510e1a004c01280870dfe0a8c19982ef079e1144249402589a6136403e8077004a1bfc043c04f0e9501f626984d9038a0dec01081d90122181c0e6808700c61af405586ff14761784027807d08fa0632055c4d309b207141bd81d90122181c03186bd00ee0e1c0e9809d804a023602f85e0804b134c26c81c506f600840ec80910c0e0e1c02980510e1a004c15182ef08aa009203ec4d509a6136439081930686026401a84d70e3e132c21282f5094e16fc2e185c709ca139c27585030ae215b42878373058601f411b809d04361be413d82770baa1b4400c80170c5a17840b1805c80ef07340e283cf0319009622883968043135426984d90e42))) (q (q (ReplayFast.packedGroup 6 0x1026204837288d709944ef821488d3079c0f581f908ab0ac4228c1f5140e0a72224c17f0255094e12981ea888f06c404a444588c606462bf8191089110f60cb80ea885704fc205440d801224ba205c41f030a04aa204ca050539101e10a81f90452079a10bc4ef042d0ec611a8214867709940fb4165813e0592011c33b0045026626b83b080f7026403d4405899a1302201c4cf08d50fe6268840287ef14dc29943d58a6e14021e9c5930b410e9e2dd858a874716dc2cf438f8b6e16221b9c585071d0dc62b88372811f025c04742b9878a0ae202dc4d300b5010e26a80428687020450a4049814a012204fc0130a95025604f809486831364206433f89b2102a199c4d90811017e051805e8663135425c431389ae11ea17cc4d309910bd626b847885e7134c26342e389aa12da16cc4d509690b3e26a84b2858707e41d342c1893a12620ddc1bb06e60bcc29e42bf8622086215dc3c9078225d215cc3bf133503fe1c789cd0b2103e607c81c101fd0a5611789f481db0f140764285878a09ac4ec423785be276201bc01309ae134c1c3837b006d07be26b84d300421bec1cf86cc83b3272c10c4193878a07640c981f683b30f140794193810228ca0acc3c1078a203a07ec1fd03c503d6215870e81cf1e0c00587d081a3004c50840bf8026135c269845908ae052c16b80c480f315bc278407785ca07da01bc41b139d005618982a08027004c39e838906f6075c0e681c501ea05640c4804d04e60a2c15c84d509a6195c337866d0c9a12040c987a480270aec39e828b06f60e2413981c503ae03f40098037072201e414c801500ed01e639e828b06f60e2413984d5038a075c07e866d09a619bc1c884d9039a03440c6865700f212041f48631017e205203cc393039a071439e828b01a20634095837b071209cc01b8079073a01dc05680e681a3004c1c8823680f307140eb80fd006e074c06889ed015a192c4048015802a014201bc1d9006e01e40acc01307260e4426a84d3039a071424984910656061a03cc73d05160dec1c4827303ae071407a80130722136426a84d303a607340c481ef0532055c337866d0cd2195c03c84810732207c0ac829483df07340e281890e7a0a2c1bd838904e6075c07a80250576195a01bc1d900260e441c4837b04e600dc14c807786f60e2439e827309a6075c0e280f50516055c33784d50cda13643348079073201dc3e4407980f21e7203bc37b071209cc0e981c5087e057414a40378e7a0a2c1bd838904e6075c0e280f50726135426981cd00ee0a1401b818d073204b40a582bb0cde19b432b81ef0902207a15dc73d05731ed413587c483df1354269866f0cda195c0f784810f4a03143f5407780260e4403b8237859e1e5203bc73d02ae0a2c1bd838904e6075c0e280f5006e0e643e280770f91076600981d7038a1cf407a839107120dec0ec827305160ae411b41d9873a075c0e2873d01ea0e241bd8273051600dc11b828502ad040e1d0861e8127118c224408789b2040c04383a507421b22043c4d909ae1bd41d186ca80f31cf40ab801307220b3c26b84d307361f8c403880d0fde0fc423f82190aae16ec2a2851703ee280416b814b066d00de1bd83890e7a09cc0ec8093010e04dc40380370ef20aec03c408786f60e2439e827303b2024c1c3820f0022021c11b85f50ef20aee042876a810f004c02a81d90e7a024c1c884d909a6055c4ee82bb04d6021c3ba8769010a17f215dc1d90126135440d877b0eda205c4078085093e17ea15cc15705330ca411342958c9a135c269866f088619aa142c01307260e4413fc4d509a60c9c248427b8b2616a211dc00b0f2d08de26c84d70c1a19ac1d0866883df135c269866f088219aa01bc7e304d6201a009c03702ca004a09bc4d7026d040e26c84d70205056e14287c8823f135c0f74037870e0dec176873d00260a2c0e281d701fa0dec1c4827307320e4c1c884d709aa134c0ec83370296025401b811f046e124c0ad84d909ae135426986690cde19ac336865709021fac406839f047508de39e839906f60e2413981d9038a134c26b8337012a00dc1c989bb02421f1c325815b8f6a09ac11b411f82b61e6201bc4d909ae134c33386710cee19cc2fb83f3006e201c2e6811f073e006432e415784fe09ec3f3401380261f2209bc13702ae184c1cf860a83df07bc315839f0c35004e1c3837b05d61cf40eb81c501ea0a2c1428012817f136426a866907b219b2009c01302960dec1c4873d04e60e4c1c884d909ae135426986670ce219dc33a867307e61e7c3f387ff017e099428e87f30ade089c2b3830d05320ac42128437102d0a2e3ca80f10f890a163de82dd0f69039e1c884d909aa075c0e680e901ce09241f34283893e003213fc26704d61f8213dc2650fe509e61e389ea84ef136426a80210e2a120435a4275877e27e2134c30d0541097610d854684b30f1424f8a03090e28642c0406589b2134c032423b8a3e02fa055c4d509a602ac04886b308fe1ac211bc7ff05be1db20c7c18f03ed086e2d385908157135426980ab0d59080e4e985bc83df136426b86cf0e260e94314416589ae134c1c3837b02c904de26c84d7026d064e3e7814d0edd063e2a383c5097a169c2c883fe821b0b5c086833683171bec33583f50de9059602682ed066d058e28a81f682b7) (ReplayFast.packedGroup 6 0xd7403d85330a1628ec38481b90bbe014c047408b811a080424f80230042120423e81f909b2135c11483dd01161ae432181e700a2075c0e681c5031203a44f6822c81170804011802108fe11f41c1837b039a07140458061066a063413b408b83f2008c1148201011a079c1e0802101160d6c08f80210a4e1f4a08fc08d073a07e411481e702c1022e04681f9045208040f3808b02be0bdc13e84a109960dc408f8a1d0271057e393822f0e51022e0458776827311f40fc8023011a0084100847f0942128c0af849f073a04e40b0c22f0a4104e61c1837b065e008400984d909ae135426987d30fb608d4209843700f614cc22b85eb088204e20afc22909b217b40f3807b047208d43e9411f811a080425082f7099609f42bb83a507ba08a424f8023004211fc23e81f909b20e1c1c1837b023e057c19781e702721104177870282bf080404682290046008423f81f909b2074c0e2815f00d2079c09c844302ba1a6a0afc229011a080424f8023004211fc240847d03f2136426b84d504ee079c09c84410d5e0a9c29984370d56077c3ed411f8b6a11f4028801307060dec21f840302be058408f8355065d047e26c81d3039a047c13b863d0d361a2c090833c840302341e0802308fa07e400984d909ae1354269838306f607340e28201065e1c5404882710d7616341ef822903ce08c4140845708360622140c38706f60bb2118c4d909aa0dec01084d70e3a0e1c09c844105de1c2a100c4d509ae1364011871d03f202341e080130a7a08041cb841304e216341ef822903ce04e4231822d8fea08bc3ed420188fa01441e8408d80a21f02011c53703f2008c100808c83df07e402881fd0a7d023602883c907120dec046826d0a4e07ba100c39f08020f6424f83d70402120423f881708fa014426b838907060dec0eb81cd038a08c40c489ed01d218fc1168636846311f402884d707120e0c1bd86a70a5608b612b8055065d080623e805109ae134c1c4838306f6075c0e681c50c8e019c0748257102e27b402a8189065e14a2011c537073e11f40fc805109ae13541c4838306f6131c011840107b61ba412b81e904020cbc38c830f0ffd080615883890706014426a84d70dd2095c1e4805504e20e8c21688168047135c1cf8537079207e4028801309a614ec011881308321f9422b81fd05ae1f5c0f38107845211ac3a2402383f20e7c29b8231003e14ec263810709ae1354269872307920a040288389070612fc25e89f907f20f4c2ce80230dd2095c0f48055056210b440840238abe014439584cb004610b440880550fae080411685768463014426b84d507120e0c12d873504621ba229fc1e70fad131e26b84d509a61c8c02884c70a7614f440984bd101d08c60f382310fad14f623e805100260d5620c83548a7711f402884d709aa0e0c1bd87fd065e0c3c38c44c78792100429d83e3898e0f8a29dc229045e079c3ec4539874609c229bc0510fe210043f940bb818602ea29ac52f053d14ce1c1837b05460cba044c4d709aa103c21b82b100261ef404487a883c715040f144f3818213ca028c9ff00a114ae26b84d50e32120435b452989ae134c38d80910d7d041608287c48a4b07f403a427f883a09fa28fc51503e5062e15984088103020426c84d709a6062a1f9c30f02150fc61f9867a851727dc08d415783ae074c0e681c513b61e4a082c7cb097a1f22073c3f106e501963e484bd02090146032851f00a21f9c3cf8747010f055c04340d184c60f1c03a408785160342032c4d709b2004c02883b50766147c067820d010e276c03280e6810f075c0e981cd038a1e4a032c9c701a1014628f87b90f8a278c02883c700ea1ed2028c51f07120dec13681f90f6a098c03280510f7d01963df838906f6147c13683430f6a098c0fc83c700ca021c0f783f50a4a1f2c293c47f13c1149626b84d90dea004c26a838706f60f2c1f383e914560e5c12a841d082e1e4417586890de2109c220881c8103020426c84d709a619e41f9867e8a431fbc3f081fd0fa5019629083870712083c1bd851f04da0192291c7eb0fbe07f440645218fb200243b04137879a0924111406583f60192043c1370102021a032c4d909a60194040865f07e6198a28fc4d909aa0f34504451b879a088a28bc3450669144e0d180ea8a23100426383e08a1f107419582ac842b098c10a450d8012220a283c4e50366141c198450985ae0ac4155450786ea0be2282c1eb056210c2281c32b097114060e481cf028d13ee08780ea89b7126c249834909b513e60a7811a8893107c09e844889ef0c1c02f44f582260cfa279c12f016513c64fc89e90afe271425ac14f017a030425a44cf93a20dcc2ac8515099d13be06780b289db09ec28d44b5896a02ca275c265042913a606980b089cf0b740fa4141828202ca203c9d106e6156428a840689cb126424981b300b5137624d849103360cc226dc1a1066113460b682f4899f0994203c40703e5133616381ea84a70b1c12944c986320c841c644c78b1a09c2260c2c903d512e620e82ae896f09940b144b5825e046a259c26301f512a6146833e894f0864277829e892f0adc14e4495841a07a2247c497072a1252079c0f3138507c613181f0890b107c096448383d20ac4204447b845e03ea23cc1f908df0ac40f4446d83fa07d2217c463085d)) (q (ReplayFast.packedGroup 6 0x341e78037061a004c0e681c509aa134c247822704be05e401284110f8e074c0eb87a704fe1ef401087c9070e0dec16e82eb009a15240fb404d89ae13544f4852f023a0a7421480f4806f0144006802508221f1c00d83cf04fe1ef40e281cd03a6075c3e289bd06e6281414f82b70ac50096009801b001a0f3c26a84d3039a07142488493065a061a009c01b001a0f3c00985648043006c00683cf0026287a006c7c50042003420a840f00ca1f2a006c7c70f9600940068051093e1f02012c0510f821f2c02881590c9e009401081050836103c3e58037093e1f3423f848100a2056426b84d3021a0a8201bc04d05ae00dc3e58091004a01440ac810a809b041426984d7066e008420d804c806f1f140e681c50042041420d818909b213540eb86bb07ea03dc32c4025804a00843de8419020900963de80510f820084209800d0f96127c3e3402180a21f043e287cb004a00dc24f847f0042019c200801309b2135c26a838707061f1c3df8437076607943d7800b0f0227b4032809f05a100de0ab800d020a075c0e280f7006e097c0eb81d3039a07143c980bf0f6900de1a18078804b006c0098025072e014426981d7039a00dc029810513da0084006806701d20f6406c40378026135c26981d703a607340e2845708b20b5c0a587930f96064c3da40258f96004c26b84d3039a07140c48037093e0034082845708b2096401282d70f960f0400d809d06e6138c50280b904ee0ca44e040b98296003400984d909ae075c0e981cd038a10041fa87bf076a030405c879281b3087432040378f9601943e3809f006d02de12f81f2815b091406d40ab818202ca03ac2b70d2d019e03a8066811f08bc0f140878012158a00dc01b011e021c3da401b80361efc26b84d900260ed406784d90026135c1d9877f041a08ea043c0870e79023e00d87be811b053408d408b81fe116a044c49f0406121a040c58d0aa901ee188829e80f3003426c84d507e219b203ac02107ae0032035ca0b14010186170810a807b01e401e405586520892029c7cb020a0a0c3e3403f848a088a00fc3c301f5006e1c4837b04da00fc00f87b9011a006c02987b500aa27241e1807480ab08cc11583c300a2136426b84d50996075c0e6840104c6008437a86f708ce11941ee8427094a18ec34489d10afe03a4056821b13aa189422d81f10202069c1ac87250375014e26c80530f6a1a843e240538f6a136426b84d50f8a100413186f50dee1b2421281e50ddd00fe02a87c6803f1ee4046805500360e7402884d907120e1c1c18257041e007c3ed822f01b21b0200fc3890706014412b8387073a083c01f805109b2135c26a81d7039a1b0436286c300a6109c1d08635003e1a1202ac0510f821ee400d839d00a2136426b84d507120e1c1c181d7039a018402a82570f5e083c11786c10d8618d41d080e90c2e02b421c841300d501563da84d709aa01543de806b006e10dc0ad845480c30e7426b84d507120e1c1bd8061041e0154035843703ca00dc175815b00f60f641ed86de806f00dc044407b8026136426b84d509a6115c0ad870b07ba1b72035c38707060dec0e681c5081e104420a82eb02b61f2c1978189015501863dc83c300360184060806b07560e9c2bf406b88021f12030c0d309ae1354058806107b2040c3694061873a13640eb81d3039a071430e89bf0f25014e26c84d50d820f64362402385ba102200fc1450c2d006e0eb81c500360e241bd826d0f8a03dc040401b803e0c3400984d709aa134c035801b091e105c22c8023087204840b2402389ae004c269806b0036105c22b84d5003e0c3424883bd00a61f1c3da838906f6006c26984d5003e0c340358417092209b400984d708ae0b5c1de83a5073e07e40fe87b900a2136426a81d7039a008c03082130dee189421383dd0d12051431d406189b21b5c0f38060804708a423584b30e8d006e035839d003607e4028801309ae134c40a87f90a461fac01181e90562079c114807b0832115c16b846b0e9101ee3f5880313f203ec29781ed053901ae3da839f004201ac220846307120dec136839d09b20e1c0fd87b90f8a1f1c131805505d61bc2035c38906f609b41cf8021003e0d5c17b801b09b21354265872d0fee1fa440c89ef03fe283437b8229067201742bb81a70b961012029c2d700a21fc43f2810703dd007e046839f03f2008c00f82710b1a014c1ef401f804607e400f80538452079c029406184c61f62029c7b9007f08bc3d7402387860efc3f9401f93ce006c3fc839f03f201441c48383003e095c0f482b100461fd402a89f90a6a1fb2011c2b10026135c269842308c6109c3fb841708b2115c16b80230fda193c14d402389b2135426981d3039a0a8c247868b0242051a00fc1f9073a079c290401b83f2014426c84d709aa0e241c1837b08fa008c010808d07820804240847f0942128c24f808b003e006c12b86e1065e014c4f3803f0fe9014e26c83890706014412b837b0dc20cbc010801309ae134c152853308ae1b7422089e70fed006e0f4806100a627e429782b103ba015400d82d70536279c3f6401b8042004c26c84d709a61c0c220801b053e02da030c47d07060dec197805500a7279c3fa401f8042014426c84d707120e0c1bd87130d721b9419a806900d6096c12b80610bde181400f81e90352) (ReplayFast.packedGroup 6 0x5fc048451383560572288c0c70161067e08785128083067c0204139833e04e2285c19f06a10b5621082af05aa13e621082ac89db04ec0a983ea80db01b420ac1b102590fae210812886a30d44517409f882a04fc094809f025506961f583e7034a0d3c171439388260b24155409987260e4411282ad055e0d3417d8098867b0d14151833c89bb0d1417d835f003500de0f481eb006e0ab226cc8f109af001c44842bd800620c2159c2b30579131e27a83b686af053426984d7090210b41ab82df03c20314263435790e6259c50083571415135e002814d1076211441082df01890fd61fa8974809b0f3c02643f587860fd226ac00b11f9134e00584228997002441144c9821e069407544c7877e21ea240c14d09010a4614884f4897f0024455445b877e26aa12ec4ab144507ce22d825d03e50a7614e88ba85df0bbc45344bd8a9215344f4838d89c612d2055c2dd01550bbe1df88a4853b0efc45c4119879e0e32055c2ef053a15842b489c507ee13e4097811901550bbe16e82ef13f50cfe146833e896707e41a944a787720cfe08a833e894b0b7414e44a3879a0cfa0f0c2df081215fc4ea81e106a512864b783c912c1125e48883c5121d124609f81d3016a032c070818302aa01e2246c0091109121e1e488d8890306a412d812f018227f223fc3c7130508ee1e2823a88fb053c500447b8012227a233c3c7114d119649683c5124d11564b883c91311114e4be83c512ed112e22583c9078e26da225c9b3078a26c2221c17b133510fe21f88bd078e22fa21fc3c5079222ea21dc36705e5040e0818456847727e413d823a844f0f3c113443780122242216c009114d10a61e7856482b304d40ac40ab815602f2213ca0b084d050e0a180b4884f053414584f301791096004889c884700244454405832a051a201c13505150ff600488a086b70efc1ad42bd857a22821fcc3c713390f761e183dc87eb0f1c4ca43f18a3a02f201ec0f100790176133805c807b0efc01e845a87c70534500410388ba06cc08142178786085a14fc2b7053d085e117821687c305b418941d984ca076419d435b88020d6a1efc3c301390f761df8976842f0c4410b83d887b7099413e43d9856601ea1cec08507390f5e003882486f70dec23043ab800a000444d439f9056000444540898782022215ac2b5073d0e861df898c826704cc09888a8873f0acc454408d811a14b41b8439d85ca01621c6c32d044d0e260058007115d0b06160843087070e0c4ab4387800e23e21c1c3bf12b10dc6061837086f712ec1ff41a386e614540d14371829a02f20fbc54d0ad207da1b7c945077e251a1b1c363077e0f1448a436392260f0448b435d877e26021adc3fd04de02ea1acc96706af0efc4b44355856e10221a9c2df03e90d0e0058342868f001c42d4343800e215219ec2fb05a10ce61ba837f05d90cbe016803106a628ba079c3c701e50bde15682af05ab0bec16a4257893e0f0412b42ef8a620a72143c23f050d0266113820101310bae1ba837705a90b861c0838505a905ae0b5805e854f0aac15382ae85970efc1b942a7868a0b52152c349059d09a60a880bd09da024a0fbc1f704bf097c1348226809b0c9c028804d044d0236099808c85430c3c1e486968537052c2304287848e006a13fc00b04fd022e1df808a84fb0f0c23d419b8842066a0afc15f04450966143827c84670e641194231873208c2101c3cd0405082621082ae83bf08240ef41db8832076a028c3cf00a101e620a8078842b06bc12c41b5860a08520c9c1b5032501961848064850710840964281884204aa13fc009109d09f614481e6818b09ac07880c484ef0b940fa426f8436146212dc0e501610966246836305e5095e13883a30861039e07383fc847712f42254239879a0924112423388e20eca118c471076906ee1e081ba8077106c0968453007508b616e849684570d2c51740678696019a10cc17d025508560b984330625084e16582cd0035080e121822484030894143822683370b8c0cd813d025507fe09f8415087507ee14c832903e30e5415741ef8256059c09641e3848a088207ac3cf09b9027e0d580b501ea02ca026c287083a013420e84b9013e0ab20efc2c503d1076e0c181550259075e1e28a1683a704fc05941cd877e14420e2c1f901820ee20ddc49f07c506e623883b88353039405a41a780da0d2c02041a384d607f40f94197878e08520c9c36f0129062612281e681c7038c06f801281c303740708012830f06cc1b3845305f1010e0d0804282eb0b7c14e4165822202c20b0c24901ca00c201ec03d0b29057e0f5822503ce0c0c1b083450512006a01bc35f006d056e20083e082b3127c2184157861e129a0a2c353008104e61a88040823f032c058411b819602ca086c2fb05e1042e1488340820f02c40ce80b2820b116423082ff0625040e1b582f28203066401640ff864e12e201bc2fd006d03ee133821880d306640348a2e81eb05a406c40e983620da404a40d9821e065c00940bf88420aaa05cc39107da0fa41468340813f0bec04cc3650035024620f812a80f304fc0934067834628ba032c1750131014e121851a80a30c9c112404f84aa079a026c347069a0ab2006c00d099100de006804e805700340154025801a09ba010c00d1459006e006838c8027076c006c7b50036)))) (q (q (q (ReplayFast.packedGroup 6 0x522076c0f101d90bd613183c7080d05ce17a84d102e604a21f9c2df07e5118625b837288bb0adc0334345868a123a22cc697056227940f544578296042216cc47505b1093e20d824f0259110e0c3820887cf110c46d434d85ae0f9a12ac2df04aa11a20ddc1bb093e08a4282428f85be120a055c4bd0156025e23c84e6807313bc24a8097019e036c10680a5066e00e41a6828f003907164ea89c503ea071405e4415832a0a0c22c848b08290fb6175851682d30fac0b4828083ab03c40ea41d781e2075a105c20b07d90dfe1bf81d0834f069c039444b800e22b2221c00711110f860a683b1942602f2199c945088623a2167c8a1000e23fa152c2cf054a0b1c27c42ab88ae0f8423041fb883207ec18f82ac83e307c402a425d82f60472018c2c706660aac21a825d00610aae16382aa86670ca4155c2090556078a0d2c3cd03490c0e051833285fb0c0c17e80be85a70dd41bb82d2862f0c5c112434d869a0ec221ec209017e0c8c1d84435858a0c5a217c501033b06740754405855e0aa420982ea823f02d408f8404826f091409b441182260eea0e8c2fb03a10fd6087843c871700ac0c44289849a079a10fc289058e087c1c581e68513090414443ef82fe12621f6c2070035094612884cc840b092c10243e7832e272c4e143e3859609ac28f43b3865202620cac12d032a04a218bc31f062d0dee41280091071085e10b801286631044256843885b307a419881e681ef054417280f708d9061e20f812d030e123a048c2d90342024209cc4f9050204e403841f785ba07da16dc0f105b5023e1e1808e86f3107c0968499025606840b3801286d30004415429b85ae0a6a16dc2db07c50a7e188829e86972804078814b06f50cfe00388b08673001c44d431d87720cfc1d94317862e006a176c3fd12a50176078805c80d30d2c0344233825605a429040fd83fa03f428481f4803308e400c416b884205aa06bc26701ad055e1e48156835b107c0d6406d830201b208ac41d0639015e02b87ba8087013c12a80e504b606a408a8a21016207ac0f38043022a0fba0b1c1e70732058c119847106f2129a143c2ed050d0bfe230845906720bb41b482ff00350f56003885086ff081c0f3436d91c20b744724361840e092c0f3435f91ee044600388988093003425c4029851e04440148048866b044c1a0415b877e056a178c3eb0842082405f828d08c20e640da405b86be0bc41bf833480770cac287840b030a28d421a848f036600ec02d421f879e0c9c10f43538486289c051403388320aba00cc04f04aa06a4072825b040e082c10780190a1600ca19bc0db092a083424484ef019e00a4183c0970039058612d800f02c10a4e28688c484bb0a4c0f340a5819e083405240c585ca054406240df8956079c12e80df07cd0ad6078886485670acc15a898485db0de41c282ec855700ac0f34289847a006a0f2c3cf007e06242c1828903c90a361418215066d022e078808a849f117422c81af08750746163801a80cf14e42174031805e019c018417181ca093c12e416383d208cc14681d081370b2c1358162812f05c427b405781361d9c18380970f62015c27e856109fe152415587ab06a607e42378174860f1ec416f876685770f2413282ba855700243a84093820e03aa02cc09300b20f542d541d584d6075212cc01301c2085e06480b081f7259c4b0896311c225ac10b894e81af0f1c06b80fa8107099404181ea81f70f1c07d41ab86120bd20b4c1ab016a02cc0b480d883cb0f3c0e881e5064a0892124c001108505ae02f830702d6146211cc25501b507ee20c82ad05560c5c173801a83330ca4122823d04820b1400d8137028b0da41b681fa826f01cc03781990289048e11c813706c20924051825903d60c0c22f801a8243048409184e4812b01bc04a8070875f0f244d2431d864e0ab2185c3cf063906b60c1849b036604b208ac115075e042a04ac1ad012905de185817705e90f9620c82e9055d0f76078888080a7014c101802501450ec6162801a87170a2400d437d8016226a18ec31d04490ace1598953056e226a15ac2b512b50b6e04282da860b0f140354205840a079a15fc413059200da15dc30f13c1027e15d844b078625f201bc0370555005e00b809e806f005c01b417f802e05fa04cc01701310a1e00b84dc84f7005c248404d802e0132109c017050d074600b821281c3005c07040e3802e038a06cc01701b1057e00b815e801b005c006402b802e00aa012c0170049006e00b801a8027005c00940df8226042a052c0b10166079c0f483e5076e0eec1cc8305086605cc17a40a181be0454058408787ba0fd2025c243079a0f9a00bc1d1010e02840528017009509a6172826884db0e6423041f3879a0fb20eac3bf03e5072e1e183b08387099c1e382be81ef152413d80928147090c0f34087810e1eb2025c73b03aa070c07b837d071609b405080a30f6e1f0c3d9875304ca072c2f2804b0bb107463a980010e5d072e0e881cb03aa070c0788792810f07440e581d50386021a290c41b025110560d7818c86630d341694165818e059400e4319884206b420a405f8602017a16cc2d906620c641a784f88a370bc415343ff84d60ffa17cc3cb09c9016e17c805b06ce082228cc17107d50c0618083070555083e0f5820e82ff0bec1a7801a8123) (ReplayFast.packedGroup 6 0xc5e267897085eb0d744c142e380ea2142120c24112f50b6645283c111590b2646c83c111a10ae64cc83bf133d0a761d0898a810709940414299907a0f1c422428d8eae0a72025c3610095087e42183c11095083e42283bf1085041e083897083e30a344a840ff858e0c9c07f8367043d072618b89408097014419d80a306a6090c025820f069e0b8c0d281c903e1037e1b080a306a6090c02580df0846083a13fc26508c219544f040f381e6195413c426f90f6127c4404025872200920d1c3bf0345097e164858284a3091419481a104a60e2c0f1423b9076000444e4133857204ca02cc05908b626b211bc4e5024d065e233889e82b70b7c1b984090a2a08da040c15b0102065a0bfc2630395012e0bf8335009508de15884b303d10186466806112f50846128845283d7070c47d41ab84f2229a0d1c2df13f208dc297825e826704cc4ca418f83560eda099c3c1134101be099828a804301cc010806e82af0d4427c40df8486037a0a2ca2903d504de00a88fa80ab0ca414c8055040209cc0a28365026e101208cc2e50475020e0ab82b10105005600a828e81db11f413780ec821b13e40868208816f0b5c2284015920a005405b40f185d210f200dc2e9003502de17a88fc80a3090c028403f816e078a00ac8f1002a241401f818e802b005447b88f1120a0ec407e818f1116242c08c8907034623fc078801f1211068e164858306d1063e445818f02460da20c7c27f1201056615b81588233100c0a688c0802b0cfc10881a3031e046419f888b11b6242447f83b105ba242c00a856113aa0004273882b03f2062208cc21103460cfc08c818f8732168c1e6801f8732083406d801f05b20c7208cc211034602b4203833f0422068c1a1811911e2242c47f80f185ba21ac13580f1031d0d0e4478001015a20ba076c26b01d90cfe018839e8677090c26041a391fa068c1d880fd92160f14482408586e6145426f80fc809f021402741a391fa23c4480890511f6068c435846d00a6240a018c2450062160a11cc3cd04860d8411c81ea86730e6c1cb427f90d611b448141a391f2068c13f432d89aa254205cc0e504b6031c05c43258012225218dc9030006266a18bc3c7078626a2184c0011069051e1fb838c80bb100402e4107878e0f0c4da40658612051c0328106828f0aac0a38312835b00340d6423b82a208ea0c3c187092d095612a897286230ebc4bc42f380d624f20a3c1bf05e5041e059810708ee051a181c83d0002227a0d5c1ab07690be6005833e85b70a2400d42cf84120fb405f42a5912e002449942a3885a256214ac895001224c2147c4d3067223e2146c3c312ad0a1e08484f30515099e48d80050995067e059819f016909561e4899284a30f1c1e489a084830f244d34187878e0f2448b403b8076140c215832b030a02440c3421f858a087a11cc2c5062d069612181a4846706b41bc4231883608ca04ac375012907ce04882a483e3042c1814137865204da0dcc28d0411068619481f082ff090c0f94167848207aa053c2a3050d000e053800281bf0f2c06f4095869205fc27c407f86ea01fc18d809482c7107c1b5408b84ce022a06ac31108b102f61e38958811b06e4148823080d7002444c4059878e0f0c4d7403d852a259a00fc20d02c5000e1d8806b000e000c00f8343022e216442b884d007a094406a84e3057e0d1c1ef8254807b083411c82db10be216c1e1828e803f11a4001c3b100d6000c00f803d000e227c132800700160164167403d803e0df4001806b007a0f9c00388b3116a221c28782c9011a22da00fc06b03860ec40018479000e0994451888501860cb2001c3b103860df40038003104a227c132800701b608e4114801f114901ae08883d5076200f41f38a35029601ac06180bd0a3a145401d8007113e2284442889d05be0cea035c0071146059c1d8803d07ce28d40a58007010e01ac4534167879600f41f3841f006a102c51a8185064a059c20f81a105f10c961e5841f0956018c272403b8a060cac01d840b146a06140c38167029212c404842db81b6077c114824d10c20d340244251909a214c1b8885c807b001c01e885081ab218c42e808d10990166451889b110a030c04683e111520b5c1c9403d800e11c401e8885114e099c16d403d807a0442027c2e502a2016201ec1c301aa0ec40058003000e11ac44f82651136209445180c3110a021419288ab009e229401e88a6809f09441b0804f05fa0f96105800d07c911ae00380030016227c44d882501b6077c11c8229049a1d5c23582d70091095642f8255109903561ea82cf01aa11c223cc007113d11c600383b1113d070e003889c81cf002c4ac40d581aa035e00388a681ab0c440e180f104ce0f1c2ab855b01ae035407341b9873206e2197c045065d0dae26d812a81eb09cc1b580f488df0f5c1cf432d85be0f8208cc32d02320f3c20f818508de0dac24d446f946a06142238072884712bc5144407905a000444643b18762101c23783cf004a23e2203c46f084500f6135803c876311bc1cf432582a20b941d8430b879e091411283250616101a237c3d7079e00941bec00706f9025e28a8a05012d11b6135808a812f025c252436786ce03d21cec15107390f5e00183d688d3000c41044078416062201fc24301b500960c48245007e009411241a18342)) (q (ReplayFast.packedGroup 6 0x2ca006c00d003200440c2832b0271004600c8421002200dc163802d0652066410481e700560882016c01102d204ec2108019005a003401b82c700720d8421e803d005d00e60088421003200ec01c821e804f009c423403d8302003a01dc421006e05ac210802d02d204ec08f8013006e0b1c0b2820701e2082a017c0a7027100b609e8218804f212c12b884280330064006823a803b25bc12b89668033003400c88290002222200dc8e700ce23ba00cc017004e004400c8421003a1d3c016839b02d204ec09e8421006e0b1416381db0026038c0508a210496006a016c3cb02d204ec09e8421006e0b1410281ad042d00760068011003203fc016801d104a227c45288a7114608d402e8850803b004400e8018805b003407f8169027604f40978421006e0b1416382b1000200741a4884100ce21240ed801300be059410383e4803b03fc01c40198032005c4548019002e003401440198842004401b8017003200bc016801c805f0f340d280a3072e02841d6810a805b10840088037056205a40978257114a108401b82b102d204bc12b800d049100a60008846804f009c00088a8804f003400b88468033006400ec01d000222b200ec00d1095006600c8001113e006400081aa8033003441e800d04f100460068166801f004c0718510801b1084006800f006e094c0b482c5027a04ec0968319030201cc191820b05b5003e00b800d001e1084016810d061a0ca4191851b05fa0c04013801104b606a406080cb027a016c09681810506052c08482c909420c4412080f704a90046014809f084a0214022400f884200ec0c2850f0656140c1e582e105d60fba006c00f02d204ec09e8421006e0b1400b8019025a07cc008800d0306110a008c00f0062006404f8169027a04ec096812f084200dc1588017066e05ec008896b003a25b2008c09f002200bc198857f09fa27540a882e50212064413b839d074a21e2017c97b134e266403e887e803b019c4b2401190d209fc471400f803a005c008800f007a109400b802e807b253c4ae88df1192256c438804f12a9007600b801d04b60304067803d00b600bc212405b929e2574464895b04d2255201ec1a9027a096c06580c70026033c00b81db059e065c04a80b8803b005c00e805b021a0244186802900d200f44b04069821a0c34014802f801200ba022c97306a625e2017c8ab1152221407b88a28053253c4ae895103e223240dc8870803b10840e8801d084a027c004889f04fe214200ec09f129e254413f8870801f13b400782830502055409e80e1065e004a007c4ed002200c40268017001e00740708101031900760de801d02ae07ec11f802e801f13b40088031009a005c023800f03f60074070818d027a02ba00ec42102aa06bc05f8105067a0262008c031002e108427780cf091204ec06e805f0022043418f851b070a0bf400e8029008a09cc111404587220112008c4ef027a066c0ab848901ba033c018801708420e6401a8155082a11d415382e9042600bc0238011008b128c1db402789de033c244813b003a0384013806c805b005c03f82d509da047c070802d050204f4096402d82fa01a400980450059047e2108155023d024600b80910892108406784890336060c14184e507220434190851b070a0bf426341d189da11240ed812c833705a409d8258812b02540cd41578456055a02dc10d00b60b3a086c4f905d604320cbc2cf037e074402d815505ce065a0e8c1bf09f20bac17d81d10219087e1e8833883a305540cbc313049d00361298321001a082c144417b82aa02fc174837f049a0742096c01301c2144208fc181025903e64508001107d024e06780930911012e0b3811f032e03e40bd8001053203fc025821e853300040b3811f0532037c10742998002014c10f417b82f603fc02582d882f705ec45680df05dd05ee1e08053114903be0bd80ef1109067e2368850832f067c0cb8001053103e607c8001084e22120cfc23b02ce067c183883c84f30c5413c8844860f133c410419f8002067a0d5c3150355067e44f819d899e21420b3c3ab06f5047e05280cf091213bc1068495085e06742198410811b033c0468488822b033c24484ef041a036c24a8029060d007e052801e81ff0afc20e805101fe0452038c96b134602ac4c2404182ce0ca40cf842f0082047c0384159878214e40ac435791420d5c442408584fe0212198c8cd04fe2192164c2c9090e058446641b7883200d2087c87d133a268c06288d481f3109c413404981f206da00dc01b009103ae08783cf072e03ac26483f5066211342494353919a03dc4bd408590f621e4117808486a3250421388cc84fb07dc4a741ed83da09f21a7c1f907c5068e4ac895312ae068c464434d907600144a741f792aa21c44ab846d12b1051e0a381f6869320f41e188428117259c4b48873011625920bfc82911d205fc475421781c6085a1a3c427119505de1dc81770039056e267815b10cd0d0e43784cf12810cfe2678876825704a4289812a833f02d4059819f07ea01c20ddc27503ae0f4c06080b3016204bc06981ba817f02fc1f540958702025219dc0151219059e163816682c706140b140838792020a132c26513c10cd620c827e83b30f2413f41b985ca07620dac30f00e902fe05f81b503710c9e424800111550c764ac83c512bd) (ReplayFast.packedGroup 6 0x4c002800d009605840178019005e004c002800d009605840998025048a160c0c4815f05620b4c0fc83950072078c00e8071130a25ac05b802c803b160c1588161026a00741b98515004100be0098005001a012c0b08133005e00244ad8403029a2322017c00500260034025816104a209142c1818901b60ac40fc802f132e25ac4ce887d03aa263a017c13304e20e8c04e83f7026a007408e8431066609bc24f83e313410066004895f12b6255c0ac8952801b004c0028947001a00bc1858018805f0024002894d002605844a28949127a06ec437400d800a0032016c06502050086122818902be07e401c803e80370ca402a807f072a0bda009c021113e004c00d40218026003c01082b30022226c45488a1113a00b412d80cf114607f406882a2805b0a34452818b03da023a008c009001e004c008801f09022322008c01300220024009801f084e2322010c01f0026003c010889b113a00ac240888480570a3445289d1045e156427588508043004c0108009017900860098027003e004c01040278012256a010c403029e00244ae894f066a21c200fc013000a0bca00cc0091279004e009800f0086021a009c00506a2004c0078043003201641a340198026003c0218087002f109c26788648027003c0218005127e07241a14011801207c2007c00500962264006c001106d001600b8005001a0584010400d8026006400283cb001a00b401081a904b604f406380cf001e060c008812f046612141868121093a007a010c01302cd007e159801f09c21a5c1fc89788027006420f80050e9e004c052839a803f25c44c3898512fe11fc033401380320014008c02d0892009c0074005800a006400f813f079e28ac00884ef0735004600c8005003e004c09f83cf083e079405a80b3002213240758236803f00ac00682b3003e008401782ef1156008c44e402f805600341598019000a007c010841f005e00241c1402f879e1a5c186803d044a089c100824701e9007e002800d1142007c027402b8042001400c8429022a0e6a010c019000a0f3c20f803500520034010800500320f3c02e8009034500860028019083e0f3c01a80210053229c45288a3033e2272010c019000a0c2c0108001041d008600c800506160084000823b108e0d5416f88268043001400fc019001a0c2c07c4005800a00bc0028019001a021c00f802b008e0acc1b98a0509de00b4014813d0722008407d803b004601ec4bd4047822a001201dc8ef11da22241b683548057021c00688a112e200244a9833f12c5007e00283990032107c006802b0912007c0b380e10306055426182ff009100be09f84ee805312240678029031e024c27a8291008e05da014c0c90162044c0c74027830605542424005802e0012009c00d027e004c20f827b005a074c05a84c901b207fc21c807908e6113c1a282d08043107c51a81850a0e058a00dc00912a1001600c841f000a008401680b50166021c060802701c2060c00d402789f60fd40de815d024d008600c8005010e004c20f802d016a02cc06080d90037115c0934013883e060c0aa8126800b0064097813d027600a4002812d004e021c01d8019027a04ec002812d010e004c0138029025e0034017801a8027006409d813d000a04b401381c1005228d40d881b30042058c18683bd00c2022c087826505c50016014812f001a021c002801300360c0c017c373140a0354159807a8037006c4444013800a021c014813b027a006401380130a22034c181802f06e6156c502805301aa0a7c1ec889a80a705fc470402f908e26744cb898f12d608d40404005810e00a409e812f003200bc002803b913e25e44b9845d12f500160438029003204f401783730ab628d40a5800d00ae04bc193803b104a22a43aa88a51146229c00281cb0d26019c2228261052d00ee1b98a050002211c116883a805f061451a841f034e03a40c9844702c60ddc1c882aa805304ec09e812f00320034083803b025a009c4c38985130225fc4c1840108c6019c2bf82b105660e9c16181e8804f060c20f8155098604141c884da803723b415b801a8033005c0148019084a253a00cc01900be00a40138161001a0acc0998373140a05d4246805f001a00a4159813308120b5c4e8821b013a138c4ac805b10e207dc135841b07320d2a014c019005e009e00c802700a6059a013c16700d200a4034805f056e009a034c8a9115a2294453804583762142013c045025e000401340458166004411880c1024a052c02283f080bf006401d8161001a260c4c4898105da00344c281bb10ed0176004894e80b70c74011895c809f00244a9403d88120d3416e803c808b00f404b823a807b0004424403b801a03e201cc21d08be05140f3402f801a160c0c482d314520e0422f827303c50066017847b002e006400682b3007200ec15088ac807700240174039801a0ff4017c01912be005c006895305660a844a8402d8276046a015c13b019a02ca00cc017003225840158019094222744b781b512d500ae00c800d12c5006600b802b0032010c04f802d12fa227c4bc8975056e095c011812f046225ea016c02b0032010c04f819d02b60c3c1f9807511a900ae00c8043001a027c18b887680330c0c006802b005a0064456402d8002212c04188208057115419f401985762142008c0b507ea))) (q (q (ReplayFast.packedGroup 6 0x660268009001e004c141842100ba230c436806b007e1454009800f04d60a1416b807705e224aa009c01300462462009c02300bd003e0358023001e00540098110802f0034492891b07b621b2009c00f051e0034035800f002a000400c8003002606dc1e8803108dd004e15f806b001e0054210801b0032000c0a5815d02da005c02280130056015c0134013800201ac1d9801d002500ae4bd897d119a04644bb401b837a06fc0aa802e803301ac00784d70029003e0008115000a00b2000c06b001e0054002800d124e249400c800f002a000420c8037000a006c02d83e3013607e416b81e70066247c11e84348037003c01580148003000400780150032006c015c00510d9006e002800d124a249c4958051043601041c7826b07c6026c200804f03f211040f383a90452030427481cc8033003c00a80050032246a007c00101ae135c061802b001e2204037801b04d60d6a015c1d707a9000600c8955131a21e4006898b07c6016c0fc89730312228c0008840803300ac00c89228057019c015800503fa21b41f183248057019c002800d1249006e002800d0635005e0df81c7031a07ba006c00d002e10da006c00d1236005e015803b0842006c00b80070472009c02b889e802f005c015403d81e62542015c89d0056001400388fa8057224c015800711e500ee011803b00ca246201dc0230712003611c803b00c600ec0068239005211e201dc1c3001b00ec006891c8077005c11c8062805f05240954023804600bc0a6803b00a6001447d403b8046011c017c03d005e0af4478402f924e012408b8059057e08e449480ff0076249413a800911ba27a4017405984ce00f626c84370092058402680091236224449282bf125200f42c140498092247400288fb00460534029c069113901260248023123e21b4025841912560b9402c404b90da015c48f404980460014006800f00920afc02982f9001a05340348049082607644284049829a01240064047800a011c00a402391a6232c03888c3001e236400a804b00a2138c10d8865056a03b418282850176008c46b814b05ae233c25d841904d901c600288c280a70afc1964047829a014c0548046802304a40b9801080db0e640a98477049d017610a81af08760aba00fc2bf05290026004891f00ba0a92004c8970612007c004893311ea09140f381f91276058449c806d126901be00783dc80bb017449a406d87c621b2035c1eb000a2472034c13100a5019e005801480cb001447b406380ba247a015c893081a224c021802a80c3016c48f405f800a0d7a009c0130341017602d886c8047008c1ff405b8046133a02cc02308c1015e011827e80ab008c0f0405380460a2a028c02313a1013e01183fa8097008c04e4049804601ba023c02302110116011857e8083008c138403f80460dca01ec2b1026a095a013c02710d900ee19482bf040609440204039800a0ec2015c0011065008e0158039000a0ec400188fd004600aa01cc03b0056001401c403b805600ec01e843e807700ac01d8005007e0d8c00382d8807f0014091846e807b001400381868077226c00283868073002c07e40098012225a017c25d026a2242016c437123500ae4938465078e0efc48f8925086e246c028824301b6037a014c023099e009e1ea800c8047008c1e3800500060cea012c003002d008e1e38005079222fc1e483c7000e245a010c8310002224200fc007112d006e002828e8033002c00bc005002900460b783ba801f000c006c137000b005c0068011001e05840028019077a0dbc00d801f05ea051c1ac401f877a018c15c401b802200640078161009a04ca00cc01b09e20034008800f002e006400f801b800a24fc43789470036252c06288c6803f109c46b401b802e0034008800f0033058404640178032228c013800d0022003c00280191286005c12f802312c9006600d83bd002e003400c801b0022007c007401b813a0fdc2bf89c5004212d400d8017097d0086002806b0037004400781610036007c1858382803f0584099401b8022003c00d801f031207e427880170022003c0b0899912da267c0ea887e803f005c278895c803700440078161000a24f44a2818903f2251c43783e3127d00661cd8a2a802f00440078161005200440078161002e0a740028943084e233a00bc011001e005c185801a802f006c00b800d001e00640088583059a062410584c503f200940b08133084e232c2bf89d5001a103c0fa829b050d006e0048011001e058413e40178022003c0b08005128a24fc4a3886f03aa07e40fe818912790046008889f002e006c07284890022003400d80170042010c108889b114e227413185251145005e008889f0022005c44d802b1139005e00888a5003e004444e83c3002d006e00d801e8033006407081430259009e004895480472644055897e80430f2c255825b01ca05c41f480c70681007616b81c480370014025401981960502009c32903320aa2006c013000a003444c889d0096058445288a70596145400c802106ae226a00cc00d0026006402688ac8033003400288991152004c0258161114e0bbc00c801b01de222200cc161008a2292006c013000a0034025816100320c2c00e82b3004e0f3c00481350706254c4a7802300ea27c4138895d061a05e41d1841705810076009804d0033) (ReplayFast.packedGroup 3 0x940254001801a00241e880130842003c0ca83eb0002002c15f803501b608340ef8011022a0522008c1cf09520042005c0090016247c00b806a801700240358005002a00640058013084200f40354019800a01ac0738014801300240028019057e0a3a00cc06b0012001400a80390896004c01c80050842003c0ca83eb0002006c00e806b007200644d1811911a90076035803900320034002801d003e266408c88d0803f003c0098421032a0fac000801b80da052200cc00d132a268400e899c8013003400c8937003624a4004801d801e004c1f5812f050605e4210825701120ac418682ac80130134004401b803e)) (q (ReplayFast.packedGroup 2 0x1e00380030011001e035800b000a21b4030806b001600144368021000a010c0c480071249002e00181368013246c00288f8800f0d3c493400387ae0df426b806b0006001c01480ad10e9001e1be800300d6016c00380ad113d000e00384d7000622b445180c310a2075c45340018026108403580090002) (ReplayFast.packedGroup 0 0xb000a0004003806b03ba015414940018002000c47f80051241)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17332 : (runProg 6 (evenMask 217) (s17332,get4 s17332 0) p17332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h68 h74 h85 h114 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s17332 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z6648,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,Z1832,Z2841,Z5288⟩,⟨⟨(R Z720 u74 74),(R (R (R Z7117 u21 21) u71 71) u85 85),(R Z720 u74 74),(R Z720 u74 74)⟩,(R u48 Z2047 48),Z3109,Z5586⟩,⟨⟨(R u32 Z1206 32),(R (R Z7506 u21 21) u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 Z2275 112),Z3430,Z5852⟩,⟨⟨Z1504,(R (R Z7668 u21 21) u85 85),Z1504,Z1504⟩,(R u112 Z2478 112),Z3769,(R (R Z6356 u21 21) u85 85)⟩⟩,⟨⟨⟨Z261,(R (R (R Z6889 u21 21) u71 71) u85 85),Z261,Z261⟩,(R (R Z1919 u69 69) u97 97),(R u113 Z2939 113),Z5381⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z7231 u21 21) u74 74) u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3166,Z5705⟩,⟨⟨Z1281,(R (R (R Z7571 u21 21) u83 83) u85 85),Z1281,Z1281⟩,Z2333,Z3509,Z5871⟩,⟨⟨(R u96 Z1558 96),(R (R (R Z7684 u21 21) u85 85) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2646,Z3847,(R Z6440 u83 83)⟩⟩,⟨⟨⟨(R Z378 u4 4),(R (R Z6976 u21 21) u85 85),(R Z378 u4 4),(R Z378 u4 4)⟩,Z1955,Z3005,Z5502⟩,⟨⟨Z989,(R (R (R Z7308 u21 21) u75 75) u85 85),Z989,Z989⟩,Z2159,Z3234,Z5757⟩,⟨⟨Z1348,(R (R Z7635 u21 21) u85 85),Z1348,Z1348⟩,(R u48 Z2363 48),Z3632,(R Z6140 u71 71)⟩,⟨(R u96 Z1645 96),(R u49 Z2686 49),Z3875,(R (R Z6476 u21 21) u85 85)⟩⟩,⟨⟨⟨Z618,(R (R (R Z7049 u71 71) u74 74) u119 119),Z618,Z618⟩,Z1980,Z3051,Z5548⟩,⟨⟨Z1138,(R (R (R Z7425 u21 21) u85 85) u99 99),Z1138,Z1138⟩,Z2205,Z3326,Z5807⟩,⟨⟨(R u32 Z1426 32),(R (R (R Z7652 u21 21) u85 85) u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2429 112),Z3699,(R (R Z6220 u74 74) u119 119)⟩,⟨(R u2 Z1727 2),(R Z2757 u50 50),Z5053,(R Z6572 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z6664,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,Z1858,(R Z2888 u119 119),Z5312⟩,⟨⟨Z739,(R (R (R Z7190 u21 21) u74 74) u85 85),Z739,Z739⟩,(R u112 Z2061 112),(R Z3131 u57 57),Z5628⟩,⟨⟨(R u32 Z1218 32),(R (R Z7510 u21 21) u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2285 112),Z3437,Z5857⟩,⟨⟨(R Z1514 u85 85),(R (R Z7672 u21 21) u85 85),(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u112 Z2484 112),Z3793,(R Z6388 u119 119)⟩⟩,⟨⟨⟨Z289,(R (R Z6934 u21 21) u85 85),Z289,Z289⟩,Z1924,Z2962,Z5408⟩,⟨⟨(R u2 Z897 2),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u2 Z897 2),(R u2 Z897 2)⟩,(R (R Z2131 u73 73) u97 97),Z3184,Z5724⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R (R Z7575 u21 21) u83 83) u85 85),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2339,Z3528,Z5922⟩,⟨⟨(R u32 Z1582 32),(R Z7723 u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2650 u50 50) u51 51),Z3855,(R (R Z6452 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z403 u71 71),(R (R Z6980 u21 21) u85 85),(R Z403 u71 71),(R Z403 u71 71)⟩,Z1960,(R (R Z3023 u51 51) u57 57),Z5508⟩,⟨⟨Z1028,(R (R (R Z7333 u21 21) u75 75) u85 85),Z1028,Z1028⟩,Z2170,(R Z3262 u119 119),Z5764⟩,⟨⟨(R Z1359 u74 74),(R (R Z7640 u21 21) u85 85),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2377 112),Z3647,(R Z6168 u71 71)⟩,⟨(R u96 Z1649 96),(R u49 Z2698 49),Z3881,(R (R Z6488 u21 21) u85 85)⟩⟩,⟨⟨⟨Z654,(R (R (R Z7070 u21 21) u71 71) u85 85),Z654,Z654⟩,Z1994,Z3074,Z5562⟩,⟨⟨(R Z1143 u85 85),(R (R Z7429 u21 21) u85 85),(R Z1143 u85 85),(R Z1143 u85 85)⟩,Z2227,Z3335,Z5814⟩,⟨⟨(R u96 Z1444 96),(R (R (R (R Z7656 u21 21) u85 85) u99 99) u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2434 112),Z3706,(R (R Z6260 u75 75) u99 99)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z2782 u114 114),Z5164,(R Z6596 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z174 67) 68),Z6680,(R u68 (R u67 Z174 67) 68),(R u68 (R u67 Z174 67) 68)⟩,Z1871,(R u113 Z2924 113),Z5336⟩,⟨⟨(R Z773 u75 75),(R (R (R (R Z7215 u21 21) u74 74) u83 83) u85 85),(R Z773 u75 75),(R Z773 u75 75)⟩,(R u112 Z2073 112),Z3152,Z5679⟩,⟨⟨(R u96 Z1241 96),Z7545,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2313,Z3460,Z5862⟩,⟨⟨(R u32 Z1534 32),(R (R Z7676 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2511 113),Z3821,Z6400⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R Z6959 u21 21) u83 83) u85 85),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1931,(R (R Z2971 u50 50) u57 57),Z5423⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z7256 u74 74),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z2136,Z3193,Z5741⟩,⟨⟨Z1315,(R (R Z7593 u83 83) u119 119),Z1315,Z1315⟩,Z2343,Z3560,(R (R Z6056 u21 21) u85 85)⟩,⟨⟨(R u96 Z1604 96),(R Z7808 u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2674,Z3861,(R (R (R Z6457 u21 21) u85 85) u99 99)⟩⟩,⟨⟨⟨Z518,(R (R (R (R Z7041 u21 21) u71 71) u74 74) u85 85),Z518,Z518⟩,Z1967,Z3041,Z5526⟩,⟨⟨(R Z1037 u83 83),(R (R (R Z7338 u21 21) u75 75) u85 85),(R Z1037 u83 83),(R Z1037 u83 83)⟩,(R Z2184 u74 74),(R u48 (R u32 Z3284 32) 48),Z5785⟩,⟨⟨Z1380,(R (R Z7644 u21 21) u85 85),Z1380,Z1380⟩,(R u112 Z2387 112),Z3656,(R (R (R Z6185 u21 21) u74 74) u85 85)⟩,⟨(R u96 Z1653 96),(R (R Z2731 u85 85) u119 119),Z4848,(R Z6536 u99 99)⟩⟩,⟨⟨⟨(R (R Z669 u69 69) u73 73),(R (R (R Z7108 u21 21) u71 71) u85 85),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R (R Z2027 u71 71) u119 119),Z3080,Z5573⟩,⟨⟨Z1167,(R (R (R Z7489 u21 21) u83 83) u85 85),Z1167,Z1167⟩,(R (R Z2240 u75 75) u99 99),Z3388,Z5824⟩,⟨⟨(R u96 Z1451 96),(R (R Z7660 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2462 48),Z3759,(R (R Z6304 u21 21) u85 85)⟩,⟨(R (R Z1787 u3 3) u33 33),Z2789,Z5189,Z6612⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),(R Z6696 u119 119),(R u68 Z186 68),(R u68 Z186 68)⟩,(R (R Z1897 u5 5) u33 33),(R u113 Z2933 113),Z5374⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z7227 u21 21) u74 74) u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R Z2104 u33 33) u57 57),Z3156,Z5692⟩,⟨⟨Z1255,(R (R (R Z7567 u21 21) u83 83) u85 85),Z1255,Z1255⟩,Z2327,Z3501,Z5866⟩,⟨⟨(R u96 Z1548 96),(R (R Z7680 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2603 113),Z3828,(R (R Z6416 u83 83) u99 99)⟩⟩,⟨⟨⟨Z310,(R (R Z6972 u21 21) u85 85),Z310,Z310⟩,Z1943,(R Z2994 u114 114),Z5480⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z7267 u74 74),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z2154,Z3210,Z5747⟩,⟨⟨Z1333,(R Z7626 u83 83),Z1333,Z1333⟩,(R u48 Z2351 48),Z3616,(R (R Z6108 u71 71) u75 75)⟩,⟨(R u32 Z1636 32),(R Z2678 u114 114),Z3867,(R (R Z6464 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7045 u71 71) u74 74),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1972,Z3047,Z5540⟩,⟨⟨(R Z1119 u21 21),(R (R (R Z7342 u21 21) u75 75) u85 85),(R Z1119 u21 21),(R Z1119 u21 21)⟩,Z2193,(R u112 (R u96 Z3310 96) 112),Z5795⟩,⟨⟨(R Z1408 u83 83),(R (R (R Z7648 u21 21) u85 85) u119 119),(R Z1408 u83 83),(R Z1408 u83 83)⟩,(R u48 Z2407 48),Z3665,(R (R Z6200 u74 74) u99 99)⟩,⟨(R u96 Z1657 96),Z2749,Z4971,(R Z6556 u119 119)⟩⟩,⟨⟨⟨Z694,(R (R (R Z7112 u21 21) u71 71) u85 85),Z694,Z694⟩,(R u48 Z2038 48),Z3101,Z5581⟩,⟨⟨(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119),(R (R Z7502 u21 21) u85 85),(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119),(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119)⟩,(R u48 Z2261 48),Z3397,Z5834⟩,⟨⟨Z1466,(R (R Z7664 u21 21) u85 85),Z1466,Z1466⟩,(R u112 Z2474 112),Z3763,Z6328⟩,⟨Z1818,Z2807,Z5231,Z6628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z6652,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,(R Z1844 u4 4),Z2864,Z5291⟩,⟨⟨(R Z723 u74 74),(R (R (R Z7175 u74 74) u75 75) u83 83),(R Z723 u74 74),(R Z723 u74 74)⟩,(R u48 Z2048 48),Z3115,Z5597⟩,⟨⟨(R u32 Z1209 32),(R (R Z7507 u21 21) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2279 112),Z3433,Z5853⟩,⟨⟨Z1505,(R (R (R Z7669 u21 21) u85 85) u119 119),Z1505,Z1505⟩,(R u112 Z2479 112),Z3771,(R Z6368 u99 99)⟩⟩,⟨⟨⟨Z262,(R (R Z6904 u74 74) u83 83),Z262,Z262⟩,(R (R Z1920 u69 69) u97 97),Z2946,Z5389⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z7232 u21 21) u74 74) u85 85),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2110,Z3167,Z5706⟩,⟨⟨Z1284,(R (R (R Z7572 u21 21) u83 83) u85 85),Z1284,Z1284⟩,Z2334,Z3510,Z5872⟩,⟨⟨(R u96 Z1559 96),(R (R Z7685 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2647,Z3848,(R Z6444 u83 83)⟩⟩,⟨⟨⟨(R Z379 u4 4),(R (R Z6977 u21 21) u85 85),(R Z379 u4 4),(R Z379 u4 4)⟩,Z1956,Z3006,Z5503⟩,⟨⟨Z993,(R (R (R (R Z7320 u21 21) u75 75) u83 83) u85 85),Z993,Z993⟩,Z2162,Z3250,Z5758⟩,⟨⟨Z1351,(R (R Z7637 u21 21) u85 85),Z1351,Z1351⟩,(R u48 Z2364 48),Z3639,(R Z6148 u71 71)⟩,⟨(R u96 Z1646 96),(R u49 Z2687 49),Z3876,(R (R (R Z6478 u21 21) u85 85) u119 119)⟩⟩,⟨⟨⟨Z621,(R (R Z7050 u71 71) u74 74),Z621,Z621⟩,Z1989,Z3054,Z5550⟩,⟨⟨Z1139,(R (R Z7426 u21 21) u85 85),Z1139,Z1139⟩,Z2208,Z3328,Z5810⟩,⟨⟨(R u32 Z1431 32),(R (R (R Z7653 u21 21) u85 85) u99 99),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2430 112),Z3701,(R Z6224 u74 74)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z2759 u50 50),Z5056,(R Z6580 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z6668,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,(R u68 Z1859 68),(R Z2890 u119 119),Z5330⟩,⟨⟨Z742,(R (R (R Z7203 u21 21) u74 74) u85 85),Z742,Z742⟩,(R u112 Z2067 112),Z3146,Z5643⟩,⟨⟨(R u32 Z1219 32),(R (R Z7511 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2287 112),Z3451,Z5858⟩,⟨⟨Z1515,(R (R Z7673 u21 21) u85 85),Z1515,Z1515⟩,(R u112 Z2485 112),Z3794,Z6392⟩⟩,⟨⟨⟨Z293,(R (R Z6947 u21 21) u85 85),Z293,Z293⟩,Z1927,Z2965,Z5409⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R (R Z7236 u21 21) u74 74) u85 85),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R (R Z2133 u73 73) u97 97),Z3189,Z5734⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R (R Z7576 u21 21) u83 83) u85 85),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2340,Z3531,Z5934⟩,⟨⟨(R u96 Z1599 96),(R Z7771 u99 99),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z2651 u50 50) u51 51),Z3857,(R (R Z6453 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u2 Z470 2),(R (R Z6981 u21 21) u85 85),(R u2 Z470 2),(R u2 Z470 2)⟩,Z1962,(R (R Z3025 u51 51) u57 57),Z5513⟩,⟨⟨(R u68 Z1029 68),(R (R (R (R Z7334 u21 21) u75 75) u85 85) u99 99),(R u68 Z1029 68),(R u68 Z1029 68)⟩,Z2176,Z3264,Z5765⟩,⟨⟨Z1360,(R (R Z7641 u21 21) u85 85),Z1360,Z1360⟩,(R u112 Z2378 112),Z3649,(R Z6176 u74 74)⟩,⟨(R u96 Z1650 96),(R u113 Z2712 113),Z3885,(R (R Z6492 u21 21) u85 85)⟩⟩,⟨⟨⟨Z660,(R (R (R Z7083 u21 21) u71 71) u85 85),Z660,Z660⟩,Z1996,Z3075,Z5563⟩,⟨⟨(R Z1145 u85 85),(R (R (R Z7430 u21 21) u85 85) u119 119),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R Z2236 u99 99),Z3337,Z5815⟩,⟨⟨(R u96 Z1445 96),(R (R (R Z7657 u21 21) u85 85) u99 99),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2435 112),Z3708,(R Z6272 u75 75)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z2783 u114 114),Z5179,(R Z6600 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z175 67) 68),Z6684,(R u68 (R u67 Z175 67) 68),(R u68 (R u67 Z175 67) 68)⟩,Z1873,(R u113 Z2927 113),Z5337⟩,⟨⟨(R Z774 u71 71),(R (R (R Z7218 u74 74) u83 83) u99 99),(R Z774 u71 71),(R Z774 u71 71)⟩,(R u112 Z2074 112),Z3153,Z5680⟩,⟨⟨(R u96 Z1242 96),(R Z7557 u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2314,Z3488,Z5863⟩,⟨⟨(R u32 Z1535 32),(R (R Z7677 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2512 113),Z3823,(R (R (R Z6402 u21 21) u83 83) u85 85)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z6962 u83 83) u99 99),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1932,Z2988,Z5453⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7258 u74 74) u99 99),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,Z2144,Z3205,Z5742⟩,⟨⟨Z1316,(R Z7596 u83 83),Z1316,Z1316⟩,Z2344,Z3561,Z6080⟩,⟨⟨(R u96 Z1605 96),Z7811,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z2675 u114 114),Z3862,(R (R (R Z6458 u21 21) u85 85) u99 99)⟩⟩,⟨⟨⟨Z519,(R (R Z7042 u71 71) u74 74),Z519,Z519⟩,Z1968,Z3044,Z5529⟩,⟨⟨Z1095,(R (R (R (R Z7339 u21 21) u75 75) u85 85) u119 119),Z1095,Z1095⟩,(R Z2185 u74 74),(R u112 (R u96 Z3300 96) 112),Z5786⟩,⟨⟨Z1390,(R (R Z7645 u21 21) u85 85),Z1390,Z1390⟩,(R u112 Z2389 112),Z3660,(R (R (R Z6186 u21 21) u74 74) u85 85)⟩,⟨(R u96 Z1654 96),Z2734,Z4875,Z6540⟩⟩,⟨⟨⟨(R (R Z670 u69 69) u73 73),(R (R (R (R Z7109 u21 21) u71 71) u85 85) u99 99),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R (R (R Z2028 u71 71) u99 99) u119 119),Z3081,Z5574⟩,⟨⟨Z1168,(R (R Z7492 u83 83) u99 99),Z1168,Z1168⟩,(R u48 Z2243 48),Z3393,Z5831⟩,⟨⟨(R u96 Z1452 96),(R (R Z7661 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2471 48),Z3760,Z6312⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z2795,Z5192,(R Z6616 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),(R Z6700 u119 119),(R u68 Z187 68),(R u68 Z187 68)⟩,Z1899,(R u113 Z2934 113),Z5377⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7228 u21 21) u74 74) u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R Z2105 u9 9) u33 33),Z3157,Z5698⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z7568 u21 21) u83 83) u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2328,Z3503,Z5867⟩,⟨⟨(R u96 Z1549 96),(R (R Z7681 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R (R (R Z2626 u83 83) u99 99) u119 119),Z3830,(R Z6424 u83 83)⟩⟩,⟨⟨⟨Z320,(R (R (R Z6973 u21 21) u85 85) u99 99),Z320,Z320⟩,Z1950,(R Z2997 u114 114),Z5484⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7268 u74 74) u119 119),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2155,Z3211,Z5748⟩,⟨⟨Z1335,(R (R Z7629 u83 83) u119 119),Z1335,Z1335⟩,(R u48 Z2359 48),Z3617,(R (R (R Z6122 u21 21) u71 71) u85 85)⟩,⟨(R u32 Z1642 32),(R Z2680 u114 114),Z3868,(R (R Z6465 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z590 u4 4),(R (R Z7046 u71 71) u74 74),(R Z590 u4 4),(R Z590 u4 4)⟩,Z1974,Z3048,Z5543⟩,⟨⟨Z1121,(R (R Z7399 u21 21) u85 85),Z1121,Z1121⟩,Z2202,Z3320,Z5801⟩,⟨⟨(R Z1409 u75 75),(R (R Z7649 u21 21) u85 85),(R Z1409 u75 75),(R Z1409 u75 75)⟩,(R u48 Z2409 48),Z3668,(R Z6208 u74 74)⟩,⟨(R u96 Z1658 96),Z2750,Z5001,Z6560⟩⟩,⟨⟨⟨Z695,(R (R (R Z7113 u21 21) u71 71) u85 85),Z695,Z695⟩,(R u48 Z2039 48),Z3104,Z5582⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z7503 u21 21) u85 85) u99 99),(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,(R u112 Z2269 112),Z3399,Z5836⟩,⟨⟨Z1485,(R (R Z7665 u21 21) u85 85),Z1485,Z1485⟩,(R u112 Z2475 112),Z3764,(R Z6336 u119 119)⟩,⟨Z1820,(R Z2808 u51 51),Z5233,Z6632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z6656,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,Z1856,Z2865,Z5307⟩,⟨⟨Z735,(R (R (R (R Z7176 u21 21) u74 74) u75 75) u85 85),Z735,Z735⟩,(R u48 Z2050 48),Z3121,Z5608⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7508 u21 21) u85 85) u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2280 112),Z3434,Z5855⟩,⟨⟨Z1511,(R (R Z7670 u21 21) u85 85),Z1511,Z1511⟩,(R u112 Z2481 112),Z3773,Z6380⟩⟩,⟨⟨⟨Z267,(R (R (R Z6905 u21 21) u74 74) u85 85),Z267,Z267⟩,(R (R Z1922 u69 69) u97 97),Z2958,Z5393⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z7233 u21 21) u74 74) u85 85),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2115,Z3176,Z5707⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R (R Z7573 u21 21) u83 83) u85 85),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2335,Z3512,(R (R Z5906 u21 21) u85 85)⟩,⟨⟨(R u96 Z1560 96),(R (R Z7686 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2648,Z3852,(R Z6448 u83 83)⟩⟩,⟨⟨⟨(R u68 Z391 68),(R (R (R Z6978 u21 21) u85 85) u119 119),(R u68 Z391 68),(R u68 Z391 68)⟩,Z1957,Z3009,Z5505⟩,⟨⟨(R Z1015 u4 4),(R (R Z7322 u75 75) u83 83),(R Z1015 u4 4),(R Z1015 u4 4)⟩,Z2164,Z3256,Z5759⟩,⟨⟨(R Z1354 u74 74),(R (R Z7638 u21 21) u85 85),(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R u112 Z2375 112),Z3644,(R Z6152 u71 71)⟩,⟨(R u96 Z1647 96),(R u49 Z2692 49),Z3877,(R (R (R Z6480 u21 21) u85 85) u119 119)⟩⟩,⟨⟨⟨Z622,(R (R (R (R Z7056 u21 21) u71 71) u75 75) u85 85),Z622,Z622⟩,Z1990,Z3066,Z5558⟩,⟨⟨Z1140,(R (R Z7427 u21 21) u85 85),Z1140,Z1140⟩,Z2209,Z3331,Z5811⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z7654 u21 21) u85 85) u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2432 112),Z3703,(R (R Z6244 u75 75) u83 83)⟩,⟨Z1749,Z2776,Z5107,(R Z6584 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z172 67) 68),Z6672,(R u68 (R u67 Z172 67) 68),(R u68 (R u67 Z172 67) 68)⟩,(R u68 Z1860 68),(R Z2891 u119 119),Z5332⟩,⟨⟨Z743,(R (R Z7211 u74 74) u119 119),Z743,Z743⟩,(R u112 Z2070 112),Z3147,Z5649⟩,⟨⟨(R u32 Z1221 32),(R (R Z7535 u99 99) u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2295,Z3452,Z5859⟩,⟨⟨(R Z1516 u85 85),(R (R (R Z7674 u21 21) u85 85) u119 119),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u112 Z2487 112),Z3810,Z6396⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z6955 u119 119),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1929,(R (R Z2967 u50 50) u57 57),Z5414⟩,⟨⟨Z920,(R (R (R Z7237 u21 21) u74 74) u85 85),Z920,Z920⟩,(R (R Z2134 u73 73) u97 97),Z3191,Z5738⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R (R Z7577 u21 21) u83 83) u85 85),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2341,Z3555,Z5946⟩,⟨⟨(R u96 Z1601 96),(R (R Z7772 u99 99) u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2660,Z3859,(R (R Z6454 u21 21) u85 85)⟩⟩,⟨⟨⟨Z471,(R (R (R Z7037 u71 71) u74 74) u75 75),Z471,Z471⟩,Z1963,Z3030,Z5524⟩,⟨⟨Z1030,(R (R (R Z7335 u21 21) u75 75) u85 85),Z1030,Z1030⟩,Z2179,(R u48 (R u32 Z3274 32) 48),Z5767⟩,⟨⟨Z1374,(R (R Z7642 u21 21) u85 85),Z1374,Z1374⟩,(R u112 Z2385 112),Z3651,(R (R Z6182 u74 74) u83 83)⟩,⟨(R u96 Z1651 96),(R u113 Z2713 113),Z4820,Z6524⟩⟩,⟨⟨⟨(R (R Z665 u69 69) u73 73),(R (R (R (R Z7095 u21 21) u71 71) u83 83) u85 85),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R (R Z2024 u99 99) u119 119),Z3077,Z5564⟩,⟨⟨Z1147,(R (R Z7431 u21 21) u85 85),Z1147,Z1147⟩,(R (R Z2237 u75 75) u99 99),Z3339,Z5816⟩,⟨⟨(R u96 Z1446 96),(R (R (R Z7658 u21 21) u85 85) u99 99),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2436 112),Z3710,(R (R Z6280 u75 75) u119 119)⟩,⟨Z1770,(R Z2785 u114 114),Z5183,Z6604⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z177 67) 68),Z6688,(R u68 (R u67 Z177 67) 68),(R u68 (R u67 Z177 67) 68)⟩,(R (R Z1894 u5 5) u33 33),(R u113 Z2928 113),Z5362⟩,⟨⟨(R (R Z775 u71 71) u75 75),(R (R (R Z7223 u74 74) u83 83) u119 119),(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,Z2083,Z3154,Z5686⟩,⟨⟨(R u96 Z1245 96),Z7560,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2315,Z3498,Z5864⟩,⟨⟨(R u96 Z1546 96),(R (R (R Z7678 u21 21) u85 85) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2515 113),Z3824,(R (R (R Z6404 u21 21) u83 83) u85 85)⟩⟩,⟨⟨⟨Z308,(R Z6970 u83 83),Z308,Z308⟩,Z1934,Z2991,Z5464⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z7259 u74 74) u99 99),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,Z2145,Z3206,Z5743⟩,⟨⟨Z1317,(R (R Z7604 u83 83) u99 99),Z1317,Z1317⟩,Z2345,Z3564,Z6084⟩,⟨⟨(R u96 Z1608 96),(R Z7823 u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z2676 u114 114),Z3863,(R (R (R Z6460 u21 21) u85 85) u99 99)⟩⟩,⟨⟨⟨Z522,(R (R Z7043 u71 71) u74 74),Z522,Z522⟩,Z1969,Z3045,Z5531⟩,⟨⟨Z1114,(R (R (R Z7340 u21 21) u75 75) u85 85),Z1114,Z1114⟩,(R Z2188 u74 74),(R u112 (R u96 Z3306 96) 112),Z5788⟩,⟨⟨Z1399,(R (R Z7646 u21 21) u85 85),Z1399,Z1399⟩,(R u48 Z2402 48),Z3661,(R (R (R Z6187 u21 21) u74 74) u85 85)⟩,⟨(R u96 Z1655 96),Z2736,Z4900,Z6548⟩⟩,⟨⟨⟨Z671,(R (R (R Z7110 u21 21) u71 71) u85 85),Z671,Z671⟩,(R u48 Z2032 48),Z3086,Z5575⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R Z7500 u83 83),(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,(R u48 Z2254 48),Z3394,Z5832⟩,⟨⟨(R u96 Z1457 96),(R (R Z7662 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2472 112),Z3761,(R Z6316 u99 99)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z2796,Z5227,Z6620⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z6704,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,Z1905,(R u113 Z2936 113),Z5378⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R (R Z7229 u21 21) u74 74) u85 85) u99 99),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3158,Z5702⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R (R Z7569 u21 21) u83 83) u85 85) u99 99),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2329,Z3505,Z5869⟩,⟨⟨(R u96 Z1556 96),(R (R (R Z7682 u21 21) u85 85) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2628,Z3831,(R Z6428 u83 83)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z6974 u21 21) u85 85),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z1951,(R Z2998 u114 114),Z5499⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7271 u74 74),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2156,Z3222,Z5749⟩,⟨⟨Z1338,(R (R Z7633 u21 21) u85 85),Z1338,Z1338⟩,(R u48 Z2360 48),Z3619,(R (R (R Z6124 u21 21) u71 71) u85 85)⟩,⟨(R u96 Z1643 96),Z2681,Z3869,(R (R Z6468 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z591 u4 4),(R (R Z7047 u71 71) u74 74),(R Z591 u4 4),(R Z591 u4 4)⟩,Z1976,Z3049,Z5545⟩,⟨⟨Z1133,(R (R (R Z7411 u21 21) u83 83) u85 85),Z1133,Z1133⟩,Z2203,Z3322,Z5803⟩,⟨⟨(R (R Z1411 u75 75) u83 83),(R (R Z7650 u21 21) u85 85),(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,(R u48 Z2411 48),Z3672,(R Z6212 u74 74)⟩,⟨Z1712,Z2754,Z5028,Z6564⟩⟩,⟨⟨⟨Z697,(R (R (R Z7115 u21 21) u71 71) u85 85),Z697,Z697⟩,(R u48 Z2041 48),Z3105,Z5583⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R Z7504 u21 21) u85 85),(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,(R u112 Z2273 112),Z3424,Z5837⟩,⟨⟨Z1498,(R (R Z7666 u21 21) u85 85),Z1498,Z1498⟩,(R u112 Z2476 112),Z3765,Z6348⟩,⟨Z1821,(R Z2810 u51 51),Z5234,Z6636⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R Z6660 u119 119),(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,(R u68 Z1857 68),Z2866,Z5309⟩,⟨⟨Z737,(R (R (R Z7179 u74 74) u75 75) u99 99),Z737,Z737⟩,(R u112 Z2058 112),(R Z3130 u57 57),Z5624⟩,⟨⟨(R u32 Z1216 32),(R (R Z7509 u21 21) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2281 112),Z3436,Z5856⟩,⟨⟨(R Z1513 u85 85),(R (R Z7671 u21 21) u85 85),(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R u112 Z2482 112),Z3774,Z6384⟩⟩,⟨⟨⟨Z287,(R (R (R Z6920 u21 21) u75 75) u85 85),Z287,Z287⟩,(R (R Z1923 u69 69) u97 97),Z2959,Z5394⟩,⟨⟨Z883,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z883,Z883⟩,Z2121,Z3181,Z5722⟩,⟨⟨(R Z1302 u81 81),(R (R (R (R Z7574 u21 21) u83 83) u85 85) u119 119),(R Z1302 u81 81),(R Z1302 u81 81)⟩,Z2338,Z3515,Z5914⟩,⟨⟨(R u32 Z1581 32),(R (R Z7687 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z2649 u50 50) u51 51),Z3854,(R (R Z6450 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u68 Z392 68),(R (R Z6979 u21 21) u85 85),(R u68 Z392 68),(R u68 Z392 68)⟩,Z1959,Z3018,Z5507⟩,⟨⟨(R u68 Z1027 68),(R (R (R Z7332 u21 21) u75 75) u85 85),(R u68 Z1027 68),(R u68 Z1027 68)⟩,Z2167,(R Z3261 u119 119),Z5760⟩,⟨⟨(R Z1356 u74 74),(R (R (R Z7639 u21 21) u85 85) u119 119),(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u112 Z2376 112),Z3645,(R (R Z6156 u71 71) u119 119)⟩,⟨(R u96 Z1648 96),(R u49 Z2693 49),Z3878,(R (R Z6484 u21 21) u85 85)⟩⟩,⟨⟨⟨Z628,(R (R Z7067 u71 71) u75 75),Z628,Z628⟩,Z1993,Z3067,Z5560⟩,⟨⟨(R Z1142 u85 85),(R (R Z7428 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2218,Z3333,Z5813⟩,⟨⟨(R u96 Z1440 96),(R (R (R Z7655 u21 21) u85 85) u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2433 112),Z3704,(R (R (R Z6245 u21 21) u75 75) u85 85)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z2781 u114 114),Z5137,(R (R Z6588 u99 99) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z173 67) 68),(R Z6676 u119 119),(R u68 (R u67 Z173 67) 68),(R u68 (R u67 Z173 67) 68)⟩,(R Z1865 u99 99),(R u113 Z2921 113),Z5334⟩,⟨⟨Z747,(R Z7213 u74 74),Z747,Z747⟩,(R u112 Z2071 112),Z3151,Z5671⟩,⟨⟨(R u96 Z1238 96),(R Z7542 u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2312,Z3456,Z5860⟩,⟨⟨(R u32 Z1532 32),(R (R Z7675 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3820,Z6398⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z6957,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1930,(R (R Z2970 u50 50) u57 57),Z5417⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z7238 u74 74),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R (R Z2135 u73 73) u97 97),Z3192,Z5739⟩,⟨⟨Z1307,(R (R Z7588 u83 83) u99 99),Z1307,Z1307⟩,Z2342,Z3559,(R (R Z6054 u21 21) u85 85)⟩,⟨⟨(R u96 Z1602 96),(R (R Z7787 u99 99) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2673,Z3860,(R (R Z6456 u21 21) u85 85)⟩⟩,⟨⟨⟨Z472,(R (R Z7039 u71 71) u74 74),Z472,Z472⟩,Z1966,Z3032,Z5525⟩,⟨⟨(R u68 Z1031 68),(R (R (R Z7337 u21 21) u75 75) u85 85),(R u68 Z1031 68),(R u68 Z1031 68)⟩,Z2183,(R u48 (R u32 Z3283 32) 48),Z5779⟩,⟨⟨Z1375,(R (R (R Z7643 u21 21) u85 85) u99 99),Z1375,Z1375⟩,(R u112 Z2386 112),Z3654,(R (R Z6184 u74 74) u83 83)⟩,⟨(R u96 Z1652 96),(R u113 Z2724 113),Z4822,Z6532⟩⟩,⟨⟨⟨(R (R Z666 u69 69) u73 73),(R (R (R Z7107 u21 21) u71 71) u85 85),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R (R Z2025 u71 71) u99 99),Z3078,Z5565⟩,⟨⟨Z1155,(R (R Z7432 u21 21) u85 85),Z1155,Z1155⟩,(R Z2238 u75 75),Z3385,Z5819⟩,⟨⟨(R u96 Z1450 96),(R (R (R Z7659 u21 21) u85 85) u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2437 112),Z3756,(R Z6292 u75 75)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z2786 u114 114),Z5187,Z6608⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),(R Z6692 u119 119),(R u68 Z185 68),(R u68 Z185 68)⟩,(R (R Z1896 u5 5) u33 33),(R u113 Z2930 113),Z5373⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7226 u74 74) u83 83),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2084,Z3155,Z5689⟩,⟨⟨Z1254,(R Z7563 u119 119),Z1254,Z1254⟩,Z2326,Z3500,Z5865⟩,⟨⟨(R u96 Z1547 96),(R (R Z7679 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z3827,(R Z6412 u83 83)⟩⟩,⟨⟨⟨Z309,(R (R Z6971 u21 21) u85 85),Z309,Z309⟩,Z1937,(R Z2993 u114 114),Z5478⟩,⟨⟨Z941,(R (R Z7262 u74 74) u99 99),Z941,Z941⟩,Z2146,Z3207,Z5744⟩,⟨⟨Z1329,(R (R Z7623 u83 83) u119 119),Z1329,Z1329⟩,(R u48 Z2349 48),Z3613,Z6092⟩,⟨⟨Z1624,(R Z7845 u119 119),Z1624,Z1624⟩,(R Z2677 u114 114),Z3866,(R (R Z6462 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),(R (R (R Z7044 u71 71) u74 74) u99 99),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z1971,Z3046,Z5534⟩,⟨⟨(R Z1116 u21 21),(R (R (R Z7341 u21 21) u75 75) u85 85),(R Z1116 u21 21),(R Z1116 u21 21)⟩,Z2189,(R u112 (R u96 Z3309 96) 112),Z5792⟩,⟨⟨(R (R Z1407 u75 75) u83 83),(R (R Z7647 u21 21) u85 85),(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,(R u48 Z2404 48),Z3663,(R (R (R Z6188 u21 21) u74 74) u85 85)⟩,⟨(R u96 Z1656 96),Z2748,Z4903,Z6552⟩⟩,⟨⟨⟨Z676,(R (R (R Z7111 u21 21) u71 71) u85 85),Z676,Z676⟩,(R u48 Z2035 48),Z3087,Z5576⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R Z7501 u21 21) u85 85),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,(R u48 Z2259 48),Z3395,Z5833⟩,⟨⟨(R u96 Z1458 96),(R (R (R Z7663 u21 21) u85 85) u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2473 112),Z3762,Z6320⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z2797,Z5229,Z6624⟩⟩⟩,⟨⟨⟨⟨Z247,Z6712,Z247,Z247⟩,(R Z1918 u97 97),(R u113 Z2937 113),Z5380⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3163,Z5704⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z7570 u21 21) u83 83) u85 85),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2332,Z3506,Z5870⟩,⟨⟨(R u96 Z1557 96),(R (R (R Z7683 u21 21) u85 85) u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2645,Z3842,(R (R Z6436 u83 83) u119 119)⟩⟩,⟨⟨⟨Z377,(R (R Z6975 u21 21) u85 85),Z377,Z377⟩,Z1954,Z2999,Z5500⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7289 u74 74) u119 119),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z2158,Z3223,Z5751⟩,⟨⟨Z1342,(R (R (R Z7634 u21 21) u85 85) u99 99),Z1342,Z1342⟩,(R u48 Z2362 48),Z3620,(R (R Z6136 u71 71) u99 99)⟩,⟨(R u96 Z1644 96),(R u49 Z2682 49),Z3874,(R (R Z6472 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u75 75),(R (R Z7048 u71 71) u74 74),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,Z1977,Z3050,Z5547⟩,⟨⟨Z1134,(R (R Z7424 u21 21) u85 85),Z1134,Z1134⟩,Z2204,Z3324,Z5805⟩,⟨⟨(R u32 Z1420 32),(R (R Z7651 u21 21) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2428 112),Z3677,(R Z6216 u74 74)⟩,⟨Z1723,(R Z2755 u50 50),Z5051,Z6568⟩⟩,⟨⟨⟨Z706,(R (R (R Z7116 u21 21) u71 71) u85 85),Z706,Z706⟩,(R u48 Z2044 48),Z3108,Z5585⟩,⟨⟨(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119),(R (R Z7505 u21 21) u85 85),(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119),(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119)⟩,(R u112 Z2274 112),Z3427,Z5849⟩,⟨⟨Z1499,(R (R Z7667 u21 21) u85 85),Z1499,Z1499⟩,(R u112 Z2477 112),Z3767,(R Z6352 u83 83)⟩,⟨Z1824,(R Z2813 u51 51),Z5257,(R Z6640 u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17332 ok17332)
