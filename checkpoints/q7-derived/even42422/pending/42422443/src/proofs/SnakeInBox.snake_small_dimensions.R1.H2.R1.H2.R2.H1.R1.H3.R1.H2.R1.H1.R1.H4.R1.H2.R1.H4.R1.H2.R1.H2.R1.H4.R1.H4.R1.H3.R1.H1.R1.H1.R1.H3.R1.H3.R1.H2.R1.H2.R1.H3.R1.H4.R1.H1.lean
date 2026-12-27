import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s38967 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 1153042459476590662) (lf 57349)) (node (lf 125906229502117) (lf 8486204919017992585240) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744817) (lf 8486466149786613104704) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121098343) (lf 9445363544462503018504) (lf 8121098343) (lf 8121098343))) (node (node (lf 1155085) (lf 3260743) (lf 1155085) (lf 1155085)) (node (lf 33538124849165) (lf 9150620972045170425880) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712335) (lf 9150666047623862812768) (lf 1712335) (lf 1712335)) (node (lf 7584194641) (lf 8707556834106585333772) (lf 7584194641) (lf 7584194641))) (node (node (lf 85232590957989897477251082) (lf 3383707) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 434227) (lf 8264952085320225423400) (lf 434227) (lf 434227)) (node (lf 6376087579) (lf 846775145632071692) (lf 6376087579) (lf 6376087579)) (node (lf 2089207) (lf 7674638252865355120666) (lf 2089207) (lf 2089207))) (node (node (lf 10671579287) (lf 13423181868) (lf 10671579287) (lf 10671579287)) (node (lf 68723839311931) (lf 7084387488397454164012) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338129) (lf 96765009772592) (lf 6510338129) (lf 6510338129)) (node (lf 141304358985951) (lf 7674638258362913259556) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1335429) (lf 3293467) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 9297915701458217795608) (lf 15503515811) (lf 15503515811)) (node (lf 581699) (lf 9372062987713613070400) (lf 581699) (lf 581699)) (node (lf 15906726115) (lf 8117288043145546956808) (lf 15906726115) (lf 15906726115))) (node (node (lf 1204243) (lf 3227987) (lf 1204243) (lf 1204243)) (node (lf 130304007577765) (lf 8265006121918684200988) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898653896) (lf 9372081032898448162936) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419347153) (lf 8191093036038052151308) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 18143888236557) (lf 1080966172667043898) (lf 18143888236557) (lf 18143888236557)) (node (lf 1098979476296319140) (lf 9150449844055423057960) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057693) (lf 1153019920293822476) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523833435) (lf 8117504225823265783834) (lf 8523833435) (lf 8523833435))) (node (node (lf 10625612834976808796184) (lf 131953878499386) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103916399599773) (lf 8486511174787770613804) (lf 103916399599773) (lf 103916399599773)) (node (lf 123710025212113) (lf 999902483382517820) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023743041) (lf 8191291207615796346916) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1155205) (lf 3408175) (lf 1155205) (lf 1155205)) (node (lf 92919941079177) (lf 7084387477402337886232) (lf 92919941079177) (lf 92919941079177)) (node (lf 13960290440) (lf 1135033563357347942) (lf 13960290440) (lf 13960290440)) (node (lf 130307900350637) (lf 8191147077034557440008) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10182981059645553131524) (lf 3342687) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 12819243183) (lf 9298167905236374257692) (lf 12819243183) (lf 12819243183)) (node (lf 16443482325) (lf 806241099449761800) (lf 16443482325) (lf 16443482325)) (node (lf 2007219) (lf 936825693676290060) (lf 2007219) (lf 2007219))) (node (node (lf 6241361933) (lf 13423018008) (lf 6241361933) (lf 6241361933)) (node (lf 2023591) (lf 8265105207707556298792) (lf 2023591) (lf 2023591)) (node (lf 8265136760400524181660) (lf 1112479278651703328) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889558125) (lf 8707601881097975398432) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1008894837821505688) (lf 117661971955796) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592303) (lf 8486529190285791756334) (lf 4362592303) (lf 4362592303)) (node (lf 6913040483) (lf 140749501890630) (lf 6913040483) (lf 6913040483)) (node (lf 141304358969569) (lf 1153018270220599344) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1188963496369373188) (lf 3391803) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15772115117) (lf 9150539907251877609496) (lf 15772115117) (lf 15772115117)) (node (lf 15906513101) (lf 9371954913417183887446) (lf 15906513101) (lf 15906513101)) (node (lf 8523751527) (lf 8707800026287440527368) (lf 8523751527) (lf 8523751527))) (node (node (lf 270361) (lf 3309935) (lf 270361) (lf 270361)) (node (lf 11216124835161333678120) (lf 6641602578033813061672) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8120967255) (lf 1062947927477813256) (lf 8120967255) (lf 8120967255)) (node (lf 16980582645) (lf 6493974574551758274586) (lf 16980582645) (lf 16980582645))) (node (node (lf 8117414157133615939724) (lf 139648580960286) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16711622825) (lf 9371972902526925963304) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424395685918) (lf 1153019921635999776) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224653533) (lf 990879885126320160) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 29140078370853) (lf 136354743648356) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 9150593965840568942644) (lf 1581121) (lf 1581121)) (node (lf 15906676963) (lf 1153057309057876060) (lf 15906676963) (lf 15906676963)) (node (lf 9482770504547611443392) (lf 8117504244514963456060) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 548869) (lf 3326221) (lf 8191345275000580702288) (lf 548869)) (node (lf 8412490009117514285188) (lf 8264852997332330070040) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197728433) (lf 9371909865326282195008) (lf 141300197728433) (lf 141300197728433)) (node (lf 7584129065) (lf 6936669400828223897608) (lf 7584129065) (lf 7584129065))) (node (node (lf 9887652997285959254020) (lf 3195211) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879686309) (lf 7084261378811794538524) (lf 11879686309) (lf 11879686309)) (node (lf 184724396580942) (lf 9372063005305799114848) (lf 184724396580942) (lf 184724396580942)) (node (lf 925745) (lf 6936696424625011425292) (lf 925745) (lf 925745))) (node (node (lf 120407194837147) (lf 3539327) (lf 120407194837147) (lf 120407194837147)) (node (lf 1532083) (lf 9297969753449839362088) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 76973800472588) (lf 14967087323) (lf 14967087323)) (node (lf 991349) (lf 9445525683944693301274) (lf 991349) (lf 991349))) (node (node (lf 14966841503) (lf 126455380754476) (lf 14966841503) (lf 14966841503)) (node (lf 68723570860077) (lf 9298023798844391161900) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689952801) (lf 990890336124108848) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881521099733975230) (lf 9445525689442251440164) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 89070240841860) (lf 3490079) (lf 89070240841860) (lf 89070240841860)) (node (lf 8486285992611741450374) (lf 7895981166252251250712) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15369674953) (lf 1035945575461994582) (lf 15369674953) (lf 15369674953)) (node (lf 2056427) (lf 6493992579054663139336) (lf 2056427) (lf 2056427))) (node (node (lf 1812127763) (lf 3490139) (lf 1812127763) (lf 1812127763)) (node (lf 130304812884133) (lf 963880281889751068) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698586323) (lf 806221308240166920) (lf 14698586323) (lf 14698586323)) (node (lf 140753663525072) (lf 792710504929165324) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 4093878299) (lf 138551887888451) (lf 4093878299) (lf 4093878299)) (node (lf 1515699) (lf 1008916278968844328) (lf 1515699) (lf 1515699)) (node (lf 12839492372788973043740) (lf 1112479278249050138) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599019) (lf 8191345245313766752282) (lf 16980599019) (lf 16980599019))) (node (node (lf 10625756967207516209176) (lf 123158187999296) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557073053) (lf 8486529189186280128556) (lf 106115557073053) (lf 106115557073053)) (node (lf 123710025113761) (lf 1153024870713393212) (lf 123710025113761) (lf 123710025113761)) (node (lf 70926889590849) (lf 8707854084876131860516) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2617319431) (lf 3178801) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 8855301930079440338968) (lf 101716168319113) (lf 101716168319113)) (node (lf 876611) (lf 1135043458961997944) (lf 876611) (lf 876611)) (node (lf 139104396091597) (lf 7674692286165279014920) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10268893331) (lf 3228009) (lf 10268893331) (lf 10268893331)) (node (lf 26941189365801) (lf 9150666010240467468316) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376054855) (lf 98415418064904) (lf 6376054855) (lf 6376054855)) (node (lf 2023603) (lf 1152998479011299340) (lf 2023603) (lf 2023603))) (node (node (lf 103914654638235) (lf 126454038577176) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362543157) (lf 9150548923247225389096) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976408625308) (lf 1112492472791433248) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 68727329366109) (lf 7674638256163890004000) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1008911880453062808) (lf 136353669906516) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523341883) (lf 9297996781644673400884) (lf 8523341883) (lf 8523341883)) (node (lf 15369789603) (lf 999913472794427443) (lf 15369789603) (lf 15369789603)) (node (lf 141304224751809) (lf 9445669811227397324848) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 92919001325703) (lf 3195197) (lf 92919001325703) (lf 92919001325703)) (node (lf 102266259734690) (lf 9150548914451132366872) (lf 102266259734690) (lf 102266259734690)) (node (lf 1679501) (lf 9150621006130030886998) (lf 1679501) (lf 1679501)) (node (lf 7181492271) (lf 9445723832432693313544) (lf 7181492271) (lf 7181492271))) (node (node (lf 88520954929289) (lf 3424627) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783081) (lf 8264916056523206393896) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510256153) (lf 806229005090111500) (lf 6510256153) (lf 6510256153)) (node (lf 16980549861) (lf 8117288053041151606810) (lf 16980549861) (lf 16980549861))) (node (node (lf 34636831121435) (lf 105564391079976) (lf 34636831121435) (lf 34636831121435)) (node (lf 11585104751533025091634) (lf 9371981909726180720680) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 122610245099679) (lf 98417297113124) (lf 122610245099679) (lf 122610245099679)) (node (lf 139104664527037) (lf 8117504229121800667168) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88253503491431971867082756) (lf 138554572243056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222010417) (lf 9298239976024551850036) (lf 35738222010417) (lf 35738222010417)) (node (lf 134706081079461) (lf 1153057309192093790) (lf 134706081079461) (lf 134706081079461)) (node (lf 3227907) (lf 8191345264005464424508) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548871) (lf 3277077) (lf 9445732879214366670928) (lf 548871)) (node (lf 2751782947) (lf 900812294651707416) (lf 2751782947) (lf 2751782947)) (node (lf 141300197695649) (lf 9298167925027583557696) (lf 141300197695649) (lf 141300197695649)) (node (lf 1621357445350457384) (lf 8191047997842755108872) (lf 1621357445350457384) (lf 1621357445350457384))) (node (node (lf 918828892453707908) (lf 3342667) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12684992677) (lf 900812294920142876) (lf 12684992677) (lf 12684992677)) (node (lf 184725470445649) (lf 9150666050922397696102) (lf 184725470445649) (lf 184725470445649)) (node (lf 7584194641) (lf 8191075021639542636556) (lf 7584194641) (lf 7584194641))) (node (node (lf 120409073901723) (lf 11543273516) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639461) (lf 9150422822457658785832) (lf 3825639461) (lf 3825639461)) (node (lf 14967070931) (lf 936825696293617676) (lf 14967070931) (lf 14967070931)) (node (lf 140754200477940) (lf 8191201130125690634266) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 35736342749213) (lf 105564793733166) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723839311917) (lf 8265096202707324796972) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510321697) (lf 1153019922709741616) (lf 6510321697) (lf 6510321697)) (node (lf 70927023841401) (lf 8191201135623248773156) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2483101701) (lf 3277089) (lf 2483101701) (lf 2483101701)) (node (lf 3288670245) (lf 9150359763266782461976) (lf 3288670245) (lf 3288670245)) (node (lf 116561924391044) (lf 1035951073020133472) (lf 116561924391044) (lf 116561924391044)) (node (lf 13429734148749317144620) (lf 8117306057544056471560) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 945853788618670227) (lf 3277149) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1433647) (lf 8265105201110486532124) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 806229004821676040) (lf 14698569875) (lf 14698569875)) (node (lf 140753663295664) (lf 8707655913298387664908) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 51131384569883) (lf 1144052852273938499) (lf 51131384569883) (lf 51131384569883)) (node (lf 2023609) (lf 1117002670025932840) (lf 2023609) (lf 2023609)) (node (lf 139103053766869) (lf 135800021368858) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114816731) (lf 9445732849527552720922) (lf 17114816731) (lf 17114816731))) (node (node (lf 106113677910169) (lf 138551351017536) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905971869) (lf 9150620983040286703660) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345474209) (lf 114357195898950) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926621089857) (lf 8117414165925346115632) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1122439) (lf 3375413) (lf 1122439) (lf 1122439)) (node (lf 792726454291169416) (lf 1026930676404617240) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1794253) (lf 8855401042256591503444) (lf 1794253) (lf 1794253)) (node (lf 9298240007368016167116) (lf 9445579717244617195528) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671546515) (lf 3244397) (lf 10671546515) (lf 10671546515)) (node (lf 35737416605737) (lf 8855193846986918133790) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976631447) (lf 936847137911209992) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859795) (lf 9445669791436188024844) (lf 1859795) (lf 1859795))) (node (node (lf 121508719730843) (lf 139648178307096) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953526453) (lf 8855446054063609479208) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 135800424022048) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658288700) (lf 9445525687243228184608) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1351843) (lf 136353804124246) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 9298023803242437673012) (lf 12953575583) (lf 12953575583)) (node (lf 1053968771944571042) (lf 1062963873282097232) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 141303956250849) (lf 8707863098672456384560) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 756688309476966532) (lf 3375425) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128655344124066) (lf 8486511163792654336024) (lf 128655344124066) (lf 128655344124066)) (node (lf 1695823) (lf 9298239994716249522262) (lf 1695823) (lf 1695823)) (node (lf 13503584177088205996110) (lf 5903651734897633214476) (lf 13503584177088205996110) (lf 13503584177088205996110))) (node (node (lf 101165808427158) (lf 3252619) (lf 101165808427158) (lf 101165808427158)) (node (lf 132503030833321) (lf 9150359772062875484200) (lf 132503030833321) (lf 132503030833321)) (node (lf 1549291054145634328) (lf 720652914179440652) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16443547829) (lf 6493992588950267789338) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357615255) (lf 123156577386536) (lf 88521357615255) (lf 88521357615255)) (node (lf 16845873339) (lf 9372062974519473537064) (lf 16845873339) (lf 16845873339)) (node (lf 9371954918371161129118) (lf 999897534573559844) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872513900345131196) (lf 8191345248612301635616) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88255274414894044227608580) (lf 5829873772398985314328) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35737953509409) (lf 9298023806540972556346) (lf 35737953509409) (lf 35737953509409)) (node (lf 6913024071) (lf 6051162634893771505672) (lf 6913024071) (lf 6913024071)) (node (lf 3383707) (lf 9445732868219250393148) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 3162395) (lf 9445795936206219739228) (lf 548899)) (node (lf 11745435815) (lf 8412471985918548705304) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545760) (lf 9150666030031676768320) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925227) (lf 6493974564656153624584) (lf 1925227) (lf 1925227))) (node (node (lf 13825720454) (lf 3260753) (lf 13825720454) (lf 13825720454)) (node (lf 15906349229) (lf 8486276978811053899804) (lf 15906349229) (lf 15906349229)) (node (lf 1008921229322191048) (lf 9372063008604333998182) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129722499121) (lf 6936714439023520940044) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 981886983818403986) (lf 16107044931) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 134702859460773) (lf 8265006128515753967656) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846119067) (lf 999897532962947084) (lf 16846119067) (lf 16846119067)) (node (lf 140754200477880) (lf 990876586591436826) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 53330676293663) (lf 131953475846196) (lf 53330676293663) (lf 53330676293663)) (node (lf 95509714816837451367415836) (lf 8486466138791496826924) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8657838161) (lf 936852088599216188) (lf 8657838161) (lf 8657838161)) (node (lf 70927023808625) (lf 999889283538534436) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 9463472261) (lf 3227941) (lf 9463472261) (lf 9463472261)) (node (lf 3825606697) (lf 7896017195049270280216) (lf 3825606697) (lf 3825606697)) (node (lf 12027736550504854511682) (lf 1080989268317175908) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132507057873125) (lf 6936768480020026228744) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 10182836931263069306884) (lf 3211615) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 11879702695) (lf 8412724189696705167388) (lf 11879702695) (lf 11879702695)) (node (lf 6241820755) (lf 1112477078017802248) (lf 6241820755) (lf 6241820755)) (node (lf 2023669) (lf 8117414146134136815628) (lf 2023669) (lf 2023669))) (node (node (lf 33537319477261) (lf 95667712540696) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564839) (lf 8265096200508301541416) (lf 1564839) (lf 1564839)) (node (lf 123709890928797) (lf 1112510064575086618) (lf 123709890928797) (lf 123709890928797)) (node (lf 9372081034554964132026) (lf 738678304516898848) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123705863938201) (lf 15436677222) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401632412) (lf 9298239971626505338924) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1153045214564941984) (lf 122057803939910) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 116061638510497148122693696) (lf 936845484885590064) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1368199) (lf 3408183) (lf 1368199) (lf 1368199)) (node (lf 11745468579) (lf 1135017067461705752) (lf 11745468579) (lf 11745468579)) (node (lf 1925339) (lf 8855473099850629562452) (lf 1925339) (lf 1925339)) (node (lf 9298226494919463764140) (lf 1062924286098456584) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429642887) (lf 3162479) (lf 14429642887) (lf 14429642887)) (node (lf 11215908654132681343016) (lf 8265006123018195828766) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 135254830145686) (lf 999873890375589896) (lf 135254830145686) (lf 135254830145686)) (node (lf 8389599349) (lf 8707863078881247084556) (lf 8389599349) (lf 8389599349))) (node (node (lf 121508719730829) (lf 139648446742556) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953526441) (lf 8486529186987256873000) (lf 12953526441) (lf 12953526441)) (node (lf 69825364418591) (lf 1112510064977739808) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067180221) (lf 8191201133424225517600) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1351717) (lf 136354475212896) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 8855401024664405458996) (lf 17114325179) (lf 17114325179)) (node (lf 59930162520101) (lf 999920075568562268) (lf 59930162520101) (lf 59930162520101)) (node (lf 9482770506747171700960) (lf 990895278289109052) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 900812294652502150) (lf 3547567) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59926672416805) (lf 9371954879332323426328) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989319) (lf 9298185957018279116896) (lf 6375989319) (lf 6375989319)) (node (lf 13503584173789402480686) (lf 693631313126834188) (lf 13503584173789402480686) (lf 13503584173789402480686))) (node (node (lf 1269787) (lf 3375485) (lf 1269787) (lf 1269787)) (node (lf 1080969475564880044) (lf 8412499016312405999656) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6376104027) (lf 792710503654096908) (lf 6376104027) (lf 6376104027)) (node (lf 1040503) (lf 8117306067439661121562) (lf 1040503) (lf 1040503))) (node (node (lf 10805829783) (lf 136350717116456) (lf 10805829783) (lf 10805829783)) (node (lf 9224227824150620029082) (lf 7084360466799689891884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338141) (lf 1153019921904435236) (lf 6510338141) (lf 6510338141)) (node (lf 2089087) (lf 9445732852826087604256) (lf 2089087) (lf 2089087))) (node (node (lf 99517413531813) (lf 900805697581842456) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288176160) (lf 7896161332227578953792) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16510673062) (lf 7674476113383164837896) (lf 16510673062) (lf 16510673062)) (node (lf 3260681) (lf 1062963868517138502) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 1062971565098647622) (lf 90117)) (node (lf 125906229436549) (lf 8855139800492854706200) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744801) (lf 8855401031261475225664) (lf 141300197744801) (lf 141300197744801)) (node (lf 7584145449) (lf 5903651732698609958920) (lf 7584145449) (lf 7584145449))) (node (node (lf 1206980094170578948) (lf 3293511) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 59927477723173) (lf 9150666008041444212760) (lf 59927477723173) (lf 59927477723173)) (node (lf 1827023) (lf 9298240000213807661152) (lf 1827023) (lf 1827023)) (node (lf 7584194609) (lf 9445426597056309575692) (lf 7584194609) (lf 7584194609))) (node (node (lf 85232590957988797898440714) (lf 3408255) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 483379) (lf 8486313014205142695976) (lf 483379) (lf 483379)) (node (lf 6107586587) (lf 1112492471449255948) (lf 6107586587) (lf 6107586587)) (node (lf 2023655) (lf 8117360110635189665818) (lf 2023655) (lf 2023655))) (node (node (lf 12819095707) (lf 116559775957036) (lf 12819095707) (lf 12819095707)) (node (lf 33539064504365) (lf 9297996777246626889772) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838175) (lf 135801497763888) (lf 8657838175) (lf 8657838175)) (node (lf 141304358756543) (lf 8117360116132747804708) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1204359) (lf 3326235) (lf 1204359) (lf 1204359)) (node (lf 11745419399) (lf 9371702677753190219800) (lf 11745419399) (lf 11745419399)) (node (lf 680003) (lf 9372081002112122585152) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 8191075019440519381000) (lf 16846266603) (lf 16846266603))) (node (node (lf 188435) (lf 3211609) (lf 188435) (lf 188435)) (node (lf 130304812916909) (lf 8486367050803601473564) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107619411) (lf 135803645329459) (lf 6107619411) (lf 6107619411)) (node (lf 141303419347121) (lf 8707601870102859120652) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 33537319477275) (lf 109964048228416) (lf 33537319477275) (lf 33537319477275)) (node (lf 1098981675319574692) (lf 9298023796645367906344) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12839492374438441861204) (lf 1153057303689166860) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523833403) (lf 8191291202118238208026) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756950164884652056) (lf 138550948364346) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021037) (lf 8855446056262632734764) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345490653) (lf 1112511166368432188) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023611969) (lf 8707800041680603316260) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1351813) (lf 3440943) (lf 1351813) (lf 1351813)) (node (lf 97318121824393) (lf 7896071238244798824472) (lf 97318121824393) (lf 97318121824393)) (node (lf 745551) (lf 1144040762612105318) (lf 745551) (lf 745551)) (node (lf 139104127639725) (lf 8707655911099364409352) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182981059645553180676) (lf 3514795) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1433767) (lf 9371954881531346681884) (lf 1433767) (lf 1433767)) (node (lf 134155184283858) (lf 792708309194244104) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056439) (lf 990868890010042380) (lf 2056439) (lf 2056439))) (node (node (lf 6241624093) (lf 116558433779736) (lf 6241624093) (lf 6241624093)) (node (lf 2023575) (lf 8412679160297501147176) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811344028) (lf 806241101060374560) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889492573) (lf 9445471644047699640352) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8265006124671624773784) (lf 123159530176596) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592287) (lf 9150611976940543574062) (lf 4362592287) (lf 4362592287)) (node (lf 6778806307) (lf 140754065293382) (lf 6778806307) (lf 6778806307)) (node (lf 141304358904001) (lf 8117504237917893689392) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1188972292462395396) (lf 3440955) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12550791331) (lf 8265105198911463276568) (lf 12550791331) (lf 12550791331)) (node (lf 14027432077) (lf 8486529212276024311894) (lf 14027432077) (lf 14027432077)) (node (lf 7584145455) (lf 9445669789237164769288) (lf 7584145455) (lf 7584145455))) (node (node (lf 3825410057) (lf 3482023) (lf 3825410057) (lf 3825410057)) (node (lf 11216124835161333661736) (lf 7084324435803647606824) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510272537) (lf 1112518859460280328) (lf 6510272537) (lf 6510272537)) (node (lf 16712114405) (lf 6936696432321592819738) (lf 16712114405) (lf 16712114405))) (node (node (lf 990895282651873420) (lf 94569274638376) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16711622809) (lf 8855473075661373751336) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195679) (lf 806241101328810020) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224653501) (lf 999887084515278880) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 55528357437477) (lf 131956831289446) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738356260913) (lf 9298167918430513791028) (lf 35738356260913) (lf 35738356260913)) (node (lf 130307497681061) (lf 1062971569863491678) (lf 130307497681061) (lf 130307497681061)) (node (lf 9482761497348356702400) (lf 8191291220809935880252) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 90119) (lf 3178773) (lf 8707854109065387671632) (lf 90119)) (node (lf 8412526037914533249156) (lf 6641584554839210524696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728417) (lf 8486511185782886891584) (lf 141300197728417) (lf 141300197728417)) (node (lf 8120999977) (lf 693629114103578632) (lf 8120999977) (lf 8120999977))) (node (node (lf 112160656171140) (lf 3244363) (lf 112160656171140) (lf 112160656171140)) (node (lf 12685025453) (lf 7895918118056491204636) (lf 12685025453) (lf 12685025453)) (node (lf 184725470322766) (lf 8855473108646722584676) (lf 184725470322766) (lf 184725470322766)) (node (lf 8657969201) (lf 720652910891106316) (lf 8657969201) (lf 8657969201))) (node (node (lf 120409073885339) (lf 3178881) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466531) (lf 7084387486198430908456) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 135799081844748) (lf 14832853203) (lf 14832853203)) (node (lf 1056889) (lf 846761397039104026) (lf 1056889) (lf 1056889))) (node (node (lf 8191210140627843104918) (lf 131952938975276) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738221977645) (lf 1035937877001551916) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010329633) (lf 999897535378866224) (lf 70925010329633) (lf 70925010329633)) (node (lf 1153061708849987774) (lf 846766894597242916) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1089541) (lf 3178785) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 8264916047727113371672) (lf 1384489) (lf 1384489)) (node (lf 14295834757) (lf 1080981571735781462) (lf 14295834757) (lf 14295834757)) (node (lf 1941613) (lf 6936714436824497684488) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 3178845) (lf 10403111059) (lf 10403111059)) (node (lf 130303739076749) (lf 1008916278163537948) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 630578722608611336) (lf 14295916691) (lf 14295916691)) (node (lf 140753663525040) (lf 7674638245168773726220) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 6241361947) (lf 1080990361923141643) (lf 6241361947) (lf 6241361947)) (node (lf 1564857) (lf 1026930677478359080) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 806241100657721370) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599003) (lf 8707854079378573721626) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521357631641) (lf 126456722931776) (lf 88521357631641) (lf 88521357631641)) (node (lf 139101174472877) (lf 9150611975841031946284) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345490593) (lf 1153057306910392380) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889525345) (lf 8707863092075386617892) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 4764803079) (lf 3211569) (lf 4764803079) (lf 4764803079)) (node (lf 101716705222793) (lf 9298023787849274884120) (lf 101716705222793) (lf 101716705222793)) (node (lf 876635) (lf 1144050658216755320) (lf 876635) (lf 876635)) (node (lf 139104396091565) (lf 8117414143935113560072) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671562903) (lf 3309929) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622125) (lf 9298275991627431346204) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839052823) (lf 74774777217032) (lf 5839052823) (lf 5839052823)) (node (lf 2056419) (lf 8117504218126684389388) (lf 2056419) (lf 2056419))) (node (node (lf 121506840682651) (lf 131951596797976) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543145) (lf 9371909852132142661672) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 87965628260384) (lf 1826911) (lf 1826911)) (node (lf 68727329366077) (lf 8117360113933724549152) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1335331) (lf 123159664394326) (lf 1335331) (lf 1335331)) (node (lf 8523341871) (lf 7896071253637961613364) (lf 8523341871) (lf 8523341871)) (node (lf 15772475619) (lf 999913478498795600) (lf 15772475619) (lf 15772475619)) (node (lf 141304224686305) (lf 8191345257408394657840) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 110512261111943) (lf 3277117) (lf 110512261111943) (lf 110512261111943)) (node (lf 128654538801314) (lf 9298122867041077215256) (lf 128654538801314) (lf 128654538801314)) (node (lf 15906611405) (lf 9298194958719975735382) (lf 15906611405) (lf 15906611405)) (node (lf 8523702319) (lf 8707863076682223829000) (lf 8523702319) (lf 8523702319))) (node (node (lf 101715631349897) (lf 3473779) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030849705) (lf 8412490009113151242280) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120868889) (lf 1112473779751305228) (lf 8120868889) (lf 8120868889)) (node (lf 16980549845) (lf 8191075029336124031002) (lf 16980549845) (lf 16980549845))) (node (node (lf 52229017165851) (lf 13423149096) (lf 52229017165851) (lf 52229017165851)) (node (lf 94905178124558541550665754) (lf 9150666016837537234984) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161194702) (lf 135800692457508) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104664395965) (lf 8191291205416773091360) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88255274414894044227608610) (lf 139654083887216) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738221944865) (lf 9372026952319524274228) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906676901) (lf 1153051258992459884) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 8707854098070271393852) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 9445795929609149972560) (lf 155659)) (node (lf 3154452519) (lf 7822176175558769311768) (lf 3154452519) (lf 3154452519)) (node (lf 141300197630113) (lf 9371954901322555981888) (lf 141300197630113) (lf 141300197630113)) (node (lf 1621361843396968488) (lf 8707556831907562078216) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 11745353863) (lf 3178833) (lf 11745353863) (lf 11745353863)) (node (lf 11611185293) (lf 7895963154052764991516) (lf 11611185293) (lf 11611185293)) (node (lf 132505178579145) (lf 9298240003512342544486) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584194609) (lf 8707583855704349605900) (lf 7584194609) (lf 7584194609))) (node (node (lf 837756402579759250) (lf 1638467) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4094074917) (lf 9297996775047603634216) (lf 4094074917) (lf 4094074917)) (node (lf 16846151899) (lf 1112503466565697548) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284664) (lf 8707709964190497603610) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 53328528793629) (lf 102266661453876) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570810925) (lf 8855392013067104190508) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010313297) (lf 103366106071100) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841393) (lf 8707709969688055742500) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 106501) (lf 3326241) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 7084360455804573614104) (lf 3825541157) (lf 3825541157)) (node (lf 125358017413252) (lf 1080987069293920352) (lf 125358017413252) (lf 125358017413252)) (node (lf 13429788193594314407980) (lf 8191093033839028895752) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 3556974611) (lf 3293533) (lf 3556974611) (lf 3556974611)) (node (lf 3288719399) (lf 8486466129995403804700) (lf 3288719399) (lf 3288719399)) (node (lf 981902380739747986) (lf 693629117391912968) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1153054011597390000) (lf 9445525676248111906828) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 2214830093) (lf 85772107743256) (lf 2214830093) (lf 2214830093)) (node (lf 1564851) (lf 1135017068535447592) (lf 1564851) (lf 1564851)) (node (lf 121510733455517) (lf 936847139119169562) (lf 121510733455517) (lf 121510733455517)) (node (lf 17114816699) (lf 9445795899922336022554) (lf 17114816699) (lf 17114816699))) (node (node (lf 123705863954585) (lf 139650862661696) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905906333) (lf 9298194935630231552044) (lf 139100905906333) (lf 139100905906333)) (node (lf 141302345375905) (lf 135803645329478) (lf 141302345375905) (lf 141302345375905)) (node (lf 70926620958785) (lf 8191201142220318539824) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 10134560903) (lf 3424565) (lf 10134560903) (lf 10134560903)) (node (lf 828755251310133384) (lf 1035937875659374616) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925325) (lf 9150548947436481200212) (lf 1925325) (lf 1925325)) (node (lf 9298240007368016167084) (lf 936823494653034504) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14429642899) (lf 3260781) (lf 14429642899) (lf 14429642899)) (node (lf 62125695672361) (lf 7895981169550786134046) (lf 62125695672361) (lf 62125695672361)) (node (lf 135254830145746) (lf 936823497270362120) (lf 135254830145746) (lf 135254830145746)) (node (lf 1859763) (lf 8191345237617185357836) (lf 1859763) (lf 1859763))) (node (node (lf 103914654638221) (lf 105563585773596) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622761) (lf 9150593959243499175976) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701855) (lf 936847139521822752) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672121417788) (lf 846764695573987360) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15235063971) (lf 139652339056726) (lf 15235063971) (lf 15235063971)) (node (lf 17114341567) (lf 1035937877538422836) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 1112518864292118608) (lf 1876069) (lf 1876069)) (node (lf 141303956250817) (lf 9445732861622180626480) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 900803497552822404) (lf 3408193) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1417261) (lf 8855446045267516456984) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 9372026971011221946454) (lf 5436465223) (lf 5436465223)) (node (lf 13503521123394619293742) (lf 6051225687487578062860) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 101165338640520) (lf 3449251) (lf 101165338640520) (lf 101165338640520)) (node (lf 132504104607917) (lf 9371720700947792756776) (lf 132504104607917) (lf 132504104607917)) (node (lf 1549304248956272664) (lf 1112477078286237708) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16443416757) (lf 6936714446720102334490) (lf 16443416757) (lf 16443416757))) (node (node (lf 10805829787) (lf 125355600674856) (lf 10805829787) (lf 10805829787)) (node (lf 138001394393243) (lf 9372080988917983051816) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918370892693662) (lf 1112511164757819428) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872513899808129212) (lf 8707854082677108604960) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125905424130211) (lf 6420169582758764707864) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862469153) (lf 1035937877941076026) (lf 70922862469153) (lf 70922862469153)) (node (lf 843847) (lf 6493884492663606050824) (lf 843847) (lf 843847)) (node (lf 3178761) (lf 9445795918614033694780) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766215) (lf 8486258962213521129496) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595480224) (lf 9298239982621621616704) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 893035) (lf 6936696422425988169736) (lf 893035) (lf 893035))) (node (node (lf 13825851526) (lf 3293521) (lf 13825851526) (lf 13825851526)) (node (lf 15906218125) (lf 8855211860285916020764) (lf 15906218125) (lf 15906218125)) (node (lf 1080978823360118984) (lf 9298276037806919712880) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8657969233) (lf 738667309400621068) (lf 8657969233) (lf 8657969233))) (node (node (lf 981886983952621714) (lf 1080949679992627228) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 846777897163571364) (lf 8412580081105698816040) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9224371956933029675162) (lf 1112511163147206668) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523849851) (lf 999883785980395546) (lf 8523849851) (lf 8523849851))) (node (node (lf 35736342732825) (lf 138550545711156) (lf 35736342732825) (lf 35736342732825)) (node (lf 95509714830349899516968988) (lf 8855401020266358947884) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510223393) (lf 936852084572684348) (lf 6510223393) (lf 6510223393)) (node (lf 70927023808609) (lf 1062939679261245476) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 11074084997) (lf 11074084997)) (node (lf 3288670217) (lf 8264952076524132401176) (lf 3288670217) (lf 3288670217)) (node (lf 12027664488512300269574) (lf 1117018065336205412) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104396091627) (lf 792708305905909768) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10182981046451145162756) (lf 3244383) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12819243183) (lf 8486511165991677591580) (lf 12819243183) (lf 12819243183)) (node (lf 761941) (lf 806234502379896840) (lf 761941) (lf 761941)) (node (lf 2056437) (lf 8191201122429109239820) (lf 2056437) (lf 2056437))) (node (node (lf 51129505521677) (lf 98966247473176) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564823) (lf 8486457129393218813992) (lf 1564823) (lf 1564823)) (node (lf 139103322218653) (lf 999897533902471194) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 7674584212968361459744) (lf 2072701) (lf 2072701))) (node (node (lf 123708011454621) (lf 16107765872) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298010295745849426076) (lf 9372026947921477763116) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9445746397716005126304) (lf 135804584968262) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304359002353) (lf 990888681219342384) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 12550791341) (lf 1144024266716463128) (lf 12550791341) (lf 12550791341)) (node (lf 128657491869900) (lf 8486511197877514797142) (lf 128657491869900) (lf 128657491869900)) (node (lf 9298240007367613317292) (lf 1152996279988043784) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1253401) (lf 3211631) (lf 1253401) (lf 1253401)) (node (lf 91882494649641645491191848) (lf 8855473070163815612446) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6510272597) (lf 999897532694511624) (lf 6510272597) (lf 6510272597)) (node (lf 8121131061) (lf 9445732841830971326476) (lf 8121131061) (lf 8121131061))) (node (node (lf 846764701413228684) (lf 117658348077086) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953526425) (lf 8855464068462118993960) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664186958) (lf 999897534305124384) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139105067049149) (lf 8707709967489032486944) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 55528088969251) (lf 138553498501216) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819226783) (lf 9371909858729212428340) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 1062970470351863900) (lf 7852630117) (lf 7852630117)) (node (lf 9482770506747171700928) (lf 999902477678067772) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 900812294652502148) (lf 3162439) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33538393350157) (lf 8486529178191163850776) (lf 33538393350157) (lf 33538393350157)) (node (lf 647239) (lf 8855473106447699329120) (lf 647239) (lf 647239)) (node (lf 1974385) (lf 7674539165976971395084) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 3391869) (lf 32437673631771) (lf 32437673631771)) (node (lf 1080969475564880040) (lf 9150368779262130241576) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6241869907) (lf 806241099718197260) (lf 6241869907) (lf 6241869907)) (node (lf 974951) (lf 8707601877799440515098) (lf 974951) (lf 974951))) (node (node (lf 12819112095) (lf 98967589650476) (lf 12819112095) (lf 12819112095)) (node (lf 1548349) (lf 8264952087519248678956) (lf 1548349) (lf 1548349)) (node (lf 53332690051153) (lf 846775148047990832) (lf 53332690051153) (lf 53332690051153)) (node (lf 8658083935) (lf 9445795903220870905888) (lf 8658083935) (lf 8658083935))) (node (node (lf 125905692598437) (lf 7822122132363240767512) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268019740704) (lf 8486457142587358347328) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7584145509) (lf 8117197971152999383048) (lf 7584145509) (lf 7584145509)) (node (lf 3293449) (lf 1153035862406725702) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155653) (lf 3260685) (lf 1153043558988234822) (lf 155653)) (node (lf 6641602578041397330052) (lf 9150287705672744402968) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557171377) (lf 9150548936441364922432) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121016361) (lf 6051225685288554807304) (lf 8121016361) (lf 8121016361))) (node (node (lf 1206988890263601156) (lf 3342663) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59926403915789) (lf 9298239960631389061144) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 9372026976508780085344) (lf 1712209) (lf 1712209)) (node (lf 1056881) (lf 6051252709085342334988) (lf 1056881) (lf 1056881))) (node (node (lf 87421711769747) (lf 3441023) (lf 87421711769747) (lf 87421711769747)) (node (lf 417811) (lf 8855247895680004816936) (lf 417811) (lf 417811)) (node (lf 8255135771) (lf 76970511982604) (lf 8255135771) (lf 8255135771)) (node (lf 2023639) (lf 8191147086930162090010) (lf 2023639) (lf 2023639))) (node (node (lf 14966579355) (lf 117659287601196) (lf 14966579355) (lf 14966579355)) (node (lf 33539064504349) (lf 8486367059599694495788) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338081) (lf 936847140595564592) (lf 6510338081) (lf 6510338081)) (node (lf 1153061709118619870) (lf 8191147092427720228900) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 1335431) (lf 3408159) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 6641602569237720039448) (lf 15503581351) (lf 15503581351)) (node (lf 811075) (lf 1080980472224153684) (lf 811075) (lf 811075)) (node (lf 1941739) (lf 8707583853505326350344) (lf 1941739) (lf 1941739))) (node (node (lf 221203) (lf 3227993) (lf 221203) (lf 221203)) (node (lf 130304007577741) (lf 8855301932278463594524) (lf 130304007577741) (lf 130304007577741)) (node (lf 102157552558725185994768402) (lf 135804584968243) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507057660081) (lf 9445471633052583362572) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 51129505521691) (lf 123158724870211) (lf 51129505521691) (lf 51129505521691)) (node (lf 516153) (lf 9371810772940340330536) (lf 516153) (lf 516153)) (node (lf 12839366271999406669852) (lf 806232304564568090) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8255266875) (lf 8707800036183045177370) (lf 8255266875) (lf 8255266875))) (node (node (lf 87046201075363972919820312) (lf 116561118134336) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 139100906021021) (lf 9150593961442522431532) (lf 139100906021021) (lf 139100906021021)) (node (lf 123710025212065) (lf 1062952878165819452) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926889590897) (lf 9445669804630327558180) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1105927) (lf 3457327) (lf 1105927) (lf 1105927)) (node (lf 101716705222821) (lf 8265006119719660945432) (lf 101716705222821) (lf 101716705222821)) (node (lf 876623) (lf 1117024662405972080) (lf 876623) (lf 876623)) (node (lf 139104396091621) (lf 9445525674049088651272) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080579607) (lf 3178857) (lf 2080579607) (lf 2080579607)) (node (lf 1564847) (lf 8855473069064303984668) (lf 1564847) (lf 1564847)) (node (lf 1761367) (lf 1112485874110955528) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 999876089399001100) (lf 2023651) (lf 2023651))) (node (node (lf 51131384569869) (lf 117657945423896) (lf 51131384569869) (lf 51131384569869)) (node (lf 9076653869361316282518) (lf 8486466136592473571368) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811278492) (lf 1112485875721568288) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889492541) (lf 6936768493214165762080) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1008911880453079196) (lf 126458065109076) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523358271) (lf 7084387492795500675124) (lf 8523358271) (lf 8523358271)) (node (lf 15504023779) (lf 990906279244038224) (lf 15504023779) (lf 15504023779)) (node (lf 141304358772929) (lf 8191291214212866113584) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9740061028098481635332) (lf 3506491) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15772016803) (lf 8486466127796380549144) (lf 15772016803) (lf 15772016803)) (node (lf 1810637) (lf 8855464093750886432854) (lf 1810637) (lf 1810637)) (node (lf 8523751471) (lf 8191345235418162102280) (lf 8523751471) (lf 8523751471))) (node (node (lf 204809) (lf 3359091) (lf 204809) (lf 204809)) (node (lf 97318524526761) (lf 900814494748737576) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120885273) (lf 1153019920025387016) (lf 8120885273) (lf 8120885273)) (node (lf 16712114389) (lf 720660607472500762) (lf 16712114389) (lf 16712114389))) (node (node (lf 990895282853224588) (lf 98967321215016) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1531963) (lf 9150620980841263448104) (lf 1531963) (lf 1531963)) (node (lf 123710025162911) (lf 1112485875990003748) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224522429) (lf 1062937480237989920) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 55528894308389) (lf 136354877866086) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356162593) (lf 8855473082258443518004) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789605) (lf 1112518865231642718) (lf 15369789605) (lf 15369789605)) (node (lf 3162371) (lf 8707800054874742849596) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155655) (lf 3195157) (lf 9445723872015111913552) (lf 155655)) (node (lf 8412526040113556504708) (lf 6862945483724127797272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115288670369) (lf 8855446067257749012544) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121098281) (lf 7674539163777948139528) (lf 8121098281) (lf 8121098281))) (node (node (lf 112161729912964) (lf 3260747) (lf 112161729912964) (lf 112161729912964)) (node (lf 11879686285) (lf 8264852999531353325596) (lf 11879686285) (lf 11879686285)) (node (lf 1513271053890756686) (lf 9150621013826612281444) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7583965233) (lf 7674566187574735667212) (lf 7583965233) (lf 7583965233))) (node (node (lf 102815008776339) (lf 3211649) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466515) (lf 8412553059507934543912) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 936825693676134412) (lf 16846135515) (lf 16846135515)) (node (lf 991289) (lf 7674692296060883664922) (lf 991289) (lf 991289))) (node (node (lf 1318945) (lf 136350985551916) (lf 1318945) (lf 1318945)) (node (lf 35738221977629) (lf 1080973873275338796) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321745) (lf 1062947930162167856) (lf 6510321745) (lf 6510321745)) (node (lf 1148555360443547838) (lf 7674692301558441803812) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 872488965) (lf 3211553) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 8486276976612030644248) (lf 2751782921) (lf 2751782921)) (node (lf 15369576581) (lf 1117010368754810966) (lf 15369576581) (lf 15369576581)) (node (lf 68726792429613) (lf 738665110377365512) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161207443) (lf 3195229) (lf 14161207443) (lf 14161207443)) (node (lf 130304812884109) (lf 1035937875927810076) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698602707) (lf 1112466082901360648) (lf 14698602707) (lf 14698602707)) (node (lf 132506990543024) (lf 8117360102938608271372) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 33537051025421) (lf 1144046255204073539) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515687) (lf 1035937876733116456) (lf 1515687) (lf 1515687)) (node (lf 123709890978005) (lf 1112485875318915098) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980598971) (lf 9445723842328297963546) (lf 16980598971) (lf 16980598971))) (node (node (lf 106113677910173) (lf 131954281152576) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472861) (lf 9371972904725949218860) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345474257) (lf 114354578571315) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926889525313) (lf 846773491667009584) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 4764917767) (lf 3244337) (lf 4764917767) (lf 4764917767)) (node (lf 6789194545579406164104) (lf 963880281621315608) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12175328519692063621130) (lf 8265105231896812109908) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104127590605) (lf 8191201120230085984264) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268893319) (lf 3178861) (lf 10268893319) (lf 10268893319)) (node (lf 62125695688749) (lf 9372062967922403770396) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232641470535) (lf 135798813409288) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056403) (lf 8191291194421656813580) (lf 2056403) (lf 2056403))) (node (node (lf 103914386186381) (lf 136349643374616) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543129) (lf 8412724196293774934056) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701915) (lf 98417028677664) (lf 69825498701915) (lf 69825498701915)) (node (lf 68726792364093) (lf 8191147090228696973344) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10699552943005363372067) (lf 126458199326806) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12953575611) (lf 8265006135112823734324) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 999913474472263760) (lf 15504007331) (lf 15504007331)) (node (lf 141304224686273) (lf 8707854091473201627184) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 92919001325701) (lf 3309885) (lf 92919001325701) (lf 92919001325701)) (node (lf 128655344124076) (lf 9371909843336049639448) (lf 128655344124076) (lf 128655344124076)) (node (lf 14832738445) (lf 9371981935014948159574) (lf 14832738445) (lf 14832738445)) (node (lf 8523669551) (lf 9445732839631948070920) (lf 8523669551) (lf 8523669551))) (node (node (lf 828750302635278472) (lf 3506547) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132504104607919) (lf 8486276985408123666472) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120967193) (lf 720652909616037900) (lf 8120967193) (lf 8120967193)) (node (lf 16980549813) (lf 8707583863400931000346) (lf 16980549813) (lf 16980549813))) (node (node (lf 10551960982613844549654) (lf 116559507521576) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12819341499) (lf 9372026945722454507560) (lf 12819341499) (lf 12819341499)) (node (lf 8265145767599913156766) (lf 936847139790258212) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104127525053) (lf 8707800039481580060704) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88255274378863047984037892) (lf 139654620758136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862567473) (lf 7896071256936496496698) (lf 70922862567473) (lf 70922862567473)) (node (lf 16443547813) (lf 5682227753418909384712) (lf 16443547813) (lf 16443547813)) (node (lf 3416479) (lf 9445723861019995635772) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 3326229) (lf 8707863122861712195676) (lf 286739)) (node (lf 3154436131) (lf 7895963151853741735960) (lf 3154436131) (lf 3154436131)) (node (lf 7121298999747529801888) (lf 8855473088855513284672) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1621361844068073512) (lf 9445426594857286320136) (lf 1621361844068073512) (lf 1621361844068073512))) (node (node (lf 13892968607) (lf 3211601) (lf 13892968607) (lf 13892968607)) (node (lf 15906218149) (lf 8264898035527627112476) (lf 15906218149) (lf 15906218149)) (node (lf 132506252353737) (lf 9372026979807314968678) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084186193) (lf 9445453618654073847820) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 981871590655615122) (lf 15033172035) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93091568025198314593337380) (lf 7822284270745919422504) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070875) (lf 990890333708189708) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315284664) (lf 9445579727140221845530) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 35736342749209) (lf 105565196386356) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570810909) (lf 9150539918246993887276) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555735073) (lf 135802303070268) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023841377) (lf 936838887815823396) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2483134469) (lf 3457315) (lf 2483134469) (lf 2483134469)) (node (lf 2751766537) (lf 900818891721572376) (lf 2751766537) (lf 2751766537)) (node (lf 125358554284164) (lf 1117015866312949856) (lf 125358554284164) (lf 125358554284164)) (node (lf 13429788191944845590572) (lf 8707601867903835865096) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5704687641) (lf 3342685) (lf 5704687641) (lf 5704687641)) (node (lf 4228259887) (lf 8855401011470265925660) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 1112473779482869768) (lf 1744981) (lf 1744981)) (node (lf 1007733) (lf 846753700457709580) (lf 1007733) (lf 1007733))) (node (node (lf 4093911069) (lf 92369177608216) (lf 4093911069) (lf 4093911069)) (node (lf 1466535) (lf 1144024267790204968) (lf 1466535) (lf 1466535)) (node (lf 139103053766813) (lf 1112503467505221658) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250171) (lf 6493992592248802672672) (lf 16846250171) (lf 16846250171))) (node (node (lf 123708011454623) (lf 14362935382) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401697964) (lf 9371981911925203976236) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1153045214564942032) (lf 120958292295750) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926084087873) (lf 8707709976285125509168) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 11208302727) (lf 3522869) (lf 11208302727) (lf 11208302727)) (node (lf 828759099802173576) (lf 1080973871933161496) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1794255) (lf 8855446078252865290324) (lf 1794255) (lf 1794255)) (node (lf 8855504637150434525356) (lf 990866690986786824) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671546503) (lf 3309933) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446957) (lf 8264916051025648255006) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553951382) (lf 1112503466297262088) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1728691) (lf 8707854071681992327180) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682637) (lf 123155772080156) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416622745) (lf 9298167911833444024360) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451415) (lf 1112503467907874848) (lf 69825364451415) (lf 69825364451415)) (node (lf 114852675792886373586534460) (lf 7674692299359418548256) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1368227) (lf 125359358771296) (lf 1368227) (lf 1368227)) (node (lf 12819325103) (lf 8855392017465150701620) (lf 12819325103) (lf 12819325103)) (node (lf 7315693667) (lf 1153035865829670992) (lf 7315693667) (lf 7315693667)) (node (lf 141303956119745) (lf 9445795912016963928112) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 900812293645844612) (lf 3440961) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538393350181) (lf 9150593950447406153752) (lf 33538393350181) (lf 33538393350181)) (node (lf 6376005711) (lf 8486529217773582450784) (lf 6376005711) (lf 6376005711)) (node (lf 13503584177088205799470) (lf 6493947545257412608012) (lf 13503584177088205799470) (lf 13503584177088205799470))) (node (node (lf 828750302635278472) (lf 3187075) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 864788446912544936) (lf 7895990182247599030312) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1549304248956256280) (lf 806234502648332300) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2023543) (lf 738675005982015514) (lf 2023543) (lf 2023543))) (node (node (lf 105014166282395) (lf 126455112319016) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325083) (lf 8486285994806401679404) (lf 12819325083) (lf 12819325083)) (node (lf 9371950412022486253726) (lf 1062947929356861476) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9335178535360133824700) (lf 9445723845626832846880) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125905692565667) (lf 6641530511643681980440) (lf 125905692565667) (lf 125905692565667)) (node (lf 96718788228421268288241712) (lf 9298167921729048674362) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16510673122) (lf 6936606350433440595976) (lf 16510673122) (lf 16510673122)) (node (lf 3211529) (lf 990906273405468742) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 8855193843688383250456) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933327044768) (lf 9372026958916594040896) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8255283307) (lf 720650711867850760) (lf 8255283307) (lf 8255283307))) (node (node (lf 13825851550) (lf 3342673) (lf 13825851550) (lf 13825851550)) (node (lf 103915728511141) (lf 8486313007608072929308) (lf 103915728511141) (lf 103915728511141)) (node (lf 1080987069898670284) (lf 9372063014101892137072) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8657969201) (lf 7674584201973245181964) (lf 8657969201) (lf 8657969201))) (node (node (lf 1286173) (lf 774711499381112872) (lf 1286173) (lf 1286173)) (node (lf 9002857885867424759972) (lf 8486367057400671240232) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 1062947927746248716) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 1062934181703106586) (lf 8389615707) (lf 8389615707))) (node (node (lf 53330676293661) (lf 105565599039546) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557187741) (lf 9150548925446248644652) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838113) (lf 1112503469786923068) (lf 8657838113) (lf 8657838113)) (node (lf 70927023808577) (lf 1153011673150832676) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1122437) (lf 3309861) (lf 1122437) (lf 1122437)) (node (lf 3825541129) (lf 8855247886883911794712) (lf 3825541129) (lf 3825541129)) (node (lf 12027736546106338197510) (lf 1080990367828803686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507057873069) (lf 7674638242969750470664) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10182981059645553180690) (lf 3277151) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1450159) (lf 8855446047466539712540) (lf 1450159) (lf 1450159)) (node (lf 7852499029) (lf 1112479277041090568) (lf 7852499029) (lf 7852499029)) (node (lf 2007267) (lf 8707709956493916209164) (lf 2007267) (lf 2007267))) (node (node (lf 51131384602653) (lf 102264782405656) (lf 51131384602653) (lf 51131384602653)) (node (lf 2023615) (lf 8855392010868080934952) (lf 2023615) (lf 2023615)) (node (lf 139103053717661) (lf 1112511164086730778) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727732019293) (lf 8117306070738196004896) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 123708011454617) (lf 16644636792) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808193998979228) (lf 1035937877135769646) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1153045214564843680) (lf 129754385449030) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304359002337) (lf 999895880608301104) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 22541666164743) (lf 3522871) (lf 22541666164743) (lf 22541666164743)) (node (lf 15772016813) (lf 7896161310237346398232) (lf 15772016813) (lf 15772016813)) (node (lf 1712333) (lf 8855446079352376918102) (lf 1712333) (lf 1712333)) (node (lf 7584178279) (lf 8117504215927661133832) (lf 7584178279) (lf 7584178279))) (node (node (lf 204823) (lf 3244399) (lf 204823) (lf 204823)) (node (lf 11216124826914795126824) (lf 9372026940224896368670) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120885333) (lf 999873892053663752) (lf 8120885333) (lf 8120885333)) (node (lf 8389566565) (lf 9445795892225754628108) (lf 8389566565) (lf 8389566565))) (node (node (lf 990879889489084556) (lf 123155906297886) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16711688377) (lf 9150611973642008690728) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 1062947929088426016) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224719085) (lf 9445579730438756728864) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 29140078338083) (lf 139653010145376) (lf 29140078338083) (lf 29140078338083)) (node (lf 17114325167) (lf 8412724202890844700724) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 1112518865097424988) (lf 7315693605) (lf 7315693605)) (node (lf 9482770506747171569856) (lf 1062952873400778812) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 106507) (lf 3211591) (lf 106507) (lf 106507)) (node (lf 59927477755949) (lf 8855464059666025971736) (lf 59927477755949) (lf 59927477755949)) (node (lf 778319) (lf 9150621011627589025888) (lf 778319) (lf 778319)) (node (lf 925805) (lf 8117261023746805940236) (lf 925805) (lf 925805))) (node (node (lf 85231410240267290920763402) (lf 3416479) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1080969475564863656) (lf 6862999535715749363752) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8255152219) (lf 792710508217499660) (lf 8255152219) (lf 8255152219)) (node (lf 974935) (lf 6936768489915630878746) (lf 974935) (lf 974935))) (node (node (lf 14966595743) (lf 102266124582956) (lf 14966595743) (lf 14966595743)) (node (lf 35738222026805) (lf 8486313016404165951532) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329693) (lf 1112492473865175088) (lf 70925010329693) (lf 70925010329693)) (node (lf 8523833439) (lf 6936768495413189017636) (lf 8523833439) (lf 8523833439))) (node (node (lf 125906229469349) (lf 7895909108658213191704) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228420168508112928) (lf 8855392024062220468288) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 8121016421) (lf 8190984947447971807240) (lf 8121016421) (lf 8121016421)) (node (lf 3326217) (lf 999920069864292422) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286725) (lf 3293453) (lf 1153051255569743942) (lf 286725)) (node (lf 8412526040113757855906) (lf 9371648634557661675544) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557105825) (lf 9298122889031309770816) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121098341) (lf 6493947543058389352456) (lf 8121098341) (lf 8121098341))) (node (node (lf 1206988891270258698) (lf 3162443) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 59927477723149) (lf 9372062965723380514840) (lf 59927477723149) (lf 59927477723149)) (node (lf 1513271053890756686) (lf 9298276029010826690656) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 925777) (lf 6493974566855176880140) (lf 925777) (lf 925777))) (node (node (lf 102815008792731) (lf 3473791) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482931) (lf 9150395800859894513704) (lf 1482931) (lf 1482931)) (node (lf 104576584825608357357961242) (lf 98415686500364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 8707655920994969059354) (lf 2039929) (lf 2039929))) (node (node (lf 14966579351) (lf 123156845821996) (lf 14966579351) (lf 14966579351)) (node (lf 68723570860085) (lf 8855301941074556616748) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329681) (lf 1112503468981616688) (lf 70925010329681) (lf 70925010329681)) (node (lf 1153061709118619838) (lf 8707655926492527198244) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1335443) (lf 3440927) (lf 1335443) (lf 1335443)) (node (lf 15503515783) (lf 7822194189957278826520) (lf 15503515783) (lf 15503515783)) (node (lf 15369609417) (lf 1008923977697722454) (lf 15369609417) (lf 15369609417)) (node (lf 1925347) (lf 9445453616455050592264) (lf 1925347) (lf 1925347))) (node (node (lf 679955) (lf 3277145) (lf 679955) (lf 679955)) (node (lf 103915460010125) (lf 954873082634993692) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 630578718045208584) (lf 14430150867) (lf 14430150867)) (node (lf 141303419117745) (lf 6936768482219049484300) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1946378253) (lf 131954818023491) (lf 1946378253) (lf 1946378253)) (node (lf 93696104730989123072213014) (lf 963880282695057448) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861148) (lf 1112477079225761818) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114833147) (lf 9445669799132769419290) (lf 17114833147) (lf 17114833147))) (node (node (lf 10625756967207516225564) (lf 117660629778496) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138605) (lf 9371954890327439704108) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345490641) (lf 1112518862949941308) (lf 141302345490641) (lf 141302345490641)) (node (lf 70926889590881) (lf 8191345250811324891172) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1543577607) (lf 3522863) (lf 1543577607) (lf 1543577607)) (node (lf 97318121808009) (lf 8486367048604578218008) (lf 97318121808009) (lf 97318121808009)) (node (lf 647179) (lf 1144046260170244208) (lf 647179) (lf 647179)) (node (lf 132507057823917) (lf 846751501434454024) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84023517438318590189256710) (lf 3211625) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 9371981903129110954012) (lf 1450033) (lf 1450033)) (node (lf 5839151175) (lf 846775145363636232) (lf 5839151175) (lf 5839151175)) (node (lf 2023635) (lf 1062926485121712140) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397517) (lf 123155503644696) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515577) (lf 8855401018067335692328) (lf 1515577) (lf 1515577)) (node (lf 9298154428528259072156) (lf 846775146974248992) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889361469) (lf 792721500045443104) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1008911880453079192) (lf 131955623329876) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228341791) (lf 8264979113515059462196) (lf 4228341791) (lf 4228341791)) (node (lf 15772459235) (lf 1112510068198965328) (lf 15772459235) (lf 15772459235)) (node (lf 141304224751857) (lf 8707800048277673082928) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1188972293469052932) (lf 3522875) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15772115119) (lf 8855401009271242670104) (lf 15772115119) (lf 15772115119)) (node (lf 1941709) (lf 8855473100950141190230) (lf 1941709) (lf 1941709)) (node (lf 8523702375) (lf 8707854069482969071624) (lf 8523702375) (lf 8523702375))) (node (node (lf 2214797321) (lf 3391859) (lf 2214797321) (lf 2214797321)) (node (lf 132503030849709) (lf 7895981175048344272936) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120967253) (lf 1153057303420731400) (lf 8120967253) (lf 8120967253)) (node (lf 16712114357) (lf 7674566195271317061658) (lf 16712114357) (lf 16712114357))) (node (node (lf 1302559) (lf 102265856147496) (lf 1302559) (lf 1302559)) (node (lf 11584834534455804051482) (lf 9298194933431208296488) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 140202833862815) (lf 846775147242684452) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664527069) (lf 1153009474127577120) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 55528894341157) (lf 136355548954736) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862583841) (lf 9150666023434607001652) (lf 70922862583841) (lf 70922862583841)) (node (lf 16443613413) (lf 1153043562411065438) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 9445669817824467091516) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286727) (lf 3227925) (lf 8707863116264642429008) (lf 286727)) (node (lf 8412526040113757855876) (lf 7084306412609045069848) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197695665) (lf 9150593972437638709312) (lf 141300197695665) (lf 141300197695665)) (node (lf 1621361844068073572) (lf 8117261021547782684680) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 112161730035853) (lf 3293515) (lf 112161730035853) (lf 112161730035853)) (node (lf 15906250925) (lf 9371657643955939688476) (lf 15906250925) (lf 15906250925)) (node (lf 1513271053890756686) (lf 9150666049822886068324) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8657969261) (lf 8117288045344570212364) (lf 8657969261) (lf 8657969261))) (node (node (lf 120407194820755) (lf 3309953) (lf 120407194820755) (lf 120407194820755)) (node (lf 1482805) (lf 8855274917277769089064) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 936847138179645452) (lf 14832853147) (lf 14832853147)) (node (lf 141303956283577) (lf 8117414153830718210074) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 18144022470681) (lf 139649520484396) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723839311925) (lf 7896161321232462676012) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838173) (lf 1112518862144634928) (lf 8657838173) (lf 8657838173)) (node (lf 2105473) (lf 8117414159328276348964) (lf 2105473) (lf 2105473)))) (node (node (node (lf 73733) (lf 3244321) (lf 73733) (lf 73733)) (node (lf 26940786647049) (lf 8855211858086892765208) (lf 26940786647049) (lf 26940786647049)) (node (lf 125358554317000) (lf 1144031966519083094) (lf 125358554317000) (lf 125358554317000)) (node (lf 13429788193594314408036) (lf 7674584199774221926408) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161240211) (lf 3244381) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488437388) (lf 1117002669220626460) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 693629112828510216) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011597390000) (lf 8191147079233580695564) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 51129237069837) (lf 1144050653250650179) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515671) (lf 1080973873006903336) (lf 1515671) (lf 1515671)) (node (lf 139103322218715) (lf 98416626024474) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816747) (lf 8707863086577828479002) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863954589) (lf 136352327729216) (lf 123705863954589) (lf 123705863954589)) (node (lf 103915996946589) (lf 8855473077860397006892) (lf 103915996946589) (lf 103915996946589)) (node (lf 123709890896033) (lf 114361222430790) (lf 123709890896033) (lf 123709890896033)) (node (lf 70926621089889) (lf 7674692308155511570480) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 4765048839) (lf 3309873) (lf 4765048839) (lf 4765048839)) (node (lf 828759099802173604) (lf 1008916277895102488) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1695949) (lf 8486466160781729382484) (lf 1695949) (lf 1695949)) (node (lf 139104127590573) (lf 8707709954294892953608) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429659287) (lf 3195245) (lf 14429659287) (lf 14429659287)) (node (lf 35737416622121) (lf 9372080982320913285148) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641372183) (lf 936823494652878856) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056371) (lf 8707800028486463782924) (lf 2056371) (lf 2056371))) (node (node (lf 121506572230797) (lf 138548666662936) (lf 121506572230797) (lf 121506572230797)) (node (lf 8120705081) (lf 8486511172588747358248) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 87968916750368) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658419772) (lf 8707655924293503942688) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11208532131) (lf 131955757547606) (lf 11208532131) (lf 11208532131)) (node (lf 12953575599) (lf 8855301945472603127860) (lf 12953575599) (lf 12953575599)) (node (lf 15772442787) (lf 1112511167710609488) (lf 15772442787) (lf 15772442787)) (node (lf 141304224555201) (lf 9445723854422925869104) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (node (lf 128655344107682) (lf 8412724187497681911832) (lf 128655344107682) (lf 128655344107682)) (node (lf 15906480269) (lf 9150666042126304673878) (lf 15906480269) (lf 15906480269)) (node (lf 8523472943) (lf 9445795890026731372552) (lf 8523472943) (lf 8523472943))) (node (node (lf 87971199107208) (lf 3539315) (lf 87971199107208) (lf 87971199107208)) (node (lf 106114751766697) (lf 8855211866882985787432) (lf 106114751766697) (lf 106114751766697)) (node (lf 1549304248956272724) (lf 806232303625043980) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16443547861) (lf 9445453626350655242266) (lf 16443547861) (lf 16443547861))) (node (node (lf 10551960982613777399830) (lf 117659019165736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685107355) (lf 9298275998224501112872) (lf 12685107355) (lf 12685107355)) (node (lf 9371954918371161194654) (lf 1112503468176310308) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445872513900345131228) (lf 9445669802431304302624) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88255274414894044026257412) (lf 139654889193596) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862567457) (lf 8265006138411358617658) (lf 70922862567457) (lf 70922862567457)) (node (lf 1099008066820260004) (lf 5903588682303826657288) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3547567) (lf 8707863105269526151228) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3326231) (lf 9445732885811436437596) (lf 548883)) (node (lf 11342766243) (lf 8264898033328603856920) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595545776) (lf 9150620994035402981440) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1621361844068057128) (lf 6051252706886319079432) (lf 1621361844068057128) (lf 1621361844068057128))) (node (node (lf 11678236806) (lf 3244369) (lf 11678236806) (lf 11678236806)) (node (lf 12684992653) (lf 8855193845887406506012) (lf 12684992653) (lf 12684992653)) (node (lf 8855446076609906966728) (lf 9298276032309361573990) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 70926084186161) (lf 6493992581253686394892) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 981886983952629915) (lf 16107044875) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447589) (lf 7896071247040891846696) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569883) (lf 1112510063635562508) (lf 14698569883) (lf 14698569883)) (node (lf 136905708437688) (lf 936833390257684506) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 53328528793625) (lf 123157382692916) (lf 53328528793625) (lf 53328528793625)) (node (lf 95509714830349899919622172) (lf 8265105209906579554348) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010313249) (lf 936852081955274803) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841345) (lf 990882084149575716) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 303109) (lf 3195173) (lf 303109) (lf 303109)) (node (lf 31339370061833) (lf 7822230218754297856024) (lf 31339370061833) (lf 31339370061833)) (node (lf 125358554316932) (lf 1035953272043389028) (lf 125358554316932) (lf 125358554316932)) (node (lf 13429788193594314358828) (lf 9445471630853560107016) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5704687645) (lf 3162463) (lf 5704687645) (lf 5704687645)) (node (lf 1360121175547961382) (lf 9371909845535072895004) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 696403) (lf 806232303356608520) (lf 696403) (lf 696403)) (node (lf 111830139851395718072385586) (lf 7674692288364302270476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6241394717) (lf 94568200896536) (lf 6241394717) (lf 6241394717)) (node (lf 1466519) (lf 7896161319033439420456) (lf 1466519) (lf 1466519)) (node (lf 139103322218709) (lf 990890334647713818) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846119099) (lf 6936714450018637217824) (lf 16846119099) (lf 16846119099))) (node (node (lf 106113677893785) (lf 15034024032) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401697948) (lf 9150666019036560490540) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1013431976714698912) (lf 135804450734150) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 116061638510497148659695712) (lf 9445579739234849751088) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 1237127) (lf 3359031) (lf 1237127) (lf 1237127)) (node (lf 828759099802157192) (lf 1117002668952191000) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1925327) (lf 9150593983432754987092) (lf 1925327) (lf 1925327)) (node (lf 9298240007368015970476) (lf 999873890375745544) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14429708439) (lf 3342701) (lf 14429708439) (lf 14429708439)) (node (lf 62126769446953) (lf 9371720695450234617886) (lf 62126769446953) (lf 62126769446953)) (node (lf 135254360342678) (lf 990890333439754248) (lf 135254360342678) (lf 135254360342678)) (node (lf 9224480056518695862450) (lf 9445723834631716569100) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121508719763613) (lf 126454307012636) (lf 121508719763613) (lf 121508719763613)) (node (lf 16711622837) (lf 9371954888128416448552) (lf 16711622837) (lf 16711622837)) (node (lf 52232909938719) (lf 990890335050367008) (lf 52232909938719) (lf 52232909938719)) (node (lf 139105067180253) (lf 8117414157129253093408) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1859747) (lf 131956428636256) (lf 1859747) (lf 1859747)) (node (lf 12819325087) (lf 8486466143189543338036) (lf 12819325087) (lf 12819325087)) (node (lf 6778806309) (lf 1153057308252569680) (lf 6778806309) (lf 6778806309)) (node (lf 141303419248833) (lf 936852081955356732) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 7379454317793297612932) (lf 3522881) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055082509) (lf 9298167903037351002136) (lf 26941055082509) (lf 26941055082509)) (node (lf 663631) (lf 8855464099248444571744) (lf 663631) (lf 663631)) (node (lf 13503584177087937364014) (lf 6936669403027247153164) (lf 13503584177087937364014) (lf 13503584177087937364014))) (node (node (lf 101165808427144) (lf 3219847) (lf 101165808427144) (lf 101165808427144)) (node (lf 1080961229026328744) (lf 8264925063722461151272) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1794139) (lf 1112479277309526028) (lf 1794139) (lf 1794139)) (node (lf 991351) (lf 7674584209669826576410) (lf 991351) (lf 991351))) (node (node (lf 122606352326811) (lf 131952670539816) (lf 122606352326811) (lf 122606352326811)) (node (lf 16845856923) (lf 6862999537914772619308) (lf 16845856923) (lf 16845856923)) (node (lf 1843297) (lf 1112518861339328548) (lf 1843297) (lf 1843297)) (node (lf 9445872510601273245884) (lf 8707863089876363362336) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 125906229436579) (lf 7084252369413516525592) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268288241696) (lf 1035937878343729216) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 135255434215590) (lf 630578719320277000) (lf 135255434215590) (lf 135255434215590)) (node (lf 3227913) (lf 999913472794427462) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 9150341748868272947224) (lf 11745419427) (lf 11745419427)) (node (lf 9445602263833815416992) (lf 9298276011418640646208) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1007723) (lf 7674566185375712411656) (lf 1007723) (lf 1007723))) (node (node (lf 113261375897734) (lf 3195219) (lf 113261375897734) (lf 113261375897734)) (node (lf 97318390243469) (lf 7822284264148849655836) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670280) (lf 9372081028500401651824) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7583965233) (lf 8117306059743079727116) (lf 7583965233) (lf 7583965233))) (node (node (lf 2214830107) (lf 1008900880973979692) (lf 2214830107) (lf 2214830107)) (node (lf 1098981675520925874) (lf 8855301938875533361192) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725987057749) (lf 1112518859728715788) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 1153006175592693786) (lf 8389615675) (lf 8389615675))) (node (node (lf 53330676293657) (lf 123157785346106) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021045) (lf 9371909854331165917228) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010214945) (lf 1112510066856788028) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023743073) (lf 8117504231320823922724) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824421) (lf 9150395792063801491480) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399305) (lf 1117019164847833190) (lf 14027399305) (lf 14027399305)) (node (lf 139104127639781) (lf 8117360100739585015816) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10182981059645284696068) (lf 3318163) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 11879702695) (lf 9150593952646429409308) (lf 11879702695) (lf 11879702695)) (node (lf 14832804051) (lf 792708304630841352) (lf 14832804051) (lf 14832804051)) (node (lf 2007251) (lf 9445579719443640451084) (lf 2007251) (lf 2007251))) (node (node (lf 4093878285) (lf 105563317338136) (lf 4093878285) (lf 4093878285)) (node (lf 1368215) (lf 9150539916047970631720) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811344076) (lf 806234503990509600) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 68727732019261) (lf 8191093047033168429088) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 864779649745649816) (lf 17047289982) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592315) (lf 8486466139891008454702) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214430625952) (lf 135805524607046) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304358969585) (lf 1062946276331012144) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 9740061028098481635332) (lf 3359035) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12550774947) (lf 8265096191712208519192) (lf 12550774947) (lf 12550774947)) (node (lf 14832771277) (lf 9150593984532266614870) (lf 14832771277) (lf 14832771277)) (node (lf 8523751531) (lf 8191291192222633558024) (lf 8523751531) (lf 8523751531))) (node (node (lf 2214797321) (lf 3285391) (lf 2214797321) (lf 2214797321)) (node (lf 11216124835161333678124) (lf 6420241649148895789096) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5839167513) (lf 1112511162878771208) (lf 5839167513) (lf 5839167513)) (node (lf 8389566517) (lf 6051252716781923729434) (lf 8389566517) (lf 8389566517))) (node (node (lf 990895282853224602) (lf 131951999451166) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12416524441) (lf 9298185926231953539112) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664121374) (lf 1112518861070893088) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224719069) (lf 936836688792567840) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 55528894275619) (lf 131956697071716) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325151) (lf 8486511179185817124916) (lf 17114325151) (lf 17114325151)) (node (lf 64328745918501) (lf 1153042462899437660) (lf 64328745918501) (lf 64328745918501)) (node (lf 9482770506746634698944) (lf 1153024867290366012) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 221195) (lf 3227975) (lf 221195) (lf 221195)) (node (lf 59926672416781) (lf 8855473066865280729112) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966989007) (lf 9298194964217533874272) (lf 14966989007) (lf 14966989007)) (node (lf 8657969261) (lf 8191048000041778364428) (lf 8657969261) (lf 8657969261))) (node (node (lf 85232590831888008332066826) (lf 3539325) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466419) (lf 7084360464600666636328) (lf 1466419) (lf 1466419)) (node (lf 6241869851) (lf 1112485874379390988) (lf 6241869851) (lf 6241869851)) (node (lf 2040055) (lf 792718201510559770) (lf 2040055) (lf 2040055))) (node (node (lf 122608365609119) (lf 105564659515436) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738222026797) (lf 9297969755648862617644) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690051105) (lf 98418102419504) (lf 53332690051105) (lf 53332690051105)) (node (lf 115457138711704186634616894) (lf 792723699068698660) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905424130181) (lf 8264843990133075312664) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115691323553) (lf 8265105220901695832128) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040425) (lf 8707493781512778776584) (lf 6913040425) (lf 6913040425)) (node (lf 3178765) (lf 1062970465587003462) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p38967 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ee8bd8632a2fb11c4222917b0c663fe404c809d003a0ac481682df109623dc434839b05260c4c7cd517b919e23dc425917985be45de158809ca2a311c47b2913f22a209f4467809d11ee0ac44259060a2e3169c24e5107a20e45c47a981331d6945c609f81351d15441e2238445220e3f7475a827f2211441e23b844522e6441c1f5917102ce45dc7608ec70c66233c47b882d1096068416f82b101ce45d46fb5177a2e6441c1f58477088e11140438807100222fc47b88d5109e20b431982df03423fe415880e71cb245d60289026a2e345cc8b8486b91be21aa8b9c27d04f63b1a8b8c471088e111489d88f71096441c1f582df0562027c02891711bee442472c5171a27623dc425823b05c5441e223913f220e3a2a8b7c86f1011451e2239146a2db009404d516b823e45a622384432181459e14980909063237c418516588e2111478e8e0b0c660144467809b11ee0ac442582dea2c704e40918e78a2c323dc456515f81be06828aec22b00e1456e02b84d6a2b345048abc01d013145562cd8490a2a714242b85151a29238728a7c59f0921453609e8526a29700b4899513b88e244ec8a4c0510131451e09c8086a28b145408a5143901221bc44e8490a27b1114801913d1fb545062368155011544fe2228f651ea644f613e8632a277200446784450c6639647639139805a021289bc49105c644d687c889aa267111488651318e0a1c042ba512f8e0a1c042b5512d83120f7404f512b83a200a2894c3350da617da893c0ff224b0034031512382ae0722890c02d00c5447e1b78116a23b05f40c28ee4a237166c7b05119824243c405290ba903f237c40f511783a209c288ac17d0ae1444e1189068a2230a44887c1d1041142fe46688d511ea22fc40c8807217d443687f8084a2171d341438145221318cc883d02f010d44163199103a1ce22ca201c40308220d12880c30d061600a287fd02f0c653dc62c6859b1ee143f62c68ed2a0cf00b411d9066a1f71cec31950f9917e213a87bc17d0ad943d644e88b50912110c2925017a1ea43dc2c0858d202d43de87a900d0af2404287ac5830b32163c80450f388de024282bc46b20ad43c603e80330266020a877c07500e60d7c07850ed82f205ec1a250eb807a10ca874c033011240bc31850e7917e2352872c469012115ce1af80f48adf15cc22a856ea1c7115c22c856ca1c3034c26a50a18e020f6485047898e021e2286fc36104a943761838355063d436e743812f1e9543662d285449123224422650d7810a435624490d3901221bc44e50d19006018c867c8f10fed408e37f90228e331bfc38c50cd896a14fa865c8f7119d1c561b18714a1930f4c3e1841ca18f04ec781436b86060daa862c33b0839430e0dd841aa183029407f50bf8106001407f50bda07e233285dc0ff217340c43ff4901894e135a43bc87710f223fa429c8f310a5217e480885ea16f04bc70147138dfe1c4a85ac6ff0e2942ce37486450edd42ae37490aa90ab050c73e47ef8fde2152858c7010e4e1e12836c70320d91fb63f6886106d10c8e1838322a15f0c1c1a8831ea15b191c10550ab8c8a1dc2854c12b1ce1429e0d18801214b23dc41650a38fde21da472c6ff0dce0d5c38947f18fe2239435b50a18e661e22112c2250bf1427e3788320a13b1c041ee878a863b0c1c18e4321860e0c8284dc71f06d30c0c1b450998e4e1e1a84bc625212b07441355091819203ca83aca3109ce289a408c8df10211dde287811486370c1c18d47738eee1aec3b94b218dfe1b8c5304b178dd21dd458ac6cb0bdd215e37f909087f71bac3ba43c187820fec193885710e1173637f907484431c0c11085cd0bed107e5908b1709ba2c5207bc6bb0d9a130a077c0f7065e03ba20dc41f0656106a849cb2516321e6c590509186c21b9438b508f982632143d88c88a11b0cac19c8252a117306464d8797193942260aa90878082022a842c35f04a9420e01f902c881f0d6c0d880f48803103c2008344919718443f5c7eb11954206155846f007e0232811c35d0e31216e020902290870c9c42188f310b541f637f907ca0ff0104234808ca0fb0d8438c507b86b20d7c0e35079919e23dc4634907853e0232422c90711c6211212bc21d0bf10946128832d04ad29861b0871694bf297c5308a6909b629d283bc3630e3141d61b18716a0e741c45a48b5309b62cfa838d0711682137459c507189c2139c59b4a5f94ba298c26e8a5e94bb13842738a5ca0df0894836c5c50bed41ae3718710a0d300d413b9067810a419616e9063900223dc425506184760b7282fc80520bb237c458505b8dd21b5a82cc031046a018a82bc62508b54156352849c907b22fc41e50538902126a828c47f0b7140ae01a902b010b01f4042504f845e413602580628e2b1b8438a504b853640b2824c4812089411e146902ca08b0af404d504380ea01cc820c35f049d40fe47a887aa07b23dc3fa503b8d0618c281cc32710a2215e4808856a06f037c0d150358be62e2a819c0e9068940c647a8818a05f235445f8806a05b118c046502b83da200c814c8f11071409e240809a89431774318449f893e113c250502587b21ccc1bc41ff83e607fc014502388d210ca810c35b036e03c280fd01f192218245b2501f8bf617fc5b5501d8bf6311280dc21d0bed0fd61a4837d07e9) (ReplayFast.packedGroup 6 0x44c42b6915b013146368b988390e7621242d0845f0a1214fc2a2811d08e2111c8c88f651d8e0fac0438807117e213c16f82b1231a36fc28485a10ada027c8adc4a722b5464641c873b1092168422f85090a8a46348c851a983a2082a8cec62708b5464641c874522e621242d0845f0e7614242a2853f08e215b48ce914923212a963148aa4a323129c2388509226212d408e815b23220fac223844505620b7c425884d11ee23c44678801101a1fdc31880870ba637dc06f802f0176030c050800d061e0c4c08d805f1d3608ac0e8825b040d467623885a10a1215b425385712262117c6a68f670f0213048afc45b154b189c36b484990721cec8af84771ff2467413e87451092441a207ca03081e2a920d0c0df22d206848bcc81911ea20aa424cffb0b4611b4284854502aa3d7c1f5814f1e2e047429f84b508e245e40b39169103223d4424882b05be068415880df2346394a8bcc14f1e2e02940aa8f5f023a452472980df005e02ec40788f1109a45e28d3c02504d146967fe874d2005468e028809aa1b3142486c51a1913a20ce437883292031c14480515f9072457c23b919ca33f1d143a38ffea33b3fe43a68ff4a3373b1c3a68ec2a32f0fac0d3515f9072457c2329197220d466678d8087100e1ffc45f88f5109e20642388447088602948b4810302ce0d941c082df056209c4012809ea32b1cec22384430a8a14fc08e814b096a021c8ca8f1aa32f45cc39d8447088614242d285450a7e04740a584b508ee3b0478b8087232b00cc05287ff100623d44788819101e040c1c380c0a32702840605191a2b6027a8afd17308e211dc7608f5f228e04e41f58807100222fc47b884f105a0b7c1588f5f01360274028816722be394a8c7c02504e1441e23b9106a31b06140ad518b823a04ac0458f0b003e05dc8a2518988be16bc24c518386ca09ba8bfc515022d45f60eb8270a2f71af43658774a2cf10fc24c5165888e11146fb8e59221639528aec03f22cd45460e88268a27f161407381a8a27b07441025125828e4494045486991ee21a2860cb1306fa2c2285fc35b082922c62be8526907311dc2388839217e43047eb846311620474045801d227a0262458d0c1107242fc23b8fd71fba22c489ec17d224d22c623884450886456404c8fd9003a40b4139863311a6237c458913ca18320e485f847708e2430408e913f08c6022c00e809902fa05cc094847d1e3544fe89f817302523c5a89fc11d22b202647fa8023003a04c40458f17224b114408a50c1907243040be9151107242fc23b91812182059c0be8173220e118c23888cf11ee212c89280510072026c04582b10356457416e512588fa233c47b87f5119a23d440c844708863c6c72b914b01fe0014892510788fa3fda860c477217e460441c84712292456404c809d008a0ac4860913f22a2110c46788d311ee237c42588b105be0fb488385770b66149c8005107919e23dc42582df07c2071c06d9106a29708ec72b513f907242fc238809908ee430404e82b1008a45648a49181088a16a48be83e1038e036c88386331cb200bc03087f7047623c442682dca20f110c46788d311ee237c3fa88b1220e395489ec4bb0a51441e0178060a18311c48ac91492302111c22284431ff244fc7298ff50c660f8446688d111a623d447888df1032203c45885270aee07140e3814701b63c5c052802f02060df405c50bfa17e3f7475a827f006644ca85fc83908ee42fc08e90c1220e05cc89dc47d1d8a04b478d5107907211dc8b990bf023a441c860d17308e205f489d914911ee212c86085a9013a071415883e105bd43067fc8ec12296394a85fc839218244f40b3817308fa42fa89ed0c122e6441a85fc447088644f476290bf1e35441e238914908fa400c762914b1cad430641c847722e643042388447088a05f42d4913b013202748a488f7008a0ac43fa884b05be0b741f081c701b6441c31988d5117e201c043823b1bed441e7638e59005a018241cc839220e449e23e8fdaa20f20e488381352211441e23b9107230220e489383eb2306059c8bd916522fd461e00f8118a2ff20b442581a105be0ac4813805108fa037c72b517b87d646042228ff71ff218cc46788f7105a16140d3516591ee233c8a8c47d227944fe8c08471088a45ec7fc51279072442623e8f62a183111c2228ff922123b0241cc47708e2441c41c811d21823d4c7eb84630116007408f8099030a3c2a860c839218204a409a911ca18320e409a91509073441c23b90c11fba3f5c41c906184e609e48418f8a9073441c23b90c11fae11c441c8f0b030a45fa41cc44521823f7431988d111e220e446788f71096233447a8819220e11dc7eb8471088e110c830816701fe005400291851f1608c42ee81eca0c3452404e8e4705624182860d10708ee11148c0918302ce061489f83eb2182459478e8633119e23dc416915ea1830fac23b9181088e111422190c10c663fe48c28f9b224e39640288039204e40b4158825905be212c47b881b01fe02840145127888e110c018822f05c6212c42688f711e2206c3fb9126a30b0a4c84150c1888e110c860513fa306059c2238443227e4474860c8cd11ea2064860518388ee441c8c0915107d645f28c0c27304ea09f47cd90831ff145f623b917ca2ff145404c809d0046007408d825b2059)) (q (ReplayFast.packedGroup 6 0xffc174834500ae025a90ec1271e194866396826e90f7014c90c407b90f623d43f9807aa437119408e84c509923f8c28485a521b215043758771024e1c9c78681770add482e03e920aa43301541a252178c3619d290ac5f30c1d484e21085f308794846017807aa41f11b40aa920d8072022a905c02d24151ff643787fca1131194844520b81062026404886f113a122a904d06b0e161aa4622520782961dda03dc0e500c101e603c801d00f548163748770a407117c2d6849ca4031d3429351ff809644828fec0e70b2206a28fdc04b2261083e23d8fd6840f083c0108206a3f312a428d51f783020d128fac50b0dad441e23d9106a3e7440c31a485d864e21e442e481b91ee206a8f8c359082945f6313917ca14b0d1402c82c3013d22b685288aca3df20b40d451ed80ce11ec34184771ff147ae22e8430a3ab14540c291d4a3d347a47448e77024a3ae28f4d1e9024204ec78751e99eae04bc77151e7847646aa8f2c7f523c723dc40051e183f609428efc3f30e8626c28eec02f2099476e0179130a3b3010c2194839805a20e2812c3092049475e2848540a3ab04548e9c023013147463988788a39f1d343194b7396de2d543cd8b72a39b12ec05d51cb858a0d128e4c45d0939471e3fa8060a38b1c1402b84d8a387037c3fb8a2e86f30c241eb8378a383099c22d51bfa37e04e4091813d1cf946fe8df8145026239c28dfce8f025a3ba28dec3eb135946ee3a689b0a373461412851b7936626a43cd89aea34b165c293519f86120de226bc70509ad464612e845aa31b056c2a2518b87d60b7a898c0e700c1449e31486d680cf11ec0335061852641fa81ec29311cf074413748cf827e050c765483984764132414c8e70d6d173e04f80230235111e46188288343174c318406788e220e40338fdd1b2a364c0d084470b9e3f643a18fdf0b66233c75a8463097611f47ed817d2316452404c8e4700460074022805900ae00bc11d912508063c2c0e380a501b64632467c27f224e11c40be9149013a44c472345cf888e068403388390e7616bc22f847108fa3f6c28491910a7d111e0d080671fba20e47a985cf1fb21d0c7ef84471d6a3f6483088cf0b4e449a467c46308e204dc24c8041087e391c11d80e70b2246ac81e88ce888f09fc22348d589761492223c4451ea604ec2238087100e22fc46a8631101221bc45a85d3088611742ee8f8b008610dc25a85910a4943be06590ee8b9f019c41c873b1fba06842e79126a337039c8d551698b0a40da2e7c45f1ea611c42d085090a8a14fc08e85cf029e1264785915b014a059c8b4881911ea202c25a843f1c8e038401780ba8b9f168422f85090a8a04747a98447088a3ad413f8087100e200445f88f711aa20b431885cf1fbe46661f9859d01c206a22e7c5a108be142429f854508e2130425f815b0bba06147c580430b9d460629291611129233e2228443119e22b43188525228f174c427c4b5086d212646788f71129068603384771fad019e41c81a1233e2124033884f200e169c23e91a4909f212441c81a100ce467c3a690010b4e451a3fbc35b082a0cec079406790720684424848508e2213c231918109321fdc7ff847d2006010421f808b1cb2047411d80671eca05f40a380991e3a011425d802f01ca02948c6c065017645963fa880d91ee20328b1c16701311fde242918108c611c43a6847d234a010421f808b1caa047411d80671ec205f40a38099013a3c6402282b1005e039405280650fea1fdc47b88f1101a213405c838f05b5019e1f580e700cd213e41c81a11092213c8cd917308e2117424c843f1cb200b4042823b20ce200415888f701361fd48a5c04500c5213e41c81a10e9a213c8a3c47d1ff9213e41c81a10e9a466c8b9884908e2213c7b0817d2292027472a91318562419a427c45d22e611141f59147100e22fc46a884f0c620b8c2e9823b22ca10fc8755109867610520d0d1090342212441c82c7229616bc2d6841b226216b42d7845f0e8a3d9c07083eb0082022c29c8431092a10fc0778a48a2974424424848523020684238845f0932422421f847d1ec6395c1f580e50476019e017806705c61fdc478884ca21344240d0913188fa400a884d1730342212441c8471088e1d1488485770b5e16b47b38ec9200a0fac09c8087100223dc41681a7227e059c8a48e5aa21320e48b981a110921cec898910907d6111c8a584590a1e458c23e91991d89452e22f8447088a151408e847d1d8a021c87488070ba6177445f8f99109e010c1718433047610fc72b513b81c2201441881a8a26344c428784712312111c89d843f231a11f47628e57229602240728803219e019a8dac043086d44c622f847d226146560b3809ca263465476245cfa26215b426b80d30b9d46ce07080baa36315ac38280d709ad173e898856d0ae2135c3c0833701b21b5c22d85cf00514636019802f1bed203e478880ea23b28cc1c38a40834311c442485a10a1220e439d845f0a7e463424c915b030e059c24e8545029e464408e82c7223a0fac25f843f01de1aac0d08ccd09ae03848d841a188e2068406f8d31127e135c3e1856aa36315ac3e1893ea23b059c2389191223a45a440c88f50fe610fc70e91af847646b607291ab805e019a8c6c471109220e439d85a108be142429f918d232314242d0817d22b7) (q (ReplayFast.packedGroup 6 0x170e43789048b8309cc83f41cd9112083c0e6423787ee218443941cd9fca170c0e68fe1046e059c0b98f0d025e17043ff80868b8709fc9048fae8b8307347f0812f1fca01f430d90e8846f07347f08fe5248a3ebc13f915b1fca07347f0880721ce1ffc9228faf04fe01f40c6861b0c6618c43a1873d0e92170c8a48e490ffe201c47090f922de365c6cd9243056219d433982dd05be3f5c2e08237078a10841fb87e710ea13ec43745c389063f8c7eb84f90b85491603e9209248a456a924c455248f0af404e52458c3645bc15e9243813a120c7eb8fe3084213e44485209850a3e344619208a483219c484523f8c6648f62258526a477008413552378bca17b436b50a3a1461ada8eac0e911dd463e4708672a1d340c427f90e901fd456e0a08086a23340c427f810321d3005c3f350bb89fe4076052810295bb10f452ec67312432384441491b8d6e219c1b4490f805a020a0e6c20f039923f628088de91f70af417d41cd91120732478c27f2271206613f88f4839b23c40e681db82e6076c786455788ae09aa0e6c819058e23c40e68fe500fa367447d85b10b4a3f9c7f18557227239248a4805108aa025c3578fd70562186c3bd8421244a19d446d88350a023c343bb811721c24284639455791f616942d8857710320b1c0e687ff1fc63f9c7f2807d1b3a1abc30d877b11fa3c343bb850f022e4384850892d15ba31cc2ab87e691fb1ffc447916f0a0222442af891b125a03ec850892091f723c447a881911e207347f2880721ce45bc28e807d031a186c31986310e761b7447e82b111f61ddc28780230a8a113c04f48fd91c243e416f82dd0cea0f141a587970e360fdc43bc8770ea123ee78682b111f63f8c280889108423f5a47dc509090615c486c809f204a114c8c748f7a3c623d6019808491e7132421d48ef8486092c1a248898cfa3f920e6cfe50cfa073447780671f5d073608e8fe5006623c404487ff02963c3403e81cd03b645242418fe31fae140430d85c388421f9a10ac61b11c5084623290ea839b23bc7d78fe511e207347eb41db82ce05f446f85011fc5073608e8e4902963c346cb8d9b0c3600cc044880721f201f402587ff014a10843f282111006433c47181cd03b6018a0e6c0330112201c873916f00fa18cc47188910dba170c38e8503039a2222108c21504220b72477c2c711dd23c67f2827f11df083c40c48ed857a027a475c48322b523a603f911891c701f487448df806642ea46cc47324152326239848a91870a2491b48bf89da29721b3c30306cd1dfe37c877e81fb01fc07e410380fe040a080c07f020110e62108438887b108421e488b8bfa407207fc07f01fd0c5618083148877108421d43f5877e0fd2041c07d0105021e03e8086811301f4044487989064752433c87910cd211e43c884690df23cc44540c790de031a41fc86f107d208e4378822902b21bc40a44a591ee129241ac8f71069006e47b801a906f23dc41b45079186141a0e6c8e3039920a647e8828916f23f447d486191fa2182454c8bf121d21b645f886c914f237c453488791e2221a3f4c8f10fd1229647888c8914323c4452487f91e221fa3f3c8f50fcd1f9647a87e4913f23d446c488f91ea22da35bc8ef0d6d223647686b6911723a435b488991d61ada283c8a90a0d129644f84a4910f2284252444d911a113242cc88b089920d6444844c902f223c22647e7910e1132193c859064d073641a81cc818f205c063401b8fce006a3f4c7e900351f963f2801a8e2b1bfc38a51298fa6408a870c4af21c142663809098844b1c0c11250778dfe41da835c6ff20d5298637f8a60a0df1c0c83742578e06095a3c2c7010f091e36380878c8f0f1c043c347178dfe1c5a388c6ff0e211e2e380878a81630c34058431f860e0c7a2fac7030be9406e381901a8bef1c0c2fb45f98e0617e2269c70509a5135638284d489b31c1426c46c98d9244a291cc4812291425e14a9096a46f0af40b9809d08ae425240cc8191fad22f646f88bca17701f409380a52176022291ac289212948ce1448208a38f0214400c80111ee471a918c04308ca1304917c5ed086d48b63bd8c9ca3eb14348fa522b8e16279a46ec5c9005120667d78d9d1b32422475b88dd00a2206408e81271e1a05cc3bb8097003e02ac16082bf068a03ac1258070903348ac40c8d9d1b3205cc287811707fe1ddc2d885a5015e43847f38fe3214213243bd8ab6a43f092c12190ed243e06fa40ccfe52112206475b522b9fca422475b814b10333c34028921b1f1a0a142ee807d006602243ff88f510320294874844b057a03fc0b38096a4471324226843b111223dc43e5221889e11542a043ff82e61ddc0e2802301560ffc2068097243b0afc1a248e1917e2382904c273241123767f290891d6e237420985b1244204740e28173243948868448eb70b62104c9119229245607140b99220a457052c910522988ca489e2208432a44301f42e9922124370a24904c2bd03a209a484a84570c520de404e48dd9fce39240258fe521123adc2109209023a486c21d887f11e2237490e81730eee008c04c809709060ac47f1861b0ef619d2912c4c509923f8c87bc4830a12169487b52219f1a0a1491052099fce11947f290891d6e36749118441241210ca911c07d00863e3414285dd2443186c874521fa1da) (ReplayFast.packedGroup 6 0x45e68bc81a2a5d33adc03d8f551fc204ec0b292e8a5d7009410552e9822a02848d9c4bb23654b9e05280baa5cb03bc4a0523383a248ca971c0df12654b8611a904ca5bf1fd496ed1e321e1031603d90f11ea902ce14d90e480f70314059807b08de4b740208090a5bb031414d807aa5b711bc155803f01214b6623782a5011d4b5e4088804a5ab09dc04242e983ae17420edc4c925a501ee03d81db01d22a4c02882e91fc600f403a8fd709b2095c90fc4c91f5f17cc61441db80f601441748eb7016636646ce807300f200ec7c6921f1f5e09dc0ed8097037e0864968c359049d4b0e15c826aa53f1cb41bc522580522d2625584c285d301ec5498fe31d6e0ba47f08fd702822b9e25d831e952705f4266c48322910c7e2649209258a4b4a174c0c508d60ba47d7807b1d6e02cc01e8fd7244a133403780eb01d20c7c7c6827704624a7c21484c1120217345738b4315262d2430381270e162d1c7868fe70c96143c960c5b10a890c7e01e85eb24620c7c8d444cd9b3a3664059807b05d200f40288071099a3e341158fd7244a3ebc75b929f096a12fc34485f325a6220c44087eb114e1854960870b038207247f3817b02f205cc208834501620754014529f84ee3f5c062846b016610dc96185e108aa17d42a386450c9e1a24427c5f3175d13360288241049243b404b81bf03820f3c2d8841685d3213c7f08eb7016601ec6cc8d9d028200cc01e84bb05d23f5c06d842108f6133494f800d101602ea427c07b016636646ce8eb7007a0ba47eb80db00de489496892d3096a10a442752d388f617cc21c484f818a11ac01980b31b32367443e8881101a229c4278f0d014a049c05d52d1818a11ac0598437258611542a08547037a191432782fc85d30144038824b048643b404b82e9037d4b3e8f18084a59b188c31086d6a57311ac95c52cb8e1648b2964c6f106454b1e18780bea58b21fc45752c3818a119c0598d991b3a4a9421b52c18aee16c4277870b1fcd4afe162809ea57b47d436b862325394aee41a88b8a53b119c22d44cd884202cc266807d08f617cc21e887d10364a7441a52b98caa19643b086b0a56f1a1438587b6a56b14641bb8118a5670a3c32a52b188ce17ac8ec52a984ee08bc95452af852a0822956d13923ca4482955c625051e09aa954d139254f200c86791aca54b119c2f085e7085247d42a3863f08b54a8e28b86d680f701ec75b52a1a3ca021294fc0b3099a01f4818929d0fcd213e28783ff02e604542bb801f109e13c2914d22910714a7605984cd018a186414782bd04da09ac1b28025012e059c0b98f0d025e040294dc1671123049c448407b9c923f5c23d807b1fc22006025802d02820394400808280f7012c016922500f610ea94cd1e5010548a68f291389197010c2f592288167031405988cb252f11bc01c929585360232949c8b90ab94a26219843108b617842f384a90a261b5a465c0c524da3e34059803d1d6e36646ce928911963eba948c2c3049d232e7eb847b016600d401e80c508ce232c08e86890be608c404488070ffe20143f5903f20ba185430884390e16138426e85d3244a13247f384371fc23f8c2d5852502fa13dc475528980a20af49448096a51f13244da526d852a49b2946c87d2517478c044528980a206ac0bd817911de01c2943c46b0ec21942059c0c501664a1614d907ea5070d4c940c6f3063d49f6152907e816739240628eb701660a3c14a8faf1f1a49f47eb527f87c2071a93ec8cb023a00b40448803219e08bc8ff527b8ffe022293cc0430bd610da393c7e30fc21c9c3c6527787b21ccc3c650d185620b72059c0c524da3e347248eb7005a232c08e8fd7009602cc7d7822f21a20222059c0c524da3e3431280b303960af413540b39fae02cc72452758132015c1a240b3846a012c210802d00fa232c93a81e908f617cc21e887d110a006c3fe80b300c949d6465811d2052200c04448cb8b82232a939c81f089949c615e909691973adc139811d018a119c9388f8d04ee3ebc31282bd04da09ac1b28025012e059c0d6817d02e60de417c82f51fc63c343968fd70cf608ac28086590be604042e988cb104149c6062926f84e649b602185eb0c4a074492e820d041249ae1a9831ea4d313fc081526789f21492819c0eb2065482627c9208a4cb45bc041526387aa467a930c55d24bf22f4440525d88ce179c32c86eb086d078e30a81e30c1d496e43e91e30105083e81f87f2818b083c0625259895602c292bc0a5025603fa92ac73706f1494e1a2925181a20354014524f8e7618d2926c5dd0c21492e8cf917ca48b10c4921c6ef0bdd48262bc8524a28f00dc0f891470181421e135826d03960d943f4881d0205366e2648a389b2f00c411780629123029407f488789921fcc81f843a839b228445740c59fca03143418faf039a218475b40c5839a3adc44481cd1d6e031443944cd89fe13e478688791fc5031690481cd1d6e3f5c2108fe5210e3f8430d818d028e3c3403f84ff014a2244411810301fe186c7eb84210fce233431885d30c661d2439e83c71122205442c8d971b3611a483f8041086e12d41b4829310c621947c68447006e176405d886f018a221c266816ca41307342e08eb6a10f07348448eb6920b22ac2924889823a21ca43ac87b00e121ce234908690c30a3483f46758efe)))) (q (q (ReplayFast.packedGroup 6 0x5dc2b6525789fe495a9e4c29b278f189413753c5897648229e1c17301314f060b99238a77f434c24653bd88a611441b793bb82324ee6013826ea76f22548f193b58066050404153b3809610ea9d8c07300ea032c47753af86de0462152c46f0549196e3c5878506561aec38946538ca6114c32d421f8052440410f83448e571ca4395845aa75b0074012820ca75705ec04e53a988ca116a9d3cb2110ae10d23efc7e10fbe1b845305345806a17749a253a588be16bc24e43cd879a467a9d1c7bb27430f7484c539f8dda1cb48cf832b07aa425c18e43f78f2e0f141fb539d88ba43aa9cdc10706f14e669cc8b31165a17f45955399a732182c3028c36a73330fc2ff8c3aa72f1a6446448b189f222c29cac75726494e4e23b868709154d5e2109356a72317cc9c6538f80964e2e909868727154e3630887eb1105486e461921aa7174d4c464538987be1e329c3c27301114e1639d853e920f00fc483538388ae438c2b583df0f0d4e0634088c887ff052c1ff537f8a124d3a32ac4590ca94df60a5850f0a814dee0508776a6f345bc87a5377805a4dd609d8082a6e74d2c24453718a1e04629b7c12f09fe14929b6d05d0a454dae0198127014a020c3ff8803207e203c21d92ff09c602ea9b4c48302fa02629b3d20909f24c8a9afd1e326be225424453658a7e4d8e311862126c3130425f86d6a6bf012c3ff8803207e433c21d84e300c14d7607280baa6b71f9c44953598b2a122241fc83f11ad4d36348934ca6af484c30d8858a6ab224c243534d80624b84464934b8ffa227246cc473269a236294cc02d25314d0e3b0853ea59f11cc0169343259e4d2a9a9c87f112d4d468698082a697012c3fa887d26954d3e241856ca69b012c04187ff100640fc867934b887a180c8ff53498c6221244645347805a4d16318902f01094d0e016934191924cfe8698084a67b13fc41a40c58b46151203dc07b111203128c7d18f102d4cee0078062a673110442d53378e5a467a94ac46f25294cbe146932ea66b4874999c18701314cbe15e808d0136114c012826aa527144c9494fe38a2614449924fe1a1ce205a42cc87f10b13ade01c8eb69faf11b40a7808a9eab1d0c2cb852a9c93392405d4a078ef6281a786c5450a821bac39486d69c9300340304733814a4bca1ecc73307b21e1a03dc0c500f63d5423480411e1a3f8472484bb0116057c9968fe30afe4cbc7eb5331a206499a997c07b1eaa076c44080e10992229c278532d890606148a442a5854a0232995c16703454ca64538880a64f146428b93258bc2179c36b5323a0ba1132724cfd71c9201ec7aa931d809600bc898930d8fe64a9681f9212a52718a422d4f0d818a4c347868fd7254a01ec7aa80a52292059c98e8fe308f2140497985850992206c94950efa1de01ca98ec0c508d201040469191a34614248c852ff89b610ea786cfd7254a0314020846900f63d54724802f01be4c74786814f0a1e024422d91fb0ff220c497f8261022d4c76724807b1eaa3f5c06f802f018a010423480a523f61fd440680bb096a4c4e2208430a54b0314952930d9e1a4c160a78872a5ef053c0208469051a0242952d31d1fad4a262648c2a9d6f0a3404640c59d6e01ec7aa8133018940ee264855c9fcb45bc0444f8d81ae13626cec61b207536660289044920b10c437785c7097e449a062cd99018a2014418930d120936667eb807b1eaa120c7f18eb703b64b7443e490580f63c340ad93131fae4a9405292f700f63d546cc8d9d007a4c8c7f08f8d08ce12ec4828fe30c4a4a22482c4ff25e615fc81889049f1b3adc9898f8d006a3f941428089260a1ffa991d2f7007a029475b8f8d006a01ec7aa8465086212d407080bb101e200c06253139d6e01ec7aa848311d23f8a952c0a51d6e3e3401a807b1eaa4c749528fe101c24c4a990d3110a494a9695280c5818a3ada952c07b1eaa4bdc0708465007a029475b8f8d006a07646cc8d9d0ffe200c818880f25e602ec7f184b50a1210dc2a3845b254a171c98fc6e90bdd4c76052807b1eaa120c7f192f32637207443f81daa633142482b531788fa1f9a98ac1210a0205ac2ae88b91176206c43f80ff001a10ea90ec099243a026a989c4ff0976164429280bb2623205445a52e98c4a0a5495c4f8da5d23e32957c1d1255d472e16191caa61f137c0d1530b830e06241a2521d87b6487210ac693042912be25784d6a60b40c427f92f700a2458c92b52678afe499a974ceb700664c1475b8fe100f63d5409d8083100a41744188803101e164425d80e10a4a068c27b84ff02ce4ba478653059d6e01ec7aa813326094c1e05d800d24254c1675b80331fae4c149858805260e20c4986d2f700a201ec7aa80e125fe0262985c0831d6d4c26158809aa60f200c40787ff20623c3497b8465246200ec03d8f5502b6038405292f301763f8c25a85090a82151c21b845b0b461ca42f58770a60b3adc2418fe309924b4c43e9303a3c64c060198082a5ff01ec7aa8167030a068c2c28fe2a5f74bec8fd4887a3f6012c23c8886a5fb142429f52fb8fea4be68f1890e89a3134425952f79d6e3f5c03d8f551c924b7e01692df23f523a60b5850111d1219e43386b6a5eb0cac0c552f382d64bc628080fea53304cc94c9130a5df015c02c8344a42711ec90951f7830647da976d2cd08b5) (q (ReplayFast.packedGroup 6 0x5386a708802aa7f012c3ff903f11e5510e82e9442aa7b4d2c8d6553b80f654e62c69379a76a050425d9378aa6f189413552798d4a126a92ac46724f104460889254aa6b118c146808eaa671624244553188fe1272a97c4a709a554b622e8051247200f421f93d3036601ca98bc4f9262d54ae2ee8285006a0214a94c80721ce549e30d867d0c61549640390e71b39548e13b8088a9ab11fca6a552180a248e403981ab21dd10660d8841891e711e4479551f8b661272a8ec141027e392aa8dc78b21420f4c1dc51e9824e04ac76a51bfa37e47a286ec6f321b942d63e4835d216954660ab9510aa2f1b8438855158f2e1c6c3bf55138b4a070aa88c7650a891b9e391877e86430d4c37881fd06410d5e3738356aa1f03dc1fd435786ae1c5a18ec3570dce0c72a86c7630cad542e867805eaa134b5c04455078eda195aa82c0d9120144960b98147224a022c011844f0131540e0998088aa030d6c078506385c6418c04354ff8dca17320bfc78302fe15c2a7ec3a908351ee61f687470f7153ee08e88d4a07713e481d54f98276021aa7bc03b062e092410254f5852e507aa79c15929b553c62c6848ca5ab00d496a53af8a1e4ebaa77c7650d551dae3b586d6a9cb142423f94e4a9db0484041511f8a1e054488f54eb868a472c1b68268a9d3433c8d754e786de044aa72c5a10ae1538e13a947ea9c3433c90854df852e023aa6dc03f29b553762ca848c854f00fc153808ca9b70a9c04854d9826e40daa6bd34b092152a602594a8a9ab16a424c54a9a9522322a69c48302fa4562a68c3550635533e44b90cf2335533607081a2a997166c24354c9897613c2a63d4c1092153162f98b2ca987122ca60d2dd112952fe3bd89bea5c300c4970546f88f651ba52ec47b14ba51baa5ec59d13b152ee3bd8c88a97300ec91954b7982e1e8c63e54b58bea17e4365917d233a0ce428a919ea96717142fa54b180ca459405c54af841e0192a56c269004e0462a55d3b7091552a69a58062a94f122c9a59120a94b23249a591fea947232444b90cf23b5528601c902ca09b012c986904ca93f0144125824321da025a832d065010d448e2039122a93b11b40a7920c82e302ac0b88114a9370d4c18d549985224252a4bd3530875525682f80868bd30aa431294708bc717a42f186d6a927120c04c5491a77e4ed2a47c57b091d523620584070d6119562288654886b00f421a548b8e9a186c87f548986aa03ca9f6c47727d9521e34f8490a90b0dbc1365483852a239a8ecc45d23b14cbe23b848aa4770af491d808d003a00842ab809aa4770af4227845324764cbaa40c46f055a023aa3fc3eb05c551f602890ef247151ee2318906a4c3012c2649261087551e627f812501fd51de09e857f09f24802a3ac139011151ce2cc8488a8e307441b7826ea8df012c21e546d81de2952a35c27f0109511e1f99446a8d317842f391f50a7d44ce13f9132a5f700b409d92faa8cf039c4a041c78132071c02b80590805519606b84d4a8c7149c932d2651169518605784b2a8bf1bac26150b9a172020aa2ec7630ca54d0e28485a32685516e09d93dfa7be021aa2cc46b2685515e231920ca8ab11a421854538066020c86988c8a8a311fc26a544f830a046aa26c13f02663d6aa25c041086d2e465d284eb172151262ce85831eed511e2ce81a8a88b20c4a21c8990911435686a808293eb0c4c4fa441986b61062a20c33b065603d2a1fc01d25d550f623b9432a8770214a1cd1e3112a50de23b868d091550d62328436a867166c244543186fe2652a17c465285b00f421b542b85260232a14c13f284f0a04044542589020262a11c5370dd61dbaa10c56707be1e2aa0fc46d02b20242a0ec6990d2a3edaa0bd2372369315e62b8b310c022cb22a4c4750a9150160528033280a040a9f8c3131ac52e261848307282d2e0ea008eb097034fc47544b7f82ae0ee25bbcb7717122dfc1be8b8296ef2ddc5c0838716f12dde1c0838f16ed471e01691c6a83708ec11a8d64819b03340648028a833055c3b28542a82f055c2058765076d50561188b5aa8271a442455411903e2262a07c231062607c2a06c0d30051502e18581d723e950260e8803b0415501e0259210a80b207c4028088a8071bcc1904c4d989a3a9a7bec287050a3df2a00d4011f6a0a047c3540184f609dc7c953ff84ea3a8a9fec25900514fee372871692071d4445b8902986b4fec61a8a4f09c2295a61ac4e509c630d29fdcc27149a13b461647ef8fde1ada167c2cf04260f029fcc3290e2d4fde2c0848f88ea123a9fac23b046238d262fc27f04f209f474c48ff8fde23fa62bc60d0c0630fa629c45908a20244010826e94bf297c16f4c4d85063a5a52fc8f7109522fe52f88bf189a138c26f8c56989b314c2748c5e917f13ac45f84e518994fce9f993f51872182c62253f58c12183461d53f3965e2cc43038b2aa7e3132475753ef8d3e23229f6c68109194fae25d93e0a7d3186c23b87e6a7cf1a64246535ba6b612329f2c27f0d0618ca9f1c12f09fe03fa9f0c141276a4f7e82f8524a7bb435487845498b0212222a1c54308a215229edc46301154f662c68488a7af048413f808681ab03540658072a7ab01cc03a821920810a9601c82a4a7a7120424c53d18ef6157a9e7c35f04a543fe87f8088a79b101c17c53cb8a2a) (ReplayFast.packedGroup 6 0x51daaf4c07f09fe5374af3d3e9112557960a7850f0a8d578e30d9186abc304d40d4547786de0a4413453bd82d614042ae518780fe14049399566a20b51dc3a6910498a70a5c1b7814d277a314c8c38090abbf1dec60e55a580fe5692aeec36f0771576e786845a821b0f5c086818aabb30fcc17155d78ebe47d2aeac139034d574e028803b22015746160809d07a20be2ae7c1270266050477455cd860e0c2c10655cb8c022782ae4c139028a3da2999c0572665571e27f812f0a4d571672d85871cad570e20383bcab83114422c8656a43b016490e55bf85820272adec173022d56ee0a0813f1ead56e623b9472ab6f0b040bd8096ab6b13fc27c8e108b2715ec2c98e6cab670a8c3b68652a67f4cfc24552b38c4a4acaad8c13b24cd56be235865108b214fa9e8c44f27a156b623b8687090d56ae23d93b2ab533834ab38e5eab4f11d4ad2c5010fcd568e10393ad05d6026aabdc2452af5568627f84f91e454cd624180512669567e31282bd04d9567631282bd2909566e18683090231566679e812f1dbd03f608180fd0a0205b245bc6250ca1210645b8840ab2f17cc3bd84c918d95426a8480c0ab2b052c0b991d30eed564e0e89262ab230924038558f8be651ba951c5192545498e137926304d556360938082873f08341cf8658891f162424750e58c4a4392ac5c0270225562622884590cb1561e38584f4ab0b15dcac1d3bf01055606241817d013955fe2f98a5caafb120c04f557b862e081aabcc44f08ae196293ad0ed24e94c260229308aaef1c1406b8344aae70bdc17c835904a5547e235876d02ae4362a8dc12701f932562f986850ef63252202c40505f954562408d98aa0f032c078548b850e522aa07c037281d0b3e1a582cea62b11e498a511980fe4462874c07f21d153ce858951aa4c311e49305405824e501246cc02d11b14d161429344a21701f4885547588c6547a0bfc5ab02fd51c601694749efb09fc7be44a5884612926d4c2991b5116ee23785ba88330f4420c43c5878a5452373c3c90dcd50661489470a73f16c4a0c439f873e4e7a85dc12b217544b6241912ca90711b4a7954558c4a520aa28c04128a9512e234944a85d3189c174540386aa500a9fec0cf1201438638290e0a7a3115c32b49ef8ef627b44d987a913dd4ee62359506a73b11fc82a52698a1e052c2a251d58eda3afa8c4c4f90ab943961b793b9022542ae2be93d086070c1418192689fe3171480d4815902a22727f6c469120d3f9e02090e49fbf037c05c4f5d887e4e7278ac50d26493afe28781510a8d3946728807323aa01d2728c05500a640cc47780789b5705dc6d542bb85160db415d82689b5714540a481149b5318941b6826c8b770ab404640d5aa8639449fe8fe7007a10fc06a805124724da4877417589f24f8206ac0d51fda05d47f893c50b763afc06a8fed116a45bc9da41758b76050475f40d5a7fa3f9caa18e51007a10fc8f5845d01aa1154296849881ab4ff47f395431ca210fc9ce845d007a16ec75f8dab1b523f7c01180d5023a04cc0938f5d1e2a16bc855849f0a8a045c322817527621aaa06acff127fa3f9caa180d51ca13f7e7f893fd1fce550c728957301ab48e49fe8fe72a86394421f939d20d600f48f584bf2aee46242d780d528a23f7c61a84c903562aa2abbd3fd1fce550c7289575887e00f4a3e50ab8b5e42aaab9d3fd1fce550c728843f273a11742dd8ebf023a04cc0938f5d1e2a16bc08c90ab893e151439690aaaae3161426484790ab955762d0849caa43003c21d527988c249e2a7dd4dd21a653e29fed5431ca201449fe8f5d26d23fc423a85811fbe1224a1ec4c9112640fc96952a5a54a224aa0ec5f313c54ff62dd8ebf136f5304a1e45bb936e550c72885bb087e3f9a2ddc477283a22744198895103616ec78a95431ca24ff4a7d8fed08da483408e95671fe25484aadc59b29995486aa18e5102ce1332a7dd41d112a4ff40c6889d1066458424285bb1e2a550c72880390a3a049427f85950a4a12d423484370b7e41ac4ec84dd09d6272c0d18947019e059c26684d8a7fb4584aa18e51007255747f693fd0b763c54a2bc4ff29f621ca9fed5431ca200e49fe541daa86394401c848928664ff6aae858d1fd93fce2cd9486936f550c72880391fe6550c72893fd241e3fb403d858d136e2a4c2da53fdaa86394401c8f5d27fa01ec2cd89b70b7e11b4906853928a94ff6aa18e5100723fcea9094569f6f54cca0895668b77550c7288039265a44947f88f5d1f6e4834a2b846d08de01ec2dd8ff30b122184357941d13ad3edeaa18e511f6e452401c8051234604149fe907e9f6f550c7288039224a4cb422784810116023403d814f2ab616ec4308fb70d1a275c14d86aeaadf045422a8098a0ab118482a556d88ea15ec244553388ea54caab5c4f90a4d23e63f888f90ea155a6287845aa2c701148b15567823e1ccaab2c2ab0cb143d687a87fd102a3922ab1c8972ac3433c8f3555f823e4b9aaaed1411eb9556e0a781471fda16547ae46e58dca1c42aacd161219614942258630aaaf09444bb5555a0522132aa9c02d2aa30a14aa7c08523c62254aa6c4772825552e2f989b8907300b441c91e528d5552602592132a8f22143fe9210aa8b108427c84790fcd550eaa18fdf261b012c9865543a80e3f7aaa0c04b11e5))) (q (ReplayFast.packedGroup 6 0x45bc15e809723ee57d4b238e791d8a559c74555f5806a02240f696e1001e484a065c03d0c56014403880750cfa177415e809b012e5b6c238844f0906032ca8386a92e120cb419583550bf2062cb8a967b21ce226cad697132be95c562ee97151d1a3b0476685850be6132462d8c6317ae16dc3e5842906263afc03d57158bba19f430d80350c62233446b903f22de02240998f6b03b63d7ab89c035267d5c462328544ae1f17745d456e58bba5b92b86c037026a0c4c05c570b89923172b84c0cf09b15c1e203968c83df0c4c0f74405854610129eec59b27b92126424967aad573a4473896ab27ed5b3630888bb914a225a091c4c902d64ef42808123117222ec40d887f2d9a03fab82c49518b54cce241933299d7120c6cc4ce999d633a41a252ab857a4aaab81c77b18e55c065a28c670c1a31a2b7fc5f30e161a1464856fd903622e42af484f8d0e213a41dc81110755bee2af877b1d2a55c47644ba997522bac3028baaadf3049c78756f79e72076c79f568d857a5a32b64c1412d915ab60b996acadeb104c2d881c8ade71dec4ee56f19aba357c1a256ef8c461e1a17ec2a305f95bb64708670ad6b0a8c35196b4add7032c0c556e98aaa4b4aa8dc0a52a351066099868728a50d6e139826d07ae5aa491a82f705ea01c41ad80cb03160d14a4284190d4635dc1408da68aaf366415e855685fb1a8c17e56d1ada235bab73c76d2cf15b9614296e38c3619f4471476b854654dc6d4802127611d6e3ad876aadc304cc0938ee4adbf0a2c13556dd8a1e056ab6dc051012e0becb6cc0cb2a014e762d3939ca16f42dc09d81211c1d315e62b8c45187a181459756d7827e049c70455878b32561ab6ac58f2b0d36ae0508daa847f091411f8344ada713fc29456d1850201eab67c33f065a03c2b66c00d11e5088e10f8223068901760f4800d00ba02e2a56c36f29595b2e1b7811aad9304fc7f556c7827e393a90cc167223d42d690c92628e2b1c5485a81c8ad8b0a3c32b52b38d4a4acab61c74711614ace23092b298c313242c1877b18c14d7e239935ea8bb0a8ca2e56c188b2151a8ebc5a123ad50ce04191e3112a50cab5fc76d08d6196285bd0b71c415af61b180f0ad770d8ca8342fd88120bf2b5cc30706160812b45c2bd2d154ebe0a893aea4071a9c901555d88be5572b5bd4771dcd54ce2d1937ea9835304a9956b588120be2b59d4c12a99453e34a914ead631de48db879d0f462762b09c6b90d861c04b0956af82e6046ab56c149037d5aaead28892ad530c2418582708fbf05140968f208e4f1c9c3ef8a610d761e32a53c22b294d5a9e3a29682aaf70a74abd56a5857a0bdab51c2bd24695a8615e9580ad3f486c20382bd05e95a763a19682ac1b5834403569ba0ba14a2a5cc24729710ae611f82b905e95a6630d867f0c5d5a5e2d7845f0a895a5630d867d0c5d5a4e09f807aad231254354568f8896148ab46c28b05e95a2e14482f6ad1319fc30d96878e8a4432b42c473090d5a0e33f961aa467174c91947e18dfe1c043f0568182ee05241b7917eacff072406581c4acfb186c3408632acf7186c3408630a5474a8c08d548b828a522aaf5c12102d657aa8d2c74323491be637c86fb0ce159e628781510a89449e138917d224d4bf622f85a125f959de0908ef0a4f7049cad2927aace7113c22a8483244259cc2a3530f89b64c3ab3ac57f2ad541a61589068ace71d942de56718296143cade566f82821d0c87f566d8476413285cc12121724bcab35c3f3035159a60e98028accf143c08d52f382424bca283c0a7014a141ab32c1271dfd598e0ab8542acbf597ca1b566184ee3e6ab2fd0d325a95976314826aacb7049c709965582e65952ab7c80911e94496ab79124ab4b11f4ad2565981ca04ac05d5657890605f404f5655a8320dbc0a48459022d594e8818636aadf007400f8173028e55bab28c58d2c224d56340847726a9593e9a988f2ac9b17cc7dd564b8e0a1c042b7564984fa1d3431b56478be61842b22c173223d590e3a681310a4d590626290f6ac7f05cc903563d912e4fdab1dc3bd04b60edab1cc8490c6d58de30d9316ac6b0fb47b748ad8e9a22b2b19c81b25e51fb63f68326ac630d94081562f8c3611ec3f355e18c3611ec41a527381c2578287dce5f1c1a49ccad4488d87a61e2a048c46d029e143c04890fb0a8d141e283888cac5b0ba436b562ba6e647eab14c1670abd43ee13990faa6774cec0f45627862607a2b12c00b262d51fe34c827d28fd588e0cd8a96ac43048c0d4561180fe5842062c5090189587e0b38100ac3b09f43a6961b8c3618ca887c03f0526443ab0cc5a30a7d585e13e874d247f04f491f54cfa99e50dab0ac1d105220c5c10656138eea1f6ab08c4ff27d1579eaf38486ac1f29f464784e518c958368738636ac170f441d48414ac1302ac0145607860e0c2c105560588e611d47de5603807257fab00c687283957fe236942aabfb09241208344abf713249de55f981960d128c5c27d231557de04d8457090600a41388097021b0344086519782d6465aafac48b08ea166c74855f3830a447a8cbc123232d57c61ee83cf0fb9473e13e91cea3a7120c0c291d3023557be0888270abdb13fcaf648ad835222b429555ed824a1492939c07f0a0249caaf1cfa11dee578c79d55eb87e6162c0d3547783a2) (q (ReplayFast.packedGroup 6 0x32940c686ff0dea1c0c16388951126478c81f94272426368c027804d080e0a2c5c28bb116ea0d3c38583c09b33138430a4d5181961b146318a932bea33ae38187051b6643bc6e74c6390c2032c6318d511b3233ac68d4d99abea342a6a8cc63019636646b58d510d0e42e46758dbaa17300d42c4848f2172225469891e3010a09cc14282811b7e56746ca4d99819656dc6cc8ceb1ae53666adb8c6301960cf41a180510d0e366415e84570906025c0c592a504e60a04a428da2ab6f57d4631c6c50196318c4308d1298c7032c3628c6319d6373a631c0cb0d8a318c6d946c581961b1435c8481087e3d7493c85ee98c717cc0658d550a96014419e83430e060af404b818b18c650f4147836f020e5b4403d81391531318e6b786c50d721c0c38285ef1ba617742648c62ab4f54b4aba483f907e18c240ac59b01c2121c40a970c8aaf155cab3559f8282456ca8ad05f2789032e02880cb299700f488054bb88f61dec2c184c90ac1527e2ee8f96a87b0a3cacf5427825a4d4285cc50102d6048403e847d2172020c00b87ff23c6223cad388950abe197c24753bd82d650f29d8c5b723ed4d4601a9426a3ef16142648c5aa1df17cc26489cc84532264a4740cb8452032a7bcc85903b529862f9847b0c36177431888cd11a2439c81f88a511364b4c30784e1090d23be21c865d27ed08a601e80512b6e0af404b949f02f205cc038903303aa00a411480b10da217d2065c86101950d6e052970c848717e44f140cbaa2a01441ad80cb2e2a3a72065c35b019601441218ec108ee3a2c15e809b09063b1c762803d2db52306644907714f1208e38594ba84870d6c47780cb057a014404d848304865c5c028809b0906090c139882300a2025c04d848308ae1a1c2f9859b007a4ec407096d92d5601bc53f8a710d4616f2411d5f51db1155e9de824b90462302121c273057a014404d84831d9a025c0b3803d1d1a5b641258243299647dc2808e7a86b70d6c2ab8f9508ee1a1ca618f388aaf0d6c0288557057a026c241868708325ba22abc47b06b623bc13980cb00a23cec01e82bd0136025c24196d921de3e84125824300f616148fb81231ded0d6e4778273019600d41408f7906b6014415e80970aae00840ea96d9049647dc9c996e126a11dae869939286b709cc028807b1b320af42ab84570906025c7af8ff9004207547fb876b2d6a49741ad8ffb0b7a2984037870b0b16038453a4f7991de032cb5d82bd00a2026c2418457012e0a041398419007a5b64b55971924ba29842f995f51eb25ad42de8f790e16166463e5719abea3ddab89c4e512915aee4778281019601ec15e803d21df014404d8483012e17cc13996d92d5643bc125824300de47dcb5d8f6d1ed65ad46d484c91ede41f4abb870b18d15aee2f99713201e0384b5a96baae27059c2f997132d6a16f42c280e114e15c4ea1e8f24adf71decb7e48ef80a223bcb8996fb2e2b3a6c15e809b090657d475056fbae2623bc23b803d0196014415e809b09065c547638e8b1d8a5b6e2c480510136120c7628e8b012e059c07096db0496090c8fb8e79014a559c280881d1036203c45c970d2df65ad475a56db80a2026c241809700e25b64a8396db06aa0d8c15186a31d6a16f476483130e162f82b8ac8ef01965c4c15e803d00a2026c24180972d565c54b8bd5f51d215c56028809b090617cc2cd80e12bea56b476c88951126203481f9213001a5c3475d96b5054616f45d0571391de59ce23b86872add57d634395e3ac7a076a477c8ef00a2032c76782bd0136120c76680971d8217cc01e96ab099257d2477c05111de3cec7ca803302660af404d84831f424a3694681da91df032c15e95e31ff200d401e80510136120c7fb8f5f0b0a0384099809702ce23f40448f17100a060c0c0883111de069403896d92db60a8c351807b07de3feaaf1c0cb057a578c7b680510136120c7b58097006a00f487781db10fa478c8ad8f690112115c08e96932ce60a8c21496beabeb014404b828f2b3e5b645cc83d72be9578e06582bd2bc55aee80885bd0e16167453896bb18f95aae12b85f900e20cb4a8355e3807a00d4af155f581ae23baaf1c5f3026602243ff903f25a61324028809721de026c241900f051e4aac07096d9044201bc51654cb899255c492f92d28197014430d95750196532caf184770d0257d474d8e85084217cc2cd95ad112a226c44988e1207e19cc33892d324260ac4005809b2bc2120c2aa8ea0abeb1a046cc84832d665ba2af1c2731d3a3e54143842108f6366415e807b08ae120ca4295e2a99709cc30d8051050a0a0c33e85dd2bea0af404d809708ae120ca658ec51d163ad4a428e792ace207c44c848ea99711dc21085f329963a24a4296aaa99700f4b6c822b0c221fac44d94caadb301c4b6c82f4a76300f49d883d704d957d6aba80511d1a3b0403d8d99057a115c2418097290a3b340b38e7b287b559c280881b117255c2065c051019619f4afa93351d363a1415e809b09063a84a1e848eadef40fc0ed56e99e7e5bdcb1ec87f2c794a9623b933f00024a9446455f59d3a3cec7ca807d006604cc04488070ffe238481f867d0c36108423d85f32c5e19cc33882b10136120cb748fa0a66b00ccaa740cb8c360144065822b0496090c99a867d0bba18c446688d111ae40c481f9029114a) (ReplayFast.packedGroup 6 0x2e4428834b06294d3e0218daf1b66032c232934f057a48d4314935eab6f057449945cb8b9617daacec77702a201ea8b5c167030a45ac78b553382ce06148748f16aa0704d408f8eb50abe39e20f0c1e503c259eaa61c4772985157e15e828b0abd52be82f852aa95b00b4aa750d3a1a64cbaa51c2572966088410454338ef64e16b768882949f11542a348418096528a36cc0450875069643080cb149e0694746931d1bf1069652781a501961b6470f80cb0266334466a80431082397423288cb269e39842e9861b0cfa238c1398287057a0744134807b06e24d7e91b84bf26252106065927110823982995c4532d45210603e80cb21e2186c21087ff10824c5c2418e5e908319f430d85f308f6108440387ff11c240fcb1793170ce6484c27f8e5f056201147068751830a027a36cca4f034a032c163932b25be147403e847b0be6563c43e8883219623843f588cb1eda186c33e8fe514ba19c41e58721269e174cb4a860f0c2218c436c8791045a0a1c3a88841056d4d3e220917ea657012c52781a526564a6430d802d00fa3da42f9867d1fca522c52e84ff00f60ac4b5b532b949e069498e92711ed945fe02184650865294628a8185269d293e0d280cb22fe17cc3438f1501de11042cd80e1149e294c52a825729661aa43e88a1114a2182c52b517fa2fe032c9c78deea4cf11949188043286a174c2f2862f23ea4e128bfc41922fd469e01694aea2ff0694065938f197232dc0218f151c4a45fc7108465088257d421984311c4612fc2419293246d45fe340916d8282514a78ac4412561334e23596e6834b032c0d28cd31e7638bc96f8e9c99a711ec065938f1c2e4f746f84cab8a163c52653c0311a6129860258a34949b58f4aa04a35a4224d2caa647e5a6be02120d2cde503491d2e2648a4c8e831424b0c4507857a0a2c1b7826887cf05acab385012df906961f38507019606946f795391c41177e312929c834b069406580ef0bbe37ec2ca80e108821a1c5278a550d4616fa2efc47b006a04cca19450787ce141c0658def034a119c07780e10bbe0a8c3b684410be6294ca5985f50c4219622efc0cb1bde038407781a50e8237d2283c3e7034a106406595f51c460c46241931883bb5b742a141a5819606940ee8def1bfe0c446fd432786de5214134845722d90c462ca81370d0200dc23d80e10976121c44a8893101a40fc98341dd819628d40ee41df8b1a4efc8ad41ddaa72399a0d2c0cb08ca334c6f78dff0a0e032c6fa8681006e11ec210859b01c2121c44a8893113a203440d8833034a09cc53082bd00fe047c0529567017237f40ee84830fca0114995809e834b11ec340859b090e225c4508895219603846fa8cab194e1474b3e873b034a37b475f84b509e21324af98dfc834b11ec340859b090e2254865967b0bbe1764b3e889d1066203444980e1006e108403f811f014a4fa405c871d0a060c440ef88f910521f94027804d034a0c9a283ccab194e1474141868108f610842cd8815090e003400988951126432caf0903f2cfa59ec38e88f30e9617642834cd388f6032c51a93dd1c4928d601a94ac87cf032c1f38e61146a334a87dc3650235334e0658df91cba387c099803501de038425d9267054611044fc959d02b928d60658a351cc1333e0b588fc946b032c70f80ef01c228d415184410be6294ca5985f50c425afa51ac0cb01c201ec3a0c3130882119c51a83230bce1bcc21743e78196387c6fc8133006a01f46678cd308f6108430d8285069e201c3ff8803100a439cb17880f106213dc8bf851d08ca03bc07091a700f643eca81854b1cc619fcb41859d11c61cec3a0871d0bb2141c05c80bb0622077c25a84b70fca3afc35b804f009a383442e81a587ce05a40d251a7850a0d3c401880f0ffe40fc01a847b2d12398c070970d001a029421d88f31c1a131472f81852a6545fe0658df91c3e0a141a7880710da1ffc30d813300fa397498b84ff1cbe3834241818522fe0af4145836f234e027a8bfc07b02ca1d34189917f06ca0e62a81c7650b4614fcb3c84b525ce383287dc0e1084243ec72f8151099227f47c690e10eed52be2cd962aa95b1a041429340a8df11ec26495410ef6509e44088bd0ab5499e72e8df91c3e04cc03d816506264d444018805101e417406092670142029472f8e0d271b14540c28114a6af059ca4952a192f6534449b4de5806237928d2c2a32b39311e8588c46a17313fc09291a49fcb012c6f4c47b26ad379611a904c9b7f3f9446b4d95884213e442cc8592a81091e01882469ae71d0cb4c4d6b8be619f411a85dd1aa34e34a374d31809608d4675d4af2425329690990bd0c61318e1b78164970b050c5bac74d0a5529860658ded057a157e28781512959091e8fd82852541032e06582470abe1b16144969e8abf032c01d8051057a0744afb434f8066540a065c0cb0d8a21846318a9319d60d3c68595f51a350d3e06580510d8a318c5498ceb220e0d3c6b58dbb0d0e16049fb88951126478c865888f057a025c0b381731a621404a13855f1b2a1dec6e196b51b7e0a142ee967a869f032c02886c518c62a4c6758d511ae617cc34382bd012e05cc1a78285050237946d184072d6a5a346f4822b2b721c2c44d83c18fd618521a7cd3d0d0e0d3cad695b90aee37a420987e10d4629846f2434f8be6))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac34394a4a34f21c46de80cb19c200c48d382730fca218468e51a7819621c467080311b7a41fc8d38d1ca3a705dc08d405d801e01728d7c2b113231894b54402b808600f4020802b1952338465d88712cbe3302015c043007a010419a832906160c1c4c8802b19ea4aac6a3824d19f63404117831312c926a61898ae080573644438802b010a200c8678043235e26a46b141758af605d24c8c041005634744c88d8d1b7a469e3f289d586160c2413982bd04d126460208d1d00864aa46ba40ed93aa03b49a78ce11aba26444cb8dbc81db03b44c8827f234e23dc44a51a7a86e03b28a7c2c7066a0ca4185830704e609e467a8043227709541024991a69e26444ea8d1d01da1a646778ca91082341a4eacd4713a944763c687d880db01b4034802893ab2644076830b061251543128271056227546808d670d3e444a4eac0ed13aa0fac1638333065210544d880ed13aa0fac69f82c706660ca420a864b01da1a344d64d9184e634fa4eac9d51a8f0a6469fc30b06124f1a4eacd4701da2644677827b13aa50e40434d2b81ce24d2550c08d08a640f24c8c1971321290608f955a832f0a5c83f4193805e1a7c11d94a8831f064c0cb818f1541064e522819313ed26c61848307132b26544ce8387136126466ab80ed1a560b1c1998329082a290469f8d9100a203b41f582c7066a0ca483f829304ba09344b4899119c208bc6ba499181da1a641f582c7090a1b4c19a8309060e17dc4c88995133a26b44d583870d5e19b44d887bb13654356664822f1ad136466ab80ed1b4a1a64a81907f0526364269fcd5701da34ac1638333065210545208309207a34fc6d2869900a236466b380ed198e08bc01894a91b2534fe185830904e20ac481e82c7066a0ca41f59503049a25a469f8d750d32462c87c889b272e35a269fc3eb06160c2413882b1045e338434c918b1096432c184830b04de09cc1838d3f2cf5355e1858309279134fe4b481e5132934ae69586190c36357418583091aad34ae6a380ed1a5634fc6c48d5d2ba6353413e869900820b1c19a832906160c1c9a485d304aa082a6c4c04105562552695ca411a56014465b4d2b81da00c43468d2a9aaf0a6c1374d2b81da08bca548d4c9497112c2944a41808244020f7c03703dd255618583070bd6083242fc0352aa103b6076885f12a9275608e8141024e355c9af8d24935308d48d64955890a06946a6485f81da217c185830d12aa267c68390f101be4a644018045219e00a48d58043046a35a24cfc4850349265e23991a692ab032c6548419199121c618592aa90bf2184076469b8e9a253a34ac0330106201441894cc87eb00cc86a40ed81da4d3c66040ed81da362c6a183f5298233ea1fac0df005e0c2c18680410052011403087f5219e206c44b95672ada34ac7eb8d8886cf05ac280926081db03b41b343858a2a474a1b3cd891a861b0419486d5066e130c07884bb01c2250a076c0ed1a860ccc19485a3083a3644070836701da350c194833701e215dc1848307070a35ec1fa83b702b233ec34d94c687eb15dc29d876d1b1a1a54a63887319f50e16184830707de44745208a4b070a14ec4fb436b86520cdc07a43679a860ca419b830701e2038449d40ed9a8603b41b3859b19f6350c1b5811d07c244ec878436b92aa04ec0908d8926be34aa1b3cd4301da33ec184830725c635ec4d4914f1b12165409d899f132e25541df836b13b60ecc4ea92dd07ea21c442f93f106cd4b7636786c106160c243c7876f0c7e09ba4eacd43229e36242ca80ed19f604ec4aa92e31af626a41b589db0766261c1838997061627540f38d63041a00eca65436b860e265c184899f077e33ec6a18d8902762554367833306d64b741fa436b8e3e21c442f836b27e303e40ae514f9a8603b467d92e3135235ec18483070a3a166c4cf8997229e1c7c36f93f110ee0fd29f8c6cf06664b763c787970f0e27728a7c9db0eca1db46c88d8d25ba22548a749a98b3626a2971cd4301da33ec184830702724b8c4ce899513520e0c1c3859f0b2a021c4d88d911b12201c3b090e72cfa3632971cd430b360c24183899f06fa265a076c33306524b8c20a8d7b1a860c2c19b8309060e0c34a998993133e26749f8819f007e24f4014805101d954ce199832925c610546bd8d43066e0c1ca998997132a067c49d934f01d954ce1c193f106fa0a4c4bf52e39a860ca419b953302b211b49af920d1a563304076811f25c554ce6a18d890b2a532ca81c30b061a01040288028a997350c1948337198203b406f8946a1e70ab4879535f8a1e566a9a7c0512995493e3468cc0a39b08d48d5516b801600449f44db18ba6493c29f4b75827a2dd26d6d3170ffd23b63b2807a90a30a1cb53434b834a032c1a588512d6637da428c34b08ee0694b5980df005e166c51a8489001a225444b90cb101a433c8d588511d8604dc8e6485181961194a8180b90176078425a8e9b0fe3010c989434b834a032c729861b034a00bc6d88ec11b5a04cc33e90f1268a1ffc7ca8043269e3fd4a45807b053a0d2c7fb84830fe223b48788803219e36bc6d9802f01be0094022805900ae017c1158205062e53aa3f8d03122d654ca1a5d0f1100a41744188803101e433c3ff813300fa00bc06f861b2b6215fc98b9675097212f40d484250022005c39e87f100be) (q (ReplayFast.packedGroup 6 0x222403d8f5d087e3f74a59954a9b4b3f749818ebd1b4a393c016888900f61174aa3890508fe16a424e867b0d4e0354ac7870b209a17cc6f2888304563e4c3f580432466183a6d2c88900f6369c6d2803d087e3d747268e51120a0cec19c906d1fba136490f530391123c4403d520789763fac98896589fd7163446a4f13823a411a4cbd1e3112a4f62444c9971d7a01049038feb111245047ad48898b363f744cb8ebd08e6122444493031e26393a981c897219e501c7ee4f13913a20cc449888f0b36481c7f589971d7a3f74239949d00a23c4cafd890526ae556a903cfdd08e61634244889522c2265c75e92071eb64494a2b8f12a40f3f74239858d091222744198897219e224c4478895132e3af490394071c9d481e8b0846908420144439811d240e3c4c03f84ff0a4a20d430c95fb120a524c241816708b64c3c2b485631395481e439811d265a4f1448249979fba265c20c8f5a932f265c7ee920711b2393a903c99726063f7423994d4932f3f7423989971c9e513490391e329ab2254244858115262412903d4d5132e393c08e96c911ea143c0b88273007a369c6d280cb2c7e59c47be8027015e0ddc1ba92372bfa08224cbc11d1fba265c7ad94d52d923f7428781712a8e241490384af21ed53560938f12a993160448253e58b02593a8bcc5830a0251ba7f7c57929913f6e228856c9f67559c2c4811f01be45e27c8c5a712093aee210962e9c9b1174a6a49059c9a24140658fb2920b3f6c9f28ebb120a01ec34682c71c9a232444a889323c640fc96a92131f2200049a0946b04e63fbc5a4c62503a200ec02885eb24aa497401492b91691533e13b933ea7cb393401c93e5252a3fba9f2ce4d120a3f6c03d80cb1f6641847c888bb8d1a08c446485dd1176591a97dc00124b700348d9c137236546e635187612b824b02726ce4d120a01ec9c78fdaa1eb08eca675047805e163407290f49b47186c7f08d9c9a631b442f749059a623aec8238da32b4e24147268d311d760b1c97d91b9120a08ec6988ebb12e6177492d52fb9fb62414726823b208e0b1c8f094b324fb17cc4ba525ba30a3e42823cd3120fe3aea7f4c29329413d661f980d49a63569c726802d120a59b47ed4c318c364f924edc69d2bb124167d989db1fde34c47ac89051fd249f475d8fdb208e276c7f7848124f1276e4ed8f9128f63aec6988f59120a3fa47ed8c31208f10fc97d8e4c986324146988fdb1fd23d642c889db1f224764a59867d0be630f461886a70b71276e4308ebb050a00d44828fe91a623d6409d80891006433c4ed86a708ba3f6c829843f25c239324edc62b1a623d644828fe901aa1dcc2cb87430b72276a698cd311d763c4602090469a63032c7268fdb01ca34c26d0c6d10d7a130a698c0cb1c9a00b4698921b1f21241648295a71c9924160178da11eb2241478890891d76049c7ed925b2b1d368e14d8fee9b430634aba8da0920b56547ac89051b43393498e8fda920b143c24093a908be368c6d0803d1eba10fc48257158c8a4c7aacac4812b29598613f966091cf0a44473570d89ca2952b76c14526a15ba6264869318b95b9e49096dd8cfa17cc30d847b0ce550061ee87869efb3df4a0056db82825b92b6cc27704fe3ea2b68c6d509ad32862758a54983f327c8458c1b993e32823ccc7992116327c60d47998f321e843c98c1e99431eb46504c9f8f621e7464f4c1b8f321e4460d4c9f8f52327ab5dc3370daa1352b5bcb8717721e5c5dd529185d64a42a66c585299954569da81412a29551e02595472a815aae27c858127d55aa609383f4ac9f593c244525f91e6497cab856a78d624ee2960c76125815a8e2e9944aa6e7166c9b99130ad3f0ab4a0f50f5897643d2b4cd3632751479689891e526ed535621f94d4aceb1894b35c6270bdd537e0ac94deac7b054ca6f562b890606141c2825b0139586630d8683239d481e0bb92068b3f0fbc2cf9272ab3706142b8557d8b9a1f72aa8c5950d32537444a91612196585aa99c59127d5540e23b93d8a9b7106c4bf54cb805a0222a60c14d29b54d0e2359342a9530144abe523d810e201c40290e720ba304e91e86348f6b1f4c38947af8bd63d723cfc7af0f3e303c3d08c888f3f1e7c3da8c208f5f1ec43d78799182539de75c812b1ced5296b5889dca7e318842e84105867e0cb407940d181a2041492c53c98902480a9e3c09b07b60262975c03b25d601da391c72306d14e5e2f58043041121ee01d820906a657f443d9608a69304bc04152e38b2e59aa96ec4810939493e1858309051209a28e9c51506120c348e9513b846a08c466050d582a652026c8c313160934060a5935e8fcb11a40a3920c85430cd41948955234e0a8412a402b8fca00ac89d8d0106160c340148045269e493c6c892ad0456469c96790d4a49f4d3c66492dd1b2232ec01a924f26814b761849454a1ab43546bf51a786160c1c2f5820a9a03355c680830928aa33d2680c329269e0cd40ec824d060e355c6548cfb045e25941898d471a0144ee015830b061a00a4022934f01da0cd4194830719c2363489d8d75049a00c411780630fea478c96a8d1d10e625940a983131b4944ee0158dbd269e338489d8273259e0a4c68e513b866a0ca4185830722751f96015830b060e032c4388ce11b7a469c6ba8fed1a3a00b43f28273040a) (ReplayFast.packedGroup 6 0x9267d682491c72092ca2b47338b065bca125c73300f6092c7a293691f5a11dc011804504963d144158fb1211258fc753936b1df920ae1248e3904963d14a9c8ea710e6449408e8bc91df91cce1248e3904963d1423f85a908ba127433d8fad2b021ad415886a11112186cabf424984963d14549824900a21ccc21f882a8e6700f403a424984963d146be8d7b0e66092412090ed288248e403d47338e6620aea20807a8e671ccc10c91748e6710fc028824b1e8a093c075803d00e5092e1258ea70e66513403d473384963a9c39989051f5a2054ad38e388e6723548b38fb08c8340c441594cc849723547d88873029e3bf41259167120a05ac2809567103622e4ab88fac849701ec2cd88d51f6221cc0a78efd01c241fc02084650c823eb42399047120a1ccc12595faa08f41fc46a8fb11fdf142424193a904ba468a320c07b11aa3ec40c68d7d1af638e40778fb3128e24142d1853b0a72120c06a841b129e50d449f87ad0c821abc4a54da5893252c424d48d591aa3fbcaa58ea71b4a38e49bb87ff207e563c7d64da5a08e36927f7c905208e01ec7f7843f1c71552e46a890509f215fc823807b08c6120424d867b10e641fca28885b023a09cc14d84b50ba6222430d8525220618c2a6ac6850e1632728e0c4590aea438c1ee85a70f0d2356823807b08ba5354753904700f612048e0813b208e01ecad38e3926ee1644402905d11a9470627b84ff1dfa06141c291c10139535628e818d10e641fcb15815ea963169c3555047a96221cc08e94d5208e38e2a6ac18d296221cc28e815f023a4cb4482960526b222548b093c4a96354e4753545d8e8622c2a2bd5471209513620c8faca6d74dacb545441920a57d47d64733807252740458efd023a1cca7f7cfad01ce55042648881114e3fbaa03c48127494fa63858c90a2cf168423f91671c724c747d653a3a4621dc2475c5a10a1205f47c9958129ca23ac9d192fca7bf1c4483586e10ca141562409054a7b300e40465357842e00a29aacf8d21c2134c256811a95430a4c550533b8e5e1e12987c4c90b0613ba986c04303a248d4144965d08a6189c91b94170dae1bcc106484390860ada307c67d2d2a1e4430747838f060f6c2b851c5a38a0262976c53b075a1dca0f8c0311096213441b90cf267507ae312826c800f07c400381eaa5cb1cdc93152c1a40e3e0c11d8e30a40f08c411a8e3e824711e409151f38b0a14040b584792bf6497c45c800d2c65422e2ee8f36962b1aec58a5051a3e6149a5f1cbe306fa30422b2c5651f193f5636886cb0a35304e8b090cb18253656b4d88d2981711e46ca4bfb98162fec26d8c0096bb180c5ae4fd38902116a7e7cfcf1fa62d6c2fe8b629fa7182c3028c8a9f9f1834300860716b13f2619c832b04993f0614b826a8ea73f8c97646559fc61952320cfe30c824a7231dc63b08b51ad623f85a902fa4ccc04e86b50ea6135a7a8c11d1fcd3c26a2096ea910f4fa49aa4815805a221a1b3c8151e1210fc7e48fc106ce57d47a84f09902a3c247e78465007a43ac21884bf1faa3f4c7e084d309923f04a598fae9fab205454983669e1320541b38f092a5a3f22784d2c1102a0d9c7848f5195263f4a784c367102a483c7e78873023a2b9c7e04eb388ca16bc9e94e45aa824b149e24bc9814a13fc0179206902b3914aa48fc086cf3d4440a83671f9210fc8458e44902b2f24ad3881497933d4472280df25c920567e4836786ce3acc7a890f123c622542cd848908e63f0234dd3771006203c86780df026612ec72445bf82ce5b2a1b3c5bf10e641fc0208f5101c2205472280ef17923f041b390511e12053414d80d51f9e3f543b9869aa0a33d4402085bf102a39145e48fc106ce21cc83f80f91f130a5c0af43679fae3e4c7848fd30b0a0d9a5e4c8151c8a3d440708fc10d56329c5e448158b7e21cc234843f28a2205483f85bf1eba191c3554815893e126c29c90508b7f3d447e486b10d0e20547e785950b7e038425d8a7318663154077806f20ee10a45a88c810c16277a40acfc91ea201047eb8f09014a21cc0ac80d50d0e11dc83f881505263e22981c5d3109321249f652c1aa723aca893c137208d422e98e8fc0892f168423f8496979342047c44bc581c2557a5d3c6252b252e7e4018755a19e203c72447538d9a1444a0085708d6b15b42b7851328010ff63a986b50ea90fe6183835306890e4e1e3909a864b0ff419283f887130e4c1c48bc4972f0ddc893473988aa115c39c4ad78f8a1e2a56ac79d0f422daa569cad3172e2b542ac8ba695a72e7c569854f15ad2e7e2a88553173d0dfe1bf839107162f2264fc7992116327c60e52838bc24af2919c46924190f061e08882a09f00c482751a7847608c47154fb382d63eca8b3c45d22cd1e663bc8798a1cb11ac96042a180860a82843c0332b190ae614482b89fbb06b4b054fb5853243923dac35d0f69255602191a68e47010c4aa43c987921c8a7c9c47f2ab912be351945c81a7034c2574d5381da354a6e8c02b1ba13d6e03f90869e2300bca584e49805e3922786c4591e19393e397845a9b4f508484e809c9113369c7278fdd1e2222247da8ceb8476012c0178cea9e23369c0728e4e9d7b0824941820c9ca316449ef4da5ab4e01ea444cda51fba3d6c444807b1b4e393c96f8f111d79393698691fa9b4f))) (q (ReplayFast.packedGroup 6 0xc1c20b8bf7165a30a45de8bd317e60a7437e82cf06fa133c48244178c561b0436985ef082e25cc2f98c3692e72abc6834417ab1a52b4ac9429f8da61b0414f8469008217bc91342eb92e607c491d80cb05d632a4683958f1ad621f467a90cb082e2ba62e9967a85d71b240f880cb05d640d4557d4ad19910bae17589b183e2032c220497385d606866d781f10196334430d867b2b1e35ac43e8d6d2196068420b42eb8c5607c436986c106160c244b985ef00860baa4b9c3290d8207c4353871309021b240658335060e568c12989b112e65c3c6bc49b197562bc42ff8bb092e707c406583350652120418395a304a60ccc36786a70f0e2abc0f880cb066a0ca424083072b46094c36086a70e261b243cd897327321254574497386521b043898ba892ab0ca4360871315f22f0c3028bc085d75ae41758268922733443528ce0882f010caba82f12b9907c619481f1082e1a8436087130d92255419a830928aa34fc1278647269e573a20bc417122634744aa81f10cf636f44b38ce122ea0ac4ae991131ae9259e016966c9227105c355891312e625544d88d4d1072259a4d8c4170d56244c4b981f10b6625540f8867b269e120419a832904aa0cdc36a84d70d820ca438b89b1199208ec4b7897109c225e24d8c61b00fa20e42f9847b2b1a18c4466903f113e3aec0ed867109ee336c3bc911492e707c436489550d820cd419486d5066e33bc2d98d070be654b465482550e2e135c11d8b6512d32d142708b4e92271b244aa89131a0e0cd419485f3269e32a412a823b12e9244e489818d03e2120422e84990c3625540f8867b0d820cd4194934512d235a49a7825519921c5c838957492d31b0419a83290daa0cdc41c934f04aa32ec38b84d701ea55d421488be922725540f8867b0aee169c2d68495069e201c3ff880521ce40fc82e89692c2e186c4898905268a26041488d70922701f4489931692d337640ed8db492cf4d3c65b45358902117424c4417832e41fc43981f10652461423184810d9e0ccc36a833712ce027412e845b0a6a105420b91250b6605543e1851b09ae15ba29ac535066a25549a78329049a25cc4d88b0b12d125ce29a833512aa4d3c194824d12e6552c86045358d9e1b0429a877492e74d3c6638d671111259e0f88955230a0cd49a78329049a3f7436986c10bde552c6a889692a960c24183897312ce2594ac6837d1acf364c6b58d669aa333846de8de51ae925560f889550d820cd419483090c36581a4aad34f198257ec33d8335065209544aa8d63227635fc8568d5092ab25546c68631119a40fcac78d7eabf707c4360833506520c24afd96079b1a1a8436483670e264d3c12a960728aa358ab03d13b2c0b42b43858b64abf707c4afbc5d3066a0ca42ee8d631eba0954aba5525aa4a44e2856c5f31afd2bfe23182a683e307c419a8329269e09524c8c897265d07c64c88aff03e242b411d8cd0a15b2bfc0f890ad0d592c2e6b3822f198d07c60f88aff932236120f8c1f1132300ac31586ac8c973aec3ff41f183e21ab21cac309060e2bfc1c38b0a83e357dc33d83090d92355c6a389911a7e515403d82b10c96191c6b690c105b657ec9a7884b23c6343c01a8cd101120e540f855fb96462d7c5b387d30bfa2dba860c309060e430457ec309060e0e041c78afcabef1abc315802b1baa3614199832906120c1c6a38d3f082e01ec32583ed15fe2c2c1c38b22ab9f552caae55938bba33d2ac6c5d30bba32ecabac0432c0d55c623a933ea15b18ac015830b060e08ac1188d6d007642b4102555d92f225d42fe8972a0e31b5419b823b12f225ac24a842909ae41c2aadc15310e5552e11d82311975513e184830d09ee13fca278d32934700b499f499b93360df44d147538bce1d4aa58ce3f028237ca6cfcd9f13cd3dc67a68f711e95515e0938f04a89b18e4b355441acea09b2a12c339049d42a6ae790a91cfa047c74746c78d8e130a0e7c03b039d42a609b90a8a6d704ac73a4ac780662b1a9abc3d1079e2eb28f4d1e91e554b5eb6c8ed504f23a7a90ec50f0a1602c2120c039283d073e12081cea2cf0d0490e50479be608d474b501f88ce10da563c141276a4b5c06146638cca198c5634bad80a2025a557caf30c162eb23d3c7a70f2a2b32548ca91155d3f3e01382709ee315fc2bd8f48974b143c29f4ab9957e2ae43058a948c0f181c5d24a4f889e293a4e9c5811ee1258601f8aa092bb050c03d495b92ba274c4b0854f12b5274e2a8855313a53ec61e8818a959f1e6c5674ac3957e2b043c88ac29cef1a9c24e41cf839e082242ac8551cee0504b7c4e7790aa39da7d6c1a51c393d160d28e8a9d4f114cb60495d93ba272c2ac895c9c730a248a84aad8dfe1c043ec4a91952218145564d9f8c0a278a6bec60313c9222e220845d2369181e4458c3f0c0e30f26bdc1652cce056a42ac13f0252215261dc79116ad2e9661d8c370c0230e2574cae90c162e925aecfcf203e323c5ae8c8c9a07075402c95f696572cbc2ff8c3c95632ac45958603186d2cae5958ab18bf618245964a8f951e33cc68b813d1a052a3e5478d9f02723562547c13b028a3522545ca8b151e2ac42ac8ac2951f154c2a88ab695172a34545854f151d235602c9424857f016415f80969057016404b421b84364d5a3f6c02f09765962125c7250fd9) (q (ReplayFast.packedGroup 6 0x5202267c78f0d0a1dec62344458992112c2228581099e22f42ad865f0cce4fdc9a98438899f13242228881113223ba24bc58328dd03d617380cb01e90dae27f93ea866716a4a98430d805a4d2440182e5901e094e05287ec83e313e492f40f581ea0b9c17281a10d820ca436a83370d9207c4129845d09021274829836b0e2e135c2e09101008a0c341998cd7196e17cc909887d22c2125c6348c9109921a1466d85a719c9125e3858ce50b4e336c26495b109d6299220bc9e52e262732199c6c106521c5c36481a1005a17cc82689e50c1a278a186cdb51992353401691e484a703b40d28dae83e30b9c43882e703e21b2407a82e503421b04194825308ba120424e85c10aee16cc2d48717220201141868db51bb6377c2f9867d27d10c3603e830d066633846de8de328de37aa199c67d1bd20cca186c4f709fe13e41868d3a86671b3c19987890d820ca438b81a11b824b2c6dc425380fa37441298691092e133c3008417025e11dc369920b19911b4e30d869100fa108446c8de926b601142bd936919b51806173817324920c32267c4f709fe0c3420b44979b6a4e3c66b441799624e3c697430d86120c34b5742539b8a094c150d44f09f2372a0f8c6c9034207c422e8467082d07c636481a120a607c415084179ba2105c6d785f30cfa30f220bc1a1099d094e6688fe51b5d07c619a832904a6068419486c10d92315c389841311f503d617381f103423e4c19486d5066e135c22090f701da354c07a946719a107c6b5d84171992336c0f89101008a23cc43f8897092e3344015869127ed125e26486c106521c5c0d08337280e4f2465b80f519ca1c2c0708a68882f105c24b81a11b5e110401584cf8d2226ea24bc6c106521c5c0d08337280e4f2407a8d4d1b82039c3858685150507c636983350bee1b0419487170342010c12981f118ad105eb5d86c106521c5c17281a10da60cd402585f7082e125c2208dcb18ae00ac3488473294d125e36083290e2e068419b9407279203d46ad84cf1bcd105e36983350bee1b0419487170342132420b8441185230ac3008c2c882f0b9440a84c90d820ca438b81a1066e501c9e480f51ac21c2c0728a6885cb068436083290daa0cdc20b88611a1e125c21f87171952135c68382e5280e4f247c98cef01ea348468c80e70e16132453442e5882e2184687845d0902068424e8577092e341c21f8ca900960cdc36a84d70d820ca438b86d3066a17dc68a86fd1a3213e447984c924c2220c0b388e1013a0ac42f996dd2e02347412982e50e451bf620b88611a2a343c22e84810342127424b843f19521b0419487170da60cd42fb8333066e0c241c285a90b4e33a467780f51a42039c092870b15062a0450286030d1e058450f8d1d05461c8c12945c1887e07c619a8329008610b412981f0899f1c2c073894c892f105c4308d0f08ba0684829441790c2341c0658861195203b401582bd2b021a045268d1885e30af492742e786120b9c6b1804305e22a8467d42f185ce358c1788d85269e33046bf8335065209549678273053d0e563408a4c85ff17cc264970085e30b9c6b182f105420ca419a8255053e09cc6c695f719820a4c67d861b0cfa4d1a178c2e72ba6358a173d34f05cd0bb63cc8c1f18450bae22f849685cf0cd40ec8329049a1b4c36086d5066e44ec17385ef0c5600ac6c282eb20da10a438b84d71afe41cc176960506cd0bb66608329066e16cc2d38d4301ea362c07384c914290bae19a8329049a068417586c918ad0bae36093f885cf0cd40ec8329049a07c60d086d30d820cd419487170bee2d720d0c1a104e634fc17381f1034209cc19a832905d6363414282ed1ac50bae17381f1034209cc19a832904fe09dc1768d7485cf07c40d08273066a0ca417382eb19ea0bb614f95d304a90bae2e081a085cf06841398d3f034209cc173907f1a390b9e0f881a104e609e483f8cfa853f0c2c1838043040907c64ea81a183e2032c0d0829f1ba20a8414f81a1005607c46e886a31baa0ca4360871306661b3c3c386c905ce01ec15180cb12260cd41298d6d046a2bb45798af10cda1e7456f82ed15c50a7e14f81f106521b04353871306661b3c3c382e703421a944448deb0d9200ac06589130da617cc17582f305e20a742f78d75273208d424a909316d21e745b242eb97162ed45d884950f362e82173c1f1034200ac0658913066a0ccc194833706f60b9c14f8fed05d61a9468e958f10fa478ca38921b2de10bae17381f10342032c1508dd085cf0dec0f881a10056032c48986d3066a0ca42fb829f05d61a9417382531aea08d42f990c115da2d9c179839485d707c40d0830b25563742173c6cf0d821a943538770853f068401581f11b5e1a946de428d890616940be915283430bac0d0828d03e1068619986cf03e20684353878705d60b9c17886c90c36032c33d829f1a0e33246e0802d05fe0a74b438d9285ff18ac36986c10bde35a42ee823512aa2d643368b60853f07c417582e70342409c02283290d821a9c38982f105e61b2430d862b019619ec369847b0be60a7c2f79399092a484c44188e10ce217cc17f85dd1ad632343858ce485ff35e438594b6853f07c414482ea8343068431586a90f1e07c417582e705e20bcc36480cb01da560414f89b112e617cc36a833709aa03b40c682ff0612) (ReplayFast.packedGroup 6 0x46b43fa91e328d63c940428273073e2da25c5c033171651ac5d8d4e910052e2e025845f0b5e0114a0393d326d23c2c78d8f1d0eda1a842a18f1f0dca1c2c2c188b08667049c0a083331e06259c78c43338282081c0938f21010204cc15283330cf61a9435391e90c363cb435a8f191e5228d6025899191e611e42f99432866704cc09382a50282081c790845d06663c64aa38f28840f04cc09382a50102081c42a89910d0e03942038bbd265d26465c58207ace609cc09f812702660a945d580e50066047423b89911dfa28d4783951f28ae16042448895112e20348679211235600341158207239a3bc251aca3500963bfa4c8c991178222245d88a349783119413991b92a8656e444b90cf24222ec60258f0a932309cc072840717621db4ae189912d192ec620380e5176255345dec897219e46ac5d9c22b2d192ec69c78f1c932308ac19091ab2b66433c33d899097570394ab19436840f49542f584b5258e081a5d4d4e9112d2e2e09381410102215478192a91df200cc23b868d267e09cc13f864d87aa3caa31fc63f0c9a116a5b4cf0104ee3bda307c29303a2183c8874b678be652cc6484b5980024e2a585c44b0c5d2be60ea82c32a6d2bc67e491f090cb0ce419582548a07140c80e45698ad25192223c44710c92b7eb1f81730046025a557c1491f692a8622e842e95331424a8c4a6981c213d24ecc14f2a69239e3a1965328b91fb613c82488c4f4d8c9434471a16a195a1dcc62508de116a1a9d1ad22ca1fb218cc27304ee09fc13d83531abe22247a08d5d03a21ce41dc88e70076073ca7b820d063211c4152941906de51dc31383db0dae02bc9514471824e3d747b6869f08e1239e13f835311cd0ee613f83530772569c473ce250eb3259c7b243b984ee09fc1a98f411eda1d6436886bf07711d6613f835304f6222413b8f410e7235746af92368e7318a41b888e687731a7c0e883b91ee645b47b243b98d3e010c6ae8d5f23ea12fc1dc80af054a049c238d4531ec90ee62598029098a01147b28473292e23221a9c27b04ee0b1c13983530c4a34fc4ec85eb08ce17842f38d411e6e3cec34f83b90e723cf43b691f5275212fc52784710a7e047401995848e7317ac34f916d1e710eee2bd9490877317ac79d83b90bd6514c79c43b98c4a17ac6a08d3f264a0dc4137802708ce1d6432b85e7023a0eec1dc92b506a24324acc8739250527661a982770bd6276252ec47f0a22116a4ecd5a71c2e00b4b368f38916312544ec435384e609dc13d8a5d0c4a29a479e83530cb21184a9c8f3a86a729a413b827304f629741a98f3d0ec63d0c69f8d410ed21cec312803302822a64152836f04de009c0eb92a30106201482e88b1030a3cfa54cc141006613fc2c7946294d309cc13b827b14ba0d4c1eac5e9073d0d4e3128f571e6e0d4c32c84612a750d4e1638d490c4a074485a8625212a51541ea81d11a7e010c9cb820d06a6086443d825494bb11ac31286592d7e1d9c79b804303a24e5c307d26b04190a961528ee10c1e09cc5348eed04fe2972534c2a51dc2183c139839f1dbe09dc52ed07f1ce1287e3b186b0873f1894233945503a217ac021839e940b4f1c0c54955a056003c890460f8c1e3b9cad382a51dc225547388e0312ce3b924eac4bf250525561528ee10c1e3b9c4aa843f1c0608ec7728041205a1a24ac785f311061fac8c2829b0c223b7c2ee8eec93635504962920892e741ac3858b6a92ab3b94020860f1dce117442d94510ba612d44aa867b12e6380c025848127b61264816811d0aee14e43238ee91dda556443e921292e70104307947d1dcd25563078ee7054a3b844aa823b0462380c7f48ede92ab01043078ee728fa216c1528ee10d12244e5c691e1165d21de1c7852a8c1f0a94770869f10ee3b7c118860f290e226c87c82dd0562225c8678893207e244c8d68e029227468c772848303b63baa307c60f122621dc76f82a512aa380c12889731dda4d347724973922601041528ee110ee3b7c118829b2d3e189492e8ee3064626a24aac46927b216047f78eea890f460424349139ce20a9477088772cbe3b7a43bc2a51dc21a7c869887711ea39c243bc46910ee380c477c29327b121de23b82a51dc208ec34f953d091521c6a1c91388f5f12a42614745a6da234a307c58d1dd10bde06680f0854b0a9417b44cf827e0fd2152cee5054a4e3c773449f8c3619f465242a5854a0bde0658e02854b3b9417b8edf054a35ac77642f79dca0a94776867d0c36349c692847b0be6120414480cb1c06563c52e887d11060ac402190cb11c21fac813809d05ee528c33880590d4e127c7778ee30c1e1dec2e98eeb2af64c2a24fc45d28f639c41528eed06f60a1c5d786a71dde1d145d987730e564e8a152c8771c060a943d78ede854b21dc70182a510e23b9423f86a50be610fc7ae803d093e52cc8f5828f1ce23bac9e884cf0a6e3bbc3b18ee3237e05841408a9891b34aac15e8899804a409a438c8711c0621de9388edf1bca3b92438c43f24f1148611a8f4087ef59a436b42f78136015c17b95d1047d0f0e18083c320721bf20cec19d0a4221dc1fb4723ac4628721edc3db24a51c4e1ed95f88dfb1b7c1c783148da70cfc12a40d981b250321d2c3a5266d1b263a6967c8d834b6c23685eb24aa4d8c29e95648c0312d4b5145c182b2)))) (q (q (ReplayFast.packedGroup 6 0x349609c88089a431bcc1914015802a07a268ec4e909d62d4a3a9c4670ea5346619790c489e34ca42784d159cf604ac7654cfb8a12130425f8bb299df13fc0958fea99d30524672c1731f69335e1b782992775048e2c28122994b118435085b325b931ae652813518d5332638186ff18ad30e606a827b06cd2cae5958c38998f3f3c08c4cc1857a2b7a56ec47b15b910fe21f936b1d5932ae0e8829129ed3296add8c6b02863a3a64bd07509d213b45ca4c8d8f764262635cc6b026604dc75c4c6bab763a22623c0532c110f4628a84832b350f3e1e883cf01390ff61fe88ff0629033629e83fa80db0d7c066806d01e530de23b95e683f307e4a4d4c2d836e42fa611c35905de10521d3c351074e10523dac6e30f6915162848544901320240434c1f9c9e1e1a5fbd2ef013d2f0eb8880f6977b00d4a144bb3a526457a4f7c46708611df611080288a6b0fac09c90628a630cfc127449988aa114424c436d89fe04c414196530a4d070e1548652837f14343958546833b320464187a91819018e0318127033a06fcb6b843f02660a94019811d038611ac3b6951f1c220db420382a3077a2dfc8dc88e5214227bc70a436d9c1a381c34f80330386547c70884750eda32d4658933f04e61df4103957920ad070e7068e130d22070c703827f267e11d48998465176638420e1ce0d1c261a44203836d098214d427b85090a1a14c42968e1127ee224c44b888f1142070c70a96f50b9a1ace3ee93890389070e2c08475096a1e3c38595870dca303c06d8c870f2e58a40e145359c2638341b684650d22193470a86e50b321c2c29a8e110b4a1aa4640464d8b62544229ace0d1c261a449fb8897114212d4385930f1c150db670984650d224e7c70a85990e160db42a085470b4a1cec70893f7113622a43bd87b686db119465a8cb10a161434a0b885f1c0906fe0ce836d024e032c09f807b087e04cc152811d037e3c9c20587650b6214d432687dd06ae0a641de464da1ca1434a8f939f08161d942d8938924ee070c1db8b7f0552500a29acf011e4a1a4c20587650b621ab430d87e306ae0ef49a282911ded06fe0ce836d024e032c780813f00f610fc09982a5006604740df951f1e4a51ac40390e708ca2ef486c41bf887e1e3c1b68127033a032c01e88230e163c0434e81bf1e461e3c358888d245906fe21f878f06da049c0ce811d02660a940658f23007a208c3858f010d3a3c5c264864d037e07242b285348c9b5c2429ac6b118dd0db6065836c873f4efc96a436d8a6a0e7c21f819d0266049c1528033027e0474359846517860db4444869904fe19321b6c43f0266049c15285b1006604743b28a990a8a0db404291e3112a4fba1b6c50d08161d942d88273077a2dfc1ab836d17e71e343ee4bc38b623c2c78e8a990d3209fcab88f1a8d671acc232803d10462f0c34c885508ea11cc899873b21b23c6a5e1cf330d3e48aa42ac69904fe4cfa411d06b0dca50d229ac133024e0a945498f052bea3bfa1cfc127006604fc29a8efd0d3e19341398277073e3bca326d3411e1514d608e812702660a940ce843f006614d414c876d0c9a562432990e50d611936a8f862b00561df404291e3112a19342a48d3c8c9b1db4315802b0c991df62f5876d04ee34a4326c2070c4a4394b5345358266049c152843f2a3e1db408e819d0c5600ac23580331a5a3c1423a858121ae09cc103854721ca4d8cb53443f8282018c0938e0f010221540ce8f21087e032c781443f80661a7c78c934104e609dc13f864d1df106760a0819d024e04cc15280631c1e34e469b85350b523ca421f8f5d007a47ac07b8da10dde1b5c253928f1e3114d621f8534833b06743158133024e0a942d78063023a569cb6b88eb1c221df470393c92246385470581b12e12160c26487958be6316a3bec5af11d6501c16386ab0eca102cb4b81c5039259fc286938901e60d8c3ee470dadce076a113c583104506760938063033a569c705419d827e049c09982a500c62f0c0998127054a018c09f819d2b4e384a0cec5af11d6501c08e876d0d425a5cb31850b0a1a1b942698785033a06c62fc8225044e409a0cec5f303623854798819d247106c63858c9719321e5463e419d8be613246368c6918b631ac3ca877d0e121c34276819d14ca06c46004bc388be16bc704888922ea48e454992dd0d423c2c112909d1f1a2414acb80d4978317cc9c2958e97671cec86c4b8b8c4a0a649dc44f5a3ea576a199c295073d081e655958880c70ccc1038133024e0a9409f806309ea3c0403d8f17080e0394019804b171622143fe8bb300c92e2eaa095ab2c823c8a27ac063066604cc09382a5027e047427a88eb1716551ca2b4b8b8b5e41545c588891ad6486c7794b8b80b6101c891967f01e60d7cb4644f589ea3bfa5b4c76d29dd13d62d788eb27923c2c78f8f1b2246101c38585830ef641dc0e28c8902f61e2a031c3330266049c152813f023a2da45c58bc1006608ec03187f9114e16bc07294070d4223ac4b38f1b1e163c7c3b6870b0b06150c25a84f497830ccc5c58133024e0a945b480330476018c3fa91e328d623ac78e95471e5d2e2e5b480e50666081c0998127054a04fc03d8b8b1e4a09fc8e34b8baa3e3c8caa38f1696d30ccc1038133024e0a9409f811d17162da25dec73b18612da616380330476) (q (ReplayFast.packedGroup 6 0x5882676d29d0a2a39ca5b3c31301792d261f5927292570fac7ac483f8fae1ac21cdc27506261d1c1cd438d80fe4cf2008c68d1c7d002e00580111c3a032c0058f471256002c74584770719189e14284a08c3f10a4313400b8022002c2428ede8baf5264482400b8022002c2eb861f00a220fcaa6889b11c257d4b6e8f4d05622716241809a907f175c77e800a8c3f3bf470c45d7801624ac00885d7090a20fc30f83e31e9d20fe239861f1e9e3cd423380350d0e122c44a91e301061894afa8f4d09060c4422d85151bb5187e34f8eec8baf11cc70c838d86321a34ab743619c06499a005c38d06c224ac30d8e870d3218ac67980111bde11cc21080ed090a1ab42f993812716225444d8893001634dc470903f09ee5b7433892d305621de426285551d22120ca54856b030a0a94b088e8f08ca48c470185a30e2246d474a83e98e162d9a1c6c36112563a1c45d8e8486c324ac749838d07aa0e344958e870be63a14118829915f217e493e824f20820cbc1b0841713ca252448084eb13890e3649580111bde12141c683e3852a2d221c6c92b1d1200446f78e871d0a20fca1b823108e61a7c2f98ced19e2225444d8893106e43e43f5903f05c60b7430a861124264b4c0ed83e307d20ac415987090bae003c000804d098e3a4442e94a903d20c4435b8167030a0e34747861f21d20a9277ec6991ddb0c64952483f850209d474344a18d221282277c69127021774b1c44498bfa13ba00cc019089220fc0f64ee9891622548b08cee9dcb4c440604d4ba5ca09ba495c8611255038e2ee823101c530de3008636925711dc6a58469008241fc4398273023a0a5c1498ee512563d1c7a98f390d3230dc7b08fd71a9e0a947b180a506263ba49fb4c378d325874873889b29e124ae772907f05260a5c439811d04e601042348d4b084224ac7eb8d4f054a3bbc61b8eed1e9930de340807f0a02160461b4eed9e7e3bb405283130462349c4634eefabea2412775c25917593ba644a82311a4d24ae2108ee520fe0a5c439811d04e6352c242892b1e9609243a6967d119a234cb08905d054a4cb47b8956b1e9924ae6a5907f052e0a4c77286810082306c439811d04e618ac2428ee9265a3bac35685f9125658743a688d111a6229482e8eed09f215ec2934eed8d023cfc2f98231249924ae340908b120a59ec27c85f3119a24ac75d4eeb8d023cf42f982310bba184483c967a845313e42bd852720ba08a2774c15f10e53b9e2ee836c9dcb41fc14980411836352c3158011090a386470e8e170d321ab412885f91dc717cc1188b629a9f11b49ec84832321352e2428041252a306c7b28f4f0d1a1ab42fc941c9a4f203441b914697ef17cc5be4ba98ec61962572c8af101e02f24d4c44128a121c69858bf68ed7142c25f946080234e3c008424b828a4802008c76b002103fe0b3818524ae0a92008c8711e723d1c008965f1d1500467a38ba910e23ce47a3822f00b6121423b829b00820944220801115ca3d8413a969f1ea5038e31b8007071e0b8a024c32304ea26a2008c8711e7200c46938e8b05363f9c1179437112a224c44b881b106e433c82c91ab001e002c0068011008e012407182752c4d038e08e8d4f1a963d4c0a682a501c613fc07f90bb0fce0f1c1254d278632349a438cee31d161dac4384ee38ed63d1c8408ba99eca1a6423b8ba909153b86789915c90e33d1c18c88708ed721843b584851e8a06949c9889523c6243c7708f65050e217c7a98f39057a51dcb704ee1890a069477092711e713b862428f45272622548f1890f0ed606941408f53234a5b823b5c4851e8a1dac89c4edf81963eb20ccc14906de56f20cac62504e1064692290ea831f063c0cc8195032227fa1b6c74d06d939de2db89d681873fd42bc8ff6817b030c00280bc9ce3166cac14789a3a2393c3c44e0388ca120c67d4deb8bba5b349c049df93be182c4f34dd9806637626f3c42109f2488a6f1d5290111377e6ed8121218d376e86d82a49bb3018c0444dd5a196549a5accdd50cfa186c9a28f8116b2553a6eacf871f8e00d434393409b830f2c4214dbd86de0524ac582709b73012c6dac4f91bd1021611a828b052208ec139829700b6411c01680850ffe40fcac78f7e9b27117c6b3847f19f5363611d82351f091bf61c786fc9b17102c3f14d89875610526c2c331213d1fb614187ec8e5b1cb481e48ff8be63ffa3a7c32f22111bf636f86fd11fe1d3a6bfc14d21e535e61ac8c2303f650925c1c331067a1052179c7cd05e50efe2f98fb8846f0efc11b83688e3f22247be93ff170504660b281188da70cbc36940d789ae035c2b843698e3e0efc1c083689aeb11649c14cd78c4a335a326c1570c992a662d18a988d8336243604d03890239da60dc2c31a050e261c883888f431e8460d4bc982562f226a1cd4301e934ee0198d3a87ab0aa41ea4d7188da537a6b4c4812785359e22f91d68f9f1f3c9764ad787a62b5a2b4c4ad0ad1358e010929490f70c1c43d405d800201726b0c03324f5357634095e89ab700ccb374d5188a63c326a6c46b2371306e33d8c1a9a8709fc8a74d418d0e591a69ec02f1fbd0d2e0c6834a9a770a1cb444d398dfe584a69bc4212bc1340613a940e87ff34041ff4d2f852e4092179c2f308351bf61a486fc9a5b0a6432c4d298be62b72693c68d267d) (ReplayFast.packedGroup 6 0x2cc2368681108223bc70344b9809212f428280b310c211b477890890016376c9c085dd1c0e22549ec90cb04e659ea059c0b300164c7428284bd009212142cf81a5097a141425c8f068b3f483c0aa8e0725b2384a282c861009235c425e8249109a246c7db807f08e64e0434888951136227447088330c364e2c69b96dd0be6013c282867107960adc42389090b3e1dfa48dc91b109a267e0c6899e9237213425e8049123626a47db8d4f1fa126a625e891b109a121472189a91ea5246e94b84bd00820124b4f8249109a063415584852672179c191931d2966121471483130be611045e9484d80921b66844800a897b012423684730166002c25e86990916225486588410db221344779483090a382499c827d15d1213602480b308e612f434c848b113a20cc00586d900823d5ca7a88bb1de51b6625e86990166002c239848b113a20cc44a881b0c560b1c02495670db2520c48d8905023e1214070859b03523ca42d186ad13ad1b66239869909162254865881b0016559c41b8a1f0db235c44264a1f8d32002c4208041090a4ce42e98a6129ea38ac4828279143e1282530c27d1a0218c47198a1f8c323c7a48dc00b0db31a6436c484f82b24832426cd4f120912f625e80b30e4b43d400544bd8166002c1638049097a520c15588890e031a7c39244bd808212f4059800b00921a7c3808f591df51c06059804100160124b4f92970e011c962cd8f2c8e031a7c24293391c0a38242e982311a025554a7144bd8166002c1638049097a0aaca41888908e603842cd944519e10aaea41848525b649542f582ab0d8214e429e86ff0e022e0c32987dd0d6112f602080b3058e121425e8c1b0d5a17e4b0044bd816601040058049090a5a7c1658625252e0a6c1888af926724974719890520da0c8c25e46d981c2166c8aa91a119e112f613a831317ed0b2e2c4891b2acd02ce8448049816601242348f8883df287c32c4193908238fa059c0b30092002c0c9899f263a38fa059c049001601042348193090a0b1c34f80b30c564e0444d88e103de0a4c8ae815f29461ab42f996dd109e0ac41659151073a30520f7c69f108222ec71840b38092002c0c980b306664c7473340b380920b1c0c992c104a2002c020848501660a5c98e85f31cce2be42fc8441165902ce16392c10d3e002c0af80b3111221347f74049a0fe0a4c0c9804903de2a4cafa8fa683df12f44398153032611cc0f78f0f2826177444a88371a02218478141ef897a01244398153023a11a405286d91d6e00dc83f827308e6092418994130bba2254449880d106e40fc06080b903de137ca9046d9814a12f4024887302a60474239869909162254449880d106e40fc36c8a931ddd1b6601b804108d20c4c84a80c1017208ac06d84df0db201c225ec193097a1c9483f491ba822521a392c29b05263ea225ec0410326416402484691d6e01040c9903d0092064c052907f04e621cc0a9811d008211a414d8889062608c46938895290e16045499014809321840c98049097a4e3c8308e30897b556c53087ed1c7e1a647ef404990c201040c984bd1e56424c7878f0300820ccc312829b1df2497412892c100911bde1918ae0897b01042348193014a4a147338fcd2ab6222409484bd20c23ea225ec22f209e09d483c419390c241840c9908b1de211a437b8f07269a381c25e82490fda418a37bc19321164e3c25cd2971c0d064e34f93ef112a458486592850326422c23486f71df612e40058fed097a3bca25cc8732ab6047477984b9239d1bde234803927de225441b880d0462428445d8889097b0a5c9ec44b988963faa16ec5950015064e0c993ef113643e444a883721961a7c25c8e131c0a09e42ee80370462128407182dd03da186470482b103963f0225cc193084212e4b288e3489734fbc44a881b24ae42ec1e3842108e60e34392812b06060294020846911361fac41b880d22c21a7c11890952102002c2ca95ed096a12e425e944b0ba6185c30886f70be2246a840d3ef112a203441b846900820294118812b212a556c84050a1806e050c13a83132133005484ac2750626451a849c15321e5422e2398cee8de31bc4a255081884259444444cef8b1a510c6775079862641d669387f4a0e30cac18d4f89a4663e249ec50638e9a13ba82cd2951e5540f694a8fcca07311cc9f2502b8d3e3d6611894f51eb22222238c29b0c4a358c238484d909a43e4867889b27023ea49708e669fdf538ca3f8fa89eb33d64a714fed8b2a1a445854fe9abea3e124d4c4b513513f7e9c0934d112a226c72590cb106e43e40714fdd8d221a7c7e64fcf8462538a7e4c4f708b53eb63a6968f239d3dc6289845a8ea3120c3a84f59a26a45527a9c04b005e037c7a991da9eaf166c5a44f53a2ca557a585cb0b1e9b18045ba4f4b807607446558c47a8ee311c8e54f4586de0e127a0d11121ba46a2747c5150bbd2c2e3a68b0b1d1d335e2878cd69e7b189414c96be99af054466b4f3784e6507c3f64241852e0902798c68d1e5b0fac24891a124e53ca6495836707de092278fc46d1ce71424241845a98474d5c6114d5d88e610846ae8e729e3302848d94f1387c21f6a786c74d0b2a537444a9161219648fa77ec2791ddb166c42446c985061b2276fc1371fd53a3e3a6914c940703bc0708a029bb71a044204cf187d6))) (q (ReplayFast.packedGroup 6 0x1c24295f503c6032c1f141e3809237f49c5804526d1001e003804903c612dc256818d0092078c00384891d464e04449903f113623843488cf719ea11cc24285f30c3608ccb6e938b25a619c475082b122d613143bc94a909ee0694241856b030a1ab46ae803d1d3e11942d18e03086e208c1f48ea4895b01240f18007001612b425bd38f1be112b602481e3000e1224751823315263a82244c1e30092001c2448e9f2bea0c4475044a5895a134a244c04903c6001c9c78df12bea3a84549800b090611cc9c98625112a1084676859519ee33d425240079bca001a20cc4bb14d1001e20c80cb000d0ade90a84dd18b1001e15b84730b1a122444a880d000e12f400544a588ce45841c695ed0c3212d494e8fe328590c063128300800f106401e84a5056e11cc2c68489112640fc44d87eb000e078c0248a931d5e17cc343938b25a608c4000800d0c2a137427284670b1a122444a8837101a33bc85080bb1cfe241408e8ce4894b23bc15b4419856e10640f18049090a23bc9c58dfd008a377a20cc04903c612142208df304a208c44b543018532521215bc2b7090a11040f18049000e37ec2358cad0c5600ac2f986872bc637f42418509253a18849b185f5085e18e461e42b7800e032c34382b7001618ac01581e3009212141808ead19fe17ccaf1803d1d5e120c284929d0c424d8c2fa934306ce1ac441193e88603166c248889b0fd643e40f180490462538c23395e306023ae42f98d410c2a174c385862505322ea476b4301846235042e983111e7a241215bc2b703c6012454995e31d5d0ade4648893207e226c3f58895101a078c0248231152657d476985f327164b4c6a08615000200342e984dd09ca3cf425c890481c7208c915400783c6012400380e31bfe032c02481e31d624fbc44a880d03c60124477938b1db200040068a932366002a071c0070bba038c16393811136238444a90cb0d2211cc2f9861b271608ccb4a8d732dba19c4027873d07961dfc42282b681c7078c02488bb01c5001e0f18049000e0c040658dfe86034e0444d87eb11c2225486588930bba1a4423985f32bc6186c9c595272d2a5b7490a867122d60a0c38587090e420f2c481877e84674e04449903f1136238434884730be6186c9c592d30ce215548b5400783c601240038eb101c733e467e86910bba4e0444d87eb11c211cc2f9861b27163504b6e8671009e01341198dc0800f078c024800708323b52003c2310d3e4e042ee827909de37ac44a889b0df617c4865883721f21fac0718631000e185c225861d06021b6c38588f9098e12dc05384a488331a7c0f18049090a1ab445d84652bc63b642418509233a17d4b0041e3a71e54e420c81e319e257d420c81e308e617cc9c98893207e10e4262884721ee375220cd5390832078c4848e3127264e2cafa889500023e9c8f180831526287a484c1e312120c447f44909a7de22548f1869f08e60c44afa938b00024cfc041827b1211215644a91e3103110660f18485083238a47c18f872a9a4e2c5ac95f5112a00047be8f8523c6020c54995f32cee002a20cd3ef112a478c0f18473271657d40008855010600ac71a8fa91aee3eac08e85090906380c2328547233a4c7ca1741e3a71e54e40f18419090a4e2c02295f5019639946efd369034910660f18ef308e63bc471f84731de200d40248687272657d499f88951f960a048f18a930492020c6ef811d030a3ed20f1cef31df2106434381e28caf119c3b085b12b822ab49b286569a9b43dc480934283c711cc01a88c9267e225414091e3010604741398d4d1192226c3f581e301aa547c06595f51cd93be6779868708e63bc401a848511924cfc44a82730502478c12480831e0e1ac477c8a1e9e0f3cf42f3967527713be666980629de73be47794efba1e2002a77cc85f1df210620f1c70b0be6078a77cc0cb2d4257d47354ef388e63bc442f8fcd1c86217c2398ef1006a12149c98b592bea22547be8fd123c657cc54980831e0e04840054cd38b62334a778c0350d3e533a777c0a50252030275bc5092b02120c146929d05825bba6edc5b513ad2f4e1478bd29bab032c7194cf1819638c25fbc2a327992f4ea1e92ab057a009417c809b012e101c9e88173253d24264848904965b143c3264ae9862604fc05e4ae19982018a530c0632b05287e099800a93534f8c0b3856e92374edc9974237870208da484ccd700c5241e26489ce91ff472c5d648ef888a23ba426c84d1bf923be239858d0912224c210962520712176162817b17592136865838d239e37b4b408df4908f4f7400544198832002a420cc630235167e0a296c2832700cc42a404983264c1402444cb8996217225cc313017d064e8308192848702bc08d419390c201242cf819309724a5c0209125090a3f7460d88ff0d5a090a25cc4691082064c9ec8273270217746ea88948327010423480490b3e2104892800b2582064c25c8e3f1cce1a7c01b8d7f108e392a25ccde51081064e348819304f212e2423c2750626538c09a884b002b20dc00a8d26908301242429125034a167c7c180490b3e449400588411c624cb49198fa7029a16247988f8e90831a7c420459f80924494005850588e64d6444a880d097b4bec9c544b998a63f7a059c23121410126024846d0972241c02484bd0a0a12e401f91410016) (q (ReplayFast.packedGroup 6 0x3f14766827f039e2fd672f92291fed073e766827f20123daca7c880721ce549c2e9813b00861a4c6e78dcb00a20a440e88cab039e2a6c014815d015653aa5f8c77507f648ba5f1c77b17c52fbe3bd868517c7160c0ce4bd188ce51a4ad747978f1e320c0ce87970f22408c64046518bce19420cec78f190a2234858819c8f2f1e3c3cb819d8cb60672398d33b0f0a1cc422d4bcd825e560a5e3c0071c752b5693b909d03d51ece5de905f0b3d1e7e58f8ad516d91e6e12884b712ed0c5e64b831687131e7c1c4879b0f661e8c64e479b87121e7c60e879b18312f060aa92da972f11ac22c850d0a16178c3284b918a7e06ec2a34999934227a41c3899896ef12d492a44198b2210625b9c47b178103fe0be80fe85df0bbc6bc460f8d9a183a238d0d508e12c1e22c8d4a87570cd458342f387560bca5b7c3d524d9134628884d096230894a5a46c388ca33ea1fec6df07f914d613d853487870d241e1460f8d862e5a01fc03f0c1d2c1e19f9166959f4544a204acba49e4c32561c4572381134605684d0933b05044ce4a2b86620d0412a49ed984a328462249e180c626724efc00b1ebd2676761812b1cf105d67dc8ea902ea3eea4cdc23b1d510c5e5c88a2a840703c445f41f7862e07dc1019252932b46dcb5894a50f6627b24bdc9e713d61e444f44797990a320c3cb8c0c8f6300ec20a90bf2b211eb6a64807a870326b44d0838113d11eae467807a8f4b1d3ca804383870625ea0cec19d0f4a321c3d88c108f4b1eb43d587a5181d264e5b98c3b16a51e9e56187a7159e2b2a1c5ca2f176e13945cd438387160e0ca18438b93260e2c4ce47df8fbe2f8c5fa47df8fbe0e3c1c38bee8fbf2f1c1c08bcc8f432dbc5888387160d1e764ef860d0c1227823ccc99513360e041c78992826301ec3ef81311d950e263cf908f19021e74606437f86fe2ddc1c48bd107062fc2176c79905da327c3d087a518410dfe1f0837f16ed33b60948f008def497437b4ce587d6162489b497d9f7a3edc77f497b92f625f41be897e987b20341294ba9801e365a5accf8504f624122c3c3ed0b0e44da595c2310532258a55fc805106240da558c2772b3d2816502809894d31c2c7684a4187d657524cfc4bb133d287e11885a5112927be13b88fc937b20dc68049b9932e3dfc13d8f8a932f0a044cb499f8af613e48c0948e82eb05d47de499784ee0922484d1f31e01240e27c8143090d23e623383230de6179ca16483b806e0c4c680883b018123be25d8ee491931c2c55f421b8436093a45dcd2710f911c6237829b08e2051c047447188de11c2098c1311cf52136139827b109921ee8a48f0109ee4a6a426d3b900f5211606c84d886a702941a9477f888227ba390c13b1ca11bee37d880688e711cc1188df08b4b203441b90a086eb00f42f58333052a0744a2a83750b491c265588b2a8e034c9c22d46fba1f2276a36dc2351f0d1b166cf860d1af918e68d382488c5f01ec79496351e9114162648bfe896f12dc71e82311c5d12de11d82351f0111ce11d90468593551c757423388de4f62003d38f000d0126b0a91cb2931004614388f4800f12140038011034a486c003829d0592001c0218485294617cc22089b8802301248f188952a9a01248f18895059208cc0088007059200ac02491e3112a232433d84730bd64954a1c8cc526c651cc25b4011859201248f18895119200442398997009108cea1b8e42838717ac0e14049809208cc28288f50baf0a1c13f82488a0b141402482b7000d08ce164804904664c04b638007009208cc93788f48467175c1648049000e1414119965a8baf3bec02442bb880e074415e82bb0d8a0ae4b6f824508ae49d2282d30100910b26065848505921ab4003803b009211cc343938b00024cfc13994a32c0112de94383668593001c31785eb2972001a15bc13300c65954005423387aa001a0f1c27b1a490126024899f03c5012615b80490d0218ac0f184850d5a17c4aa6889b113a238441982c92dba08cc1588eaf2952059c0c28a411ce90b262828007008601240f1818d056e1a04242862b0d5a17c4aa6889b112a432c1649435097e238491880ed2dba08cc15884b71a361c0455285d6896f01444e242c98c36174c31887eb11c25b741648d40856f078c0c68485034a1a1c28281e3031a03b40038049090a12dc8aa889b11261fac81f8d1f08ca1ab42f981db25a63b6428484831c0646748da85f50ba60ada25bc4b70c5f001c24283e283871db40e1462388d64752310c2a92d7d1876a9792548a0b078c0c6800700921214282859b0d0e0694af184911d5a3b4c44d889d21ea23844198dfb07c63b54b6e82b12952059c0c28a411cf917c622089ba8a0b14140f143f18e92176c317423984720fc417145a590f608322aac4e51379131e27f964286e713640e880d886c305241b9811683c7078c00585f1090a1ab42638007271e0d8401d855486c31a1c0038049195232b46ff93810c3608cc44a8dfd219616941b044c7898e17c6065804927164e3c0228dff26d208cc6fe44c78be24e3c26345f1800e010c24286ad0aab001cb0084ef844a528c2fa8bad05221b2c8be817306f1131e0248473084237ec6f98dff0d0e4e4c30d8233109a225225ec5092d3112e63118f7083c7078c02d84b7800e12b62428f14891354bc62e41e38016) (ReplayFast.packedGroup 6 0x1f8438b845923ea502c19685f90ba117166128f948923274c24885c5184a567c7cf40e993a601bc074942f10ae172419085f1055e0e2a190c3211f4917c62d887651b1517267ca85dd2c1d171674e83218bba13246324053807a134c26c90e10d7e0cbc19f80530efa1c5c1278b5c85df274c02a803f01fa10a403484d305de01bc2e280e885df01a426989d301fa0bbc19085c5886a0abc9cf8ffb1f4a13241188b46886b2bbc5cd823118750c8607e89d30ba633bc24842ef93a62c84190838b055e0bbc9cf80e885df3fec2648a6718a202d45ec41f38992299c63784eb18a103a6483849080d31afc6984055807a03f402a806901d210d47a092eb06ae4fca074c0fd00aa01a407485ed0b9a17c20c8cec1183a13246284069807a4e9c0c881fb03e62114034827f171901a69448ec080ab00f4034843504220bbc02a94ff27e5015603b80550e1236842fb42ef807a4e9c0348191886a08443038da1203501a60c886bd0b8a01a407485cd18ad03a601e807280d306442e486d1007a00fc17780e900d2410403693d5016205cc41542ef807a0bbc2328431274e064436884d3007e03f44cc8b5b25123fea4ccc52d18690bbe0c88da105dd182e2648ec085df00f41778430832300f417781908be352cc62b42ef889e01449ea809a807f1a0c07e85f105de182c70f823b133229cc26080ef01ca287452a8251085200fa539ce1f047611a483f8bf101de039450e49999c3e08ec2db8f690af22d44369857301ca29ca305c5f105de182c07780e11332520c03d827d052628ba4ccc251096e03bc0708a1c8c17182c07e43a78be62d8a177c68305dd0e069ab8c2c85df17c402080fd05de54bc439907f0c16273c29e853902b23f5c4eb807b0aa2153c4af89eb1a5e0f7c4cc83a7070130962ee941485df0104a25887320fe271c139860b02b201ec17789ad07d6277c2648c25139d0bbe177874f2042325e02880708c1739dc2c285791ed117c6349860b0be12fc612891e12369182e07e8bf1192e54bc67a8e8d1d821a4c26480e11856299c21494ff00de3194637860b168d33d6341952f04fe12d448389df0b0a23d4019813301c21ffc40188052062203c4189567017653345a48f170142059cace4c2589a61afc3688c250bdd325e5f880fd192e00f4a1a8ec109921a4c4e784d309b21afc36880d903a217ba678d39103b533be6ce90bd03b5325e5f8827f007a50d42e9952911e93096b8484d9065e036438b81f5176e13ac5174bf181fa2fc42db952f184a15e464b96e91d81325ea978c250af212d42db827f0d26317464b84c913bd30963498c2497e32fc407e4ca18c3636b264fcd3718ab21f40ed4bf18b6e2fc42bc8693097631525f8c5b71ed21a4c5f8858501c25c24539403fa90600fa291c4f90af21d342914c9d84a64c449e249f5826a27d2613d52f184d325e27c8720990b1a0c4a549198d06186c48c93169907567c7fa4c598e7649a2607cdf91ca6303c72e49a1846e268261dc4c91f2930962db8bf080e70144039449189223fd260ec4bb1d9530462da8c34981f13e403e8ebb0ffe456a5f8cf691fea1614b8549d384f209fc74e44919d825984acf40fd81fa1244524472380de29fc26f84e518b2215c6484491892203f44e990610d3e1c8a5d7c91310b5124607e80070922274c80186992ab61f9490780071ffa3c6c0338cee93a703f44e9800717e23b12248c0fd0922274e0039002892303f42488bae8e47094460e89768923303c248869913a51246607859b0e461a64248889d10663084a418c1098431a64437472384a230742cd80410d32124444d90f928fe2d4448285b7283e056413982e301de1c8a60ecd8d046238ca607c00b181e3fca608cb491209303e44a90cb0b3611a434c923327b221bc4eb82730a7236742e9942e97e309fc99a4baf975e03f25e2c2790bba21225d7c007001626dc7624b5b8c9a0abc62f8b8c9493001c7de49d39c4603bc072894a937b03844a5486f8b6e274c4eb4827897e2a923d8caa527511cfeb0c88d1101e40a4850472d898e4bfc29445038182073e988852881fb073c7e2900f202203f40208d7122821cb47e2890504fa1a4c7e289051ed60fac232829327b22e1c8e18e5e84174d5c3d840fd8c3611947e286931b923734766827f2a563e8402189bd120a082c7b585b1027e00cc47190ff0112174c2ed85d50e761cfc40387ff100650d493490f92062203c25a8f23014a030405d830f071e0e1c06e91a90a0608ac43782db104e0ad407e420b920a54ac7d09231008609fc34983eb0a6a04e41158087100e074487395270ba650d41058f41215e038452441d38eca48c40218465081619349cf85b10a1a142c8fa87e3246e074c1ab8857041526f67e28ecd2a563e8413f86930522262a396d00f1f421774118890504fa1a4c7b583eb05c626f4425472980662f120e7cfc5201e1a4c5d781cf22f61ca47d08b17046217745ad901b191617cc7fb4729a01e3f14804890517ea3b34020846917e21ca43964bf58c361a4c88541cfa01e065c76681cf2a563e825d7d0091f8a403c3498baf08d201040cb89050e9a09f4b0c8bb911a2203c8148293016702cc7d04bafa01e186c8048fc50d263b34a958fa1039e442c48241cf9f8a3b3413f81cf17ea010c3498ff70be60a442778bae839f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21cc3f2907f0492047478080a505263e0401b831311de4f12061c03f099e0dcc07e84cf018611d442340c3807e0d9c06184cf092205d203ac05100e601d49ea9043175a0ce40d9872682eb001c7dd84bb02e9133e26780fd007e0d9c0618f491d5617c43b284651f72161423c84c9026643c407080330aae200c4028f01101e20c40a88ebf299a12d40b3937b017517c62e88eaa899f00fc061836701fa133c2488fc2899f13e42678eaa889f113c22a864c8ba354547e144cf8af24faa061c03f018603f21b9c0071d51030e06180071d5211d41248581099d030e1b980c28b8b16c40a581730b8a58fa1b9ceab06e6175c1248e3d2272200c40790cf100e439c23285d1027e039472484b5236a174ca9345d19c7a44e440190cf1f0212dc2ee89548b8b07040e2841121210dce01e8eab0bae3ee4264867d1316273c1b982ae8187030c2e244ef8976240a061c24909de3ab43a68691018513be12484ef0b93001c7dd45c59d56175c1248fc309f215e40f945598cfa522a277c5d709f215ec0f943d38296143c0b9817111fd074e2c28b48835f11e442c41558976148a076c7e307a61f6201fc0fd007e03b40aa81af03a6001c2c083f509a73e6c907800b007a40aa1fad20f0016520c798888883a7074c0058581000e3b1c34f94c683a7074c23a8007069b3b1c7788f9a83a7001c763900703a61524444889504f623da0d7c34d01fa00fc07680071ffe13e434f948f112a4584439811d1fd5055607680fd007e06bc34f83f5000e396411d872502aa3f9c1398441175d0fd60039007000e3b1c23284750b024f741fa8063001604fc287864d111106be1a680ed007e418434f81ae869b03b407e803f08ea001c7ff8ec70af61a34a48422981ca038471241af84a24fd44bb40ed807e03f411480ed035e483c00586990b1211a491993d913ae09cc29c9303289506be01f8c2101da03f401f822920c201ac34c88730fca41fc2c0818d139e275c0d781bb037216d44af89ad129615641a689eb0f7a34bc4d089e8891f57d47ec44498d721b1a0c9d6490c023eb2076c03f01fa08a40c984490016001c0768699091e2254865843481db002c34c848f113a20cc44a881b000e16240768b491d6a342c01e81d11956559c6238e78889300fc0c980fd08ea002c2c4820a88733b242d88ec2886b3a6c13c85dd2a4d064e07e803f0326001c76480070b021a649fb8893122e275c2d889191d850e2e117953c845308a401f42a79f1a4712114c4410d3226ea10ec4e51855082e42a93e6832711d40c940c3828608a201fc0fd007e030c10e820b1ff201ac1c5420b9eda10d47fc820b290601ec091949d1e49082e7fc8f6d0992161402084690b6e01449ec82a701d201ec1f5820b17fd10d67b68e6108d208ec2c280e723561fd43fc880d106210d48059483169201ea21ac0e7005e12ecaaf8b491e4a5304444421d818600fc07e821d10e61f94907811d02a63c94805807b014a3fe48308fa308f2010423482310b4a21f445184c90af212ec21c84491075087601f80fd1cc208747d1822f1ff2109eaa088850ffa4772107d6f70ffd030e01f821d01fa083c73084272016030c21a44918b62055c20585f1273e53fc0e444359ff20e2e264838a841f00fc07e821d1ff23b3c7d1822f2a82083c8ff44279d9e2ac47d1438b8d12273a1b6c25112c5087601f80fd1ff21324344821c84972d24019928b105908760218373139d069e78981a6841308ec02ad2a7299500fe341820920c200fc02a8209043a010c07e824b06da01ec13e844122fe08ec489436d86da074c7fd88391cc5074e5c4840b0b621f840e9436d9a1e3b4468981d285df2ec4478429fa642094a10ec0fd00aa0874104424b9ca611042648373185508760218441049608ec59786d3274e1364615821d04fe182a10ecc45165e244c303821d210a5c32125cdf904fe303a104c68300aa1e6a0fcc3131f3d0156341805483e7051412540c3aa5e134c034942e80ab00fc07e805510e61f94907815320fe0a4c06140e9aa5e1364a2581f501b1030e03d806b03e6512c07b83fb01d230ec2648ff501863b9c78b41f380f6174c58b80e9187613247fa80c306da3c5a074c07b18e21d347cf823106262d1c0fc8bd880d754bc26980692895015601f80fd00aa03a417781f300d650bc104829f09923fec76085b104fe2e8c27084e3176e53fc517429f98ca2e6c316827f04fa31c44768ed0841303f401f805501d20bbc0f9806b285e12d401e827304123fec6d78ec11b66074c2d8803300f604fc0c880891006203c14f838b086a14f43f181b7084d10d655e84e11591109e0e8805100e200a42778723014217f405d84e319010e2e63b84e1191d0a7e62e8ab518de052c27692e71e2d082607e80e905de241a0c8c35710ae5022035c0fd007e015407482ef03e600f414f819103a20824106806b0de6489214fc0fd01d20bbc1c5424ba92a092a0f9c42903e610d4213827304fe09f414f8ed11a26074c03d4427885217b42f284270ba6241c7fd8daf1d8236cc2d891f526fa14fc39d960d1bb110d61c58191931609fc0c8438b84e6241c190cc831d8107ce0378b2103f60e2c13f81f31d810bbe01e837281d3015401f80fd13a60bbc02980e9086a0abc2e2832108161244232942f0b622e242f8864d0982) (ReplayFast.packedGroup 6 0x1c75a8f0b0f5a5aa20d9c0c30166014c35885b108ca1ab43b092691526441c19985b1241e2a4c01e867b11f2001c34f8ec51d36160413a823106262dec580864704ae407c5ee8bdf10ae17f45f040c38166014c35885b108ca1ab43b0926900a22a4c298920f00f6030c67683bf1f723f147558f010992076c280887d1036224480e816706ca2eb4a2a822511f2077c7c040c38166014c35885b108ca1ab43b09269066601ec05980530d6216c423286ad0ec249a4549920f007a030c7d08f231d9a04fc0198275046202942248088818716c4232876124d2483c01e80c31d8239ec74e81db0252029413a8231062622ea061c5b108ca1d84934803d034219ec13d806301863c5c6d98f95014a140411883131a4e212c16d8167112220840d9881c85b721745d682b105860b6c819927e8893201c40181b3907a203c84a40c3806616c4232876124d2018c13d928c81672a4c029867b0d5a441c05981b3252e030a0efc31317ad030e247824901863abc0ef828108922d62247cfbb2bea3f2a0d9c0511526014c3568531220e3f0c1df8fb91f8a13e42bc84c903b6220445e855d02ce2eb411289cc8167014c35692971526014c3569107016606cc48286b92a72123a0d9c67b0d3e1b440d94531807a14c2368c4490d3e119c01e86d11d4243f450f95ac8da3050c4cf46b9abea3ad20d9c0071d8502ce03d86b9007a014c3568467099e2a4c22488f90e121b440b180b31fea07e42f98a9c816709ec0198467007a022440387ff100620f481f880f036602ca384ce9d1d963b0476682310b4a3152368c173175a014c356844911f200f423384cf00f62a4c13d86d11fea07e480484c90be62f5c5be825b26a9112692a844906e91b4603d827b0d72014c3568467152600f40198089100e200c41e880f016609ec35c803301121ffc81f80530d5a06ce0ed81b28d8f33c478b46bd81a200a234fc27b0d3d1ae608e8873119d1a7e09f88088d23177468046778e9a201c40290e720ba292c8e7465788d61d842d881a10552547ca46864d16fe49dc286850b2b121f7437f85e28c3f09ec13f88888c3b08c4678431b86460c7418d83510d762fca305c313027e02e2303c74d0e8a473a300c22b255d17de8b9888904fe3ad22f8c4030fb9038e356805380a61a1401e878f01c62a4c80b8dda8ba309ec52f40539526014a2abc51109ad15462328db1286913be3a6842109fe0e343f3887d11561cb2248c149038911d6043880721ce5862238c4651531014e035847100a5030e2c684ee80eb17cc5f2405380d618ac029802b00ea030c24883671d5e33fc5c085b10ec21a1c2c08474892318ac01584670aa23b6c68d85b10ec212445e89269120a12d49b18e7f02524a1c05285d30bd620ec75045518a3a18ac015868d000e3b2468584390ec21604244cbd10c3e30ca23ac48917a1030e029807501863abcafa8ea88187014c03a80c300ea01ac02984770d1a001c7618581097613e42438903133a33a475a40c3800e3b12029c07500d63b3475586891a263b042f984c906ea3a741188cf10ba6014c6338257168d01d601e806b0c56030c01584750aa20d9c2d88761155a2f4425f84c126c64a1c21485eb0bc24c948fa807517851546315802b000e441c2a890050cae00cc139943a8aa318ac01580070d3e16042a4839f112a478c47a82730cae370c1ba8f9c88eb030c0358475149257d4b558fba88eb001c23a91071ffa1a7ca554475800e11d42c0869f073e54546db83751f2d05d64a589cf09ca137c4f38857138d030e03584670aa2030c1b382e71b0e00cc2d887610922195c5e8926900f609cc25a93631e02018c94380a50bd63e041899508818701ac2a88467018640446e58dcf0b621d842488bd124d201ec25a936300c63c8c94380a50ba617ac41d8fa0818701ac2a8934f02ea36cc7fd85b10ec212445e880c300f612d49b180631e2e4a1c05285d30bd620ec7ca417580a24d3c3448467007a13240ed887d101a20dc01981751bae18941ba8b8b109a3e9403d8231062604fc84c41758be611f423385b10ec205d49348aad1f1a018c5e88c67156a03443be41b78a66415a03ac073036e01d22a8c5510ba23f122a8c06b08ce00f426785511fee1a24a0e455180d600f423384cf00a206cc3448550836706cc6d983748aa313242f98c670a635c2426c861d00e20cbc29844cfa96617d46d0843687a717cc2648c66838300d4a9141b3864209dc7ca4175812e0ac41128c7b15b6154c2a8867712424b4a076c0ed223901ae035803f01d103f6264855681d33f1c0038fbe8187052c0b983d301d60702035c0fd007e030c0ba806b01d2002c00381b31c76039c1cac4410d2251b20d9c007293a25f2074c0e903650dce09a8248836738f4aa38fb881d33d24919949d1f720474484406b82ea00fc07e806b0b6e06ca035c0c302ea00fc07e8f491f8615fc2db806b1e9238f407380ef128d01ae020846927b23ee426489cb01d201aa0bac0c3007e03f40ba8373099e2f1c84483951f75133e90787e51f763c0c2c0842100fe1404443437381fa00fc06181752ada22548b0857b09f21a44aad82490e9a0dcc29382731ea10dce86591610e9a30dc29141b3800e3eec2bd869113ad05d60ba8e3d211221cc7e1811d028e4f1478082e5115d05d69078fc32ab6)) (q (ReplayFast.packedGroup 6 0x16042448ec90e161dec082865b137d04165988a57020a4f3a39bd3331a9a3ada263c485098e002c003834b1d8d131e07a8381098e010c232848508825a848bf8431296654bc39b8ec7243e3b6239bc465008612142208431097e12d4b5086810efa1cdc3cdc2bd15951df6340861b090a110476293f70b02039444988971142561c76484390b8a2494ad28e788ec701fc6f444a18bba1a0430d84a10032569446644c7ad42131c7638de51d45131e2638cc10ec5131e3408a4d098d1d8e3408e9b1d8a39e4018823527ee03942808893112e45aca854745aa8213c626484f08e6f293468d4381890a11dc1c080070d0e268c9c9889523c6243c39b8fff0e8a3c547cb474585023f648d289e08e6f001c6db848510be0d2c1438f971ec20aec7ec43819d861a1c1c0873724e23a7a39bcde51d850e06ac7888311c212140d2804b1daa0e0430d8d6b2dba2dcc74f82b12b023b4c2a68de900fe230c73e473582e6491a244c7610d4616c4244472da9ae473235cd12f0d85195601193ae890f0394243459398b2443226ad4e100c6243a22bc0a502520c4c78841df83be2f1c0ef8457000e13545e48efe89ab449435c4457800e54e4754443f800a00349b942fd8a3a10fa15cc02d0ab107be23386250532177c32a8fe303dd09161768366822b438426a85170229077e17e8861000e077a10fc4411821077e6fb8477043e382c396812f01ea077c2c98e590c36101c66682bd2d1a189c71694990572091422b90ed0139164e0ef812f09fe0af4a1e869f2d6a56041b281671cb6164c72b96fb0201077e723921b0e6a38b472c803503bd1cd615e8bd324e256043518e2d1cae1ecc72d421f864e37dc7238735043e396239acdf70e121cb616e93788e1305cc34f444d884213fc03e861b089a207c69b88db10fa17cc6f492d30ce20034262877913511b460c28f192289189e01a82851b7e189a365c36b1c251b26a8a8e6a8af71894b6241b38e6a06ca212c4670bce1b42211c6cb24950c960eb826a85fb218424282fd2a720d2c0058325084a5a8490d8423098f35ac7504425890a0d2c0058eb5084a5a847624425890a0d2c00586810af6523c44a91612196131c3648e7911861c22192c48505fa0d2c00586810c3654e428e8325084a108c87e8380884b012cac082b11a51108e2bd8380864b121417e834b0016101c1bd86810c3654e423b8d051a1211042c69503112a432c1f88325071a0c9c73c43258c5610942118927124a248c35487cb0f1e24a4192873d21450bf617e858d07010bf64309539090a3b1c17e800b08824ac4391c0e7090e3a6a17ed53908ce121422082fd1d6a0af49558bd3287a009401086a3012e10cc764906b02e64a7c385874718910bf6a9c9503112e433c242844125623a6c11a80310a3a1c8c17e8727979239e2391c17d2296524a384c8611d351b4696687008d8f1a1ca4846b9a24e002a193c2bd05160c9a34fc2bd2556009404b42fd82e60afc20381492d5a07149e782fd0b69195e234872b019a2c5ca2541f3850e07ca2aed5ed2622557a298c13715ca2dd2247c6252305113e30d84ff08ee4fb444388951126109421191612232149c84d8749089d121e9c9934b2399113e39e8866889311646de4381ab1e4d4cad6421f8c361a0488541df8d02522a0d9c73708b503ae0288c23070201c2071c27b04fa3b3a059cba315362e1c3e78bb880a702cc02981a10d62102c075846502ae1d9432680e30cae087a075ca930166556c0ef80eb01c611dc02986b10ec6102c33d80071d8a3b0c2c084f909763ba42438e79023a06ca0efc0eb0166014c358867b0d5a077c224951f19a600cc0319107000e3ef42c095828893014c0ef80eb0cf6001c48d8fba864316345e641df80a61ac405986ad0ec6119c20581a103be055c32b864d043f0a6479e82071b0a0ef20efca9301d6014c35680b30cf6441c1ea800703be16047788f9883bf001c1cf94911f2d03ae059955b03be3b040ef80b300a61ac4205955b007a01447dc8db30d5a14c42338f950642055c227864d0b6259fc9e3809b243a0724075821e864309dc54983211fed077e02986b10166556c33d81df1d561ab42338763152614c476684491d39077e05980530d622a4c0ef8fc50d5a119c0ed887d1102206c45e848f1f86113c669887b0c99123e8b084c908f202cc2bc918902ce2abc03193c483bf2a4c05980530d62102c35684670ec6077c0ab844f273e19342d89149098214340e493892af9077e29880530d6202cc356876308ce2a4c33d81df20123e842f98625053219642e98141091d14c602986ad07aa02ca0efc0530d6202cc356876308ce19ec0ef8f9f089308c467885d30c4a34b20efc1df00a61ac405986ad0ec6119c33d8625053219642e98449025e2b9a247c23103821844452880288933bdc11886c683bf02cc02986b10292102c356876303670a64aee40c388ca2cb2059c0b308ca483c54980530cf61ac42d886ad0ec249a406181b30492077c7548fbd027e00cc9fb889523c60ccc4dc808883bf00f402882db152614c490781df1d5e2e042f9858118b50b6ea5985f90efa407c19f925883bf2a4c09f80332bea3c1405283331f0a0c4c9a8880323c6203c44a80c1017213a4b4241b3818602cc02986b10b621194356876124d22a4c883920f0366) (q (ReplayFast.packedGroup 6 0x2c4db820b0bba3a6a105c485009a014c00596b31d363bf4754416982d211dc1058007009a0b7415b92971d850b76242804d0196014c88d42b7890a01340658fbb0d0e0e7c1f18f968417001c0b48485009a032c029800b0d0e3ffc105907f04e61ab4437859b090621248d1825b12c2527a105c1691ffe11dc242804d0196014c0058ec30b360134065820b1f7505a6003816908ee121402680cb00a60b7434382b7064252441814321809a4a5c15b4303809a1a1c242805305ba002c7548eb51a16521c44d90f906ea3f3c74d42b7809a032c343816908ee1214029800b056e0c0ca7d85f70bae3efa15bc04d20fe0a4c065848500a605a401e887301d609cc343847700160c8415b86ad237a2222190c485009a014c00582491e1a3efa181c485009a014c0058ea91d6a55447634169800e11dc242804d0196014c16e86c7009a00f418181690b760134065848507c63a6a0b4c19706f6121402680cb00a60b74005934f1d52342c6848ec71d36521c44a889310363d2c73c90a902d10c0e026803d060616ec181804d090a032c02982dd00164d3c7548d0b290e22548b081ef1d8a13e476f41ef890607ba181c485009a032c02982dd032e3aa45e28ec6856f11dc2ca848d112a432c8b08007161621242ee8f8a817f032c02640678196014a026c4770606013405f800700ce09fc15b8699064216042c685991cae395472d90f708e2034cb1f84448643001c15b859b1c390c0e02680bf00ce09fc47a804d00ce1a648a140bf856e001c6fb82b7000e02fc72a86d90b360adc0038067017e395423b8041009a4f9c44e883329ea391c8448b491c3902fe2c68007056e11dc665804d00ce4f9c05f88951126391c40d955b18a63874705812502d108862ee8e2a82d311dc30d807f0606113c0b490e883db1ab403541df8ef624b20c9cba903d902fe033804d0d324f9c44a91612196064a033c0670b12001c9428067017e2dbc71640bf80ce37dcb2f804c80cf0134190806721121c92033c221017e01340038ec70d1a50dc03381df1129088605f804d000e3b1c9548f9a80cf019c1104321809a001c05f832108d23ffc770804d017e001c7cd822f06423ffca1b8895112e203441b90cf235610e4444955b077510e6117804108d24282190c0071ffe10fc76340bfa50a0134242832111961a3423b846b000e00ac16383110872179c2f080bf1716335c35884891a163b1473c91f50c9a3ecc0054489800e122c4d1889504ee478c8438ef4817f0c84188804d058e1214465825104761a3428e800709123a6c75a8ec504ea02fa21cc311009a12144658625058e094411d868d0a3a001c95c8f3d04e6122475a8ec5017f33942c3800b0872121422080be89131a3423b8007058e26e44d143bb81be002a190d28506410e2e0229492864312b4190804d0d1a001c1dd8ec31d363b141c5948e87771a342429107000e12247cb83bb1f310c8602684830bbe145419080070e4e3b0a190c68d08ee001c01684891dea0c847cb448988ee1a3413b89a2890f145422d4445adae202221fc68d12350f3685495b6872b09d467242f5858e08ecaab42b797560132155c0ef01ca24d2110c02d0c3e4cfa0f0d1e311e105ee29f875f176505e6b2e8e39079a0bd2082d6d7025237b205fc5811651024616093aa809f11ac243404d809e01345e3404f809e01340bd804122821214003809102f2002c7df80df0d5a0e52048c007008245040058f7f012212247de4091800e01048a0800b1e3e186404883111f7d02460038f7f01ce00c423b800700821a04aa6843f112a225c865880d219e46ac0f08d3d017e047c25a80911dfd013e0bd804d020a12140038ea9009e1a0423b848b295a22542eb81df856e4be2082c17b009a04140038ea91f7e00b423b868709164cfc44a89b923c6335cb32890e820b001c0828ea882f701340ef85c882f32f041554105aaa63dfa027c8cb1f7d0136430810508ee01340058485034a4f746fb404d83be0414250857b08ee03d415e8627044201342258619246a111415e9581198239ac7088cdf1c661a7c955828f02ce05e40bd81d511be0d14140840d120a0bd40ab876d07f20ef2026c0f503be04142bd8687198257d403e8421057a56047358e1119be337466c869f287a4aac2f98033014a059c0bc817b06ca072c0ea951b068a208440e834711c21fa43388673009a013c6e04221857a56042428dff1bfa2f4ca1e92ab0d4649dc1108e010be61dec2208c428c4f0af4ac08cc11bee395c72c8e0b0d3e2f4c28081670d46396cae2877b2dfa2242250c57b01ea001c15e9581198233346fb8e0b1cae186c15d8e2d006a0a1431384a1025a08acb838e4685770aec90d4589800e39622bdc0071ca9041643081048a930c8c26086f08913037c2c48488843b311410e8a54898f0c4c51244878ec21a8c2bd4381846a0a04956410583be03d41c08105090e26dc0054487890a131c4658737090a441c01684870b022f4c660867b14c1121e00384871f31131e24284652d4211042638043086212fc3918549112a478c48788c300c51c8e0038dbb0f35131eb5084c70a9222548f18ae1121d131e0038f99000e554c801410581ea0e042638105090a232c00580070e451226343872c820b03d4003848511963a6c11a86871a16110407287371d8a) (ReplayFast.packedGroup 6 0xb1c3568c84915b04f42c880e1097622b24e9c59d0b2239a20b0c161237e254a4e3c2c70bae09f46fa49bda2c21d347a68c12937708c428145bf927e269c26f89a48337282456c819b151913f625d81370b2203849f58ac7276a16fc27e880503b220c482e92e303521bf42954929826e00cc4948818937316dc4a389b78b0a16443734929900624a440249a98b4214248d894e4915b0fac456443b899210ea4d1c8230b3a1c2c53a49a1a2063d520e6c4bb026e03840e6499f91da326a0e6d6d5039a3d52279d0a7010d10ee21d8881114e13ca2dfc51d0b7d267682f94f89333314c2c0498b88fe118425c8625162229743a9962c92fb17240e087e2890f11fc24349618d06246a4afc47f1b492576ac78ffe8b7f16fc3d9495581c2161448d45bf806a1c949ba88051062200c40785910276020407084bb23664fac0d1889d014213dc2df492d9006201427b8929901e20c482e859101c2078c8d981a300f602842df49278be624960708a00924737942c3492188825144a878a5886474b2419186f32895246e4a58919928212544a349179f2203523a9c45d08fe29743a94913a4ca4822487c2530b311bde13a83130082189414d84b704a21bda484c4bb11fd00fe33d868b007d241e312829b1ac6498a481c14311f123feb0c874d1b290bc63129293090e0bc2075c3a901d50bd602d82f4835f10840d748f9805e4d7247bc479207523d6ae98f4a87370fb41cd42f1852a2e9a15dc2f1057500fe163803e8d9f152c5f7460f8d9e183a0eac1d525850eae19683aa91df145ca3043078ba62d720fbc30703ed21c623c8de68e03119c380439b82860e6a324c48310e118ee324863a889b19f422646b98a121ae2476c72b0edd236e372906b236907ce27c857903e5233e341861b097613e42bc860686c314641b0474baa5e1d2a1e0c5f3078122ee3bd8b56914b368c00cc0090031228e2f98faf187e139452948a19bfa3b146b58ed890db550425d80e50af213c21ccd6d30b1105de34696810b11030625d814100f622841408313100e200cacf886d101e227477780c101ca162405087bd0d1a14543a6817721f60e62450c7ab26a201ea44ec7ab16ce01ea44dce4718c2035244bc0af0eb5225639d96828c1700d430546ed901e3bba0a7c14f00f61bb44fa48938b0a03f2376c46d06461bb437995e4898f038426348878cfa37fa2a2c5a10a8905e60e8828902f121ee34292148593427463940e39be60b247544007800e038a0fcc00703f104c600381308f57001c3d544b7800e12da317c0070c5d21be00395a090cf001c53443bf800e0efa42fc0071a290a8600382a090bb001c4ae4859800e5a4a42ac0072b91213600395a89097001c6684849800e3352423c0071a6920e60038dd2906f001c6e3407b800e01ea415c0071a1d20860038d0c903f001c6884809800e3b3a3f4c0071bf11f960038e8c8fc7001c73d47e1800e3b423ecc0071bad1f3e0038dce8f97001c6aa47bd800e39823d9c0071f451eb60038ff88f37001c8074797800e404a3bec0071ed91cde0038fc28e5b001c6c34727800e3b2a392c00720151c8e0038dc48de3001c80646e7800e402236cc0071d991b1e00390108d33001c7b5468d800e397a343c0071f891a060038f488ce7001c7b74627800e3da2300c007194517de0038f248b93001c77b459b800e34ca2ccc0071e4516560038f208b1b001c7934589800e38322c3c0071e2d16060038f008af7001c7fb4531800e394a281c0071f29134e0038ec0895b001c7fa44a1800e3ee2246c0071b65122e0038ffa8913001c72e4485800e398a23bc0071c3d11c60038e3c88af001c7d0444f800e3e02222c0071f4910fe0038e2e8873001c79d43f5800e3e7a1f1c0071d390eee0038d6c873f001c6b74395800e3aaa1b9c0071a2506763bd819c869b1a1496543038e623222170c0e508ad0b7600380531e910b2e385877b15990ade30082e0841700ec0e882c319560f6a0f1c4bb1709064618984ff014a140a0b4c5f71d5102fe62f8c4c809b4904373400b89760c4c0708530800f001c005402ba5920c8c260942e8017064405f8169090a002c2f592e8801702fc0c88169005601343439297090a0134029800b08ee078c188820b0066166c242804d00a6002c1cf83732b05082e242804d00a6002c7548eb51d8a08c41ca41e3890a0134029800b1efe3a6c0f18f8a8057013401e969f090a014c005868708ee189479e8cd7053249742f0802b2dc200cc738402b99ae12140268053001618ac0158d0b1d5239e48fa82cb20ae120c7624191809a05a424280bf00a61a1c005820b03223efc2cd83f5298e3b1a0c8c16904160644b01804c832302fc0c882b7009a1214029800b05ba17dc77642dd8416013405f868703a212143568053001600f465582f713790ade026848500a6002c34394c31d51064605f848502d2013410586ad00a61a1c01e85d3285e06444f38c1b0bf217f44f1420b817e05a4026820b056e134c7df42b7817e05a4105830305ba013401e82b685bb02fc0b4820b009a174ca17803d06060b7424286ad0d0e553444a90cb2cfa1cec9198d4f0a7201ac2cc8796864317747bf43038482013215bc2b705bb3cdc7bf827d1f150ade242804d00a63bb4005420b817e11dc105834d1f7d082e242804d00a6)))) (q (q (ReplayFast.packedGroup 6 0x119c0bb8145269e00f426984cf01c217cc1b983d505322be40f783e30b6e08c45389041169d05de0b68591001e03840778625053205dc24185df0a2a14441e6804124ba130c3bf417787aa16dc25b8251142d0516156823280bb0e841c2815c807f003c14c8af907aa051401e8467099e4d3c0b6808100ba07bc01f868906020ac4889951508ad05160b6813b010203bc070814513722a6c0ae416d801e119c0b687e5055a01049ec8d7f08ee295c152416d9aa61f2c00783192b3e07bc34c405d86620e7c246824f04ee08c42f98aec807f04ec01f897d0b0e083c2cc403f827616dc883803f0a0647cc22b403f89fe01f42c8827725aa2e8448f87ff0fce19a432e9112801f01ec007816d007e0e5434080e90b221d3430d846903c622cc873805d27b209cc33e863280bb05b401f80e900f61a04070800f072a1d340778920807f05b4007807b00ba16441f58177032200e4919907f02be1ab4075932d007e16dc606419180f603840c887bd0ca2479a0c8c3eb027a164413e89bd23dd05de40496192206078a02ec77d00ba233446984bb028640fc82e88ff0a46078c22184ff0d3215dc152932d14a211dc26293b313bd05b6007816d072a4a5c0c8416d801e05b40c8929700f60fac09e859102ca12ec07081991b4217d426986890be605da0ccc9fb0f4a2a7a0c8c16d01de03845b784b704a211045084177958a2a8c41f8aba82db003c3f2929708ee55244ef400f80f62154007816d0d0203a42c8874d0bae28920b6c07b0c3e05b42c8824a82db1df425d80110d0619da02ed6190ef9003e0408165001e1a04019859121e254549f588030d0e13fc40786d10b01003e03d827b0102059442a8087100a20c40a2805d001d0516077893301c2039423b405d8b222d22007c27b010e201482e87ff207e201c3f5883d21f21f2c4ef8375087200d43448231242617cc96982e3001e18540f484dd09c221da018c03100ba0514aad8726828b014c244873701ca051439288f12ac2200a0a2c3d519d20fd4031827704110176018805d02da0514aad839482db014caad87e8828b556c0a284d32d020556aa386d8828b03943f180dd84a620443fc91e680bb0174018805301ba1ef4238827f2b3e05dc13f915b0ffe01f427f8ebb0a6103760a2965501b905160a2844f01d20a1425d81412b3e456c3438803101e094c47c8dab0b01051606e8173028a055415884490331055613f868320cd0516a8a96810f3503764008a2e80bb00c402e83d521aa0e5402987e907c608bc86a8ce906a61f8a02ec03107aa00c402e8a0901ba050425d872d05ce094c40788af241207bc34340dd99d2160202ec03106f6014c0c6803300ba10fc13b84bb0282456cacf87ff10062014818880f20ba05dc27f80a5280a495c29480bb078e0e4c06e844702d901761868ce90b9209dc0a0820880630b84018805d0e4a05148308726828b1cdc03d827d00a6122404087ab0411017e050912a80bb0174029805f20c20e5202fc07b00be1d34b0c88d320ba05143f491250976050c1cc414580f65864469905d10d6234440790cf119a227c341827d0e9a06340a2912502e6207c41087ab01ca12ec01781e302aa240c29485770b1e1b64050800d0146110c27b83d102361de41b29217059e0e5a0a2c25320c21f8a02fd0611011017603d805d14120ae4074405d80f60514029861f00ba11d43de405da272201c873961910021eb2018c07b00ba00c402987270e4a26d439b848907ea07e48928469008221cc1178595095a04748ee80a520e900c603d805f072a113c50480e9224a00c40a1874d0322160202fc07b00a6017c8928469008221748f684ef0f7a10fc2c4874d149913be2d287b30b92140c30d84ee8b4b08bc37b87ad0b4a1fd48ee46f7845e1cfa277c04b00fe13ba02fc07b10120f8c3f4961901ca12ec468880f1139017603d805301023df43d586f700661cdc24483f503f2022411780e5100e200c41e90cf101e017402f46f781021eac0198f7d00f6014c044880721ce0e04b0c80c1089d0e06019808101821eca170cb6f07020b8494283e285c301ec02986f70e4e1cdc24484ad224a08bc02582e10b291bde03d805314c21fa437b847094c34a141ca84d3045e039425d91dd22ca22720c9c22f0062433c81481928703014c1c083f5087e2004281438180f6014c5308489095a012c1c04a61806a01ec14080532dda200c4078a6109760c4cacf8eef0d1a162454dc4831d1d2986530807a95330a4447a815d0d5a2a6a546ccd700f52a262ee8e368fef01ec0b283eb12a61fdc4994a75a3760352539c27f050a3dfa05fc0bf0e3d11ce23990468fdb01ec3f6827d089d29a65c58df4859f0b3c02f4a67abfa44f24dac73704f20fd22aac5551369298625d80e506262b1a276c23b09d9297e372906b28952966231963c94af08ec1a941cf8976073c1294a4d806e064625d8190949719ec34b806a94933c749a48ffe89db25c44bc84e709c213b44b6896f27fa24d2517c30d0b0d28960a084bb295e456a50fd2310ed61b5a504c05308e127de029868c93eb22c462449f181ca389a4f4c6251f91067e254819e93c303844fb419b81c227c20c7c18f13e2066c54446518b2212ec09b87f50ff2458440688310a5602f41c791fc833f517c32884c28337036c0cf819a93af) (q (ReplayFast.packedGroup 6 0x4614960825112e9082e8c292c0815b02b473384890902206440387ff11c240fc72a8111adba4c2490940ad815a09f40884195a0620402088cb6f1c620b1c24482331bf61184240862508b6082c14c8e4b0ba20ac404e9027022200940ca427d891202b413e8e4b056e0aa41928e21194a39a4a2a83d9131e1dec3d18e650b52261a192c48904fa392c1f9821f1cd10ade0568e3104fa392c1638299041509f624483ed07d639a46528e2084670a6c105d20706d902b6056820b09120c9473382331c6209dc13a8dfb1c96435410f8e2107e639a2119c48904e6420c1a98dfa841709cc105823304e609ec13b827d2b4e0fd213ecaf90c4a515413e807b090248e4230811108b509f61f0800f19561ce42f4803b00a20744014909728aa1894ae984812472118410f845b07b60f646f084b10a36158c37f8994815b0dac13980ad04170adca50923922ea4b5cae9827d0c3e09fc6ee820a84fb09cc15b94a125ae574c8ba92391daa345c13e820b1d710ade139872504fe41fc39340ad80a209cc163823304f609dcad38723106e014c03d83f50c4e1ce46558af903a200ec84b90f129d600a41588807015a43e42f182b6846709cc11995a70e4d0dae139835320fe37ea1a9c3251cce09dc5b78e30864b1224139827f04f237ec8418e3085c30b8422d430d809e1f82180c5f31cad0b9630d867d16e50b866ba82cf0ad50b7e31582c7031a14743b9841b1e52477c53a40d78d9a144c16780d70ad50b3e2898e4e855b13e48c742a3ab1e3b1a14fc4ff264642e2129c25108e62d5c32d90b1111a2d4c5aa87a91631087e23086a103e507e634595de83e7189414c950c83df37bcac78e8a83d32a9419286d683c7248c2e441a9810e40bc61841a389f242aa0ccc45f0a7d0646ac78fbc831f1aec30741778c3619f451a416f8f3a52cc362416d8d4a2fda0a2c2850bba378a007c00f028a218439384ad034a05b40b787250196122415e83272b0201ec373953f002105be2568709034905b625680cb09120694393802d00fa1654031816d014a032c24484ad0096069421082bd0c4a0a3cac08f5b0a021b9a0b6c7250c3605b4b5086e682db14040d74145801e2184018411b834a1eb2018c031001d03fe065834b0f7900c601880f901ba1a6c06040f9834a134a06ec0cb034a14c2060c1a513bd00fe2c89036806300c401f83272d42032c06087e90fc6217c64e86d88183032c06087bd10921a3415d959f050a10fa060c14100fa21bc060879b0af6243c75d880a818312ec9e289b1115e0b942c3403f80625a843d580cb007e1fa436c8e4509a500fe03d80cb007e1ef40f9868c807f032c90d802d00f60e04143959f0182115a018c0312d420a8c20380cb057a49c434f8af92d1a5ad47c693cf20fa087a018c7090f56058cb5080cb17a61a8c80b85b508822aaa007c031001e189c01f80dd007211a4919907f095a133c07580f9032e01ea07cc7370d1217cc1f58c15252e1ab206ec62709124c74256403f81ba03e401f87370c4e1c9c3928683026609fc41b8a992a560fd201fc7370c4e1c9c07c87251032201441880dd0d06014403d803f07d617445a482b10ea226da07cc0dd00a21c9c313813301f2119c01e84ad099e03fc25685f30c4e20dc391836f03de4d549d886e681ff17cc0b2895681f3189c393813302ba00f425682db0be6255a06ec62701c21c9c099873701de05dc3fb40a38be62d3a02ec27b28e100fe39386270e6e165439293d7100a20c440390f90d0601ec8c582b1007e29048cb816729521b9a01fc051138a26da007c031001e00fc02e868101d2164425d80a3133201fc27f95ed11563aec25040a38d020e542c884bb01c200cc2ae8581026e4f8449693b480bb00c4007805d02da028c0a69232814700c401f800f00ba03fc0b680dd0d06186c07c859100a20dbc25d8137031e207c410837311ea0f8c13c8037014614ac9e285250e921cf436c844309ee13ec0c2875102360ac405091b31026439c87c88e10c6205142ec85c2814700dc13c80e1026e1a0c30d8591116622ac45788b521ce203c41986330c6246cc0d481a30e921cf42ec80170026029c05183e5262e20a4412816e831f54cc27b892882db003c0cb803f001e017407f816d0d06186c0ae81370b2212ec070818f0fc600cc13f8dd927c22b1c27990ff100a21bc18781670e7620c4a5481a907c258ea0c7c4bb0b2201fc27f95ed27d622ac75d84d282db16442fb836b101103fe028877d0c361a0c25d81970fca05b418c81410066238c044959f0ffe200c34c9031101e03fc28a8751056241943e588f506de10e408d81e5232505b6152812b09fe01fc3f28319006602243ff8ebb13bd0176007805d007e05b4341805d01c200fc07786ad088229520bbc3cd1e8a26e20b6c0e10b2203bc3de802f026e05b48f387f50ff220344188253236647f4a6c85f701420f840b3814d031e45142db416d879a037627e880880bb03bc007847700ba039462980dd0549017623b80e50fca0c640a09515126e24cc02e8698828b1a0c16f83c5242d00fe007803f0d0204dc0b68145072a00cc25083bf08f6020c3ff8803207e203c92d843c82db00fc3408137097616440078471005e05b40208d7f0b0213fc14f416d8d020e5423893771006433c8fd84a0807f003c0b68591007e) (ReplayFast.packedGroup 6 0x3643c585bd089103661a1848309a22eca064c32f0196014c19d841d007a208c19f83430ba611949a780c90906142432493a904ca061c06c843c8193032c35880530f1616f41c4848b06ce1b1c20a8444804f1e3c23280cb01e2168c0f6929700a650bc0159255065e0cfc127876106864d3c2f085e723ea151c064802702b606045d6407184ea09ec1f140278f1e119406580f10b4607b494b8053285e00ac92a832f067e093c3b08343269e17842f391f50a8e032408e85770c460a640f983f500e207aca9b867b06e2009c99284b3098a5c240bd89df0af6140c2c38277199d05ee3119255019650bc015833f20da174c029817b09621a620bdc17b262a18742e4417b88ae17cc0708277145903261a1934f0bc2179c8fa876106760cbc01e9057252e025443a82f7213e03241e3826327a235ec3eb83b481e31e3c015834308ca50bc9a780cb00de07b4241850909a205ea037c465040500ae232942f269e032c028802b067a03c403782010f1e07b4101c76128d1080601e8823019601bc028802b01e213641958053040501be028802b01e2032c029806f0b7903c62418189257d01c63f284d30db247cc3f1406f8b4600ac3c7832b067200f4065805300a207b492a824f01e201c2015c03d08ca50bc065805300a20b44015878f083618bc35888230d0a2ff40378201292616f2100c0cb00a61e3c20d862f04023062037c0cb00a61e3c20d862f18322ff4037820189ce3032037c0cb00a61e3c20d85bd0ace120c28482ed0e561ba431f877080570b4403d803d08ca50bc9a780cb00a60ec4037820109b2062c28788ef06ba0e4492a87610bc2179c0158547020e107c24480eb0f3112269e8837f17064af220fc6470fae0dfa1c8c0cb00a608040f6435d88ca032c5d2876103d9080623281850a12168c2a08d4f02b501be1d8803d08ca50bc028806f090614242d19343275214fc21e85c70ebe034c89585ee80df0b4426c8201091201ec23280cb0942014c4ef83eb007a10c4a1792550bce26ec5d6835d217e01bc2e6841e86bb032c028807104324b442df420188ca13641d882d1007a10c4a1785d30196014c1ae84cf099a01ec26c80cb00a60fac343812309921604a4e839510b2038427789fd0a7629ac1c8838f145228e4100802a89df01bcb5e96cf13a225bc83686051399133e03d80cb099e0fac34385850992272a267d42f0ba6032c02984cd85ba1a640f684b1a4aa10e420ac6890c390d76a1780cb00a60d7424492550ec252cc26684b10faa10541ac84cf09921a1c22b86891dc5133e2f99700896301ec26784c91806300425887c10cc23022258cc070fb649dc5f684b1070e53445e544cf8d0e1a242f98c14899b1f5c3e884468963301452184eb17f1122606581ec86bb032c029835d088e1b8c38b832d20da17cc5fd435da17e10541ae88be87630b440658053083618bc339848b0762133426c85bd0d8e161428243b181960d9c01e88230d62014c168862f08360ec418887970d262ff460c84dd09ce300c2b28c0c87631f6406584650d6250bc9a7805309b2062c2de806b11de143c9ca853e85a31194065805305a2122425186b107620614311806a87630b442448465109e032c02984a30fc219cc0b3858d02420ec42bb8694876350bc065805305a2062c28484650906116c2e3848909461f6401e934f0a7e15043b683b1263e0ecc53344a38eca3afc3a0818a89131a14385803d0f1e208c065878f0d62279a168c03d08ca014416884830a1252a422d843d01a6099401444758d3a1a3c074411f823e018c3f2443d890614249bf85750b460b3c3c342d1807a1194a17934f00a2032c26c82d1087a22fc04c8455244214fc81087650eda42c45b48449871207b221ec4650dfe208c37187650a7e487446e91f4823f047c03187e287eb032c1ca858105ba048421e42d188ca032c02985bd0eca3afc3c784d9007a10c4a1780510132293c0f6811d07ea01c481080f106c60a6421e8447089211d426e896f05a2261223ac98305a225b2224c97905a22632223c9a5135e13744d3443d8196160434382dd23e612821facb2100de0f6c1f2c9c113a213ac4a243db87b62724272894287b7137c26e894c878f541c77582f6878b11b490643bf8c82559a1ccc59101c200dc25d855c80171644005427d8d1209f21cbc77b08fa162c1f340a181424eba143c0110ffe40fc40388e121ce00cc09f828700fa186cb6e847b0be6214433e8ebb2a4e076c96990ff0ce21c7425185d50bb60f2c33a43938a3a003a01fd377100a20c401f436b950a1e4454141a984fe06a2056c0ad04660dacad3873686d7032c119c0ad1c7e122411990551cce395424083ab0bf217cc22e8d031cd21c2c1b58c7d11b641ac71885dd18e90dae734848913a6160c71086b51cc908ce72a83931cca02b471f84c909121204153836b1cce0eac2fc85f30cfa08cc7d7439386d6399c72a80ad1c7e122424083ab0b52169c734867f0bf217cc710848901de038453f849514a50e062fc83758be627321b5c0ad1c7e0dac1b6c02525550dae24480ad209238fa1a9c4c9284e23ca192c495185d0ade3858c1520463242154c54b0b0a13247c68c5b04671254633419d8a96162c0ce40ad846602b213ec2310a6908cead3800e815b1a240568dfb09120b1c72a81b10be6))) (q (ReplayFast.packedGroup 6 0x385c15281c10462201c3ff88050fd640fc82e861525a6138426e936e81bb11dc05e81410a3a02049ce8e2708ee12041d586a51c3a17e4342870b0be62b14648907d0e3210140b240bd8a3a11dc2408e2505ee389c3a1867f02820b4470c82e32dca385c99588db0b1e1c2c05e85ed01b90b8e17b82e31c4d0d4e3509170833b1e1c0c4819c867b27744df849513d50bde17b8e2309f201f464f8e1c85ef11dc2d382f71c320cae22e8d0285ef050403e8319010e201c3ff88e11c3a1a0c23b85a70c3611ec75d84ff054a0f443bc82ed8be619c2171c47709021e3c33f874305a238641d58e1d0bf217cc3858c912a2e324a168c67f0c360c646ad4283a576156a132c4811b4d098e03e8fe484bf27dc065868c8483268c1b340c582ae117c2d786ab16d21934062840b0a1a1acc0ab9129039241dca7f939e842b39ac7d58ca7200508467408ed91bfe3b748bc8ec68407348c68d8d0b02ee32b2008c01108ed080623c835283e701042dd8041209601ea0f5c3dd0f11074e24184b8836f4e243c6819d87ba02720c3c6812cda277a047c46f0902116c14d8d6304de241c085808e829f0634077410d9446286c3308a1c81ff13fc7f240eb911e242a06ec8ed13e902f622e91b523b2037424a80bd190d03766408c9b0e56508a05ec6eb11d902ee23c843a8143545c37292fc802f1a9c8b84013802e004cb1b409593425a72029c0dd026603fc06e80eb001e014c08680bd004e130425f8465096a004403d80e100660254401880f014202ea04ac01100f6206441c809481ff003c0298011151903ae05e8027001e130425f8465021a014c065801100f61cb404ad35f0a1e0dbc88f8aa5198e0254ab44053817a032c00780dd0102009c25a818d023e4d3c029872d0b02029407080330176202c81895671c061a1a029c0bd031a0374040811f01fe03ac00780bd01fe084406580dd021a03840c68081023e0144958805329662a444fc96cf208103fe05e80dd004e003c0c68081023e004403d842901fd043605e8027021a10a406e80bd023a004403d800f02a2053c07fcf3d006603849a78027096a032c07f88191006201440788312abe511c4238186829f4d3c065800f0102009c3968e0307e9043600780bd002201ec0a8811d01ba03ac79e80bd004e037408e801100f6003c0a8853901d6032c028818d007a4ac4029810d090654bc61a96cf208504360db802681d7003c10885d3269e032c007802701fe03ac39684a10b02380c30d842108f6461c34340ffa69e009c41c85f70f5a380c23d88930f3503ae13f821481bb02f4008807b001e090441580bd01960e540078027002201ec06e84291e7a043206ec0bd004e003c232882b01960e541b982110ba603744049363256239cc1f184d30d1208c467886d881bb18ac41580bd01960e54007810d004d02f606e80bd01fd0376238814f090a02f43de80dd0fd209fc0758087100a20c48cc414f831a03ac07780e1002201ec007876508e202f43de80dd0fd209fc2328933010e05443ff88030b1240c44078033109a557c28485a3219903ae06e81330fd1037600780111ae201ea05ec00f002201ec2e0800f08d6004403d876d017a3afc2c481eb08e21fa4188868d02d603744f7843e81bb00441ea807a817b004403d800f1e7a063429880bd09061a3421480e101de1d2a05ec00f1092212c02fc6ef13a900460c680dd0022003c23280bd087e2124425847100be495436093630fd239cc09c80770d19017e008818d01de038423889d70f79004605e80270196003c07595d32c06004402f8007021a04e40a7824b0b3a061e70181ec829f1bd441c8601050e1232086c8090d260dcc0c686ad1c0607b436c878f0b7a067202fcb6f01d50046008831101961a1c0658027096a1284070858509e2076a008d60301960e5409c803b004e12d402880e9006603840088803101e017c05d40eb8196113c01380eb07c604e41dd839f1c0601dc22b40eb819652746a792970b92115c1cb81ec817b003c0c6814f004e032c05e83c5007211b429e808d01d6353c1bd81d9004e34840c6879900a2043412d8bac821b043412f8028817b032c0c380bd072a08044088805069d02f60ec80cb06f607cc1578311004e061c25a8135062600dc07080bd1022203c402882f0112074c36c41f386f607640138d210196061c10181f28403009c25a8200840700d409c84b50112200c407820181c22ba20f9c18706f606341ca8313098e0fac3d28b78829f0804238814f0f7a1a0c0c682010406010423883eb1092212c0ec837b1fae038407785490b120c4c0f98a33147a202c20d87d70fa640c451d8a3f109a139c7018a36840706340a7820108e20fac3de828303b20dec3f482af027200d4044897f100e2bc48738d9d12c6079407092a08403053c07fc86101fd07ce070835a829f063406e81f303b20dec0c6847106221a3407080ef029e04d403b87e883e71624188868d024614c20f5c18d01b9061e1bd899704ea0e520bdc311001d03c639d81a881b318ac525407784f601da064c2310d120b8a03bc5850495009e013800e80a700f49d386e30b9a01da015c02b14522e742758b8e805700ac51384e5172900ae26f84dd1461009e9a7803d08ca50bc0158343004e208c064923124aa17948fa832f0196014c19d841d0d62) (q (ReplayFast.packedGroup 6 0x1241df817d0b56592c2418043001e454c9188781094e034c480833700ae0fda1dfca930086003c2329312809301249b443818b5605f4241856d08a24dfc681800e809316ac0be84830ada11442b783810a22144c871937f2796592c02b8025003a0efc1379263061248dc02443bf8522003c96e87c302c607121c0c01d28550dfe1ac83f906fd0d763c786850d622bba09ac135027e3a52167c05b01ce27c215ad005056a552473642b5ab4e1b1a0e6c48500a6019c33941ad84a237dc23994c48223120422c8ac3059e15d203bc0531c16044470980771c2a12042ce870b036217cc2258e11035a073470741ad8b42028463e411180ee38540298481031a4a140d68ded1c1e018c1598e0707561a943428e0b0bf217cc0ae8ac480ef014c22e8481056a044470383ab0d4e340c2d38e11054e0d7470985eb095e01da1aece0b0bf20cce33e83d28223014c15a8111230a37b215ac333056a381a199c05308ba12041d58d030b4e382c1538e1109920e0215ace05056a383c02982c7056608c41288ded0666169c1ae8e108667014c2c88e0b0362028a15ace0500a606349e48e0704a208c40d88e0b01de070e2f980e1143506b602992851bda070c0d693c90222381a0e1c481196a32c492a85eb097a4d8c3108076835b38549428ded00c6014c70281ad0d4a381c13b82310df607020d6ce1500a606b42d08e111c161dec2bb848106b506b6702805320aa381c128868b046216745a841118222384c02982b31c1e117c0318081058e32d4658818d0d4216b43b08e0b035a381412881c10462201c3ff87eb207e1a242f992d31b322d420d6c1c3172e4632088c0630566383c65a8cb100a604440d68e1085670ad41598e12856b0ad413b83331c090ad60298461090253e440390f9077e38144f482b4877f014c118827d13b6382410f8e14856b2ddc39042b384fe1a4ca7c880721f208e43ff903f11c2439c029845d0b22018c6578cb30c3606a4a9596e307e21cf470285d30baa46d425a945b1c1613ecb6e92d30d6e0ad415984ca835b545470780e10b0a06340778053128e16b470a9447105a478c0d688191c250d760cb8e071c120fac02980e10b0a12040c680ef10e6057c1538e0b0992298c52185ad083507ae210847926cd06b602f80ef00be0bdc2c280e103371a2448d412382d60efa07ece4108fa381c07e8e3a80ef017c17b9285020a06b40ad848101de0de403b9055075615dc2fc81eb0336048c6fb847d07ce0f140708661140107ae18089248337249c705407785ee04141bc80ef02b60f1c0f5874f1f620d7403b8dfd0d120f1203bc19b00ee37b20cdc16b03350f1e1ae83eb06f3382448291f31c8d0d767208e071c76048c12441eb81de278417b41ada50a056c35286a108363ca44a94105820a5b5c6fa419f81ee47e202fc05f194a120435a819f06ba39047088e6d0d0a0c043858e57250a37f419985df1c6613dc1188615118e231440d903f2426011494d8098833f017c65284810d6a39b434283011cae336c66f92851bfa35a40b99595008a027490982b110fa2b748f186190e024acc5b78ce91c8238cca8e81c082db18943a984670d4222dc3ae898a80bf12042ef8ca50902152c02f8173238a35a400e80590bf20f1c0cf81ad08ce02740f584590a2e4f7c0b68437084a10ec07a41ad99ce333434283d2833f56540568481194a0de467481ac82db1164aca8467033d017e02f8481194a05b423383c7015a018c0d6837925ba15dc20e8e5b063e076c25a887d24aa478cb768e36883b1d1c2cf88b311521dec95b43798d4a06c433d854b09020a9c2bc8379083e396a1bcc5790b3e22cc454877b0f7211bc71d41ad9c8e115406a405f8902152c1538ca502da119ca0385af0e6206b402f889a835b339c2c1841480bf12042a58467194a501c1e381b1034216bc153816d00be0de4286850b264a407c00e802101324fc40d691f486f3120431d8198835b059c35d876706f2150c29f9589035a06ac27b8273083a1f7c1ab88be883b237c2c18e1480bf130425f805f05d24af20b6c41d02da152c2338481194a0a9c05684490e62501c2d786a518c20d9a0b6c41d09023294224816d08df0d9c22ac57908971dec1ad44499c7605b615e816c883b107421ec4810bbd107622c84550a96119c6528731083a501c7ea82a727be17d421dc68907a64b2c72d441d88aa0f1c2a58467194a1cc415381b1194a10742c185791cb602b42f984c902ae018c559441d883a107e2f984c918b612547d7441d9cb610563bd83f58cf60cf21e3cca5250a38043bd858306b637da1e2c18d0266280a1d8c77b16490e7e13f807d0afe53e448a8ca087234bf425a8728871316b422f80c525b90dc61c283d907a10d763528bd283130624adf435b88fa13242f981db1106220447088bd0ab61584225816722ee19e217bc0bd1c4611dc2408e1d03620a9c87741119c06364c97e80f1823a03c205ec477090232e465b82f71bde02f4710845f1ce616847c986190cf64c647128e031b26387408e96e51c2e499c466903f113e044217bc19710c2386423b8e1b230a385c128831300820c8c60d85f91c3a17cc1188b0285c7118c24082d1830a0e142438267013903763c787430d1e1c2c388899e817b11dc70e85f301ba38643448141017a12042ef8b6f0a2a) (ReplayFast.packedGroup 6 0x1cc420d83b082c32bbc58f8b63296617e445b832d067236220acc08f02c2056400581991bfa1dec23084810e6226cca7e895883330584047815905ee1204139868908c20884056859729f2201c87c89db046206643bd8731067908860e18161011e18f40ac82f7090209cc2308087100e201487c883113b608c4ab480772bd6066614a8e3282b3017c0058e0105ee0a6406a827d02b105860e1863d08c2002c02480bd090e39cc0cc829902c1087614c892a83e704740f981cf015907ce2308e730c8615120e7c049026e02f20e1c0a3011e1a240cc82991e5226b20ccc18d0532106a0acc2951c6d050e2cb813b133a149a094c72b20b503f610e952f13d9023e238808f0147017c17b408f88e2023c7208625090211842c280a31c7e55a407e40a3801637cc5b78e29006a023c720813b0976244a047c47108c212043129319090e38fc7038b6f073238a2005c00b014604a424088611c8607cc1bd86250772023c28c81ce8253028c94287bc8147218405180ad0082003c9ed811d001604a472084bb063e38ea094c00b014602b40078049017a0b8c03b807f09fe04a44558ebb1c7504a602480bd014602b4007859105c601dc25d95ec8147218484482f700a603bc0058e3b01c206c404ac5f31291002e942809500164224007400b812a01240059125230a296471a8e331c0a38ac280812912124224119409585ee014c8c28095032e0bdc0058e351c6222b4715409585ee014c8c282f700823f5c03b887302b20474029907f090203bc0058cbb1c5a32f471580e10be647cc60d83eb1c6617e428485a11f261b0c52382f30331002e0ec800b21120104a7a8c1b0a9217e407782f7058e076412880950c72070c7234095858e0764128831304622592005c0ad001641fc439800f02864a140ec829711120c8c0af831305c639ac0078481045203bc1538d9b1cb1002e0cb800b04f2050c17b800f03b20b1c0208873023a306c341809504a218e42fc8e470b22028a04ac2c7012a125412886390bf20e9c7234095a8a2216c25a85d3012a367499889168017050c00582f68287003c0a18223250a0884aad88888443012489295b50902076413c8a591c12241403f812b049a035434b822111cd0936024890504f2076416394750cf6088431c847d1149088e0a1800f08c658f47254143801e02b40249285028639ac1118e6f073615f43bd868b10d224343dc422386260124735837b03b20b1c2d9825104620c8c2bc8b008287012489295b5028624220e7c1f306f6073c1dc409f89ee1164135826d004a0d94b0f809e839f0a6c6b18b0682ff11841a9417d846a08ec79a4163846a08ec7bf415388f61132098c4ff039d033e284847f225e359c2538d508093033c02486b481f7134c1728808819f033c0248a930906003c28490f7275211943978787067644b400e89012625033e146800e809305f424185ab019e0cdc0d0804925ba5b447ed40498262054c0678329066a012454980f5058e09348e981a1061216ac0be859b10960eec11781631ba21a0c5688b3d16a22c3c07d817f29a6003a0bfcdd101ea0b1c41582af03522e2428f872282c74d0c00741318262033c0d085ab02c504c625a815304e6033c194833500922a4c07a82c7049a474c42583bb045e05fc1888d471aae46bc391813100f620ac1508bbd100e201487c905d05b22bf4294417f819e03d4549884b00920eec117830b06123744341817f08a611a41389069105505fe0bf8e73001d05fe06786d5066e16ac0be84d721c5054e06780f503420c2c18480490b56054c69f826f08a64b741dd82791ba1054e0678049152616ac194833501ea0b1c12681a106160c2469f826f08a64b7442583bb1ba208bc3418aee819f01240be85ab2c96120c0a98223001e14248ac817f2d420e3c98c82af07020e0c18e80cf1a420c5a067c0cf06aa42921c1c3bf0092054c241817d001e4564b50838f26320abc03d85090b56454c1c190252c7e008cb2b826727510efe0a9848302fa003c284817f0b56592c208933321490e3e0be8153001e088c0ab840b273e4ff4a8943818fda1c7a111c15302fa16ac9bf800e838f113c4b383e282a705f42d58483266656040a9878307ba155c2b741538b5605f4999964b11aa100c0e28483038e036cac082b126d20114012801d004623ac65280490f1e2a4c111806d068e0d8c1aa83bf279615b42b7838108a213dc28984990ef24b7433d8c8d02a610a41c783c720e50e3e1c783f120e50e3e839838f1c761d8c703438f8462186c6948e2c82a7089433d811d040a12d40a9838f07ee11cc20e8ded0ec637da20ec02f00ca1fd486582e5086a3aa21fbc2b107ce5b941728f7f14e6419a1f3c07d2dca37a4716438f878e55721becec71bfe329c7514153823a06340a9902d233e09cc1fb8889078e1e841be83e70bfa2c741c78b0287ef0fdc056841d07ce08843a6837c883b18e43a685291166439cb0d43f7aaba0fc611d823505ca3dfa1f3cb1b16be08dc58643c7a7ea0f14721437d96262c241be8b22878b08ec36d43bfa6d200742d59333194a01249fe84d702c601a48f58205892610da0b1c45d25b901260be85ab2c96120c02483bf11aa4cccb6881c7080607142ab817f26d2009400e80232b024ccc475822300da46141aa820504b60a441c28162877f))))) (q (q (q (ReplayFast.packedGroup 6 0x1034a5b8c988147089c05185011c29017e2c48531000a1a3423c84210a02002c3f4807d0202073430d877b1d7634dc46688b910a201ec0ab84072976059c0e2857700bd0406002800b27921fa4029868d00fa0bdc2e285890a02327c29840dd800a0374029868d05ee04042e284130b12186c15e800b0fd20be4298827308423582080c0dd0a6203740e6867f000a1a343bd847d0c36014c17b800b0fd201f4424842102020ffc2c48501102e23841764101884203740e6867f000a1a343bd847d0c36014c17b800b0fd201f42bb84c9050613dc2808589029605cc56f8171022a0b2206ec00509024f2422f83ab01ba39b472b85f90d1e1c2c2f98c9111ca41f483588db17ca2d8c64581e51c65037622f8481093a0eac9e48005054e09942fc80c920fa408c47d40c986660d3472d409f801258da02fc4c90505005e23f8016800b012402f80bd00a6027c7c980ad028211fc15e9045013a00940228167030a01dc27f845d093a001485c85a7014701f46f48e5a800b13fc45588b5206245bc080947906ca00149c38268813f017c02480bd00a611fc15e809d030a018c03b8167208a0074353801100161174949819d011e02b427f809f0aee5a442b191eb0866467425a92432bda38e445583650329027e0058049017a014c23f86a708ba4a4c0ce808f015a017c15e809d030a018c03b9045003a00449e9809f01461d0c2cb8ac10ede42cc37582048147054c72d409f857a02740c2804902b9023e22e847f057a02740c29045003a06840c480490b421ae44d48d6725fa10dc0ad86bf074a0a2c567405f809202f4029847f0312002c654805f2406117c7c985a10a1239cc1b882e1057a41148ce801d2a0a033c97e83a51c725c5421b405f809202f4029800b00be38042d3832a80bf02b4005861b009202f4029847f057a02746fb8185084211ec03b807f053d00d606e8c930dc2324200fcc3f2a2e3102008cb6f0022007c17b8053090205b40478689006a38cc230805f043e1cc471b877b0b160cf202fc011003e0bdc029848102da023c344800b1be20944715813907d609ec02f80c929b5017e24084610d4212744d689770faa05ba01ac01f05ee014c2308011001611fc01a8df10c4a0c447e980ad09ee05b4047805f1c56027c0bf8e3680bf007c17b8053002200d418880ad043e017c2cb8e36813f1d1c13d814280bf007c0058011006a37c418882f700a611843128487216e01dc7e984f7015a29740e98cbb197a0a643a986590e761da4ae386d71156075ca31903104de0014b184035803e0bdc029847f08c20f54178401f8022017c5b7843e8023007c01a86a1002207640b0808f04a2027c31c868912ed027e00f821f006b00d400f846100220764005809f1bea38046fd80a3009202f40e981cf0b2e0664047825108e60fcc0ac81c3035a2a5458c839d075a1894136865928021ed44c941ad801612540d881ac83870664024800b1c0202f404783f302b21a1454b8b1f075a07cc3294199801638043428481195232b435283ab266606241a28df70bf21c2c20285f320fa3242051c01f090205b4005809f1c0200d46fd8dfd0afa007c3bd848108c21cc434281d904a211cc1298b6d092a2cd204fc01f0902027c0b6808e813f028c02480350466050400f846103a602f424082c7038203243ff90310c4a116c24380770332500404f4199806a08cc0518049028207043ff801f058e03240ec82510d1213fc13b807d0462444c48e8af30cd619bc3f340c985ee070c04740a382c2023c0ec8251014609dc0088b2b1209028e01a823302c2023c00f80a303821ffc13b848108c21cc403e81b101920bdc0cc81c3843a05620ccc989131e24443339316814704ec0514035803e004400580350d4229a400f80350d42118424080c905ee00443128e732ad2018c5c58378806b0584047801f0902032417b84610d1206640e182070c4a09dc01a956908b6018c03b8089100e1ffc87c90310462434404f420785ee023c230863d043a0564ab480628387007c24080c908c2189417b800b1c0239ccab48dfd072e01da0ccc161011e007c34481c3033107ce00589731c010666008816117160764128800b1bea265c31c8aee82c3236400f40c980be007e008800b001e1fa44248053109601ec23582f70192018c0b9963f06c2007c0579325244d032602982f7002201ec007884b10920a64024825f0eda055c23582070c9a151c0e694f30dca0b2a008c0c900220124007846b06f607640cc81610b621d84351926904a212dc18981d50a6217cc58182250bea17e419c842283ab41c418d416183320324008804904be058414086b1039a1dec312828f03aa14c456a85f90be62ed20ccc0c90022003c23581d903320734342870b0c4a2f4c9ef8251096e2daa0ccc0c90022003c1bd81d9062618945e99287011e094425b92c90d122c12064c481019205b61b690448193058401a805f05ee0a0409c808f0112201c87c83eb0191058600587e90016017c17b848102c2415435283ab0aee17e46fb85f302da169c700868507de0ada0b6c00b1bee17cc6fe82a706b613241e98665057a2efa0b0c00b195232b402f82f706f60764047825108e609d41f581611bfa05b420d8ae303e605620b0c00b011e1a24239825100be1204230854b1bee17cc0b086a11c02) (q (ReplayFast.packedGroup 6 0x17c06780132a5e004475984c901de08a44a240cf812a004c004805f0022396472b827f019e0bdc2c2813301c2092c09184f31c8e486403b40cf80be395c29880132b2a382c28094070022396430d8095001209fc34184b5000a031401980631bb2501472390ff10060e1c37640958016025417b8df700be002c6fe87e900265654a03845f195232b40088005099254bc26084bf018a06c42f9810515662a9404fc5331fa5025602f800b1bfa16140c680e101de37dc009800b0fd2117c240805f1bfa1324a978a630b5a3804398877b14d9004e0058095096a02b40088dff019e0bdc02f8dfd0afe13e409b8525115622bc009880f2366000e001809e819f002c04a805f1bfa02b427c8009002237fc341861b001e12d42bc86071bea033c6f681490165033e02f800b1bfa01fc09581eb1bed025604a80bd815a04ec17b8063023a003ca8e80b39ad205cc01194e6814f5b947194095815a12d402f8011012a39ac90488ab207e076c72c4095801209fc05684b500660224402905d241209fc044880711c21a0c3ff948b00fa017c4828e57028a5b7475d8e33056251dcada4009896a017c00280111c82390c30d847d012a02b4002800b2962002c0028df300fa017c72093670012244a04ac00508e212040088e43197e330c0058df3012a0bdc9d28e3b018a0a1c1244095800a11c422f8481001637cc02f8e41031a038409980ef012a16b429c8731140e0d9a04ac18d01de002c0028df30266038402f8e410b0a12fc260847109020b9c66289ff0a661ec2043c6972bb1017e0058087012a37ec6548cad1c0602cc0058087012a37ec02480bd00a6004400286ab05d6028470080a700be37cc341888b07d237da059c00b010e012405e8053012a37ec97e8d6708be017c0028df30d0639cc2848ca9195a1d943af8aa5016609840ad8185048502ce0058005010e37cc02480bd00a602546fd92fd0eca37d41f5805f138e25fc0058005010e37cc02480bd00a602546fd92fd0eca37d41f5805f138e1cec6b3811d00221f343e480b31726139c5db40a780be002c00280871be602546fd8509009202f4029845f08fe00446f8827908e609442ee919d014e033c97e8765263e0abc57540cf8016021c04a8dfb195232b470140a78016021c04a8dfb0a12012405e805308fe117c0028df31be24674128847300be09e43418e730b4232a40088e0105c21aac1f980cf15de53f458f4095809202f40298591010e002c0028df300be03bc0708960810f017c043827f000a012405e80e101de0a1471482730086528c04a8e3a810f001402f80870cfa186c02480bd00a6117401981332dca0d3c07088e31c521ffc40185d3207e203c8da8e3b096a4c1a043c049017a017c34180eb00c6021c40390f90472201482e8803101e2384b7185d503521b7439d807701ba0dec02980a7072202b2053c049017a017ca95861b014d03ae02f8049017a54ac341861b01ba0dec02980eb100e200c40290e721f22384407905d0c6618c411c873b0dba175422e80f1015a029e39e8033027616448d984bb01c2149418280a7158e110c18a86f90fdd03c62d0967881d7206402f40dd81ba012405e805f00a616842d382df0159037602480bd00be037405694f9100e1ffc873903f2c32391c0a992d30566131452840dd809202f402f805301ba4bf40788d6681bb012405e805308fe142489780dd009202f4029847f08be04cc260805f000a1ae45888329066a1c5c12a83072dc5037602480bd00a611fc0d086c2814703bc48c405f8022017c7338011009202f40298e591f2600147218ce319c2380c97e86ab03621d943e685f311120fac4d5405f809202f4029845d08fe0b440088049017a164400586cb1bfd001600880050f7a017c73380a31f2612040c4845f2792142460f800b011d028e00880050f7a017c7338e59279239bc2408e6b0b06112a02fc011000a39640518881114e0014008805f1cd6012405e87bd08ba005c737870b0831028e00880050f7a120490980452089017e00880050f7a117472c842108fa13e40058dff00fa007c30c8f78803f12048228025057a02747e996df2bdd001602f800f09020eac00280ad0bf2028c180867d01ba39b43a180351cda1c2c00f4035801e117401a40dd80be003c33e86a713c500d60088e6d0e86163c38580dd2d2200d206ecc7f2a2e31f2051c05f001e12041d585f9015a0014008800b014637dc44382a70af20f4c22586a71c01028e02f800f0902491c06e805f015a15e4051867d08fa059c04981011cb61d0c3bd870b034603ac3db410180ae0114051867d199a0b1c07a805f001e117405684f90c3612041d586a71a0610042d982f905ee09cc09d910507ce0a7472340dd80be412400740a380fa017c05684f90c36003c2408d37117215e447b916310e1017e15e805f05ee014c06e81b1204e007408080050022208c0518e6d060216743858c3f2d2231f2051c05f05ee014c8138057000a040406e84810362136404e867b0146396c2f984c9055230a2051c05f05ee1dec002810100a6117c2408731204e0074385882301de0384543405f8202037433d800500162b7c02f8481204e027400e80450c36028c6fe8e01132237da051c05f01ba040422f800509021cc41d585af0362068441180a319be39b418090ed0e16) (ReplayFast.packedGroup 6 0x3b1a080c0cb000204047bb8e4d20050406a24841481e3015c0c0809881d7120492380f101d604040828107057a38e2082c45f20a61204ab488d9019606fc753888b0abe4812080c173020903ae078817302ce0384009878b11b212040808273020a117cab489d9093a15dc824801d01d610dc41185c7263e1a144bd40eb8196000416780350abe035409a811101d644e2088cf43194e3d9a082c013090216e48e44101819612041d582bd2ae503c60b9801309020eac065845d20a61274214842b0b7214e4ab4904900460094049937101e2098475e957281e31204009817308ba12742dc8655209103ae55f800081c31204160818301390376240873481a717ac12840cf857a05e204ac049012a0b8c57f815e812b012404a815c8193125406488b109b62722064c4dd09c2270a03bc0af10e601240578077032e057a05fc4db142902f683f9451289612548f08a5f048a252c49f82d7126902ce11d8934815f012405e80b301ca02ba05ed5a701dd02ce0248077079902b611d8e8680ef01240c2851508ba02b41718076815f569c000407781a601da056c5151fa606142418a510aea04442d383d90b9d029e0728000812b01241c28c6310f101de420938c80bf4ccc26b40359d92329c7524013830a120c92340119efa02fa005c27f2a49002632f8200800b3afc0a8875b0ed602bc7c68776800705cc2484001800a04740058077000237ec0018013026e04ac17b80b31bd90016005800100ee37ec02f8dfd15ce37da000c09500ee02b400882b1000a00d4341861b04fe0ac4009845d00fa002402f96e5014e46d42e98d9d119a235c8b780010111029e02f8e2d1c66108423c85f3055900d603b80bc800b001402f8e410e1a38ea008c01308ba00240088437003a409a008c077015a004c22e809500fa1204004805f0ba6029c7e9919d0c3218a4813809d036e52cc011801d008a016402b816708623e3425980d9002200d433d81a1092a032413f8631119a033c03e80130902551466681290be20e7c17b40c980be00147208db51c7500d6009805f000a12742bb85b305ee00d472081f11c7500d609d827f29f248f4402873b1062069a008c0ad00be001400886ab0192390418086830069036637f86e30e2e0ca455240a780ee004c001805f00221164a4c8069162a146c1b7889904e1025600880771cce017c00886c8800701dc02f80110466029c04a80032b3e39aa001c2330006017c48280952b3d000e04a82332b3e017c0028bf51c8100060008003019f127c72b40a78466017c0028011001637fc6fe8df3119e37d204ac0050022187c2eb8e4280ef004c22f848100120014008800b00ee0254287919d019e37fc7218ce119c6029c30f40cf8026117c00480050016350c067827f0bae331405340cf8026117c0048005001632b46f980a7138d025603b805f0016033c06c8dfd012a4c6c6fb40d980be001403e827f1c82381c2808c9f1c75033e009845f0012017c0028011001637fc7218e6b1c26187c03182771c6a46d402181d12966211472c868907a647cc06282f680ef004c240800900be0014008800b00ee37fc73580cf1c26018c66782f70b5e396406c82a7099206c42f98c4f1732316c27484e7055e299463492310b99036600880130b5e017c7358009273e055cb318e6f0e2a160c46440cf80be004403b8e6b19c633840028e43001637fc009845f09020024aca850f05ee4674099858504962224053cebf112e4eba03bc01308be1204004805f000a004400580772b2a143cab482f70c32029c01981330cfa43fc471873b0ba63afc5d28547236a10bc15785ad04ca430c24a96b71511029e03b8005001637cc341805f001637f4009959505ee03bc4aa407780ee025440e887f001637dc02f800b03b637f204ac00b1bda029402f8dfd0026120400280112ace0bdca038df7018a1c3408282b1232a4bc203bc01308be01f40318dd9100e1ffc87380a700ee0364067809481b33aec70540778026117c004800509ee1404703807718620bdc39d85af0a7d029e004805f000a39046ce85d3236a029a04ac01308be3f4c30c80a5206201f42408009112202540b392f305ee16bc8ab8550819f02946ec87ff207e40c403e801308be1204004805f000a004400584f70a1614344488167012a4bcc17b85af280e47140db809903422b4c02280c511e60abc6669416812b017c75d8e568027003c002801108ca002c3f484710f7a09fc02982f700be1a34004861b00264df404a85888027004c2c4800500221ef430d800b0fd211c413f805f0d1a02566b084210a61004e02f868d001e004402982f70b6207343bd80050d5e119400587e908e21ef413f80d90012143cb38814b24ee151c69d8bbb074601ea004c05f000a00440048013012a033c21080dd00a61ef434680d905ee09fc30d952f099211940198d610b1259c493b85930b621abcb8181cc81bb004c260845f00be0044070861901d633846718e6b1fa603748fa842903620ba2070c0cf01c211e400984bf0982108404a807d002203ac6708ce30902076c43e8aa5020220d2075c095001209fc07880ea820313dc9d440f181c2083c06740eb812a004c6ec834f2b2a0bda070c013097e130422f80cf012a01f4004805f002239ac66d8cdf090209fc55295692752376427b864a81bb))) (q (ReplayFast.packedGroup 6 0x406432f887081c3008400980cb000217dc78e848108ba0eac07082a71e5e2054152809101f21e2c2fc8f33022a3252070c0131e3a032c0008021005a012472682a48033032c0008235004201f40098d6b0cfa186c14285dd0af6161c31880190a023f8206ec86f0dce14042ca40a18576140a010c86101ba008424080e101e2480c76e870b020a01242d080a1297a3a4a082c0dd01c2008424080f12406004c065821081e303740708ed501ba0384065800100263a04763958f187a21f2070c8d90041037606e80210196012424083ab0bf2218422e80f901221e2c07882c701ea080c93a840d020a16bc009800101c2008406e845d01f203c4385802101ba117407c80f10d1e032c0248481075617e443080910f160b1c07a820324ea103408285af0aee000430d847d0ef605dc0838ec30e861edc486838d1262545c497410588ba120424e862b00021c2c3998ec5114204142f982e51d421e8c46d8c1681f316cc68140f1804203744308481075617e402482a71d9243bc76d40918902024206ec0f101ba2184057802081e3037407c886101e1037643080f9004203747c980cb0902480c15a845f0c560eac385867d11423b142fc8ea10be6236c64841078026032c00082e51cf103e606e82bd01f1040633e957e81f300842a584810026032c813809d00ae3ec40c582fb05f20a2484640dd820e008408080dd08be1a9c24080f90e62218406580010ef605dc74585830e16039c46084950245041e08080210d4e21840098e831d2a4ef4764410190c203e4010861b0d4e0ad474880dd08be19ec31584810026032c00081b111423b1475085f32afe0ac446d809d1e121c2c0738a8081f30084240818901ba1424353845f183e218404740dd90c2008405780210d4e218400980cb000203c406e80f91d0601fc07dc5011fc903e60658177000103c600980cb0002038673f8ed300fe13fc7f28ec481bb39e47458ec302d6049430d847d21d222aca2e8ec88043218407c84d301960004010880906e60aec6b583e280db0cbc97a402180264a143f1802100921b6428080cb0002134c03686a3092e1f82036cbd300434a1401083930e4d0086942830d250a1f9400987e302f60e5c36c4013804201b40b9804910c2038400980cb00021f8436c877b0d3e03ea036c02102e61a7c0658001005a00840b982bf00922184009832700f60384354806d0f560af4461957304e60224402905d01e234ec2ac86f080db3304010c8610026030408080dd002601b415e82c701ea032c955943d051e1894010837724ba07a425f877e81bb004c06e40f18f2e1c94b61879a81c3004c007804f25ee004c07880e102030d2c08d40f181c2004c06040eb8982209a070c01302e6104c007814b0b62071206ec393034a12b2036c1a50919007eac79002802741240118025003e412401280eb0202038403693c9023a21cc06e801311b2032c00080f1020e044409d8815048e3e9a088c8d900da4f24824802501d60474439810101ba0384065801301e2041c00081111ad63a7a088c0eb027a236403693c920920094075811d10e6040406e80e10196004c07881070002141c6b58e98820f041c761813d0a0e3ad2083c13b2a563e5a078c1071d8e04ec7ff40e1890203c416380f501c201b4353823f2d15041e0008215102a0df2080c481075603c403693c9058e03d4353845d093a16cc075811d10e60404824802511b2141c69c410188122a3c20040eb81d603768248023004a032c00080e7003f01b4353848108ba12742d982c701ea4f2407888d90756032c0008861057a007c28384590202100406e82f8820335646a48d5f057233ca075d049004a12041d585f900da1a9c22e849d0b66004c07880cb01d65a942b982bd031e09a404e82f9036e041c1f0840f0cc627ca075d0490046120403686a708ba12742d993c910c2007c145845901bb098408c40a381ba028c50d860914f5037653f8a1d0bfe29f2051c5fb0c062862036c48101d6038400982a700da028c3c588d910c20af4822809d003a00940b985070b721dcc06e8c6b02ca1e9a06ed06b0dca08146358165154e2aa426d8aaa80db004c15a80a301d6236424083ab0bf20a9c03680dd031a218408840dd854e037476491251ecd037615a80dd224a05cc76e809d05621c3206ec2b5099216e47ba85790f2901b60518013056a120415380e10f162364065800100fa040403680dd1eea36e47bd406d8196000401680eb09020eac2fc80a3034219ec07888d901c2370c80090071ece0d14a458d69081a0354011801d004a000c0a496ad00da050424a90771521040615a818d102a16e4800895b0276059c01f40a381d612041d5845f2ad2172c0808013056a2764aca8481054e028c088cec91d2a13242f98faf092a47da051c01309020a9c15a845f2ad21864aca867b0196000403e80a31ece13242f98b73035e3ebc2a697048147004c15a95950196000407385850145040607584810756117cab485cb13b2565407080130f1623640658111020104563bd84c9064a3182088c45f2b2a0454088412381de296a082cec5114217cc0828ea0822b1c2c00085830b3a3d8c0778d6b0be6039479f88db15010446000959501ca028a05dc04b0175041646d8c3f092a31f2080c48101960004a248105005a0402082ced90896) (q (ReplayFast.packedGroup 6 0x940a39089033e195c07b81d508b606dc130825d013a06ac04a402588ba120424e81a103620ba4008804d0d7618a40128fd2809b002422e8481093a06840d882e9002200a401182af10e602140498f5d04a21aac3c781b7019a03bc0ea936102be02847e9810b014e0132050c00901de09440008261012b0394026c04d144228341c38a0a810b012470182e302bd00a600880931eba0004042802881272404999952e805300a4027404d9446285c50a8a0d0a9e01341e4404f80123d74011825105560002014c00900221174240849d0d5601241c4840b000600a413081b323f23f4a014c00908ba120424e86ab08160e24024818d00223d7401182510f1e000401481c9076603dc0db87dd27f60d1c0728a0d141e08dc510402980121174240849d0d56102c0018389009200447ae802304a206c4a7f940301260ecc014804e8127117424083b70e561eec8fc845b04ba024c04a8af7169e19b45ab409589c22d2c5a2866d15e9024e5b28b710cda2bea008c00908ba3d740118251090212740d08001289610dc00e93c70132409c1618011055e09747e98569010a024c93a809506c641ca04ac00904a20004072802081270024128800101ca03bc01040118012120422e8437003a02649e3944b1eba008c24e86ab01260254024933301de0c5c03b84a30021025600480930902117421b801d0132512c24e81b105d23d7401186ab03420a9c0048251000222fc83980ef035608ec0b980a1258202fc04a40a18a86575c2a0409580120bf455c40938012117421b801d204e0b0c2408099278e512c24e81b105d23d7401186ab0f1e0684000835722521efc3e38095012600441bd83b504ce02840d98fd3068e1c3c36b91f50a22039405140c189d2138c59b40a38012094405180bf1426282c50c8a2103ce147c31683fc817f00240008d8d0af24b02051ca3b14de285c5228a7714f20794316871b0df902860048251000249d4abb930b01ca02845378a710bfe285a050c0a1017e284a050c009002616146c640118012004204ac3630e25024e00080e5126d00a61e780928047010c01191110051024eaf887dd07be0272014c009004611748da80430902127435581b1034246a417483570de64a041a8802508b618a407587750fba01dc0db4025895247d4261402380121204011809d0052009422e8f5d008646d404882552c2a0d6484286d31202215c432849d0d5606c40d0918505d2024c0e480a100da063c50f878d07f61f72049c0090902117424e81a1236a008c04e8f5d0086024412a961506b2215c43286ab0126445c31480eb019a02545f9409383664e6a011c0091eba1174369886501220fe401493ad0046010c8da82552c2a024c12d825d230a41ec7e98d7b09521174240849d03620ba40d081130142067c26084f48143364c057402980123d7422e80910da621941fc91b50086120404c902703a20834014825d09563f4c08780b08123016410c9026811f002475482e51d61013e07b8bf2808b00244cd4021942602fc50b401981ca028a009c17d0013002446c8009001e0c4400940178f260daa009c0170026140400c8009001e032c00080210a06125c02784448043032c22080170012003c00080e5194e50f40279277297e122a009c0190026032c0f18000803349c40044017802e002400780cb1195005e22b80cb00020394653857a8013006400b802100921f3c00480cb00020aec2bd8d6b08ad008600b80c1001200840408017069500660228019002e03c40604045802e00240108045091a023c14280a0811f006400b8045014a032c00080e50042004c031800f08ca1404004802d1bb25014403880306ca439c40788f9017212d418787f10a06182c03d840702ae4e7c1db88950915011600c8021001201f406580fb0001006600b80130b0e0064010800900fa032c000861b035d006600980170a96037406580010042161c40a82a5099200242328443088200640bb82e50b9216342a687f10b62309a01fc4c90a9a316a00fc4951895005e2409045008a032c000802100261352004c009002e1e6c024811a802f12041d580090196000400b80492006117407c85f9003e0ad444185f30d0a1c2c3f58615046a3eac46d89e4802f002407080cb0002008401680170ffe200c81f90cf012204848fd900308ba023c01f913102ce0e2a00bc0e101960004010802d002e53b4048408f890200240108081019600044ae9203011e007a048c0cb0002563c7b2401789020eac0048013019600041638883110a1fac3fe809101ea3d947bb8d5f2666062422e8345002e3dec2f986850e16485430a85d304561484abd80ce8123120400480cb000200840168081002647ec524900308be480c047cf930a12062460f808e8013038401080130196000400487ad001e1194aa0887d101a018c05280e511f2329c25a87f10f6500262a580e10042032c0008481001211740828f65012203e43c490070b061dec1fa93a51ffe041e0978c9c820b0384078c8e9004100262a58481054e0eac0708501004201f406580010096205424b80f11ef611749e486a71a0617e47b9857707a6002443840f188ba024406580012a8221f440d802101c2140424b84c90096152c24082a7075603e43c485f91f5e17cc63680f1092a316c2a9889081e3120403e93a507a6) (ReplayFast.packedGroup 6 0xa9ca59918500123a1c7458e931d221a4c1e94023a30a004e0048023003a004421495a70002004c1288481007e4a1403480570042125458a94b3036e03bc072810c8047002400e80110852569c000801304a2120401f928500d2015c01085a100ed008683986e30b9a008406080231671015e02f82a6807f0024ad382510002004c008801d0852000c7428e8b007e015c24a86a11d2a41ac3858b3f1a3a329a02bc0092b4e00040018e8b1d0e0944009801129661a241d3403fab4e00040018e8b1d0a35ac749401d8012569c0008003002200fc00e80410086409c026825120de5314745403f8012569c0008003002247ac01f805900ae41b4480808504a207ec84290df20fe228c7454085807e004402c906d012646140424093a3d611749e980110dde120424d944d1fa614b422e80110dde51343d78fd2807f00448f586ef08ba4f4c240849b0132059c01f944d1fa613dc2b1852d01264a14439924302123f52049d5a7000211749e9857700063a2c9308e90807f120422e849b23d600fc008902720de0264042907f10e607d435e4085ab4e00040018e8b009a531201fc009090202649e380110dde0684ad3800100061174515809104a207ec0fe86d304aa07fc2f2907f06b212ac06886d702520ef40d9837f1d11000e001803f00b608ec03240818192272c4e084e713a10196004804909020a9c008802b00ca25ac0488b21210a15544a040658012012424082a7002210a403e80911642421412a8359117e0f6c223849505aa273a015c04909020a9c0088065085200ac03ec96f12da136c26f84dd12e224d44bc85b320ed00ae004809123c22c84842802a80cb00244b591e1130100fe00180110ba601942f58319227248a401f880280cb01943ac800280cb000c00885d3001500fe0c98f3880070024016805b0022174c22e8481000606c47a385f30096563c44188850fd61ff401f861300ca1844275867b0cfa126c7a7842901a62cea01fc0092b1e220c470887d219635142e9822b0026010c2f685eb1e9e549cb6e82730bae0ac4567913d183602741eb81f680531c2c43d40038102000c00fc009009200442e9845d090206c4153801f0b6632949e9849d1f7e3f44214867b2a821324012c5f31106316c62787eb09ce485200fc009009206c402d801108ba41ac1b3801f1f7a3f4438586852dfe17ac0128028803f002424080490e620d9c3bd85830e16535400f830280070024315802d00fa00442e9845d0c36000c75985af280e0314aca84290cf609242eb863111ae45bc044811d025a150477f84f71fc9000e004804909020a9c0d8807d0022174c22e80850b66127433d80031f763f2cb2682e5007e327a001c0090c360124016807d2916092420580030126302c0838efe812700247de80ff1e090216004862b06ce1aac39880851ae6233481f81910cfe077cb1b408580123eec0bb8fca809b0024056402389be2d0200cc4c1097e1174240809509e9004600480110032476424a81b1008611748da80231eba2d7404890850099013e74a96ff1d1501365ae91b50126105c0ba85fb2b95008e1ab8857235100660048011004616cc0268f5d04a206c400080ef0031008e004804d1eba09440d8800100462d72026c0091eba09440d88011092a2a8402686e527310136004849504a206c43e89398804741dc00c401180123d7400080110dfe28ac027802309da00246c18d651ad6363a011c009009e11747ae80111456120424e81b10cf600040268d832836008a027c00908ba3d740088a2b09021274021804f0f1e4abc355404f801211747ae801114561bfc1a18705090212740d88001009e0d9c6c186a10be6363c30d81010562409ca1f9489082d013e0048f5d002228ac37f81b1000208ecaae40238e0a00a42f9896880231174240849d1eba00440118b6f009b002435081b10002094411d955d06ae1b9483b896512da02d449a402380462dbc008402388ba120424e80110d424a147ae8025004618f40268e73015d0136004845d1eba120424e92850d42009412883670cf600043988009009a3ef42c188ba809b1c2c014c3c12b1d0096004836700021204239816325be004c0248731054e04546c64023801211747ae82510902127400886a10362189432c95172ab90046004848103623d7401182510022024c012907f0052013c02680851f7e02847e84085801209440008085013e228476380a1899217cc5a2409f84ee258a042cf9b12ce3a8a026c00909023d740d880230022024c012907f00520944026808512c609fc93e8e9a810b177413c8aea809b0134027c4811eba06c401180110126009483f80290092013a026c009090211747ae849d034206c401180110126009483f802904a200040268fd309ee02142ee8b4315d60a145c0408580123a5c1318f7e809b002431480eb036e013404283210bba3a5c7c1807d1b7102165a18b610a9e2d32026c0091d5e3f2cb6d8f8480530024000847300fa00a40b183f10ef217cc7f284f7007e15ac6c6402980120f12012c009002212d422e8481093a008c0d08f5d000200a41578873023a02140128639012a195c02683c4812b1174075809e809b0024000823b1b1a4b0405f874d18f226c4190402580121174240849d034200440148023055e21cc04280931eba0944355878f0002)))) (q (q (ReplayFast.packedGroup 6 0xe601c8000807700ec000404f80a20002008c05b002101362a58be2802f1cec00b4027804e1fc2023c2f5001900c6104800c805726ec006401d803a1712014c01b20990096038800c800f001c006402392ce0032010c04904bd007e1628da8803b4f04033401b8476003200cc0530ef90036001800d010a03ac02480f70122006403e801b015a007405096712c7e052c28792770156438487280e501961dec2c1804f09921d1455b8a6d016e03cc1aa8bda803b000c0068085003201f4892851d0061006e001800f00060034042801900fa449400e817300920244b38963f029649dc870801b00f634ec09f80cb0b622a2a00dc003001a021400c964500f90066001800f000600340428019015a006c844801d024e03dc07580e5002300bc00180891006433c3aa91ab096a004200dc003009e09cc0018019015a00340429089003a049c02480910a02029403f80f7005e1084025958f10fa206c00d81030396123a00cc003001a021402480910a0201fc07b861b035e013a008d25501c10036001804f00064c7402940098cf603fc035400583c21fd2001c005230a569c0008003001a007c0118005250a12041538025015e19f402b80bf02d6039c00894b320fe03240c68b15003200240db8429004212545688f0902190096ad380010096001483f8273250a007c00680110ba6009424f80a6804b000cad3800101ce0044a59800520fe03242c280bb09921d1438384b505fe51442f997048047007c0028873023a41fc1398041250a003400195a7000200442e98fd7029a0334012802300b2015c2bf84f90e9a186c8284023ab4e00040258011000a41fc1399285003e00342e9849f00490016002800d003e569c071401fab4e0004002800d008e007cac788830fd6221402580c5013e030407a80030022174c22e848101ce00a465380cb0056169c2f580d7016a023c91b861b0cfa04043bc83cb0a22008c109857107a215ac11e81670102131442180a9018d011e03b801108ba4a1407c84291ce64bf42e39185263d0036ad38003031a03bc00195a70002003401a823b1a5500660208092801b000cad3800101ce00342c8819b0006569c0a7400da30a000cad3800101ce479c3f9903f000a0034ac78ec2801b000cad3800101ce479c3f9903f002217ac00282a30006569c00080e723ce1fcc81f87fb0fd61fd4865823b0022174c34986170e16003400c95a70002000c0738cea803300442f585e50bda00142e9845d1a163b24683801923ea14fc39d876501e218da006c0052b4e00042d685a1056a550476440058006569c00092df2b4e0004001869b0226037c099810f047603d411680110bd617942f681d9005a174c22e848100b202bc05e804d253247d4041800d008e116c40387ff1006201430c90e72062203c3aa88311a7a12d408580572ace44fc8b480bf07860014069863482171174240845b0c32000c0c695a701de0004087823b0226010c2d092fd021615443b280d28227043cad3800100064b7c004410f800643c44018003219e043a088d4590ec20772087d5a723360002004c00902c5042e0048240821300240c341078012071a082c00906b903fe004847481f700240f640f98012257a07bc0091411038e00480e281e300240b440eb80120b72074c009043501ae004806a81c3002425b40dd801218ba069c0090bad03460048c38819f002468c40cd80120922065c00906cd032600491e0818b002467e40c1801233e205fc0091dfd02f60048d80816b002475840af80123efa056c00901d1029e0048fd08147002435840a180121cda04fc00919fd025600486ac81230024343408580121a02040c0091ce901f6004858080cb002420d405f80120aba02cc0091f75015e0048fbc809f0024250404d8012360a022c009049d00fe0048254806b0024128402b80123a5a00fc0091d51007600483948027039c49f40038026000c83f82732b4e00ac004801d0026000c439811d21124494aad80492b4e000400f824904161d3409880091dfe21b4782401fab4e08ec000401d8012004400e84290026012424082a72b4e000c83f91e121124a14000801f004208ec012c0091f9a3f444368fbe803f0024008801d0852004c00190892ab621cc942845d0092569c00084810b6606e40dd87310ee6039405e401d8012004c001928508ba007a001c00900061174009801d003f4f4c2d986ab20a5000e004848108ba004c024801d27a616cc398801120a641acad38001000618ac2f580d30c8a0094153800116622cd45998b270f22139401a401d8026569c000801d009a007a012c009000211cc2f5823b1d61007600480112b4e0004001801d08e617b4315845d00260124240802520d61cc401f868f008a16bc24a88ed12f50116012845d00260044835804909020a9c214808125b90096009845d0b664b7433d80090022004ca5985b32b4e0004001801d008a012424082a70852174c0268b81004a563a026d5a7000208ec00e403f801208ec1b34023a722563a00ec0090026012424082a7002210a4ad38001000601f4032809121be42145c083e48027569c00080030022174c22e84810026127433d8023009a3a2c9c881ee80270074009845d007e169c46d8011092a569c000800329664614027403f803a125400880130bd6569c00080030902) (q (ReplayFast.packedGroup 5 0x216400ac9df0d32014c019800d0632076c43e803d16de10e411883130029005e001801680035bac036800100a200ec9484029add601b438c88be802f005c009846b014601c43b080490b6249a4014952f094a5162014c4d300e2008426485f3009e00f416d89cc804b05542694017805e000c01484d280272e2c00b818d0006014c18880250026039c02c894b008a1f543e2894d12a218343328935007f24e41ac803e808b0634029805901ce0034942807b0222251c25a85850db204cc5cf805c8027005c001800d00f60fac0094025802e0634001800d00f60fac0328012802f000c00b800d250a01ec012804900f100960408017800611ac0128017256222dc2f092c900f601f42a58045010616c483585f518ad0116958846b004a22dc03985e1001a00d4027803d220210c425f9361164201141af868901f9011602280e9067e086410b818f016101ce1988341008a332200bc02508d622dc03e807f00f6152c01285eb0852179c2f092c9010a16c400b80730e065bfc2464085801a10e404183130d123fc45f285f313bd005e006846b0b6201cc34283ed01120c4c5ea8bcf17ce2fa404281bd09d6005a044c685077647d43858b91183102165e78ad717d5020e041800c80ff01ec006835700fe17ac590906b0b62020e21c86890462364203fc02508d622da03ec0030d9e01ec942802508d601f445b854b010612d423585d30bd6178421494b32a5e01fc2868bc3023a487c00689df0a0649a441d80a50b0d01fe2608aad00fe4d82041caad08d614fcad7806f0a1a179c03fc3290e2e03b2012c0250ec2000c006928500f601fc032804900fa1b3c03cc6d9004209ec03c407d80fa01ea03fc003250a1d8403f408186221a6203fc07b2a2e01fc03ec1cd0fc2034403e407f801a0fb4342870b183100963b0852f004a035421e807381964a140e687e104f601f2012c07f00e614dc297843d212e4a14006807b004a0204327803504760412040c46b00b610ba03fc3110a5e10f43b093a10a5e14ec29b846b00f616f49429255004a1a1403f803d004210dc3bd864f177501fe3429517004a003401a823b020a1e7c5b58a9704b606d4433811700c501ce3b087570622019c006807b07da014c027878500e6008404b81b503f101f63f08079827e00c201fc219007d015609f805480ef1b6421384d280e7003403280dd0d3207e4339401380a6063402c8012800f0614024848300f6003c0728059013a0e14188825b000e24da038c0530fc9019e240804f0135016e02d844080b3016c077403f80b600fa01ac05b00690006039800080af325c000405180f2000201ec03d0001) (ReplayFast.packedGroup 4 0x25402680fa8027000400c8053002601c4a9584388027000423680391ae202340458fd705260474009800d0032014c03d8439054a0c4c01b8323014a005406d80b9102620f4348401580320034029868300ae095c4ef809500e9004e01c8fd708da0234027848100ce026412e82591ce649445024011800600040298d530f96119401e89df002610dc01380690022120c73985090b46467406c81cd014617d4b7f401180020042009c0011c0600462de878f01f500060018001250a005c006802d002603940848133002209dc02d92b1020e140a009c46b0026000c05187610b6249a4000800d250a005c001805b2562000c01181e30a06049c072827700210006001800100260084024804f007a028c2d8801d05b6005426483750026068423587052a5e01bc21b4015a50a005c009867b0b0e018c5b7800d0a0600ac13b81c111fa201c0b390f921a2025a000c015250a005c009867b06223cf414c8af920da000400680530632014c34c89df0992174c2f9903519e22e64216822b2e12015a000c0151e7a007c66b83110c4a1db40278013034211ac24086a100ce3f4c04c8a05054e1434285806d00020d0c06785e3092a427cb1d853300510056942801708d60c44019800300a6047c00a807a80670c44942801708d6143c21e805300f6))) (q (ReplayFast.packedGroup 3 0x6c008400b800a002c0088059001a039401a80b280170104aff400588ca42240018015001a01240138003096a0044000802f01ca0094005804b2a8e0184002879a801700440728043000600043d688f10016200c2e990cf23561d54115813f222201ea00ac01500064224008800d05de0f8c024822f00ed005600090890006004400688090f6608bc13b805500f6005405180c300c600c200ac003009200440008009008d004601e80010006025400880490002000c004806b0f1e208c3c780210092013c026834d2842427404b401380020252008c00300220004006801900a6354c3e584650026009c3498e030d32) (q (ReplayFast.packedGroup 2 0x164072800b002a005c148815b000e002404a894a802f0044000805f06f60ecc1d483a1075e253c49f893d12761b7c1a4836910c6214c18a822f006a24d200ac0050022002c072805904e60054499811f10f2000400691ab0fea1fec8f190f9002e04cc404808701f5005e006801100021f94478877c802b) (ReplayFast.packedGroup 1 0xc0078003002200140728059000224dc00680110026252c16982d5059a24d401f893e80030014000800d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38967 : (runProg 6 (evenMask 217) (s38967,get4 s38967 0) p38967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h52 h55 h71 h72 h74 h85 h98 h99 h108 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s38967 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R Z7786 u99 99),(R u1 Z3 1)⟩,⟨Z927,Z4916,Z927,Z927⟩,⟨Z1641,Z5727,Z1641,Z1641⟩,⟨(R u52 Z2652 52),Z6730,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨Z247,Z3647,Z247,Z247⟩,⟨Z1112,Z5048,Z1112,Z1112⟩,⟨(R u101 (R u71 Z1988 71) 101),Z5847,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,⟨(R u55 Z2862 55),Z6929,(R u55 Z2862 55),(R u55 Z2862 55)⟩⟩,⟨⟨Z642,Z3881,Z642,Z642⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5345,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2291 37),Z6058,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7335,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u71 Z761 71),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1504,Z5443,Z1504,Z1504⟩,⟨(R u44 Z2440 44),(R Z6459 u99 99),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3240,Z7504,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z977 91),Z4950,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5751,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2732 101),Z6787,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z406,Z3701,Z406,Z406⟩,⟨Z1134,Z5141,Z1134,Z1134⟩,⟨(R Z2063 u72 72),Z5872,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2899,Z6954,Z2899,Z2899⟩⟩,⟨⟨Z673,Z4499,Z673,Z673⟩,⟨(R Z1357 u74 74),Z5370,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2345,Z6098,Z2345,Z2345⟩,⟨(R u57 Z3117 57),Z7371,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4845 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1534,Z5489,Z1534,Z1534⟩,⟨Z2463,Z6514,Z2463,Z2463⟩,⟨Z3273,Z7541,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3538,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1018,Z4991,Z1018,Z1018⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),(R Z5781 u36 36),(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨Z2786,Z6824,Z2786,Z2786⟩⟩,⟨⟨(R u10 Z484 10),Z3757,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u71 Z1182 71),Z5176,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u98 Z2160 98),Z5982,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2934 121),(R Z7001 u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z689 10),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1391 91),Z5390,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2377,Z6296,Z2377,Z2377⟩,⟨Z3169,Z7408,Z3169,Z3169⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4868 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1558 27),Z5572,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2490 57),(R Z6598 u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3296,(R Z7659 u99 99),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3591,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1077 85),Z5026,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1934 101),Z5822,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u55 Z2811 55),Z6860,(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z3824,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R Z1226 u8 8),Z5314,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u44 Z2229 44),Z6018,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2973 121),Z7295,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z721,(R (R Z4783 u8 8) u72 72),Z721,Z721⟩,⟨(R u91 Z1429 91),Z5407,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2407,Z6346,Z2407,Z2407⟩,⟨Z3198,(R Z7455 u99 99),Z3198,Z3198⟩⟩,⟨⟨Z894,(R (R Z4891 u8 8) u72 72),Z894,Z894⟩,⟨Z1606,Z5635,Z1606,Z1606⟩,⟨(R u98 Z2573 98),Z6672,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3315,Z7706,Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3380,Z7803,(R u1 Z7 1)⟩,⟨Z932,Z4930,Z932,Z932⟩,⟨Z1647,Z5731,Z1647,Z1647⟩,⟨(R u52 Z2660 52),Z6768,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R Z272 u38 38),Z3663,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1122 85),Z5062,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5851,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u55 (R u52 Z2866 52) 55),Z6935,(R u55 (R u52 Z2866 52) 55),(R u55 (R u52 Z2866 52) 55)⟩⟩,⟨⟨Z648,Z3886,Z648,Z648⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5350,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),(R Z6067 u99 99),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u52 (R u44 Z3066 44) 52),Z7342,(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩,⟨⟨(R u71 Z770 71),(R (R Z4808 u8 8) u72 72),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1509,Z5462,Z1509,Z1509⟩,⟨Z2444,Z6470,Z2444,Z2444⟩,⟨Z3260,Z7511,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3465,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z985,Z4958,Z985,Z985⟩,⟨(R u98 Z1752 98),(R Z5763 u36 36),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6794,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u1 Z417 1),Z3739,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1139,(R Z5149 u36 36),Z1139,Z1139⟩,⟨(R u121 Z2096 121),Z5954,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2906 u116 116) u119 119),(R Z6973 u99 99),(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩⟩,⟨⟨(R u10 Z677 10),(R Z4583 u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1378 91),(R Z5375 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2354 u38 38),Z6240,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3136 121),Z7383,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4852 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1540,Z5494,Z1540,Z1540⟩,⟨Z2470,Z6530,Z2470,Z2470⟩,⟨Z3277,Z7554,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1029,Z5008,Z1029,Z1029⟩,⟨(R u37 Z1883 37),(R Z5786 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2793,Z6831,Z2793,Z2793⟩⟩,⟨⟨(R u91 Z541 91),Z3795,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1202,Z5187,Z1202,Z1202⟩,⟨(R u44 Z2175 44),(R Z5994 u99 99),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2938 121),(R Z7008 u99 99),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z700,(R (R Z4746 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1395 27),Z5394,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2381,Z6308,Z2381,Z2381⟩,⟨Z3175,Z7426,Z3175,Z3175⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4873 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1566 27),Z5596,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2523 121),Z6609,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3303,Z7666,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z175,Z3599,Z175,Z175⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5033,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z5829,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨(R u55 Z2819 55),Z6873,(R u55 Z2819 55),(R u55 Z2819 55)⟩⟩,⟨⟨Z596,Z3837,Z596,Z596⟩,⟨Z1232,Z5320,Z1232,Z1232⟩,⟨(R u44 Z2236 44),Z6038,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2977 121),Z7301,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z727,(R (R Z4788 u8 8) u72 72),Z727,Z727⟩,⟨(R Z1469 u21 21),Z5411,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2421,(R Z6366 u99 99),Z2421,Z2421⟩,⟨Z3202,Z7462,Z3202,Z3202⟩⟩,⟨⟨Z904,(R (R Z4899 u8 8) u72 72),Z904,Z904⟩,⟨Z1617,Z5648,Z1617,Z1617⟩,⟨Z2585,Z6688,Z2585,Z2585⟩,⟨Z3321,Z7718,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3417,Z7811,(R u1 Z11 1)⟩,⟨(R u27 Z938 27),(R Z4942 u36 36),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1651,Z5736,Z1651,Z1651⟩,⟨(R u52 (R Z2670 u36 36) 52),Z6774,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩⟩,⟨⟨(R Z298 u69 69),Z3670,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1126 85),(R Z5078 u36 36),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z5863,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u52 Z2871 52),Z6941,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z660,(R (R Z3991 u8 8) u72 72),Z660,Z660⟩,⟨(R u10 Z1321 10),Z5360,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u101 Z2313 101),Z6071,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7348,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z780,(R (R Z4815 u8 8) u72 72),Z780,Z780⟩,⟨Z1515,Z5474,Z1515,Z1515⟩,⟨(R u44 Z2448 44),Z6490,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3265,Z7517,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3472,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 Z1002 52),Z4963,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5769 u36 36),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R Z2776 u38 38),Z6800,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z455 u74 74),Z3746,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1148,Z5165,Z1148,Z1148⟩,⟨(R u121 Z2109 121),Z5966,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z2910 u116 116) u119 119),Z6979,(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩⟩,⟨⟨Z681,Z4731,Z681,Z681⟩,⟨(R u91 Z1382 91),(R Z5379 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2361,(R Z6260 u99 99),Z2361,Z2361⟩,⟨(R u121 Z3143 121),Z7391,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z809,(R (R Z4857 u8 8) u72 72),Z809,Z809⟩,⟨Z1545,Z5500,Z1545,Z1545⟩,⟨Z2477,(R Z6571 u99 99),Z2477,Z2477⟩,⟨Z3282,Z7637,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3563,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1038 u116 116),(R Z5015 u36 36),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1891 101),Z5792,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2800,Z6838,Z2800,Z2800⟩⟩,⟨⟨(R u91 Z550 91),Z3813,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1212,Z5204,Z1212,Z1212⟩,⟨Z2209,Z5998,Z2209,Z2209⟩,⟨(R u121 Z2942 121),Z7015,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z707,(R (R Z4750 u8 8) u72 72),Z707,Z707⟩,⟨(R u91 Z1421 91),Z5399,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2389,(R Z6316 u99 99),Z2389,Z2389⟩,⟨Z3181,Z7433,Z3181,Z3181⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4880 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1585 91),Z5606,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2537 u97 97),Z6618,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3307,Z7679,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3614,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5037,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1958,Z5833,Z1958,Z1958⟩,⟨(R u55 Z2827 55),Z6917,(R u55 Z2827 55),(R u55 Z2827 55)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3854,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1240,Z5324,Z1240,Z1240⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6043,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2981 121),Z7308,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z751,(R (R Z4792 u8 8) u72 72),Z751,Z751⟩,⟨(R u85 Z1482 85),Z5416,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2432,Z6382,Z2432,Z2432⟩,⟨Z3206,Z7474,Z3206,Z3206⟩⟩,⟨⟨Z909,Z4904,Z909,Z909⟩,⟨Z1623,Z5661,Z1623,Z1623⟩,⟨(R u52 Z2597 52),Z6717,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3341,Z7726,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3441,Z7841,(R u1 Z17 1)⟩,⟨(R u91 Z967 91),Z4946,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1655,Z5747,Z1655,Z1655⟩,⟨Z2700,Z6781,Z2700,Z2700⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u72 72),Z3692,(R (R u71 (R Z348 u69 69) 71) u72 72),(R (R u71 (R Z348 u69 69) 71) u72 72)⟩,⟨(R u85 Z1130 85),Z5097,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z2059 u72 72),Z5867,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2875,Z6948,Z2875,Z2875⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4035 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1351,Z5366,Z1351,Z1351⟩,⟨(R u101 Z2322 101),Z6082,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z7364 u99 99),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z787,(R (R Z4834 u8 8) u72 72),Z787,Z787⟩,⟨Z1525,Z5483,Z1525,Z1525⟩,⟨(R u44 Z2452 44),Z6502,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3269,(R Z7534 u99 99),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u52 Z1007 52),Z4983,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R Z1786 u36 36),(R Z5775 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2780,Z6818,Z2780,Z2780⟩⟩,⟨⟨(R u10 Z480 10),Z3752,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u85 Z1175 85),Z5172,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u10 Z2124 10),Z5972,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2930 121),Z6986,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z685,(R (R Z4737 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1387 91),Z5383,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2368,Z6272,Z2368,Z2368⟩,⟨Z3155,(R Z7402 u99 99),Z3155,Z3155⟩⟩,⟨⟨Z816,(R (R (R Z4863 u8 8) u36 36) u72 72),Z816,Z816⟩,⟨Z1550,Z5504,Z1550,Z1550⟩,⟨(R Z2484 u108 108),(R Z6582 u99 99),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3288,(R Z7652 u99 99),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3574,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1069 85),(R Z5019 u36 36),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1901 101),Z5807,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2804,(R Z6853 u99 99),Z2804,Z2804⟩⟩,⟨⟨(R u91 Z558 91),Z3818,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1222 u8 8),Z5261,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2221 u99 99) u108 108),Z6009,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u57 Z2947 57),Z7028,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z717,(R (R Z4767 u8 8) u72 72),Z717,Z717⟩,⟨(R u91 Z1425 91),Z5403,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2401,Z6328,Z2401,Z2401⟩,⟨Z3193,Z7439,Z3193,Z3193⟩⟩,⟨⟨Z883,(R (R Z4886 u8 8) u72 72),Z883,Z883⟩,⟨(R u91 Z1592 91),Z5628,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2548,Z6654,Z2548,Z2548⟩,⟨Z3311,(R Z7699 u99 99),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3620,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1108,Z5041,Z1108,Z1108⟩,⟨(R u37 Z1969 37),Z5841,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u55 Z2832 55),(R Z6923 u99 99),(R u55 Z2832 55),(R u55 Z2832 55)⟩⟩,⟨⟨Z618,Z3873,Z618,Z618⟩,⟨(R Z1251 u72 72),Z5334,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z2278 37),Z6053,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7314,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u71 Z755 71),(R (R Z4796 u8 8) u72 72),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1496,Z5432,Z1496,Z1496⟩,⟨(R u44 Z2436 44),Z6398,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3211,Z7482,Z3211,Z3211⟩⟩,⟨⟨Z920,(R Z4911 u36 36),Z920,Z920⟩,⟨Z1630,Z5717,Z1630,Z1630⟩,⟨(R (R (R Z2645 u99 99) u116 116) u119 119),Z6723,(R (R (R Z2645 u99 99) u116 116) u119 119),(R (R (R Z2645 u99 99) u116 116) u119 119)⟩,⟨Z3355,(R Z7773 u99 99),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R Z7788 u99 99),(R u1 Z4 1)⟩,⟨Z929,Z4917,Z929,Z929⟩,⟨Z1642,Z5728,Z1642,Z1642⟩,⟨(R u52 Z2654 52),Z6764,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3649,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1113,Z5051,Z1113,Z1113⟩,⟨(R u101 (R u71 Z1999 71) 101),Z5848,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R u55 Z2863 55),Z6931,(R u55 Z2863 55),(R u55 Z2863 55)⟩⟩,⟨⟨Z643,Z3882,Z643,Z643⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5347,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2294 37),Z6060,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7337,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u71 Z764 71),(R (R Z4804 u8 8) u72 72),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1505,Z5452,Z1505,Z1505⟩,⟨(R u44 Z2441 44),(R Z6460 u99 99),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3247,Z7506,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3449,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z979 91),Z4951,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5752,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2734 101),Z6788,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3726,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1136,Z5143,Z1136,Z1136⟩,⟨(R u57 Z2076 57),Z5922,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2900,Z6956,Z2900,Z2900⟩⟩,⟨⟨Z674,(R Z4515 u36 36),Z674,Z674⟩,⟨(R Z1358 u74 74),Z5371,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2350 u38 38),Z6100,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3118 57),Z7372,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4847 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1535,Z5490,Z1535,Z1535⟩,⟨Z2464,Z6516,Z2464,Z2464⟩,⟨Z3274,Z7543,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3539,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1021,Z5004,Z1021,Z1021⟩,⟨(R u37 Z1879 37),(R Z5782 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2788,Z6826,Z2788,Z2788⟩⟩,⟨⟨(R u10 Z485 10),Z3763,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z5177,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R (R Z2166 u74 74) u108 108),Z5983,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2935 121),(R Z7003 u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z4742 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1392 91),Z5391,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2378,Z6302,Z2378,Z2378⟩,⟨Z3172,Z7410,Z3172,Z3172⟩⟩,⟨⟨Z826,(R (R Z4869 u8 8) u72 72),Z826,Z826⟩,⟨(R u27 Z1559 27),Z5574,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2497 57),(R Z6600 u99 99),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3299,Z7661,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3593,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1079 85),Z5029,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1935 101),Z5823,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u55 Z2813 55),Z6862,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨(R u10 Z579 10),Z3830,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R Z1227 u8 8),Z5316,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2230 44),Z6020,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2974 121),Z7296,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4784 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1430 91),Z5408,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2412,Z6354,Z2412,Z2412⟩,⟨Z3199,(R Z7456 u99 99),Z3199,Z3199⟩⟩,⟨⟨Z896,(R (R Z4894 u8 8) u72 72),Z896,Z896⟩,⟨Z1608,Z5636,Z1608,Z1608⟩,⟨Z2574,Z6678,Z2574,Z2574⟩,⟨Z3316,Z7707,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3412,Z7805,(R u1 Z8 1)⟩,⟨Z933,Z4939,Z933,Z933⟩,⟨Z1648,Z5733,Z1648,Z1648⟩,⟨(R u52 Z2662 52),(R Z6770 u99 99),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3665,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 Z1123 85),Z5065,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z5853,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u55 Z2868 55),(R Z6937 u99 99),(R u55 Z2868 55),(R u55 Z2868 55)⟩⟩,⟨⟨Z654,Z3887,Z654,Z654⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5352,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),(R Z6068 u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u52 (R u44 Z3069 44) 52),(R Z7344 u99 99),(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨Z773,(R (R Z4809 u8 8) u72 72),Z773,Z773⟩,⟨Z1511,(R Z5468 u36 36),Z1511,Z1511⟩,⟨Z2445,Z6474,Z2445,Z2445⟩,⟨(R Z3262 u119 119),(R Z7513 u99 99),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z35,Z3469,Z35,Z35⟩,⟨Z989,Z4959,Z989,Z989⟩,⟨(R u98 Z1753 98),(R Z5764 u36 36),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2753,Z6795,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z443 65),Z3742,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1140,(R Z5150 u36 36),Z1140,Z1140⟩,⟨(R u121 Z2100 121),Z5955,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2907 u116 116) u119 119),Z6974,(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩⟩,⟨⟨(R u10 Z678 10),Z4693,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1379 91),(R Z5376 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2355 u38 38),Z6246,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3137 121),Z7385,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z804,(R (R Z4854 u8 8) u72 72),Z804,Z804⟩,⟨Z1541,Z5496,Z1541,Z1541⟩,⟨Z2471,Z6532,Z2471,Z2471⟩,⟨Z3278,Z7558,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3546,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1032,Z5010,Z1032,Z1032⟩,⟨(R u37 Z1885 37),(R Z5787 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2794,Z6833,Z2794,Z2794⟩⟩,⟨⟨(R u91 Z544 91),Z3799,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1203,Z5190,Z1203,Z1203⟩,⟨(R u44 Z2179 44),(R Z5995 u99 99),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2939 121),Z7010,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z701,(R (R Z4747 u8 8) u72 72),Z701,Z701⟩,⟨(R u27 Z1399 27),Z5396,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,(R Z6313 u99 99),Z2382,Z2382⟩,⟨Z3176,Z7428,Z3176,Z3176⟩⟩,⟨⟨Z830,(R (R Z4876 u8 8) u72 72),Z830,Z830⟩,⟨(R u27 Z1571 27),Z5600,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2525 121),Z6610,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3304,Z7673,Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z177,Z3602,Z177,Z177⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5034,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1939 101),Z5830,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u55 Z2821 55),Z6875,(R u55 Z2821 55),(R u55 Z2821 55)⟩⟩,⟨⟨Z608,Z3839,Z608,Z608⟩,⟨Z1234,Z5321,Z1234,Z1234⟩,⟨(R u44 Z2239 44),Z6040,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2978 121),Z7302,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z728,(R (R (R Z4789 u8 8) u36 36) u72 72),Z728,Z728⟩,⟨Z1470,Z5412,Z1470,Z1470⟩,⟨Z2429,(R Z6368 u99 99),Z2429,Z2429⟩,⟨Z3203,Z7463,Z3203,Z3203⟩⟩,⟨⟨Z905,(R (R Z4900 u8 8) u72 72),Z905,Z905⟩,⟨Z1620,Z5649,Z1620,Z1620⟩,⟨(R u98 Z2586 98),Z6706,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3326,Z7720,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,Z7816,(R u1 Z12 1)⟩,⟨(R u27 Z941 27),Z4943,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1652,Z5737,Z1652,Z1652⟩,⟨(R u52 (R Z2671 u36 36) 52),Z6776,(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩⟩,⟨⟨(R u71 Z343 71),Z3689,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u85 Z1127 85),Z5080,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2049,Z5864,Z2049,Z2049⟩,⟨(R u52 Z2872 52),Z6943,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R Z665 u69 69),(R (R (R Z4011 u8 8) u36 36) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u10 Z1324 10),Z5361,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2316 101),Z6072,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3100 u116 116),Z7350,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z781,(R (R Z4826 u8 8) u72 72),Z781,Z781⟩,⟨Z1518,Z5477,Z1518,Z1518⟩,⟨Z2449,(R Z6498 u99 99),Z2449,Z2449⟩,⟨Z3266,Z7519,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3475,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u52 Z1004 52),Z4980,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5770 u36 36),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R Z2777 u38 38),Z6801,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u10 Z462 10),Z3747,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u55 Z1155 55),Z5167,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R Z2112 u97 97),Z5967,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R Z2911 u116 116),Z6981,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u10 Z682 10),(R (R Z4733 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1383 91),(R Z5380 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2362,Z6262,Z2362,Z2362⟩,⟨(R u121 Z3144 121),Z7396,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z810,(R (R Z4858 u8 8) u72 72),Z810,Z810⟩,⟨Z1546,Z5501,Z1546,Z1546⟩,⟨Z2481,(R Z6572 u99 99),Z2481,Z2481⟩,⟨Z3283,Z7638,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1039 u116 116),(R Z5016 u36 36),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1892 101),Z5793,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2801,(R Z6848 u99 99),Z2801,Z2801⟩⟩,⟨⟨(R u91 Z554 91),Z3814,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1214,Z5214,Z1214,Z1214⟩,⟨(R (R Z2217 u99 99) u108 108),Z5999,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2943 121),Z7022,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z711,(R (R Z4757 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1422 91),Z5400,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2392,Z6318,Z2392,Z2392⟩,⟨Z3182,(R Z7435 u99 99),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4882 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1586 91),(R Z5612 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z6620,Z2541,Z2541⟩,⟨Z3308,Z7681,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3615,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1095,Z5038,Z1095,Z1095⟩,⟨(R u37 Z1959 37),Z5834,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u55 Z2829 55),Z6918,(R u55 Z2829 55),(R u55 Z2829 55)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3861,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1242,Z5326,Z1242,Z1242⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6044,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2982 121),Z7309,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u71 Z752 71),(R (R Z4793 u8 8) u72 72),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1483,Z5417,Z1483,Z1483⟩,⟨Z2433,Z6384,Z2433,Z2433⟩,⟨Z3208,Z7476,Z3208,Z3208⟩⟩,⟨⟨Z913,Z4907,Z913,Z913⟩,⟨Z1626,(R Z5667 u36 36),Z1626,Z1626⟩,⟨(R u55 (R u52 Z2600 52) 55),Z6719,(R u55 (R u52 Z2600 52) 55),(R u55 (R u52 Z2600 52) 55)⟩,⟨Z3351,Z7731,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3443,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z970 91),Z4947,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1656,Z5748,Z1656,Z1656⟩,⟨(R u55 (R u37 Z2703 37) 55),Z6782,(R u55 (R u37 Z2703 37) 55),(R u55 (R u37 Z2703 37) 55)⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u72 72),Z3694,(R (R u71 (R Z349 u69 69) 71) u72 72),(R (R u71 (R Z349 u69 69) 71) u72 72)⟩,⟨(R u85 Z1131 85),Z5098,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2060 u72 72),Z5869,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u52 Z2876 52),(R Z6950 u99 99),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R Z670 u69 69),Z4175,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1354 u74 74),Z5367,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2325,Z6084,Z2325,Z2325⟩,⟨(R u57 Z3106 57),(R Z7365 u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z789,(R (R Z4836 u8 8) u72 72),Z789,Z789⟩,⟨Z1526,Z5484,Z1526,Z1526⟩,⟨(R u44 Z2453 44),Z6503,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3270,(R Z7536 u99 99),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u52 Z1008 52),Z4984,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1787 u36 36),(R Z5776 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2781,(R Z6820 u99 99),Z2781,Z2781⟩⟩,⟨⟨(R u10 Z481 10),Z3753,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u85 Z1176 85),Z5173,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z5974,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2931 121),Z6987,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z686,(R (R Z4738 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1388 91),Z5385,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2371,Z6274,Z2371,Z2371⟩,⟨Z3158,Z7403,Z3158,Z3158⟩⟩,⟨⟨Z819,(R (R (R Z4864 u8 8) u36 36) u72 72),Z819,Z819⟩,⟨Z1551,Z5505,Z1551,Z1551⟩,⟨Z2485,(R Z6584 u99 99),Z2485,Z2485⟩,⟨Z3292,(R Z7654 u99 99),Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨(R u85 Z1070 85),(R Z5020 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z5818,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2805,(R Z6855 u99 99),Z2805,Z2805⟩⟩,⟨⟨Z565,Z3820,Z565,Z565⟩,⟨Z1223,Z5303,Z1223,Z1223⟩,⟨(R u44 Z2224 44),Z6010,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2950 57),Z7030,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4776 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1426 91),Z5404,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2403,Z6330,Z2403,Z2403⟩,⟨Z3194,Z7441,Z3194,Z3194⟩⟩,⟨⟨Z887,(R (R Z4887 u8 8) u72 72),Z887,Z887⟩,⟨(R u91 Z1596 91),Z5631,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2552 52),Z6662,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3312,(R Z7700 u99 99),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3642,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1109,Z5042,Z1109,Z1109⟩,⟨(R u55 (R u37 Z1970 37) 55),Z5843,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨Z2859,Z6924,Z2859,Z2859⟩⟩,⟨⟨Z621,Z3874,Z621,Z621⟩,⟨(R Z1252 u72 72),Z5337,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2281 37),Z6054,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7317,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u71 Z758 71),(R (R Z4800 u8 8) u72 72),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1500,Z5436,Z1500,Z1500⟩,⟨Z2437,Z6450,Z2437,Z2437⟩,⟨(R u55 Z3219 55),Z7487,(R u55 Z3219 55),(R u55 Z3219 55)⟩⟩,⟨⟨Z922,Z4912,Z922,Z922⟩,⟨Z1631,Z5720,Z1631,Z1631⟩,⟨(R u52 Z2648 52),Z6725,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3357,(R Z7775 u99 99),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3376,(R Z7790 u99 99),(R u1 Z5 1)⟩,⟨Z930,Z4918,Z930,Z930⟩,⟨Z1643,Z5729,Z1643,Z1643⟩,⟨(R u52 Z2656 52),Z6765,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3651,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1114,Z5052,Z1114,Z1114⟩,⟨Z2011,Z5849,Z2011,Z2011⟩,⟨(R u55 (R u52 Z2864 52) 55),Z6932,(R u55 (R u52 Z2864 52) 55),(R u55 (R u52 Z2864 52) 55)⟩⟩,⟨⟨Z645,Z3883,Z645,Z645⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5348,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2296 37),(R Z6065 u99 99),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7338,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u71 Z765 71),(R (R Z4805 u8 8) u72 72),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1506,Z5459,Z1506,Z1506⟩,⟨(R u44 Z2442 44),Z6462,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3258 u119 119),Z7507,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z980 91),Z4953,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5757 u36 36),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6790,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3727,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1137,Z5144,Z1137,Z1137⟩,⟨Z2086,Z5934,Z2086,Z2086⟩,⟨Z2901,Z6958,Z2901,Z2901⟩⟩,⟨⟨Z675,(R Z4563 u36 36),Z675,Z675⟩,⟨(R u27 Z1363 27),Z5372,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2351 u38 38),Z6234,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3123 57),Z7374,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z800,(R (R Z4850 u8 8) u72 72),Z800,Z800⟩,⟨Z1536,Z5491,Z1536,Z1536⟩,⟨Z2465,Z6522,Z2465,Z2465⟩,⟨Z3275,Z7545,Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z88,Z3540,Z88,Z88⟩,⟨Z1026,Z5005,Z1026,Z1026⟩,⟨(R u37 Z1880 37),(R Z5783 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2790,Z6828,Z2790,Z2790⟩⟩,⟨⟨(R u27 Z518 27),Z3793,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 (R u71 Z1188 71) 85),Z5183,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨Z2170,Z5984,Z2170,Z2170⟩,⟨(R u121 Z2936 121),(R Z7004 u99 99),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z691,(R (R Z4743 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1393 91),Z5392,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2379,Z6304,Z2379,Z2379⟩,⟨Z3173,Z7423,Z3173,Z3173⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4871 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1560 27),Z5587,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2516 121),Z6606,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3300,Z7662,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3595,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u85 Z1081 85),Z5031,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z5824,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R u55 Z2815 55),Z6869,(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z3833,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1228,(R Z5317 u36 36),Z1228,Z1228⟩,⟨(R u44 Z2233 44),Z6026,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2975 121),(R Z7298 u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4786 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1447,Z5409,Z1447,Z1447⟩,⟨Z2415,Z6356,Z2415,Z2415⟩,⟨Z3200,(R Z7458 u99 99),Z3200,Z3200⟩⟩,⟨⟨Z898,(R (R Z4895 u8 8) u72 72),Z898,Z898⟩,⟨Z1614,Z5643,Z1614,Z1614⟩,⟨(R u98 Z2577 98),Z6680,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3317,Z7709,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3413,Z7807,(R u1 Z9 1)⟩,⟨Z934,Z4940,Z934,Z934⟩,⟨Z1649,Z5734,Z1649,Z1649⟩,⟨(R u52 Z2665 52),Z6771,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3666,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 Z1124 85),Z5066,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5854,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u55 Z2869 55),Z6938,(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨Z656,Z3888,Z656,Z656⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5357,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z6069,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u52 (R u44 Z3072 44) 52),Z7345,(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩,⟨⟨Z777,(R (R Z4810 u8 8) u72 72),Z777,Z777⟩,⟨Z1512,(R Z5469 u36 36),Z1512,Z1512⟩,⟨(R u44 Z2446 44),Z6482,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R Z3263 u119 119),Z7514,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3470,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 Z999 52),Z4961,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u98 Z1754 98),(R Z5765 u36 36),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2771,(R Z6797 u99 99),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z447 65),Z3743,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1141,(R Z5152 u36 36),Z1141,Z1141⟩,⟨(R u121 Z2102 121),Z5956,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2908 u116 116) u119 119),Z6976,(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩⟩,⟨⟨Z679,Z4719,Z679,Z679⟩,⟨(R u91 Z1380 91),(R Z5377 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2356,Z6248,Z2356,Z2356⟩,⟨(R u121 Z3138 121),Z7387,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z806,(R (R Z4855 u8 8) u72 72),Z806,Z806⟩,⟨Z1542,Z5498,Z1542,Z1542⟩,⟨Z2475,(R Z6569 u99 99),Z2475,Z2475⟩,⟨Z3279,(R Z7634 u99 99),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3547,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1036,(R Z5013 u36 36),Z1036,Z1036⟩,⟨(R (R u37 Z1888 37) u38 38),Z5789,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2796,Z6834,Z2796,Z2796⟩⟩,⟨⟨(R u91 Z546 91),Z3810,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1205,Z5191,Z1205,Z1205⟩,⟨Z2181,(R Z5996 u99 99),Z2181,Z2181⟩,⟨(R u121 Z2940 121),Z7011,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z705,(R (R Z4748 u8 8) u72 72),Z705,Z705⟩,⟨(R u27 Z1400 27),Z5397,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2385,(R Z6314 u99 99),Z2385,Z2385⟩,⟨Z3178,Z7429,Z3178,Z3178⟩⟩,⟨⟨(R Z852 u21 21),(R (R Z4878 u8 8) u72 72),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1580 91),Z5601,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),Z6611,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3305,Z7675,Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z181,Z3603,Z181,Z181⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5035,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1940 101),Z5831,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u55 Z2824 55),Z6877,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨(R Z612 u74 74),Z3840,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1236,Z5322,Z1236,Z1236⟩,⟨(R u44 Z2242 44),Z6041,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2979 121),Z7304,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z749 u7 7),(R (R Z4790 u8 8) u72 72),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u85 Z1475 85),Z5414,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2430,Z6370,Z2430,Z2430⟩,⟨Z3204,Z7465,Z3204,Z3204⟩⟩,⟨⟨Z906,(R (R Z4902 u8 8) u72 72),Z906,Z906⟩,⟨Z1621,Z5655,Z1621,Z1621⟩,⟨(R u98 Z2587 98),Z6715,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3331,Z7722,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3420,Z7834,(R u1 Z15 1)⟩,⟨(R u27 Z947 27),Z4944,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1653,Z5743,Z1653,Z1653⟩,⟨(R u52 (R Z2672 u36 36) 52),Z6778,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩⟩,⟨⟨(R u71 Z346 71),Z3690,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u85 Z1128 85),Z5081,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2054,Z5865,Z2054,Z2054⟩,⟨Z2873,Z6945,Z2873,Z2873⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4023 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1329,Z5364,Z1329,Z1329⟩,⟨(R u101 Z2317 101),Z6078,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3101 u108 108),Z7352,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z783,(R (R Z4827 u8 8) u72 72),Z783,Z783⟩,⟨Z1519,Z5478,Z1519,Z1519⟩,⟨Z2450,(R Z6500 u99 99),Z2450,Z2450⟩,⟨Z3267,(R Z7531 u99 99),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3483,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u52 Z1005 52),(R Z4981 u36 36),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5771 u36 36),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R Z2778 u38 38),Z6803,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u10 Z475 10),Z3749,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u55 Z1157 55),Z5168,(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨Z2117,Z5968,Z2117,Z2117⟩,⟨(R u57 Z2915 57),(R Z6983 u99 99),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u10 Z683 10),(R (R Z4735 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1384 91),(R Z5381 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2365,Z6264,Z2365,Z2365⟩,⟨(R u121 Z3149 121),Z7399,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z813,(R (R (R Z4860 u8 8) u36 36) u72 72),Z813,Z813⟩,⟨Z1548,Z5502,Z1548,Z1548⟩,⟨(R Z2482 u108 108),(R Z6578 u99 99),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3284,Z7640,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3570,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1040 u116 116),(R Z5017 u36 36),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1895 101),Z5798,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2802,(R Z6850 u99 99),Z2802,Z2802⟩⟩,⟨⟨(R u91 Z555 91),Z3816,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1216,Z5215,Z1216,Z1216⟩,⟨(R Z2219 u108 108),Z6000,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2944 121),Z7024,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z712,(R (R Z4761 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1423 91),Z5401,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2394,Z6320,Z2394,Z2394⟩,⟨Z3184,Z7436,Z3184,Z3184⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4883 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1590 91),Z5621,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2542 52),Z6626,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3309,Z7686,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3616,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1106,Z5039,Z1106,Z1106⟩,⟨(R u37 Z1960 37),Z5838,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u55 Z2830 55),Z6920,(R u55 Z2830 55),(R u55 Z2830 55)⟩⟩,⟨⟨(R Z616 u108 108),Z3866,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1248 u72 72),Z5332,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6046,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z2999,(R Z7311 u99 99),Z2999,Z2999⟩⟩,⟨⟨Z753,(R (R Z4794 u8 8) u72 72),Z753,Z753⟩,⟨(R u85 Z1487 85),Z5426,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2434,Z6390,Z2434,Z2434⟩,⟨Z3209,Z7478,Z3209,Z3209⟩⟩,⟨⟨Z916,Z4908,Z916,Z916⟩,⟨Z1628,Z5691,Z1628,Z1628⟩,⟨(R (R (R Z2641 u99 99) u116 116) u119 119),Z6720,(R (R (R Z2641 u99 99) u116 116) u119 119),(R (R (R Z2641 u99 99) u116 116) u119 119)⟩,⟨Z3352,(R Z7770 u99 99),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),Z4948,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1657,Z5749,Z1657,Z1657⟩,⟨(R u37 Z2708 37),(R Z6784 u99 99),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u72 72),Z3696,(R (R u71 (R Z350 u69 69) 71) u72 72),(R (R u71 (R Z350 u69 69) 71) u72 72)⟩,⟨Z1132,Z5122,Z1132,Z1132⟩,⟨(R Z2061 u72 72),Z5870,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u52 Z2877 52),Z6951,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z671,Z4255,Z671,Z671⟩,⟨Z1355,Z5368,Z1355,Z1355⟩,⟨Z2329,Z6090,Z2329,Z2329⟩,⟨(R u57 Z3111 57),(R Z7367 u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z793,(R (R Z4838 u8 8) u72 72),Z793,Z793⟩,⟨Z1529,Z5485,Z1529,Z1529⟩,⟨(R u44 Z2454 44),Z6504,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3271,(R Z7538 u99 99),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3495,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u52 Z1009 52),Z4987,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R Z1788 u36 36),(R Z5779 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2783,Z6821,Z2783,Z2783⟩⟩,⟨⟨(R u10 Z482 10),Z3754,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u85 (R u71 Z1177 71) 85),Z5174,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u10 Z2136 10),Z5976,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2932 121),Z6989,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z687,(R (R Z4739 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1389 91),Z5386,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2374,Z6276,Z2374,Z2374⟩,⟨Z3166,Z7405,Z3166,Z3166⟩⟩,⟨⟨Z822,(R (R (R Z4865 u8 8) u36 36) u72 72),Z822,Z822⟩,⟨Z1552,(R Z5546 u36 36),Z1552,Z1552⟩,⟨(R Z2486 u108 108),(R Z6590 u99 99),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3293,(R Z7655 u99 99),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z149,Z3579,Z149,Z149⟩,⟨(R u85 Z1072 85),Z5021,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 (R u98 Z1932 98) 101),Z5819,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨(R u55 Z2807 55),Z6857,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z3821,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R Z1224 u8 8),Z5309,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2226 44),Z6011,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2951 57),Z7035,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4777 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1427 91),Z5405,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2404,Z6338,Z2404,Z2404⟩,⟨Z3195,Z7443,Z3195,Z3195⟩⟩,⟨⟨Z888,(R (R Z4888 u8 8) u72 72),Z888,Z888⟩,⟨(R u91 Z1597 91),Z5632,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2554 52),Z6664,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3313,(R Z7702 u99 99),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3644,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1110,Z5043,Z1110,Z1110⟩,⟨(R u55 (R u37 Z1972 37) 55),Z5844,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨(R u55 (R u52 Z2860 52) 55),Z6926,(R u55 (R u52 Z2860 52) 55),(R u55 (R u52 Z2860 52) 55)⟩⟩,⟨⟨Z639,Z3875,Z639,Z639⟩,⟨(R Z1253 u72 72),Z5340,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2284 37),Z6055,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7332,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u71 Z759 71),(R (R Z4801 u8 8) u72 72),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1501,Z5438,Z1501,Z1501⟩,⟨Z2438,Z6452,Z2438,Z2438⟩,⟨(R u55 Z3225 55),Z7501,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z924,Z4913,Z924,Z924⟩,⟨Z1632,Z5721,Z1632,Z1632⟩,⟨(R u52 Z2649 52),Z6726,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3359,(R Z7782 u99 99),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3378,(R Z7795 u99 99),(R u1 Z6 1)⟩,⟨Z931,Z4920,Z931,Z931⟩,⟨Z1646,Z5730,Z1646,Z1646⟩,⟨(R u52 Z2658 52),Z6767,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3661,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1115,Z5055,Z1115,Z1115⟩,⟨(R (R Z2032 u36 36) u38 38),Z5850,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u55 (R u52 Z2865 52) 55),Z6934,(R u55 (R u52 Z2865 52) 55),(R u55 (R u52 Z2865 52) 55)⟩⟩,⟨⟨Z647,Z3884,Z647,Z647⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5349,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2299,(R Z6066 u99 99),Z2299,Z2299⟩,⟨Z3052,Z7340,Z3052,Z3052⟩⟩,⟨⟨(R u71 Z768 71),(R (R Z4806 u8 8) u72 72),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1507,Z5460,Z1507,Z1507⟩,⟨Z2443,Z6464,Z2443,Z2443⟩,⟨(R Z3259 u119 119),Z7509,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z982 91),Z4957,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u98 Z1750 98),(R Z5761 u36 36),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6792,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3729,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1138,(R Z5148 u36 36),Z1138,Z1138⟩,⟨(R u121 Z2093 121),Z5953,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2905,Z6971,Z2905,Z2905⟩⟩,⟨⟨(R u10 Z676 10),(R Z4575 u36 36),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1377 27),(R Z5374 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2353 u38 38),Z6236,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3132 121),Z7376,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4851 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1537,Z5493,Z1537,Z1537⟩,⟨Z2469,Z6524,Z2469,Z2469⟩,⟨Z3276,Z7552,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3543,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1027,Z5007,Z1027,Z1027⟩,⟨(R u37 Z1881 37),(R Z5785 u36 36),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2792,(R Z6830 u99 99),Z2792,Z2792⟩⟩,⟨⟨Z534,Z3794,Z534,Z534⟩,⟨Z1201,Z5186,Z1201,Z1201⟩,⟨(R u44 Z2172 44),Z5986,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2937 121),(R Z7006 u99 99),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z699,(R (R Z4744 u8 8) u72 72),Z699,Z699⟩,⟨Z1394,Z5393,Z1394,Z1394⟩,⟨Z2380,Z6306,Z2380,Z2380⟩,⟨Z3174,(R Z7425 u99 99),Z3174,Z3174⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4872 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1565 27),Z5591,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2519 121),Z6608,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3301,Z7664,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3596,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1083 85),Z5032,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 (R u98 Z1937 98) 101),Z5828,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨(R u55 Z2817 55),Z6871,(R u55 Z2817 55),(R u55 Z2817 55)⟩⟩,⟨⟨(R u44 Z583 44),Z3835,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1231,Z5319,Z1231,Z1231⟩,⟨(R u44 Z2235 44),Z6028,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2976 121),Z7299,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z724,(R (R Z4787 u8 8) u72 72),Z724,Z724⟩,⟨(R Z1468 u21 21),Z5410,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2418,Z6358,Z2418,Z2418⟩,⟨Z3201,(R Z7460 u99 99),Z3201,Z3201⟩⟩,⟨⟨Z901,(R (R Z4898 u8 8) u72 72),Z901,Z901⟩,⟨Z1616,Z5647,Z1616,Z1616⟩,⟨(R u98 Z2584 98),Z6686,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3319,Z7711,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3415,Z7809,(R u1 Z10 1)⟩,⟨Z935,Z4941,Z935,Z935⟩,⟨Z1650,Z5735,Z1650,Z1650⟩,⟨(R u52 (R Z2668 u36 36) 52),Z6773,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3668,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1125 85),Z5072,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R Z2036 u8 8) u36 36),Z5857,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u52 Z2870 52),Z6940,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z657,Z3891,Z657,Z657⟩,⟨Z1307,Z5359,Z1307,Z1307⟩,⟨(R u101 Z2311 101),Z6070,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3091,Z7347,Z3091,Z3091⟩⟩,⟨⟨Z778,(R (R Z4812 u8 8) u72 72),Z778,Z778⟩,⟨Z1513,Z5473,Z1513,Z1513⟩,⟨(R u44 Z2447 44),Z6484,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3264,Z7516,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3471,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1001,Z4962,Z1001,Z1001⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z5767 u36 36),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R Z2774 u38 38),Z6798,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3745,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1147,(R Z5154 u36 36),Z1147,Z1147⟩,⟨(R u121 Z2106 121),Z5965,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2909 u119 119),Z6977,(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨Z680,Z4727,Z680,Z680⟩,⟨(R u91 Z1381 91),(R Z5378 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2358,(R Z6258 u99 99),Z2358,Z2358⟩,⟨(R u121 Z3142 121),Z7389,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z807,(R (R Z4856 u8 8) u72 72),Z807,Z807⟩,⟨Z1543,Z5499,Z1543,Z1543⟩,⟨Z2476,(R Z6570 u99 99),Z2476,Z2476⟩,⟨Z3281,Z7635,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3550,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1037 u116 116),(R Z5014 u36 36),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1889 101),Z5791,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2797,Z6836,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z548 91),Z3811,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1206,Z5192,Z1206,Z1206⟩,⟨Z2188,Z5997,Z2188,Z2188⟩,⟨(R u121 Z2941 121),Z7013,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z706,(R (R Z4749 u8 8) u72 72),Z706,Z706⟩,⟨(R u27 Z1401 27),Z5398,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,(R Z6315 u99 99),Z2388,Z2388⟩,⟨Z3180,Z7431,Z3180,Z3180⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4879 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1584 91),Z5604,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2532 121),Z6612,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3306,Z7677,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z187,Z3613,Z187,Z187⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5036,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1941 101),Z5832,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u55 Z2826 55),Z6882,(R u55 Z2826 55),(R u55 Z2826 55)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3841,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1238,Z5323,Z1238,Z1238⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6042,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2980 121),Z7306,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z750 u7 7),(R (R Z4791 u8 8) u72 72),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u85 Z1481 85),Z5415,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2431,Z6372,Z2431,Z2431⟩,⟨Z3205,Z7467,Z3205,Z3205⟩⟩,⟨⟨Z908,(R (R Z4903 u8 8) u72 72),Z908,Z908⟩,⟨Z1622,Z5656,Z1622,Z1622⟩,⟨(R Z2589 u116 116),Z6716,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3339,Z7724,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3430,Z7836,(R u1 Z16 1)⟩,⟨(R u91 Z964 91),Z4945,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1654,Z5744,Z1654,Z1654⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6779,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3691,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u85 Z1129 85),Z5084,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2058,Z5866,Z2058,Z2058⟩,⟨Z2874,Z6947,Z2874,Z2874⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4033 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1344,Z5365,Z1344,Z1344⟩,⟨(R u101 Z2320 101),Z6080,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7362 u99 99),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z784,(R (R Z4831 u8 8) u72 72),Z784,Z784⟩,⟨Z1524,Z5481,Z1524,Z1524⟩,⟨Z2451,Z6501,Z2451,Z2451⟩,⟨Z3268,(R Z7533 u99 99),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3489,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1006,Z4982,Z1006,Z1006⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5774 u36 36),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R Z2779 u38 38),Z6805,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u10 Z478 10),Z3750,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R (R Z1169 u7 7) u21 21),Z5171,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u44 (R u10 Z2121 10) 44),Z5970,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R u57 Z2929 57),Z6984,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z684 10),(R (R Z4736 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1385 91),Z5382,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2367,Z6270,Z2367,Z2367⟩,⟨(R u121 Z3150 121),Z7400,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z815,(R (R (R Z4861 u8 8) u36 36) u72 72),Z815,Z815⟩,⟨Z1549,Z5503,Z1549,Z1549⟩,⟨(R Z2483 u108 108),(R Z6580 u99 99),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3285,Z7642,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3572,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1041 u116 116),(R Z5018 u36 36),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1896 101),Z5799,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2803,(R Z6851 u99 99),Z2803,Z2803⟩⟩,⟨⟨(R u91 Z557 91),Z3817,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1219,Z5221,Z1219,Z1219⟩,⟨(R (R Z2220 u99 99) u108 108),Z6006,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2945 121),Z7026,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z713,(R (R Z4763 u8 8) u72 72),Z713,Z713⟩,⟨(R u91 Z1424 91),Z5402,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2395,Z6326,Z2395,Z2395⟩,⟨Z3192,Z7438,Z3192,Z3192⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4885 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1591 91),Z5627,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2545 52),Z6628,(R u52 Z2545 52),(R u52 Z2545 52)⟩,⟨Z3310,(R Z7697 u99 99),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z191,Z3619,Z191,Z191⟩,⟨Z1107,Z5040,Z1107,Z1107⟩,⟨(R u55 (R u37 Z1961 37) 55),Z5839,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨(R u55 Z2831 55),Z6921,(R u55 Z2831 55),(R u55 Z2831 55)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3868,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1250 u72 72),Z5333,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2276,Z6048,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7312,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z754,(R (R Z4795 u8 8) u72 72),Z754,Z754⟩,⟨(R u85 Z1493 85),Z5431,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2435,Z6392,Z2435,Z2435⟩,⟨Z3210,Z7480,Z3210,Z3210⟩⟩,⟨⟨Z918,Z4910,Z918,Z918⟩,⟨Z1629,(R Z5712 u36 36),Z1629,Z1629⟩,⟨(R (R Z2642 u116 116) u119 119),(R Z6722 u99 99),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,⟨Z3353,(R Z7771 u99 99),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z973 91),Z4949,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1658,Z5750,Z1658,Z1658⟩,⟨(R u55 (R u37 Z2714 37) 55),Z6785,(R u55 (R u37 Z2714 37) 55),(R u55 (R u37 Z2714 37) 55)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3699,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1133,Z5139,Z1133,Z1133⟩,⟨(R Z2062 u72 72),Z5871,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u52 Z2878 52),Z6953,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u10 Z672 10),Z4343,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R Z1356 u74 74),Z5369,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2341,Z6092,Z2341,Z2341⟩,⟨(R u57 Z3112 57),(R Z7369 u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z796,(R (R Z4842 u8 8) u72 72),Z796,Z796⟩,⟨Z1533,Z5487,Z1533,Z1533⟩,⟨Z2455,Z6512,Z2455,Z2455⟩,⟨Z3272,Z7540,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1016,Z4988,Z1016,Z1016⟩,⟨(R u98 Z1857 98),(R Z5780 u36 36),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2784,Z6823,Z2784,Z2784⟩⟩,⟨⟨(R u10 Z483 10),Z3756,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u71 Z1180 71),Z5175,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u98 Z2148 98),Z5981,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2933 121),Z6991,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z4740 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1390 91),Z5387,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2376,Z6294,Z2376,Z2376⟩,⟨Z3167,Z7406,Z3167,Z3167⟩⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1554 27),Z5561,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2487 u108 108),(R Z6592 u99 99),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3295,(R Z7657 u99 99),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3589,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1073 85),Z5022,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1933 101),Z5820,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u55 Z2808 55),Z6858,(R u55 Z2808 55),(R u55 Z2808 55)⟩⟩,⟨⟨(R u10 Z576 10),Z3823,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1225 u8 8),Z5313,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2227 44),Z6012,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2953 57),Z7293,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4780 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1428 91),Z5406,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2406,Z6340,Z2406,Z2406⟩,⟨Z3196,(R Z7453 u99 99),Z3196,Z3196⟩⟩,⟨⟨Z892,(R (R Z4890 u8 8) u72 72),Z892,Z892⟩,⟨(R u91 Z1598 91),Z5633,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2559,Z6670,Z2559,Z2559⟩,⟨Z3314,(R Z7704 u99 99),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3645,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1111,Z5047,Z1111,Z1111⟩,⟨(R u101 Z1986 101),Z5845,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u55 Z2861 55),Z6927,(R u55 Z2861 55),(R u55 Z2861 55)⟩⟩,⟨⟨Z640,Z3879,Z640,Z640⟩,⟨Z1254,Z5341,Z1254,Z1254⟩,⟨(R u37 Z2285 37),Z6056,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7334 u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z760,(R (R Z4802 u8 8) u72 72),Z760,Z760⟩,⟨Z1502,Z5441,Z1502,Z1502⟩,⟨Z2439,(R Z6458 u99 99),Z2439,Z2439⟩,⟨Z3234,(R Z7503 u99 99),Z3234,Z3234⟩⟩,⟨⟨Z925,Z4914,Z925,Z925⟩,⟨Z1640,Z5725,Z1640,Z1640⟩,⟨(R u52 Z2651 52),Z6728,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3372,(R Z7784 u99 99),Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38967 ok38967)
