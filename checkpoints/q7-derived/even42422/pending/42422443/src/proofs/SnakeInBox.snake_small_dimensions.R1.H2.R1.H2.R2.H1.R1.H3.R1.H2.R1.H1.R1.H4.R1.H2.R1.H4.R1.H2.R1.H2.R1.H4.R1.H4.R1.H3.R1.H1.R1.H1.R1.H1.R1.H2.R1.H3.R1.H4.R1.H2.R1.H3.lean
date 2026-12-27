import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s16997 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1112496871106445348) (lf 57349) (lf 57349)) (node (lf 4228243471) (lf 999889284478255140) (lf 4228243471) (lf 4228243471)) (lf 15772442787) (lf 3309933)) (node (node (lf 147337511018500) (lf 720650714552205320) (lf 147337511018500) (lf 147337511018500)) (lf 35738222026805) (lf 8389599349) (lf 125357413072996)) (node (node (lf 6789122479188201341064) (lf 891789699281633292) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 745551) (lf 115457138711704186634616894) (lf 138551552344110)) (node (node (lf 1297071879269629976) (lf 122055723565076) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 122609976631495) (lf 3375413) (lf 1144052856904466556))) (node (node (node (lf 1138823) (lf 990899682174271556) (lf 1138823) (lf 1138823)) (node (lf 101716973625493) (lf 891820485607211076) (lf 101716973625493) (lf 101716973625493)) (lf 13208400238163494748198) (lf 3473785)) (node (node (lf 1155209) (lf 882780301137838088) (lf 1155209) (lf 1155209)) (lf 138551150149788) (lf 16443547829) (lf 1116979578335592478)) (node (node (lf 8043618172539944263818) (lf 666610818766503950) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1794187) (lf 3162371) (lf 1116999922454822970)) (node (node (lf 1351717) (lf 990876586591518746) (lf 1351717) (lf 1351717)) (lf 14967070875) (lf 3375425) (lf 1026919677798285356))) (node (node (node (lf 2483134469) (lf 120954265911388) (lf 2483134469) (lf 2483134469)) (node (lf 1515687) (lf 120959567364166) (lf 1515687) (lf 1515687)) (lf 68726792478821) (lf 107212853936152)) (node (node (lf 10182981059645083369476) (lf 7305550241306580729868) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 96718788228421268288241696) (lf 8389615707) (lf 138551552344104)) (node (node (lf 121506572181645) (lf 882783599672721422) (lf 121506572181645) (lf 121506572181645)) (lf 13893165199) (lf 3244303) (lf 138551552344128)) (node (node (lf 1368103) (lf 882793495143153696) (lf 1368103) (lf 1368103)) (lf 9298167940976811278492) (lf 3260753) (lf 74774173081608))) (node (node (node (lf 4764803079) (lf 7231790284410349322248) (lf 4764803079) (lf 4764803079)) (node (lf 12416622745) (lf 14764834908) (lf 12416622745) (lf 12416622745)) (lf 974931) (lf 10470121512)) (node (node (lf 10671562903) (lf 720652914783420428) (lf 10671562903) (lf 10671562903)) (lf 1026932878448541828) (lf 70926889492573) (lf 136348770959404)) (node (node (lf 122608365609119) (lf 84672327663636) (lf 122608365609119) (lf 122608365609119)) (lf 121510330785989) (lf 3293467) (lf 1135030260728823904)) (node (node (lf 1342130966160048162) (lf 7305793448880598712356) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 53332690051153) (lf 3342685) (lf 999897533499818004)))) (node (node (node (node (lf 155655) (lf 11006828580) (lf 155655) (lf 155655)) (node (lf 417827) (lf 882808888440160316) (lf 417827) (lf 417827)) (lf 55531981545509) (lf 3482023)) (node (node (lf 1171471) (lf 738665112927502344) (lf 1171471) (lf 1171471)) (lf 35738221977645) (lf 8389566549) (lf 138551552606332)) (node (node (lf 828750302635262088) (lf 122055186694156) (lf 828750302635262088) (lf 828750302635262088)) (lf 876635) (lf 140204243140798) (lf 1008913530995081268)) (node (node (lf 10805829789) (lf 87971265249306) (lf 10805829789) (lf 10805829789)) (lf 9076798001593970114710) (lf 3522869) (lf 837756402578964510))) (node (node (node (lf 1204363) (lf 13289021510) (lf 1204363) (lf 1204363)) (node (lf 9002857885867424759972) (lf 999906875724660804) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1108012517094375590) (lf 3375485)) (node (node (lf 1204243) (lf 9127460872) (lf 1204243) (lf 1204243)) (lf 4362592287) (lf 1040503) (lf 13086588968)) (node (node (lf 103914654638235) (lf 87970459942926) (lf 103914654638235) (lf 103914654638235)) (lf 14832738445) (lf 3514795) (lf 116557561364544)) (node (node (lf 55528357437477) (lf 10335649818) (lf 55528357437477) (lf 55528357437477)) (lf 68725987057755) (lf 3522881) (lf 806229004821676040))) (node (node (node (lf 9463472261) (lf 5903588682303826657288) (lf 9463472261) (lf 9463472261)) (node (lf 1466519) (lf 8191345269503022563398) (lf 1466519) (lf 1466519)) (lf 1639378441399517284) (lf 83572212367384)) (node (node (lf 117108525703317) (lf 639588120282644492) (lf 117108525703317) (lf 117108525703317)) (lf 581699) (lf 17114833147) (lf 98965375057964)) (node (node (lf 8117288054694580748428) (lf 891790798793261070) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 6107603027) (lf 3178773) (lf 1026937276360065108)) (node (node (lf 6912598055) (lf 120957017227296) (lf 6912598055) (lf 6912598055)) (lf 105784551419033653416149022) (lf 3391829) (lf 98415686582284))) (node (node (node (lf 13355786375) (lf 6936669400828223897608) (lf 13355786375) (lf 13355786375)) (node (lf 1531963) (lf 14899069022) (lf 1531963) (lf 1531963)) (lf 111830139851395718072385586) (lf 10470121518)) (node (node (lf 14429708439) (lf 90169349013516) (lf 14429708439) (lf 14429708439)) (lf 6912925767) (lf 68726792364093) (lf 139647305891884)) (node (node (lf 122608365592731) (lf 7231862348601457147924) (lf 122608365592731) (lf 122608365592731)) (lf 121510330671253) (lf 3277089) (lf 1117018065000661092)) (node (node (lf 4094009381) (lf 882795694166409252) (lf 4094009381) (lf 4094009381)) (lf 70925010313297) (lf 3342687) (lf 882803943590625306)))) (node (node (node (node (lf 548883) (lf 891816092325429308) (lf 548883) (lf 548883)) (node (lf 1466531) (lf 120958896275516) (lf 1466531) (lf 1466531)) (lf 13134604253569890156580) (lf 3473779)) (node (node (lf 1215997190170861574) (lf 8117414143935113560072) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 103916399665309) (lf 16980582645) (lf 107212987269150)) (node (node (lf 50031738707987) (lf 8191345237617185357836) (lf 50031738707987) (lf 50031738707987)) (lf 1794253) (lf 70927023808609) (lf 1135014320561684532)) (node (node (lf 15100813469) (lf 738675008532152346) (lf 15100813469) (lf 15100813469)) (lf 6376087579) (lf 3506487) (lf 10469359660))) (node (node (node (lf 1597587) (lf 12013371472) (lf 1597587) (lf 1597587)) (node (lf 466983) (lf 13154222148) (lf 466983) (lf 466983)) (lf 2040037) (lf 3383707)) (node (node (lf 1812127763) (lf 9127690248) (lf 1812127763) (lf 1812127763)) (lf 8523341871) (lf 2089207) (lf 116561319460904)) (node (node (lf 121506572230805) (lf 7231862345302922264590) (lf 121506572230805) (lf 121506572230805)) (lf 7449747535) (lf 3178765) (lf 123154631229504)) (node (node (lf 88255274378863047984037892) (lf 90170691190816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1567320846287716436) (lf 3162443) (lf 891811141637423112))) (node (node (node (lf 10000375941) (lf 630578722004631560) (lf 10000375941) (lf 10000375941)) (node (lf 4362543157) (lf 14764703824) (lf 4362543157) (lf 4362543157)) (lf 1639378441399468076) (lf 1026904287253135384)) (node (node (lf 7822122132367603810436) (lf 84671790792716) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1630403) (lf 17114816747) (lf 9328656428)) (node (node (lf 18144022454287) (lf 9530343438) (lf 18144022454287) (lf 18144022454287)) (lf 14430134419) (lf 3375385) (lf 1144030866671910996)) (node (node (lf 10920724715757726105608) (lf 10738466848) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 140202833862815) (lf 3359063) (lf 9530433550))) (node (node (node (lf 9740061028098481635332) (lf 84671522357256) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 94905178124558541550665754) (lf 1048686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 2056439) (lf 107214867234874)) (node (node (lf 84626873552489231146975240) (lf 882782498147827724) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1035945575395639430) (lf 139105000128732) (lf 116561319460910)) (node (node (lf 8191075032088930599054) (lf 107762072190996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1098999269653364884) (lf 3375401) (lf 1144039662764933220)) (node (node (lf 7315365933) (lf 90167201890340) (lf 7315365933) (lf 7315365933)) (lf 12987084341976450596896) (lf 3457381) (lf 990890334647713818)))) (node (node (node (node (lf 1138821) (lf 990895284127760444) (lf 1138821) (lf 1138821)) (node (lf 93091568025198314593337380) (lf 12617515068) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16443547813) (lf 3375481)) (node (node (lf 927828394254614662) (lf 107761266884616) (lf 927828394254614662) (lf 927828394254614662)) (lf 138551150198964) (lf 16980549861) (lf 107212987432990)) (node (node (lf 87421711769747) (lf 999876090472939532) (lf 87421711769747) (lf 87421711769747)) (lf 1794255) (lf 70926889590849) (lf 1008908580441292858)) (node (node (lf 319523) (lf 107762474844186) (lf 319523) (lf 319523)) (lf 14967087323) (lf 3440955) (lf 837768497206870068))) (node (node (node (lf 872488965) (lf 901171) (lf 872488965) (lf 872488965)) (node (lf 319511) (lf 999906876798517316) (lf 319511) (lf 319511)) (lf 8255283307) (lf 3211649)) (node (node (lf 46732801155093) (lf 999873891449683976) (lf 46732801155093) (lf 46732801155093)) (lf 35738222010401) (lf 13872528070710259515448) (lf 125357412614184)) (node (node (lf 103914654638229) (lf 7231970431693979353102) (lf 103914654638229) (lf 103914654638229)) (lf 7449862223) (lf 3293453) (lf 126456924258368)) (node (node (lf 125355399856260) (lf 103364830920736) (lf 125355399856260) (lf 125355399856260)) (lf 139103322218653) (lf 3342667) (lf 9127780360))) (node (node (node (lf 13221666949) (lf 639585919246123016) (lf 13221666949) (lf 13221666949)) (node (lf 4362543129) (lf 1048656) (lf 4362543129) (lf 4362543129)) (lf 13503584176538449985582) (lf 1134990677303123992)) (node (node (lf 1677910023) (lf 8117288045344570212364) (lf 1677910023) (lf 1677910023)) (lf 6778691653) (lf 2072701) (lf 117657073008684)) (node (node (lf 34636696870927) (lf 990869990595592206) (lf 34636696870927) (lf 34636696870927)) (lf 12544308438262509879364) (lf 3490073) (lf 1026943873429831776)) (node (node (lf 3959791651) (lf 87968313081888) (lf 3959791651) (lf 3959791651)) (lf 8265145767599913156766) (lf 3178845) (lf 882803943187972116))) (node (node (node (lf 1171595) (lf 7305631303900850290696) (lf 1171595) (lf 1171595)) (node (lf 9224227824150620029082) (lf 122053173543006) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1859763) (lf 116561320050772)) (node (node (lf 10330428900450345598984) (lf 882782500161093644) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 5436399625) (lf 139104597278908) (lf 125357412614190)) (node (node (lf 1318945) (lf 882786899415564308) (lf 1318945) (lf 1318945)) (lf 1761367) (lf 3522857) (lf 1135043458626453624)) (node (node (lf 59926403915789) (lf 11006754852) (lf 59926403915789) (lf 59926403915789)) (lf 15101296800) (lf 3539303) (lf 12013797408))))) (node (node (node (node (node (lf 155653) (lf 891811143516471332) (lf 155653) (lf 155653)) (node (lf 7449468943) (lf 90168544296996) (lf 7449468943) (lf 7449468943)) (lf 8634112179769926238370) (lf 3342701)) (node (node (lf 17985536013) (lf 6936714436824497684488) (lf 17985536013) (lf 17985536013)) (lf 35738222026797) (lf 8121131093) (lf 136349911965816)) (node (node (lf 720660063086346376) (lf 891789699415851020) (lf 720660063086346376) (lf 720660063086346376)) (lf 876623) (lf 115457101795695841518534718) (lf 107214463828020)) (node (node (lf 1297089471455674392) (lf 9932996628) (lf 1297089471455674392) (lf 1297089471455674392)) (lf 122609976533143) (lf 3391797) (lf 810733705034629144))) (node (node (node (lf 1204359) (lf 999906881429028932) (lf 1204359) (lf 1204359)) (node (lf 103915996881045) (lf 891820486949388356) (lf 103915996881045) (lf 103915996881045)) (lf 13208400242012120989734) (lf 3539321)) (node (node (lf 1319053) (lf 108860778528776) (lf 1319053) (lf 1319053)) (lf 1564735) (lf 16443416757) (lf 1134993976845107230)) (node (node (lf 8043618171440365453450) (lf 84671925010446) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 8634058124478226382986) (lf 3195139) (lf 1135009370007896122)) (node (node (lf 29139809902627) (lf 84669643751450) (lf 29139809902627) (lf 29139809902627)) (lf 14698569883) (lf 3408193) (lf 1144050653250650156))) (node (node (node (lf 4630618117) (lf 122057804054622) (lf 4630618117) (lf 4630618117)) (node (lf 1515671) (lf 13288439878) (lf 1515671) (lf 1515671)) (lf 59930565189677) (lf 83572212203544)) (node (node (lf 10182981059645284720644) (lf 78074720927756) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 11806492703664705568800) (lf 8389615675) (lf 139651063988264)) (node (node (lf 121508719730837) (lf 108861181181966) (lf 121508719730837) (lf 121508719730837)) (lf 14966972559) (lf 3260687) (lf 139647305891904)) (node (node (lf 3154452519) (lf 882793495277371424) (lf 3154452519) (lf 3154452519)) (lf 9298154428528259072156) (lf 3293521) (lf 74774777544712))) (node (node (node (lf 1543626759) (lf 81372987424776) (lf 1543626759) (lf 1543626759)) (node (lf 16711622837) (lf 14764851292) (lf 16711622837) (lf 16711622837)) (lf 1007699) (lf 13087506472)) (node (node (lf 10268893319) (lf 6936714439023520940044) (lf 10268893319) (lf 10268893319)) (lf 1026937276495052932) (lf 70926889492541) (lf 136352529055788)) (node (node (lf 87421577519247) (lf 693635715065659412) (lf 87421577519247) (lf 87421577519247)) (lf 121510330785941) (lf 3326235) (lf 1135030264486920288)) (node (node (lf 1342130966965370924) (lf 882795692287361060) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 53332690051105) (lf 3162463) (lf 98416223682580)))) (node (node (node (node (lf 286727) (lf 990890335318802468) (lf 286727) (lf 286727)) (node (lf 417811) (lf 882808889648119868) (lf 417811) (lf 417811)) (lf 64328745918501) (lf 3359091)) (node (node (lf 25840603750407) (lf 7231970428395444469768) (lf 25840603750407) (lf 25840603750407)) (lf 68723839311925) (lf 8389566517) (lf 139648446849150)) (node (node (lf 1269787) (lf 9396125708) (lf 1269787) (lf 1269787)) (lf 1486246157188972610) (lf 70927023841401) (lf 1026919680415924276)) (node (node (lf 10805829785) (lf 7231862351899992031258) (lf 10805829785) (lf 10805829785)) (lf 1794139) (lf 3359031) (lf 1026907586928869406))) (node (node (node (lf 1335435) (lf 999907980940656710) (lf 1335435) (lf 1335435)) (node (lf 9002857885867424759956) (lf 107759387934788) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1892581) (lf 3391869)) (node (node (lf 1543675923) (lf 74774039101448) (lf 1543675923) (lf 1543675923)) (lf 8523358271) (lf 974951) (lf 107214463729704)) (node (node (lf 121506840682651) (lf 8117288046444081840142) (lf 121506840682651) (lf 121506840682651)) (lf 120960037978252) (lf 3547567) (lf 116561319460928)) (node (node (lf 55528894308389) (lf 10335666202) (lf 55528894308389) (lf 55528894308389)) (lf 68725987057749) (lf 3547567) (lf 806234502379896840))) (node (node (node (lf 10000343173) (lf 6051162634893771505672) (lf 10000343173) (lf 10000343173)) (node (lf 1564823) (lf 990900776921169990) (lf 1564823) (lf 1564823)) (lf 1639370194860933164) (lf 107212584779800)) (node (node (lf 117110136316053) (lf 639588121490604044) (lf 117110136316053) (lf 117110136316053)) (lf 680003) (lf 16980599019) (lf 107214463729708)) (node (node (lf 8117414157133615939724) (lf 9530114062) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 14430150867) (lf 3195157) (lf 1035944475614822484)) (node (node (lf 15503515811) (lf 122056528871456) (lf 15503515811) (lf 15503515811)) (lf 105785658228184424664121374) (lf 3473749) (lf 12013633548))) (node (node (node (lf 13355835527) (lf 7231817306008113594376) (lf 13355835527) (lf 13355835527)) (node (lf 4094124059) (lf 14899216478) (lf 4094124059) (lf 4094124059)) (lf 2056437) (lf 98966516621364)) (node (node (lf 1253401) (lf 738667313292935180) (lf 1253401) (lf 1253401)) (lf 1035945575865442498) (lf 114852675792889672658288700) (lf 139651063988268)) (node (node (lf 122606218043535) (lf 90169885884436) (lf 122606218043535) (lf 122606218043535)) (lf 134704470204565) (lf 3326241) (lf 1135032459752079460)) (node (node (lf 3020201997) (lf 891802893421166628) (lf 3020201997) (lf 3020201997)) (lf 53332555735073) (lf 3490145) (lf 891811142845382682)))) (node (node (node (node (lf 548899) (lf 12617932860) (lf 548899) (lf 548899)) (node (lf 1466515) (lf 122058407919676) (lf 1466515) (lf 1466515)) (lf 15369789637) (lf 3506547)) (node (node (lf 1216014782356905990) (lf 8191201120230085984264) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 139100906021045) (lf 16712114405) (lf 86870747103262)) (node (node (lf 1270046982769172498) (lf 990868891083964428) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 1925325) (lf 70927023808577) (lf 1144021519816441908)) (node (node (lf 15100813465) (lf 7231970438291049119770) (lf 15100813465) (lf 15100813465)) (lf 6107586587) (lf 3522871) (lf 98966515908652))) (node (node (node (lf 1597603) (lf 16576774224) (lf 1597603) (lf 1597603)) (node (lf 466967) (lf 13154238532) (lf 466967) (lf 466967)) (lf 16644882660) (lf 3408255)) (node (node (lf 5570256915) (lf 9127706632) (lf 5570256915) (lf 5570256915)) (lf 12819325087) (lf 2023655) (lf 117660831105064)) (node (node (lf 103914386186381) (lf 90169483231246) (lf 103914386186381) (lf 103914386186381)) (lf 5436465167) (lf 3195149) (lf 123158389325888)) (node (node (lf 88255274414894044026257412) (lf 738678307067035680) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1567320846489067604) (lf 3195211) (lf 98415418146824))) (node (node (node (lf 11074117765) (lf 5903597689503081414664) (lf 11074117765) (lf 11074117765)) (node (lf 3825639449) (lf 14898937936) (lf 3825639449) (lf 3825639449)) (lf 69826438324271) (lf 1026927927625547800)) (node (node (lf 7822230218758660702340) (lf 6051252709085342334988) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1728707) (lf 17114816699) (lf 13086752812)) (node (node (lf 52229017165851) (lf 9530359822) (lf 52229017165851) (lf 52229017165851)) (lf 1744981) (lf 3408153) (lf 1008923977362178134)) (node (node (lf 1333096278779019272) (lf 990879886200242208) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 122610245099679) (lf 3490135) (lf 990890333842407438))) (node (node (node (lf 10268778629) (lf 693629116653715464) (lf 10268778629) (lf 10268778629)) (node (lf 138001394393243) (lf 999920070803832924) (lf 138001394393243) (lf 138001394393243)) (lf 2056419) (lf 10470121536)) (node (node (lf 10330320810210796666888) (lf 107761535320076) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8486466157489704943750) (lf 139105000128700) (lf 123154631229486)) (node (node (lf 8191210140627843104910) (lf 8117450179329202356244) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1098995421161226388) (lf 3408169) (lf 1117019164512288870)) (node (node (lf 7315234829) (lf 120957285662756) (lf 7315234829) (lf 7315234829)) (lf 123710025212065) (lf 3539301) (lf 98416626335770)))) (node (node (node (node (lf 1204357) (lf 999902483382517820) (lf 1204357) (lf 1204357)) (node (lf 93091568025198314593337364) (lf 108864805060676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15369543845) (lf 3408249)) (node (node (lf 1171597) (lf 8117450172732132589576) (lf 1171597) (lf 1171597)) (lf 1135011022429913244) (lf 16980549845) (lf 963857191004717086)) (node (node (lf 102815008776339) (lf 76974404763660) (lf 102815008776339) (lf 102815008776339)) (lf 1695883) (lf 70926889394241) (lf 1008913531397734458)) (node (node (lf 11208532131) (lf 882790196742488090) (lf 11208532131) (lf 11208532131)) (lf 14832853203) (lf 3522875) (lf 98966516006964))) (node (node (node (lf 1409359877) (lf 1466478) (lf 1409359877) (lf 1409359877)) (node (lf 93696104730989123072213014) (lf 107759522381892) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 893035) (lf 9328681000)) (node (node (lf 10182836929063844724740) (lf 74774173548552) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 70922862567457) (lf 1693419988264583224) (lf 136348770959400)) (node (node (lf 103914654638221) (lf 103363622961166) (lf 103914654638221) (lf 103914654638221)) (lf 6375989263) (lf 3326221) (lf 136348770959424)) (node (node (lf 1026919682161262724) (lf 882793493264105504) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 139103053717661) (lf 3178833) (lf 990890333439754248))) (node (node (node (lf 13221798021) (lf 78074452492296) (lf 13221798021) (lf 13221798021)) (node (lf 8120705081) (lf 120953527566416) (lf 8120705081) (lf 8120705081)) (lf 974965) (lf 1135014318682636312)) (node (node (lf 5838675991) (lf 8191075021639542636556) (lf 5838675991) (lf 5838675991)) (lf 11953940565910645915652) (lf 70926889607277) (lf 123154631229484)) (node (node (lf 52228882915343) (lf 990869990729809934) (lf 52228882915343) (lf 52228882915343)) (lf 12544200348022960848916) (lf 3162395) (lf 1035951072684589152)) (node (node (lf 7181131821) (lf 7231970443788607258660) (lf 7181131821) (lf 7181131821)) (lf 9371954918371161129118) (lf 3195229) (lf 891811142442729492))) (node (node (node (lf 1269899) (lf 87970057289736) (lf 1269899) (lf 1269899)) (lf 1126003273486450842) (lf 1728691) (lf 123155772432480)) (node (node (lf 10330428900450345582600) (lf 108861046964236) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 5436383241) (lf 2089087) (lf 136348770959406)) (node (node (lf 35736342749209) (lf 108861583835156) (lf 35736342749209) (lf 35736342749209)) (lf 12618104422856248672278) (lf 3162411) (lf 1144050654123114616)) (node (node (lf 59927477723149) (lf 11006902308) (lf 59927477723149) (lf 59927477723149)) (lf 6913040483) (lf 3178861) (lf 10738393120))))) (node (node (node (node (node (lf 286725) (lf 98417297195044) (lf 286725) (lf 286725)) (node (lf 434227) (lf 107764756545596) (lf 434227) (lf 434227)) (lf 1876069) (lf 3285391)) (node (node (lf 147337511018500) (lf 7231862342004387381256) (lf 147337511018500) (lf 147337511018500)) (lf 33539064504365) (lf 8121131061) (lf 136352529350776)) (node (node (lf 828750302635278484) (lf 9395896332) (lf 828750302635278484) (lf 828750302635278484)) (lf 745539) (lf 140204511772862) (lf 954870335466537012)) (node (node (lf 1297089473536073758) (lf 9933013012) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 1108007568553951430) (lf 3473717) (lf 1008892088639291416))) (node (node (node (lf 1335431) (lf 107764152893508) (lf 1335431) (lf 1335431)) (node (lf 134702859460773) (lf 13153992772) (lf 134702859460773) (lf 134702859460773)) (lf 15504007367) (lf 3187075)) (node (node (lf 1319049) (lf 8117459179931387346952) (lf 1319049) (lf 1319049)) (lf 4362592315) (lf 9298276040562678857908) (lf 1144001176099864606)) (node (node (lf 8043618172539877081226) (lf 6051252710184853962766) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 14832738501) (lf 3227907) (lf 1135014320964337722)) (node (node (lf 55528894275619) (lf 84670985928730) (lf 55528894275619) (lf 55528894275619)) (lf 16846119067) (lf 3440961) (lf 806221308240166920))) (node (node (node (lf 2483200005) (lf 5239505895649074839560) (lf 2483200005) (lf 2483200005)) (node (lf 1564851) (lf 13288456262) (lf 1564851) (lf 1564851)) (lf 68726792478765) (lf 83572212219928)) (node (node (lf 117110136283283) (lf 8117206980551277395980) (lf 117110136283283) (lf 117110136283283)) (lf 1597507) (lf 8523833451) (lf 9328508972)) (node (node (lf 121508719730829) (lf 8117459183229922230286) (lf 121508719730829) (lf 121508719730829)) (lf 184724396580942) (lf 3293455) (lf 139651063988288)) (node (node (lf 2751782919) (lf 108862389141536) (lf 2751782919) (lf 2751782919)) (lf 1826911) (lf 3342673) (lf 806234502648332300))) (node (node (node (lf 2617368583) (lf 666607518889443336) (lf 2617368583) (lf 2617368583)) (node (lf 16711622809) (lf 14764998748) (lf 16711622809) (lf 16711622809)) (lf 811091) (lf 10470121516)) (node (node (lf 14429659287) (lf 7231862344203410636812) (lf 14429659287) (lf 14429659287)) (lf 8412670172895966150788) (lf 70926889361469) (lf 138547794247724)) (node (node (lf 105014032031887) (lf 7231844334202947633172) (lf 105014032031887) (lf 105014032031887)) (lf 117112149942421) (lf 3440927) (lf 1144037463741677664)) (node (node (lf 1342130966965354530) (lf 107763145932836) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 70925010329681) (lf 3211615) (lf 135799619026964)))) (node (node (node (node (lf 548871) (lf 98417297424420) (lf 548871) (lf 548871)) (node (lf 1482931) (lf 108864268189756) (lf 1482931) (lf 1482931)) (lf 59930162274341) (lf 3391859)) (node (node (lf 43432789794823) (lf 7305757404690416893960) (lf 43432789794823) (lf 43432789794823)) (lf 68723839311917) (lf 7852564565) (lf 139651064234110)) (node (node (lf 32437673615379) (lf 9396142092) (lf 32437673615379) (lf 32437673615379)) (lf 1695949) (lf 70927023841377) (lf 1026927929504596020)) (node (node (lf 15100813471) (lf 738675006653104154) (lf 15100813471) (lf 15100813471)) (lf 6376104027) (lf 3408183) (lf 10469343272))) (node (node (node (lf 1597579) (lf 108863664521286) (lf 1597579) (lf 1597579)) (node (lf 9002839869819446395028) (lf 120959433146436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16711999717) (lf 3416479)) (node (node (lf 1812111379) (lf 120955406614536) (lf 1812111379) (lf 1812111379)) (lf 4228341791) (lf 974935) (lf 9328656424)) (node (node (lf 86322065875085) (lf 720654012952870926) (lf 86322065875085) (lf 86322065875085)) (lf 5436465223) (lf 3383707) (lf 117657073008704)) (node (node (lf 55528894341157) (lf 10335813658) (lf 55528894341157) (lf 55528894341157)) (lf 1567305453124927572) (lf 3227973) (lf 846775145363636232))) (node (node (node (lf 11074084997) (lf 6936606350433440595976) (lf 11074084997) (lf 11074084997)) (node (lf 1368215) (lf 990900777055387718) (lf 1368215) (lf 1368215)) (lf 1639378441399517228) (lf 1008889888743620632)) (node (node (lf 117110136348821) (lf 7231790286609372577804) (lf 117110136348821) (lf 117110136348821)) (lf 811075) (lf 16980599003) (lf 102263909990444)) (node (node (lf 8117414157133615890572) (lf 120955809267726) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 14698586323) (lf 3227925) (lf 1117009268907638868)) (node (node (lf 1333096278779019300) (lf 10738303008) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 140202833862871) (lf 3490133) (lf 9529876494))) (node (node (node (lf 1122313) (lf 7305604282303086018568) (lf 1122313) (lf 1122313)) (node (lf 4228341787) (lf 901228) (lf 4228341787) (lf 4228341787)) (lf 2007251) (lf 107214464581684)) (node (node (lf 18143619751945) (lf 7305757406889440149516) (lf 18143619751945) (lf 18143619751945)) (lf 963883583311200390) (lf 139105067049149) (lf 9328656430)) (node (node (lf 122608365592719) (lf 738671709997269012) (lf 122608365592719) (lf 122608365592719)) (lf 1098999269653364932) (lf 3227941) (lf 1135032463510175844)) (node (node (lf 7315234853) (lf 11006509092) (lf 7315234853) (lf 7315234853)) (lf 70925010313249) (lf 3514795) (lf 12013748250)))) (node (node (node (node (lf 9518817198302440767492) (lf 12617441340) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1482805) (lf 12617351228) (lf 1482805) (lf 1482805)) (lf 15369789605) (lf 3539315)) (node (node (lf 1216014783430647814) (lf 846751504118808584) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 139100905971869) (lf 16712114389) (lf 837756401438113822)) (node (node (lf 1270064574955216914) (lf 990868891218182156) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 1679499) (lf 70927023611969) (lf 102263910039610)) (node (node (lf 1335331) (lf 103364428267546) (lf 1335331) (lf 1335331)) (lf 8255135771) (lf 3359035) (lf 102265050841132))) (node (node (node (lf 7158066364012550996100) (lf 14765416540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 516135) (lf 13154385988) (lf 516135) (lf 516135)) (lf 1925227) (lf 3441023)) (node (node (lf 10403094675) (lf 9127854088) (lf 10403094675) (lf 10403094675)) (lf 17114325179) (lf 2023639) (lf 123158389325864)) (node (node (lf 121506572230797) (lf 8117306060842591354894) (lf 121506572230797) (lf 121506572230797)) (lf 7449731143) (lf 3244301) (lf 125353654517824)) (node (node (lf 98967120789636) (lf 738678307201253408) (lf 98967120789636) (lf 98967120789636)) (lf 139103322218709) (lf 3260747) (lf 9127223304))) (node (node (node (lf 13221601413) (lf 6936615357632695353352) (lf 13221601413) (lf 13221601413)) (node (lf 8120639541) (lf 884816) (lf 8120639541) (lf 8120639541)) (lf 13503584176538450182222) (lf 1116976279800709144)) (node (node (lf 7822230220957683957892) (lf 7231844329804901122060) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1859779) (lf 16846250171) (lf 116557561364524)) (node (node (lf 18144022421519) (lf 9530507278) (lf 18144022421519) (lf 18144022421519)) (lf 46734814781461) (lf 3424537) (lf 1026938375871692886)) (node (node (lf 1333096278779002888) (lf 990879886334459936) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 140202699579551) (lf 3539287) (lf 98415821193230))) (node (node (node (lf 83572078723204) (lf 6936696422425988169736) (lf 83572078723204) (lf 83572078723204)) (node (lf 855787295844221082) (lf 999920070938050652) (lf 855787295844221082) (lf 855787295844221082)) (lf 2056403) (lf 13087506496)) (node (node (lf 10330428900450345598996) (lf 8117450174931155845132) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 5436399685) (lf 139104999932092) (lf 123158389325870)) (node (node (lf 8191210140627843072142) (lf 882786898073387028) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9003002017000365523092) (lf 3424553) (lf 1135033563021803622)) (node (node (lf 33538124849165) (lf 122056797306916) (lf 33538124849165) (lf 33538124849165)) (lf 123709958095008) (lf 3359079) (lf 98416626352154)))) (node (node (node (node (lf 1335429) (lf 891820490371940420) (lf 1335429) (lf 1335429)) (node (lf 93091568007182266614972436) (lf 8117459212916736180292) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1099004218327990436) (lf 3424633)) (node (node (lf 1171593) (lf 8191237149027105013768) (lf 1171593) (lf 1171593)) (lf 138551150198940) (lf 16980549813) (lf 1008893187278503966)) (node (node (lf 6862900449933387776138) (lf 7231790287708884205582) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1794243) (lf 70926620958785) (lf 1026922978950807610)) (node (node (lf 15235063971) (lf 108861986488346) (lf 15235063971) (lf 15235063971)) (lf 16846135515) (lf 3277117) (lf 102265050890298))) (node (node (node (lf 2483101701) (lf 1466496) (lf 2483101701) (lf 2483101701)) (node (lf 1515699) (lf 107760730357828) (lf 1515699) (lf 1515699)) (lf 909419) (lf 9328681004)) (node (node (lf 10182981044251920580612) (lf 5682236762817187397644) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 11806208975238779568160) (lf 136905708437688) (lf 136352529055784)) (node (node (lf 121508719763613) (lf 107761669537806) (lf 121508719763613) (lf 121508719763613)) (lf 7449731087) (lf 3162383) (lf 136352529055808)) (node (node (lf 1026919682161262724) (lf 107762877497376) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 9298167940976811344076) (lf 3211601) (lf 999897532694511624))) (node (node (node (lf 1105927) (lf 639585921125171208) (lf 1105927) (lf 1105927)) (node (lf 3825541145) (lf 120954869743696) (lf 3825541145) (lf 3825541145)) (lf 958547) (lf 86871888715806)) (node (node (lf 5838725143) (lf 720652913441243148) (lf 5838725143) (lf 5838725143)) (lf 1026937276964839618) (lf 68727732019293) (lf 125353654517804)) (node (node (lf 86441664369572614550798358) (lf 999877189984567310) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12544308438262509879316) (lf 3195163) (lf 1117015862219309152)) (node (node (lf 3959808035) (lf 103365099356196) (lf 3959808035) (lf 3959808035)) (lf 9371950412022486253726) (lf 3277149) (lf 12013699092))) (node (node (node (lf 1155085) (lf 8191075019440519381000) (lf 1155085) (lf 1155085)) (lf 1126004372998078618) (lf 9224480056518695862450) (lf 123158389817440)) (node (node (lf 84122774184073) (lf 8117459182130410602508) (lf 84122774184073) (lf 84122774184073)) (lf 180325276237892) (lf 70927023726687) (lf 136352529055790)) (node (node (lf 53330676293663) (lf 9932767252) (lf 53330676293663) (lf 53330676293663)) (lf 12618104422856248573974) (lf 3195179) (lf 1144050657881211000)) (node (node (lf 3154436111) (lf 990882085223497764) (lf 3154436111) (lf 3154436111)) (lf 6778806307) (lf 3195245) (lf 87968917078048))))) (node (node (node (node (node (lf 548869) (lf 12013830180) (lf 548869) (lf 548869)) (node (lf 483379) (lf 8117450201319434911804) (lf 483379) (lf 483379)) (lf 59930162520101) (lf 3309935)) (node (node (lf 918820095354028164) (lf 90169080578056) (lf 918820095354028164) (lf 918820095354028164)) (lf 68723570860085) (lf 8389566565) (lf 138548935221372)) (node (node (lf 828750302635278472) (lf 120955675049996) (lf 828750302635278472) (lf 828750302635278472)) (lf 876611) (lf 1148555360443547838) (lf 1008905281906409524)) (node (node (lf 10625756967207516225560) (lf 9933160468) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 1108007568553951382) (lf 3506485) (lf 711652306961285144))) (node (node (node (lf 1597575) (lf 107764153057348) (lf 1597575) (lf 1597575)) (node (lf 134702859460757) (lf 990899676335702084) (lf 134702859460757) (lf 134702859460757)) (lf 15503777959) (lf 3219847)) (node (node (lf 87970460827784) (lf 8191246156226359771144) (lf 87970460827784) (lf 87970460827784)) (lf 4362592303) (lf 991351) (lf 9328492584)) (node (node (lf 88521223397525) (lf 7231844330904412749838) (lf 88521223397525) (lf 88521223397525)) (lf 13758931085) (lf 3318163) (lf 1144021520219095098)) (node (node (lf 29140078370853) (lf 122056126218266) (lf 29140078370853) (lf 29140078370853)) (lf 1810525) (lf 3506497) (lf 806225706286743560))) (node (node (node (lf 4630814725) (lf 5682227753418909384712) (lf 4630814725) (lf 4630814725)) (node (lf 1466535) (lf 13288603718) (lf 1466535) (lf 1466535)) (lf 68726792429613) (lf 878300893584719896)) (node (node (lf 99516339658901) (lf 639588120148426764) (lf 99516339658901) (lf 99516339658901)) (lf 565315) (lf 8523833403) (lf 13086605356)) (node (node (lf 6936696433977169445004) (lf 8191246159524894654478) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 5839167571) (lf 3326223) (lf 1008922877850550356)) (node (node (lf 6912548903) (lf 10738073632) (lf 6912548903) (lf 6912548903)) (lf 53332690034719) (lf 3375445) (lf 882803942651101196))) (node (node (node (lf 4764852231) (lf 666607519023661064) (lf 4764852231) (lf 4764852231)) (node (lf 136351858458776) (lf 14899052638) (lf 136351858458776) (lf 136351858458776)) (lf 679987) (lf 10469531692)) (node (node (lf 14429642899) (lf 7305649320498383061004) (lf 14429642899) (lf 14429642899)) (lf 1630279) (lf 68727329366109) (lf 138551552344108)) (node (node (lf 122606218076303) (lf 87970862596116) (lf 122606218076303) (lf 122606218076303)) (lf 134705007206597) (lf 3178785) (lf 1117018061242564708)) (node (node (lf 1342130966965370914) (lf 8117450188125295378468) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 53332689952801) (lf 3318163) (lf 806234503587856410)))) (node (node (node (node (lf 286739) (lf 882808893070671932) (lf 286739) (lf 286739)) (node (lf 1532083) (lf 12617121852) (lf 1532083) (lf 1532083)) (lf 13134604257418382426148) (lf 3424627)) (node (node (lf 43433863536647) (lf 103363220307976) (lf 43433863536647) (lf 43433863536647)) (lf 11658900734477227950124) (lf 7852564533) (lf 86870747086878)) (node (node (lf 50031738740763) (lf 9396289548) (lf 50031738740763) (lf 50031738740763)) (lf 1679555) (lf 70927023841345) (lf 1116999922052169780)) (node (node (lf 10805813401) (lf 90170288537626) (lf 10805813401) (lf 10805813401)) (lf 6241869851) (lf 3424567) (lf 123155772080168))) (node (node (node (lf 1335443) (lf 1466448) (lf 1335443) (lf 1335443)) (node (lf 9002857884217955877012) (lf 122058944790596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 2040039) (lf 3359103)) (node (node (lf 5570207763) (lf 122054918258696) (lf 5570207763) (lf 5570207763)) (lf 8523341883) (lf 2040055) (lf 13086752808)) (node (node (lf 103914386186389) (lf 720654013087088654) (lf 103914386186389) (lf 103914386186389)) (lf 6376005711) (lf 3227913) (lf 117660831105088)) (node (node (lf 88253503491431971867082756) (lf 7231862355198526914592) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1567320846489067610) (lf 3457353) (lf 882803942382665736))) (node (node (node (lf 13221568645) (lf 76974940848136) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361316282518) (lf 999907976175927366) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 13429788191944845590572) (lf 1008913529116033048)) (node (node (lf 6641530511650192507012) (lf 81373255860236) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1614019) (lf 16980598971) (lf 107214866432044)) (node (node (lf 1302559) (lf 122055320911886) (lf 1302559) (lf 1302559)) (lf 14698602707) (lf 3277077) (lf 1135023667417153620)) (node (node (lf 1333088032240467976) (lf 10738319392) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 123710025162911) (lf 3539285) (lf 12013649934))) (node (node (node (lf 2751668233) (lf 693629114774667272) (lf 2751668233) (lf 2751668233)) (node (lf 8254873627) (lf 1048684) (lf 8254873627) (lf 8254873627)) (lf 2007219) (lf 102265051504698)) (node (node (lf 31338296188949) (lf 103363488743436) (lf 31338296188949) (lf 31338296188949)) (lf 1035941177349128326) (lf 139104664395965) (lf 13086752814)) (node (node (lf 7010483411371519295630) (lf 103364025614356) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 990909030104334484) (lf 3309861) (lf 1144039659006836836)) (node (node (lf 4094009357) (lf 990882084149657636) (lf 4094009357) (lf 4094009357)) (lf 70925010214945) (lf 3391845) (lf 10335739930)))) (node (node (node (node (lf 1106053) (lf 16577429564) (lf 1106053) (lf 1106053)) (node (lf 33538661720085) (lf 12617367612) (lf 33538661720085) (lf 33538661720085)) (lf 16443547845) (lf 3252619)) (node (node (lf 1216014783430770703) (lf 7305793433487435923464) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 103916332548252) (lf 16712114357) (lf 86870747250718)) (node (node (lf 1270064576834265106) (lf 999876090338721804) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 1695939) (lf 70926889590881) (lf 107214866481210)) (node (node (lf 303139) (lf 882790194729222170) (lf 303139) (lf 303139)) (lf 104576584825608357357961242) (lf 3391803) (lf 10469507116))) (node (node (node (lf 1089541) (lf 1466476) (lf 1089541) (lf 1089541)) (node (lf 516119) (lf 990899677409542212) (lf 516119) (lf 516119)) (lf 7449976939) (lf 3539327)) (node (node (lf 1220629) (lf 999873891315466248) (lf 1220629) (lf 1220629)) (lf 17114325151) (lf 2039929) (lf 125353654517800)) (node (node (lf 121508719730843) (lf 738668411462385678) (lf 121508719730843) (lf 121508719730843)) (lf 5302181903) (lf 3260685) (lf 125357412614208)) (node (node (lf 125356406513826) (lf 7231970441589584003104) (lf 125356406513826) (lf 125356406513826)) (lf 123709890928797) (lf 3293515) (lf 12013600776))) (node (node (node (lf 11074183301) (lf 7231763262812585050120) (lf 11074183301) (lf 11074183301)) (node (lf 4362543145) (lf 901200) (lf 4362543145) (lf 4362543145)) (lf 13503516619794991923246) (lf 1134990678310223896)) (node (node (lf 2080579607) (lf 87970325725196) (lf 2080579607) (lf 2080579607)) (lf 1613893) (lf 9372081034554964132026) (lf 116561319460908)) (node (node (lf 52229017165839) (lf 8191345238716696985614) (lf 52229017165839) (lf 52229017165839)) (lf 51132995510293) (lf 3473689) (lf 1135024763170685014)) (node (node (lf 3959808045) (lf 999887085589217312) (lf 3959808045) (lf 3959808045)) (lf 9371954918371161194702) (lf 3490139) (lf 846775146168942612))) (node (node (node (lf 1155211) (lf 7231844327605877866504) (lf 1155211) (lf 1155211)) (node (lf 1126004373065261234) (lf 120953661915228) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 2056371) (lf 116558702665812)) (node (node (lf 10330428896601853558792) (lf 882782500026875916) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4765294601) (lf 1139548161054572732) (lf 125353654517806)) (node (node (lf 8191210140077751713934) (lf 882786898207604756) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1098999269653250196) (lf 3457321) (lf 1135043454868357240)) (node (node (lf 59927477723173) (lf 11006738468) (lf 59927477723173) (lf 59927477723173)) (lf 15101313184) (lf 3457383) (lf 98417028759584)))) (node (node (node (node (lf 1597573) (lf 13154803780) (lf 1597573) (lf 1597573)) (node (lf 103916265447589) (lf 8191246189211708604484) (lf 103916265447589) (lf 103916265447589)) (lf 1892455) (lf 3449251)) (node (node (lf 1319055) (lf 882780301003620360) (lf 1319055) (lf 1319055)) (lf 1135011022429913244) (lf 16443547861) (lf 1008913529518686238)) (node (node (lf 8043492070650799079562) (lf 81373390077966) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1925339) (lf 14167680482238421467232) (lf 1116994971498381370)) (node (node (lf 1017911383462019235) (lf 10335420442) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 14832853147) (lf 3350935) (lf 837756396002181150))) (node (node (node (lf 1409392645) (lf 999920075568562268) (lf 1409392645) (lf 1409392645)) (node (lf 1564857) (lf 13288210502) (lf 1564857) (lf 1564857)) (lf 16779141346) (lf 85772108652568)) (node (node (lf 10182981059645284720658) (lf 5903597691702104670220) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 11806492703664705601592) (lf 8523849851) (lf 138547794247720)) (node (node (lf 103914386137229) (lf 882783599538503694) (lf 103914386137229) (lf 103914386137229)) (lf 14966972615) (lf 3211535) (lf 138547794247744)) (node (node (lf 125356406513796) (lf 8117450185926272122912) (lf 125356406513796) (lf 125356406513796)) (lf 8265136760400524181660) (lf 3244369) (lf 98415418376200))) (node (node (node (lf 1006706695) (lf 639585921259388936) (lf 1006706695) (lf 1006706695)) (node (lf 8120639529) (lf 122060555403356) (lf 8120639529) (lf 8120639529)) (lf 958515) (lf 107212988186654)) (node (node (lf 10268893331) (lf 720652913575460876) (lf 10268893331) (lf 10268893331)) (lf 954875284410613892) (lf 70926889558125) (lf 125357412614188)) (node (node (lf 88521357615247) (lf 78072708431886) (lf 88521357615247) (lf 88521357615247)) (lf 12544308438262509764628) (lf 3277083) (lf 1117015865977405536)) (node (node (lf 1342104577880981538) (lf 846766897147379748) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 1843297) (lf 3293533) (lf 990890334245060628))) (node (node (node (lf 17985282052) (lf 720650714417987592) (lf 17985282052) (lf 17985282052)) (lf 1548349) (lf 2007157) (lf 125354795688036)) (node (node (lf 88520954912905) (lf 8191246158425383026700) (lf 88520954912905) (lf 88520954912905)) (lf 647235) (lf 115457138711704186634747966) (lf 138547794247726)) (node (node (lf 53330676293657) (lf 120956211920916) (lf 53330676293657) (lf 53330676293657)) (lf 103367511432038389123694614) (lf 3309867) (lf 1144052853146370172)) (node (node (lf 7449468967) (lf 990882085357715492) (lf 7449468967) (lf 7449468967)) (lf 15504007331) (lf 3260781) (lf 882803944261713956))))))
set_option maxRecDepth 524288 in
private def p16997 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12b41bf437b895a0dea25cc4a7097112ee25384ba8a0312a428045038952140a27fc4a909fd08661028218843b081410e45ab854a29ea2cdc5ab0b3515e62d585788b3f187c2da458d8c3e16322b1c59f0ac5151e2cf85468b63189c2d840158c4e00521cbc5ed072d174e2f685d28b9b17b42e645f18c1217c22d7c6090b5d1836316860c8bdf18b431545e38c5a17ba2cbc62d0b2d149630b85248b1f18942c745218c4a14822ebc6250bc511a630a84688b6f184c23445b58c1e11a22d9c61108d10e5e2eb8396861716d418545b18b660c2a2c8c5b70615163e2d8830a8477164411d458d8b1e08ea291c58d0475005629180148a4b149400a45218a42005253ec33715211dde02782e08d4b12bc352435180ee1dda073c35101cd1d76167875c89f301ec27c412180f6048208ec07b0239048e03d8122824b01ec09242f385a20bca175c2d105d5026603c809884f7083c13d45058962141208fc07b023d021e03b808685bf0b3c16f450989621422115c20d045510a6259842885e30b4417842ed85a20bb2201c2d508050b7616782dc85cb0b3c17242e3859e0b8a0cfc211033d18c625a8a7c870b12d41c24389896a0e221c3c4b5070d0aa6154863086ef0b3c1bb4afd873a2bf2303c30d06320efa2f3c5e70c0d2c16209841708f92c0e19282e1859e0b82580c43b03e62a9a57fc1a301752a662de853300fd06fe27483ae836f08ec2348a990b1900760df801d036d058e0b1824e95fb0e6c23e4afb8bbe113a2c9c23b0b56164a2aec6270ab914ce313853294170b3c02d82e0940f281c2708a0a95bf01ec56f4279841e09e257cc7330e8a144439e4af789d2113257ac3ed075d2bce1a5847c8c1b18342344af1804a06e2577c3ad15db176c2de45fd8bfa189c2de454b8c4e152a2a6c6170a992bae056811684ef083c13b4ac987322b222b5c59f0ad52ba616a847c95cf15ec2fd4acb86022af2302c2cf15951676302859c8a77167c29d45698c0a15a22edc6270bb52b961cc83da95c70b3c193805508360b82570c07b016a13e256fc0b50742047a56ec03901010f5e25a84b107ad2b6e04f89c895772b040568aba8abf18142af4ad9809e01d256bc06905dd2b46568808095ab13a40fd844d150a020a2efc6010bbd2b4e109821100692b46542844c959f297c1f589ca959b0bd45234acb80b20c941b482de958300fc03f4aa7807e1dfe0428a85089518062f386008eef0c9c043475d80b60b8a073c0e7070d141e25885068e870834063826104551cfe03d8275841e09d2351c7770d461cfc28587428d47144c28c877e8d43065c0d84173958205cc553875c8d2f1a5c35185190d412b261f983c08b7316e41854ac78a76167c2e24275856609d225ec4af097914be30b852e8d2b19a433281d70cdd1a4e349868f03ae1a52562c53f1587189c2fe4a9b895e2a6a352c265153509c610382708c630a94155869504fa1a92317c6310c5d2b060b9873a957f0e440ad8114957b02b408a418d831a064432e4abb822a156c2984ab78bc618942dd4a818172086a2cac6310b291afe35f86e8852701ec1498a808d7f1b4428986e0849712c41e6850704960e222c1c4a704aa160a356c49909e51746253848306f612ec55b85d08b131afc28c86ac84fb0ad413e452b8a56162210dc2050435172631685c895731a1c28c8672956f18c430c45598ab203d2558c17902f61a6c35146ff83861bfa3abc25f094e2ac22bbc6090aed1a6e03d807907a205c213ec07b041e134c13e40db81b6035c34d417781b6035c3ab81770d4518762d2861f0c392ad61448730845f08341174ab3899213ca558c1d309761d862bb86090c411cc612f84a7040a12140d38583897608642c1861a82e705cc3b085190e6105ce28b851d0e7d05c60b8824b02e5182e23984f082ef0adc0bb45a98a5616a22aac61f0aa905de03d807901d205da2fbc6090bed14b6296860b08d12abe2c185528b47168c2c1c62d0b05162e296858b04752ab62d285758c3e15d22fac6310be92a5e11d8a970aa12aae15e85598aaa187c2d2455784ba074c07c85770c12155a294c5290ab1212e03a884a82ef0f540bb484b80de212a554c20f0962134c23e46c98d9206a40d3870a8d931b740d586c884530834114422d841a08b23bdc64d0cae146c32447778eee1dec287873a954f146c3bb4aa583e610ec226484b80ee212c0f988888a9f18142a744f9873e047a27ac4f908d613d2540c20f099e09ea2d6c4b501ca0d2c1c345a1841e09d2121c2a7058608ec54b85a0821311ac23a837082070424121810282c3041c0b0824e88db185c2d6437d895a0df21bbc05515010bbe16882ee86df0dbc2368376954711ac23a836c9543039408340df81c2037c1ec8321006915ee312857a953f14dc2eec6050bb915fe10180948a4f149c2bf456f8bce15ba2bec6270af92a7604a8a87950e15f20d8c0410362020254dc49109792a66316860c952f18c42c54a9581da060a549c57b0c4a14c2548c06701292a0e15b84c915052a3e04a8a8d86060782545c5310a7b189429e455b8c4a156a544c55d150f189c29f4a858c02179c29c41b1836215b629a86170ad917ae2f685ea86f70d1c1bd4a8389620f442834279856a134c13c4a81864e0b8253fc2a902fa0b0a53ec0e5070d29ee1288281057d) (ReplayFast.packedGroup 6 0x1a2c33786730386131c12b80e50a9e230c14e86870a1e074c280862f0ae1153e03b817900f2029c03684c70386080c28185750c690396334807b00f20394491429d805a031c03c82930cde09ac49d8223126607ac332417d8cf619740be867281c307ac0f780e1044624ec0ad8a1281c324cc0ad89f4805b098403d8077005a2344070829d045623bc235826b04f6063c337429d81c200b410a80eb17d6153c0c7807700f62344190831b053a062c0c9827d0cba0f6c0ad89088a9f12743a182930d29038603b807b005a234410a80eb17d6098408288d701c2054432e814705221a4a016c21501d62fac03d802d12c2267c01f833300fe14c429a853d0a9a02ec004809501cb080c4d540df85be2662016c21501d6153c016808303e6260a016c21501d62fac2a7826117da14c430489810a6e15a4075802d0056006418d810512ce039406f815117312fb610a80eb0a9e260c0f9818f0cc92fae03d807700f2247c46189230a9f00fc056854f01752fa60f980848a8f19dc1d586868793151c1e44be7828a2bc25f2c135010d13be277847c816302c406b811495e3014c04345e987d60d121d7caed075d055603181550125158600b8af08a8f17a42a38092860f0c14008830717ca09ac2b0852703c92f96135811697c7088c0da4be1825e2b7a54fca9f01052f7e5ca8ac097bb0f845edc32f06892f6602782e297af13a421b8ad08b27081c156859297ab0fec2104bd386620d122c8c6350a010c2e21d81f104d60c2c2c8855f0a4e045c0078b9297a30f8c1c681be979f17f42254b63871a175c29e83e3166e055c02e8b62973b07e4225445d81d20e1a1bdc3af163217821afc49b06e10d6e5ce808284670d7c22e835a81f703741bd40f381f608cc0794bcd864e0b7a5e5c62309752f2605288b0978f01541724bc584d626a23b0c1cd0ec212ea5e1c62704392ef652a8bbd14612f0610b8782977f01ac1a082ec977b0bec4584bbb85da0cfc1fb4bb9805e06ea5dbc0610a412ed60fa808497670c9416e4bb1942a1034502450987a20adc28447958652051404347938f2a1e4c140879694372ebc51f82fb14352ebe17b82f914492eae0658baa975b0ccc04a46098ab614f419d86089757128c1164ba98386090a5d3c333012d2cc602b80ce957f2cc45448abe974b10dc198858e962f017c58b85309747112c20282e297430e3c08a4b9f95822e7654f83ac97370e3c1d745b1871a0cbc2d84b9987be060a5cbc38f15792e5656383448a8b14e42a280810002024a5c9c43b03c92e46021807e88830b1c021835700fe14c429a85370b1e11b42ee844105b52cee07680ad017a152429e855b16752e3e21881b894ff0bd417b88a88973120c25c86230b5229fa556caad0585133626584cd064513fe15884fe971b0b3c1928322971713242784b89890a12ea5c3c4c704e11d0e14a874281eb035c05c80f48c3b146412d84b90c3a0b025c2c01705dd2e0e02081f901012d76000807e95172a2c53e46278aee16122b9cb5d0c4d103e0e68573081d178e095839f077d15ce2f18572970301440a0808696130dac5844b7f87422df6096862696f70e7c0914b79814626e25bbc38f07592dd62998b7383e6020a591c1eb032e2c8a5b8ca8b16412dbe2a385c496db054404946a183d61a825b5c38f0b6105d61d0817496d30f0c265843e95bf059c56f4b67880a0dda023c047081a0b6a5b2c43b0b1d0cde033833701252d8e1e4837905d92d8621d81e096bf003c0f04a7d840629f22bac57503a52bfe1e083bf0936132c23e44d3815a2bfa15ac4d3056a14125aec2b302452d6e1a5837096b3042421f4b3f82ae0f8c59f4b5796362cdc2a385e096ab2c2c5438a7c9677017c59d4b5382a2185a5a8c41b0375072e0e583ff033d2d3e19c858e969b09841154b4b85b21cda5a4c215017505b604c816b82d605b41274b1b87c62c6a5a3c131168b02d4091459b8646048c26a827688d3166c2344aff82a60e4408a416595fe14820b1c16502c517362e685b68b9717c42e54b15871e054458a81149687162c2b881d2952710ec0f981e51526020a2eac5930ba92d065438096967f2cdc0c185690a852cf60268074966f0cec59b4b3b82a22b2c0494b39815a02f259bc15701252cd6033833702a2024c545807e812305440484b1387861014589454f80fe153c29b41a5834a0302599c49716552cc619d815b012d2cbe0f58b0b887a065c5854b2d833a10942014b2b84c612f2594c02f0371057e1d1847c824f057c09345b58a7214c4293853d0b692c9e0058094964b14fc2998082964714842988084951b2a3430a4b21867a080c30a4b1f86960e1a58ec55f06152c6e1c683ac963314ec03f4b178a7a024a58ac55f0a86024a589c4d9089d110622083b09623065c0f04b0f80d200d2586c5ad05d9049e09386269617080c0f04b0986ca11f2583c03f01092bae18483ae8c5b156c1c7862d02292a462c6863494f7156c1c781170c5b00442c7462b871e2baa313c0b5023d189601c807e8c3f0c9402c836905c9185e02f8092834b0694290461580be0252309c34100d60262308c38b0b61183e26982b504ed18260ad8abf0bdb002404945b5812a002c0f04161864a1dda071c0e102c1037e07180de8b0712142c1442189561082211c4ab08450b6e16382da86ff)) (q (ReplayFast.packedGroup 6 0x2e5c31d808d03b6163a07fc0f9027204f4070807b01fe258456085310a7a2c844d540ff80720384048807f00be00e4298853d1642261453180fd8a62156c29e8535015a18ac0ec81d70a4a0bfc04a40f981be03e2048c02d0c86024436840f98d4e07cc0f78a1481bf00b400c802100ea037c0c4863f028e199206fc15904ae00b407f817901be18fc332865d00de035c07c81ef1555037e00c8021005a01d40c8815901fe05e407e86430c8a19340e181170a3a1dec06f8654822f07ac11440fd84ae01bc3dc87b5022e1a3c36d86c501ae03f45d441598032008401680750da219240a3c06f022f07cc45840ff81fe08dc11a81790c9201bc2ab40ff85520a9415581890d1609f433740b184ba095c32440ab958e020a048c0e101220214298853d0ab6002c00780ab02b20244042853101c218242ad800f03320964058820901fe1b3408b827d05260e5437486e50952143c2c6859081ff199412c80e1010a14c4058853d0ab60244005800f0156054430482090166064436d80fd01fe09ac16040ff8016169c2f583f103ba2eb207ec51b0a3a1b9437080df893a2caa059c2590ff616342d2826b057902ae06f81148123021429a854d0a62156c29e85390a4e0384016821500f601e407f86430c7a1994048829d03161b943688207054a130c12c80ab0c1202c4059800900be019c03280fd043e088c112815d02f20544347814702e10576368825901f215442c584a7097a1b820a3c2590cca0c8418a807b00ee053c0c4811502920e4c0a386db077a05fc1a980c112cd051e34d83cf0dd21b6425485d506fd03f6058860904b201ec404823f0b1608ec2a885d301f20df40a8817f0db21a3c1e786da8167062c31e80e10a4a02b4086809306660cf44be822313f102ae103827f01c201ec3f78271131e1664111896100c61494055858d03fa2a3a031c06300ca1632048c665005a190c07f80e1042a01ec03b815d028e033436a80b30122263c0168077004201e459e80a68123021429880b1012102ce12e86a68163156c29e80b08123021429c8527016601ec332807702960e9c0a380b70c7a01e404880f701cb01b405340b3840209b40ef40918aa617242a880850a62156c29e85350166116c22f84890b1603f40fe8065012226e2059c35d08ca1184231846701660394032852482bb199431e802d0c86021407081790322062436886db0d1e0aa412c80d702ba146c121826f01f214a42d382c284df096429a805f0a4a02b42ac82c2848701ec4d6415d805a190c06b825902f218f429a80e1042a01ec37282930d9a081c13787ef04f60a3c0fe858d048615940ae83e5133d0a3e298853d0a72149c546427b814a21c2137c20701ae03f408688150a4a017c07c8065152d08fe4c7860913e9089e03d823f044e2d841018a1704d626aa11fcb9303ca10f4536422b83fa08a612b8aad03990366131822a81630364058422780f62f1450a41c58a72149c5b040ff810a14e429380e1165e085404285390ade06bc0d981c50cca0a74372802d0c861b440c582a5098609fc07080ff0dc2085404285390ade06bc0d981c50cca0a74372802d0c8609741138b2a81ff121c12e85310976187407f861902f205440bf86090c5e1a3c36d85030d361ba2113c6d103160a94261848704fe01ec03b8497044e1b8425d861d0a32186c0bc85ef02920e9c27541c5810a14e42b7821503661014070831500f6006433280ff045211ac251827b038908a620281a1062a01ec00c8229045e08fc06685a1038b0b94366826b176103fe29c8527161603fa0dbc263092e08a207fc07b13550396072805f00c62a5c07b40e58a4a02c405981b681c301ec03c892301ca03844998197008203fc49d826b010a14e42938b9312a103fe03c80e1126601040cb80e5005a085404285390a6a15bc0d781b301fe247c0e280cd0c7e0064010807900de01d442d41c5880a0c5400c807905ca24f4206895081ff10142a68079032e1f4403d89230f9a085418a8019015a030405d8353091a097414782e504da09bc49e82c706aa1024292860d01b2071429140e180f201ec49180ff1276088c48f8215015a038407280850a6a15340608353017614cc2de85310ab60c5400c82a3129a0d5c16f893c85470a7403c807b12460c8418a83c3077a04f41ef86d1125205ec565834512950a7614a8664851f19940c5c2910d9903fe072807900f6248c10a826b12a22a4c00280fd09c6255207ec26b010a0a3c2ce853681cb01e40f9895081c300fc020891f044624ca058c0d70162037e1808092805b037c072807711ae241401680c70196098419083150cee062c0c9865d0ce60efc33d890707d2151c54d868304b612e206fc02d01ca031c190831b00f2037c07f81eb03de03f40c581930cba03841ed827d02fb19bc0eb866881ff00b4063866481bf039401680cb062a01ec00c899f131203fc43882fb01bd03f64dc8223136103960bc802d018e032c18a807b00ee0064010831b00f219dc053806d0cc20b7c072865d01fa0544468899f13320ccc17a8b9105b22674298867f05de14f421689ab0d06080c2418757038a025207ec02d018e0394065831500ee05e403c832100f6230c491829d02fa0f0c1fc40e5805a01dc0bc8079018e029c33080fd00da01ec0b8816f078a0a8c15b82b30cd2) (ReplayFast.packedGroup 6 0x7cc02185590aad164621b84488b1b0e34449458b96e22b722acc2030ab11626528835712f9160e21b844a8aeb0cf42b8c2030adb16d4040456582be04922acc333010214e429885270a7a2c9c5b04557814a216a2aac419093a00722a9c06b05d915462708af4895312a425584548a9f0e7c09b83c085ff088c17f4547886e1dfa292c34307ee181a291c2150039140e16a819d0069140610680d289d70e7c09244c7881a2e721cbc499083902be05780ad072d130e0058b6088a3177c22844bf869618c406744b981da25f2244c437066a163a1cbc3970b6d0dfe21d81f106fd119e4e484e91371118e07380d501a20984550446187c221f222fc4370899116e1948141078510b60968b4488130e3c5d2440184d2079a1f8c12f02450f2621d81ed16210c2e1c7830a877f0f9c5674395829e184a156c34105590dfe271844c86fb003c060435d86522f921aac38f0bd22e942dd43518bd218b42dd432185ea23ea18dc135073e0f0a183c391163a134a17fc0b5025e2cc2179c135073e0482137c3a104dd0b965e7829085870e7c5a342c187da0aec0c242bf80362ca215ec22100390ace0118124855f088c09c82a0855b12cc25a806b05e50aae41a83570fb90aa625982f2854b0e3421e8b4e85470b641d9429d8426083c0914293816a04bc02b822301a9057e1d2815e85230f9c5ed428f8b7a2f7213ecb9500fd09ee00f80330369087e10f801c84df02d4092426d8446007212ecac70bd10636181818c848707ec5eb423f80822c8a059c203016503d612980f48477004c183423780762cea11ac1fb010508a61028582831f10040c740f7855e03da113c255171108961578b8684370ca45c041fd86522f9a0efc055179907761938bc683b709845d540e7896a039a0ecc2070412074e21e81e483330e7c09583c0831f135421f418d871a0f842298bdd156e0f2a0c5c05717c506261f4834482ff106c3ae417d87d60eb20bbc05506a105ce07680ba826304c4570417184ca12f20aec0ab0bd1056e19f832282b3017c59b41478a5a18a4275411785a62ba2087c04f05bd03fe0ab833b07c60e341e440fd871a2d3a016c48f043500ae25180cb1699008635b8021005a1b22010c021003200ac0dc80ff0db9008601087670dba1cd437b85130ede09f407e40ff80ee280c0f988ea80432ccc38586dd0d6e1cd437b82570d920a240e180210ed6122c10c85850aee0732010cb330d6e1b240158019037a1b7401086a51096194207ec1d70e3903ee03781d281f3070c0e640f387720fe2070c1ed11b9036e0158019037102c648d81ed11d5023e2618270811712fc280402980ee2434536807b1356036c0588001010a14c421d807912a614e4293800b16c2022c047862d14c6089c0148665027a273c52b83ef14e102c603b890d016201044fc802d005600640da40b1816222cc06d807b135601e44a98077121a0214298853d014a273c0a880930666295a058c077121a036c01c80850a72149c29a802d0056006433280b10c7a01e44a9805f00ee243401c806d00f626ac0cb8525015a261403c895300ee029c09c8226805301ec4d5807912a600a44e7815100ee243400c8021014e036c04185370ad2060c075807481bf0ccc58b862481b701dc486802d005600640f580b1836a27e2014c0b100f2254c03d89ab02b629a403b890d005a006401480df0322064c1f980cf0cd618fc5318985071e036a06fc07912a601ec4d5815b14d2053c03b890d005a0c8418d867b07b61c1c0c7827d0c9a1c64135810f142e04e409e898514c6036e05c8b9e8163063433d81890d3902360f688e8805b01dc046807b11a200b413580b1121e2ccc366827d05261a8a016c0b1011a00b403b864301b6235c05286a700de213a06dc02d0162038403b808d11de190c368825903160a9403d88d100f2230c0bc815102fe1a3c36d81710d360f1437480db01bd0386058866481bf037c07b40db96661afa059c33d16822c2a058c077011a01e446180b10cd2080c48640b180ee023448780b3005a2ccc0b98191016102ce0598293052a05f2059c077011a23bc0f8890a812302042b681b2811b023405980910cc90236059808d012307cc537408d81660234070809104fe01ec4e889ad01e60544366873f0d1d024604680e101f203ec06d809081f701ec14889b9132a1cfc0a8868e81f302cc14a8a1881e701ec13589ac812302cc046802d00f6190c36d86d10d9a09640bf82a513120b0404885a5007200fc2aa80f281ef131c28040db81660234016807b00f2190c37286d10d9a096415284c301b61a3c0b8869b078a1ba428080df8c6e16a415f40db8da200b432182590166023403d80d702f6262416080910b4a00e401f855501ed02ce59980b302e60a4c06f80db0dc21bec0eb871e81bf1b4438a81d70dd9036e28e86db0de6075c38c40b3811a00b459983f901620a4c1dc869481630fe41fb807b0d4609f434d83cd0d2e037c1db80b10d761cec37d86550e3e0aa40e180db02f602ca058c3f7079a1a6c13e83c500f6129c2c480b10552146432b87230dfe05dc55880b3840e02cc4c440b18162192438a86ed0e5a1ca406d8207055a070c2ea80fa81bf2ae4341408d81be198407c80a501be038403d813d027203fc43888ad10c60e3c560803f0a6202442ad80fd0c56))) (q (q (ReplayFast.packedGroup 6 0x88c088841506c613b4150429385fe0a4c2d68bbe833f05ac15285b50c0a00e40b6807f0a6e177429c860100d60d041778059033e0d0c215833905c60d4c30385eb03f21664528460794ba2ddc4d245eb931a19ec4f7433994b20fb4528419f8672283a0b6c06b06820bbc212842705a201e402c8ad3055a02d401a819f083605b22dac16b00720a9430283410aa6039c03f806b06820bbc213842505a2016403c80350b6a283c29c860106730ce42f545b58686067a152c16b00d60d041778a25007201fc29c8601086e10ac52c8339141e09b4152433983f616d20b5c06102d60ce447d897b06622b0429985bd0cc2291a12ec25d0c491496133829082d70ce404e816b0a49102600384088b83001c03f419b852222ba0b5c339033605ac46780390c0e17041f5897e8c0f00e419a862f17a616f4299808103f225aa2e0cbd304cf16f42998be882d70ce40b58267072b0fbc487426781da2f4c2e2856b072a060a0b5c03b01da01ac1a08331158214d4299854d0b7a198414882ef0c2629ac04e810302ce0ab4213842f107a26b40b580ad1692099a19cc09d115225f44828061147e170419c806b06822b04298855b14a602640a781671596267a2e0c06b06820bbc20f8ac10a6e15a429c85e701da10dc22a8613029e060c0c0851514b10cd620d85c08337066c19a809d0a4b218c3458331158214cc2de85238cc2027445a433583360bec4b8833511e5131e0d581a70b050cd61988ac105ef14cc2de82bd8cc228d2159c0bd01760b64145844e833724140cd8a2512fa10dc56085390c020a9626389ec83370274454890503e624145128039010214d42a6897d007210dc0768aa7080a0b6429140c185020602030c09d0182018443d40c181360184060819b0d0e181419a809d0d1622c404e82b2847f2dd42de419b8cee018404e818b85ea2262030c09b05f20182088c0570446062a030c43d05ee0184060833505920af40cd8677120a181c08889f1106220cc1528a5b0c4a14e4298823f0a4e163c054865107160e3c13483f11345044601c843d00c20cd41648be90a7214c430085270b1e0e2c2928111071e018416489ed0ca208fc13480a907e2267a088c38b13de065c328852104d202a408883f1134114960a183690c3e0c9458942a580f2050c1b4861f064a104c20b852515fa2da45c6419b8caa066c152834314550a9601c843d066a0b245f485310b1e0d0c51382a5071e28a45f0899683170354017818a8cab23c41a1c41b04d90af650782f70182066c4828a55087a2b54528419b8c0a28920b6c34300ae0af40dc8561033605b2060c09b0181179644d840910d505961a981de8183059448281650d0e0594060897c8b83016c58140c18b8203b40608ac10a6a15342f2841b175d179601c8baf00b60b8c1a985238a46030a2e0c9c702cb0bd40b282f90d150e4e2e085e882cb03040b282f90725153e1f58bde87270cd404e88991162016c20d82e1064a0ace0f9839282cb0be42a740c181820b5c33b82f5018303044f6809d01fb0be444340c181820be407e89c682a7054c26983910bc903f60608165120a0b245288a550c4a10dc0fc85390a62122429380fd07160e3c529899f0686059c1594165818219cc4828655097200f403082c914aa25f40fc80810a6214d4244852f0a9a0e2c03881650152003c056899f026e048c1348a928cab12e45078a550caa25f22e6c5cd06b11a2e04e884e818319cc06086868a9f027443d40c1813a0304427809d11620cd40fc887b072702ac0a3c5e91159030604e884f064a0274060809d11620274431809d10f607e421b827f00820e9c19a82c9158214c42998ad1154e2e942de87b90f6a1364203840b098219845e9814707be0e4c2a78870818322c40208335059210dc0fc8ad1010a14e429886010bce2e942c184a909821014203840b10c621ec02080850a6616f429a854d074e0a445d9888f0f6a0d4c10b80af01811a1e04e88a88567065c5c982690566026232ac1f9160e14d42a68041042e1954061800f06a602442028bb28d07221417c89e28ce719cc17c86768cff07a433f426f82ce09ba33fc26b0ca119ee1c785508cef2894173809d0b4119ce04e88988b2313842c8466f801e079a335c4e907650ae615c8a908cd30b3c0278ad28ccb01045da452586d21492330c3ef068919760f681f311c9195e36581ab0dbd19560228217017519460cb81d28c9b0a4451746498c92233402288e48c93010401f89688123085c04846458bfa160a127c7e50fc6093a321cae70b0518fe02685d48bcb15742f283ca8c7b0fac1f088da89df07ac40644ed89da13ba30ec1f30c39181e0f986068c772e5404045ef83e617ba31bc2f5105104e609c8223052d17be0f785ee8bdb05442f68ba08c5f259c1f789868c5b0cc44ae4575887a15d2315c4e5076518a60a88ba08c3b07ac4f5460d83d626ca303c1eb13e117be0f589de8bd7090c52e45df950e078a280c2130a0114960a185248aeb010c2ba45d5841a08440da45d394d2059c4d545b784d62e4c00781128ab3027c2ac45b589c6117a2d4c25f0ec1169e52b85a585f622ca2d0ca7f05ae167650d88a28b33138422f458b827a0a6a2acc55914ae15642c5843703e6010c2ba80a510b1162e2ac81f30b16252a2acc2fb0ab20294459455985f6) (ReplayFast.packedGroup 6 0x131c03843398b7a0ea45e942ff83e615c216dc3cf163d0b0e020808085671264305841c855723cc0f98a30854b2c6c5ab85e100022c62136c3a504d90a7620281dc8527027c0304267874201ec0adc2d102b5097654381e68493157429e85ec848f2a24089421382a20cda108c0830a7214dc30085dd15d6113a0d9c0d70b262f2a0cfc49516b5060610c862703a105d63c981750f320a0c3cd417585120a143ce416f83e615d2097c495097904760858019106e156440f410b80b60bfa080c06b06820bba072c3330c29037e17d87a480ff028c00c407396de29f2023c047003101760528018808f028c3e54019854a1fe400c87ce806f014c2ea40198202006401b863f008e07cc406404783f213ba00cc1010032020c01b833302a214c429e809300020174005853508da15142b782450492042c0b7807f009e01fc026804b00e61e1c3ee881f100e20dc2068047017206ca03fc6910d1e2b4a01bc01902a2040406f87b68033040400c807f00ce1fb419980830a6214cc29e85bd006e024a03fc101004207cc3df863f09dd008603e80e480331fb400c8101023a008429885330a7a16f43db833300be037c01bcb37029e06042f4836280432b0431280830f4e1efc09781fb0f59006608080190a62008403d807f006e0104149863f100500863f98b830c7e1f9a00cc3330a7a006401081750126053c0cf4175820205d40cfc7ed0303083c10984ea82eb01a41228249041e05bc03d811d05860a4c3348137009a207c409883703f6000400587dd1026201c20680908043006429e81010666083c10987eb105a01ec08e82c3073e04dc3ed8125102200fc560814f03f614e429a8537012618042a6856900ba0024334881d102220b421d802101d62cf419c880280430acc0c040198a7a0ccc10782130032024c59b814f02ea053c010836302020ccc3f68069029e083c109807b024a19a4133838b07420d9422087e08043083c10987f304ba210a00cc19f106e000402e800b0af6040400c866900f607cc5b082030fe90066080833300321fa4410807b04ce153c3ec4019842208341238021081a0a7400c807b03761f9a14ec293009a201a010c02104ce01fc29a846d05560b6a123c47908de18fc20e419f80ba1fac03d866907e104063e580a1020105d63f5825d105504060ba853d033e091c19981010f76017c1c886168203091c3e5819f053a05d403b833308ee11bc11e82110492084c23d812d0266040427b850100ba019c02f87b10f4e1efc3d682d1006a015402987af06721eaa280c53d041e084c0498b37029e04941c583a10f7a206c42187e1087613a407686590b1d11ee12387ec853b04743d4817705f61fa20bac19f0f96091c2a485670bb214040ba829d0fe21eec09681330fbe2064076803b05f620840ef8ae306a6202c10b80c2853b1fb4237847b025a04cc14e85250ab60fac2c68365152a1eba2c6c3eb05f60d5c33587ac8a4b209417d87be8a0302843e5429d86e2077a0cfc7cb048e067c3f64247848e1f2c0a88333053a02b42808ba10abe0e4a280c50101421eea280c23705f60d4c0ef8820853b028414e43ad866617a214ec29d0fbe093c3d3429d82a20ccc02885250f760fac1c7829d0ace17640c183ad01d60d4c2804525906a093e19981510c2e14f42dd85e8848f0914124810b02de091c11e87cb0a4a163412785b501421efa2dac23705f60d4c0ef88248b1b08f4124820d042601440a080cf0142041a292c20f041a14940a282968ab71e9c17d87d88a4b0284199852502a2083c2ad87ad0c2e14fc2ae87890282044c05687d68ab707c43cf45538b762f4a292c26b10250a7629e855b0bd905d63f6811d848a09241078213023a05d414e4523840610f40f7856c881307bc2ba43f18c6e207a1c8cb37029e0d8a1b2c20f0426053c0a881570fd209744114363841e084c3f8825d107d0ce623c846f041a068410b81f7081a10743d042ff842208345a842a58ff2026c41d8111106d0a4e108821305a22c3a0cfc135033d099e16882110426012c587425d874204920cfc39f053905b6068826101a90446030816b033e04440b688fb066210dc04e826704ba18144528ad50bd222342de85bb17c214cc436840900fd0976133833104ba1814520427383f22e0c542858284cf02742ce416d8222067c0b5806111f610dc04e816d114e0a442de853304ce181445285c10b61099e04e816d0b42225a0b6c33104ba00e40b686050a4a29220b6c2fb0072149450f41478b1a2242088c19f02d60444302814704ce05b419884370c26053c4688351120d099e0b5811100d60d04177855300b2184c074838706ca08fe21582e2828f181404e8267047e051a133c273066209740cdc66114c904460b5819f02220274427816b033e044417d88f2822302740cd82670222051c2de85bb0a660a945f08be91722001c2f241478662051a088c267013a0a4c2de853317060a945c887af02222212149c3310a45099e17d826704e716f4299862484cf0cc415e419b84e60bfc0cd85bd0a662e0c2dd809d04ce001c0218ba5113a22141c8829310d5099e133819a85ff09cc0cd85bd0a660274152cb91010607ec445419b813a066a139c2fb0072099c326419f833e018451f419f833e1a1a136c0b504e60fc20cfc19f120904460a182ad04da)) (q (ReplayFast.packedGroup 6 0xc410a81930c82033c14d868909ea124427884cf052d0a6e10a80f50d0a026433a850705aa0b3c16984d90a1e0da4346829b14622aa4270849512e602e433c419381ea1a1404c8507059e00cc00f86a502e21a242498a3109c206ec18c89e681eb026433a85070a32147428986890cfa1a3427a8b8b150609fc24d849d0cbe19e433680f50c820fe40c9867c813319d4283831d05aa0b3c1698027062e00c41e185ab0d0a1474289867d0d1a0ed42588a83099200dc33c8099023e197c276811704f21274338866d0502264c49c80f502a219040c989b68b5719d41e1850705aa0b4c25785ab0cfa145434685b5806e13b424b45ab8cea0f0c3528641076a19e4018801f01a20b3c599866d017225c21e1c507063a0c3c167801f05a600c434483c30a321a141618b33092a08c21b9c2cf146108c6067837283ab0b3c168868313c1073e0ea8231039d168e32b81a703521c322cdc59b0f0214543b1459b8a36143c3b2459396661c422c6c51b0a3a1de22c3c5870ef214743b14237893608da2c5c77d0a1e1de22c4c5070e821cf428585170e8a142439945878a32146c3af45758d82143c3614385879a0e122b9c4b10992045a145c251051515c611c86ee8ab7154c36045498a921dd22a9c6af0a321af22a4c7730a321ce22a2c2f911410fb61f68a2707de26fa294c2cf11360b3c1688a2705f22872292c7090a2a1c4a283ca590a0e0b441678acd1445141e52c82cf05ea28d2282cb4b0e550dbe1db80c906dd0a0e14186d3050a1c0a141c28305021b2a124c3eb0491140603482ec89fb16ec27bc53d09d7080c5d344c787d218aa228c58914490ec60ef837706a6101422883b0892f132424884f284731c0428c86fc843b25440e8c09d116103c6129848f035608740e88587047214a407844038916069c10c862701f10eb61cc83c0873b01bc0c0439b835601bc27b431f93e626c44c789ed075a24ca18cc6630cda06ac3404181891e06ac0c04249866609241a242a7854e070c12b8b4285d70ccc31d42dd896a12cc1754025864a0e6c1ce8b0505ba0d9c18c831f15fa1094201802505dd120e21d81ed08950c26184844888bb04cc0bb40b383d602ca1e9c3d308b911de10181ed16a911be3218b0a8747283c0b5888f0746028447743a3942e283c0b5888f013a285449d8363886e0ccc0f982030ada0014000838916c10d2e04e888e82d72854241847713720e8c4b780ed08de284424b89dd007a0fac0b588ef05f628141bb81df093e0d4c1b8834b177e285c49d8bd300be0d8a1d1c4c708de284423b89b907d60d1417d8a0502d623bc1bb8477137211bc5088817102616ec29e809b1276017c1278093132a053c1d18b7c892f0bec502816b15c623ba23bc16b014623ba237c16b11de2de40b588ef05f62814302896f00aa026c49d804706ba26520b5c47713720bec502846f0c0a01f40108a1702d62852241c2f9141911de50a82fb140a11bc19a89dd170614c429e809f12762c8450b446f942211bc29985bd142e062450c446f80722fa450a40e189de0382236c43b03e22bda07ac25b090605ec07a8aaf15010a2e245828b04310b0e24a817081e301bc07840d9892e036214ec49704c608b20e8c48f03562f0c0e8418986620622122c353053908de1da836c841f10dc19e85b88217080c03fc04103d615b202ec05d105d011e0b28236806f00dc0238837041e01fc085420f806e20dc023820f03e61f12107c04703da20da085c1ed100900de023863f006e042c41b820f0f661e943d785590031083e10782fb03e61f1a107c1f30f91011e41b80471076026c04f811108d908362028582808f011c417411d965e2a1c59040df889617ec2bd8b0a808f0064051805d008e20dc41d811d041a160c301853b0586037c3e3420d80ba011c41d8837086e0064107820d023a10343e3882700822b4427e84d909c6162c407411d906e006408e855901bd011e023810b100d011e41d8837008e0b0c29985bd17a6010421b8ad108ee11bc122823d0a0a12f4275883c89fb20dc16185390a4e180458587d30b321f5208ec7c7023a1ffa27bc1c703010e265438bac856f0f5415b80e90a0e11d41c443ed87d20fb44dd44ef83e61832232c6210c3617c42e4841108ca0d62275c5170a1a1e8a070c0e111a513961df89c889a7070c2d4445b80c221e217fc33d086e0bfa1b4c369140e28521b4c4e509c628da0a9c399059e0ca403b861f06d2116c26686ac80c70ccc163815309fa018a07fc33b01fd0eb61998151012614f42dd83ac898f0cc450b4071807a01c2262c55d0afa16da239c9db04d6262a235c46b08e61072016c2510b560a042d1802c88a72e942a943a58c8a2f4a183c1ed161503be1a98b3880c7054419980ad07ce134c304830702a62afc2af8567098a0ac42298543030613fc59b80ef00c618d21d1c3a507462c12126c1ed0165090650a85ef03da238a083c241049a041a244cb3716de0a4223dc06900e90efe0bc83be88f302d42b942db81d20b6a236c0190fed069602281a4888301ec2cd42e3863e2bfa015c04f08360b8c00e802b15b103fe5b180ff0a622d721f8c33b0a7a163c0068b36873f0b24244435b86b614e41a9860117450e46034841b15b20d963bb8bd9061a2c32124c5bd049216ea1b1c5bd0b7e2b0c2a5852f0186) (ReplayFast.packedGroup 6 0xa6c28c858b0dc62aa41128720822f03d4042c0cf0132021408b81b702860a7208bc08501b2033c04c8507059e007c08b85190a2604dc3c086e705561e5409a860f0e4a1b040d38472826f141c1dc829502f5045e04280d9019e02642838137022e0ee40bdc49d156606d209bc2cf028a0aac37141178a0e0b3c518877909c6276c0f686e2810b0b3c0bd8085022e28c409b8779088e1b8a09bc08502f6101408b8099019e141c06c8587076e129416a82d30a32144c388878115521c941408299059e276c0d586c0822f141c06c80850132033c1dc81b509620eec0bd82d505a600dc27681170a3a1c3c0dd81ab026d06ee0da830f059e276c15d8281135e1c842f18278822f00dc28381b50962132408b847f0e121d7c37a86b50356134a0dac1b50eca144c3af41b58a3a14543be41378d6a147435e408581b2033c04c8507010a0ee409b81b5092e1ad428a86c2836b12bc06782d505a613b411e8a9a826f021404c80cf077205ec20280d90a0e0b3c09b85a30ffd04de24884af05aa0b3c16984ed022e125c26785250356276c140871b0a2a1c9a042c17b01b202143888251091e1b040d5842f0eea071c1fd84110be615e40e64085836a141c1678a3109c605ec22380d9019e02643658487059e0b1416881ab13c2276c1458143026e05142c289691316192447285f10aee02b40428411039e14c41fe8bb6836b05ec24380d90a0e146c06783a701320b3c51884db0d561ad42ba8205076e06f435886b3095a0d1c1ac85c70b9e14b42958407051505ee06c80cf0132141c0dd81b50ab605ec35c41bb85aa0b3c1dc81bb072e07563ac851d0ed106ee16a82d3095e05ec3ac85150b6a1dc20dac0d9019e0e9c04c8507036a1db4386851b0a1e122c3ac8771076e06f43a48755068e0d642e785a30a560a2a0dac0d904ae141c167817b146206d43bc870f09c608e420186e2836b141c06c85190e222ad437340d9819e141c18e830f05aa0b3c06c81b5080a10740bd84990942127c39e87410e060ef42858517146210ac113874509c61abc39c86190c421cc40e3824b0bea16bc21183a505f906d63578737036a1d041678a31006e0364067809905aa0b4c0dd823309da168c40041bb8132033c0da874107761cac24683b90e6603641d381bb0e0606ac10c81d50e79086616780d9036a1d0404c80cf07721ccc0dd87030356276c24884f3099e0a0c38b41bb8a0e12740db84f30e7a13242888744836b0b3c10c40d9813206d406c8737059e28c40dd8233852a0a5c3a040d9836a1cdc16780d90e82086614b8a30837700cc00f81ba81b306d406783a701320ee41dd873301b21caa0eac465044d036639b848d0342141c06c873d0a221d1423284c9044e13cc24e870281b31cdc24681a10066007c21781bb0e7203641fd80b70822172c11941b5819e026428381b503aa0ee424c84f30e6613243a2851108621cf20eac5070e820b3c51884e3140906d604c850702761d0435781a1059e28c407a842b09be1cf439c81c70b5104ee14a827a819f0264019801f019e04ec3a084f5052a06d409d874109ea1b4c14a8703059e0acc1558737035a075209dc2cf0a0e04ec13f821902f61cdc35781a90da50866283813b0432141c39e85170e66142c3a282cf14620a5c39b842b04961ce214bc4470da5092e16782d305a2107c17484330e5e11ac125413b8a0e086416a8033003e0b4c16880f50e7a129c28584810a2e1d1439981b90aa61064215825f15521ce438b81c705d21cbc1e682b70c621a640d9864a819f026409d80ce84ff27a427089e684330b3c1688a2109c228720dec2d305a20e1209dc1bd043205ec28382cf146213844f3827f0276111c2d186b884ff0b3c4f3817b0d522ccc2d142198a0e146416786e3146213840f689e6837b0b3c283851901ea1b8c51884e10a5207cc05088f4819f06f404c84f500660a5413f80cf0a0e0b3c00f81b50566086415583170066007c0da82cf0d561ae40d6829713d10c5e2d181d58142075210cc6e30d961aa412d84850b4608642c286c70aee03e20dec0cf037a026214dc6e70a0e1de4289878105aa00cc00f82d3037206d42508aa90e4a08960eb8570837b141c2c6876303220fe20d3c2d5059e069c0d487110eda128420e4193892a0db20bdc2d5059e05ea067c0cf01eb00cc00f8b8e819f033c373809905aa0b3c09d80f502f7124c20e413b859e06dc14e813f055503d6067876d0dce026428382cf0e220a240d689e9052e276a067c0990a0e0b3c019801f05a613d424884f1099e0a540678193037a03d409d870d0dbe1a9415586b90ca604fc0d3837512d202e43a4413b852a00cc00f8491032606f416782d1044a1b2c3528a310556110c32386ab026604ec2d1898b135e27844f389e302f60cb41a84225852a00cc00f8491032606f413f82cf04a2123c1b982970d9e1aa42d189e7043210ec2c0844d0b2a17fc11285dd17350a5e16782d1055606b4099813b13c2262c4f389af071e15442ec809b0a7a084c498419385aa0b3c13d841c81eb124427884c9013213d414a87130dd600cc25b8507059e007c28f86391462176c5c786c30cba069c099898b1736279a067c49109e200cc27a84c90a0e0b3c00f85150dd628c45c7865d02760fb204cc0f50d0a0264599866c813303d43428099003e)))) (q (q (q (ReplayFast.packedGroup 6 0x45e17c888a80e7026c0ea406181fa03ec03081171186241c48683eb00e507360e682450cd5045e07d8ae303d2045c1f581f500e701cc5e9420585f221aa0fac0a105ea15120f4c0a103ab0bd417c885680c3026c030890c839b13a418481be81fb03f407d81d5039907760f683a483ab24344748477121a02e446141cd81fa242a0e4c0ed042e269c0e1c1350f0506de0db889e832307c40c840fd839207340e18477014203f20e7c57b0bf62d9c2c141cd85f2028445941c981420be445841c792a2018453641c385f202840e0c8b300c2216a0dec2f511e506ee22e83a2836b10ec0f881b482e305c42f441b7813a24fa0c8c21302a206420dac4e900aa0c9c0ef82e106a6101457d866a836710fc0ce41a7825a02d423c81a6825f0284483411785ea28b2015c561005503ee08b80fb025e273449481ad86c6273a0d5c3e904f906a625984af0865007e00f84cc834f007c220419d803e0c8a01ac01f0069064e21b804103f22e0c56885310a660ce41cf41898b3217f40c44191898a14fa0c0c1e9161504be09788d682f70d9c20b81dc82e729f4562846c825f028409741718b7a04ee561846c826f08ec185412f822e21ea095c1e90221045e17c89c48223080c1c48b0a81f7027422d888081f306e400e819d094611f207ac01f016a016401a40f38412082c29040c38a9a0df205fc16b111d02de1c78aba81330d4c5ec40038186000c05f40919532031a019cb250425007e00f8032810b027449e4031813a2542013c9cd01da260a00fc031003e009c1688172806300c40428265058612f40428491092603e2042c0b7010a024424c85070222026427a813b01e50266042809101320ee428380f38d1a1a1428986748133021404c40b7810a02dc04cc0990a0d02de05b80fb010a024205bc507010a04dc08b85130a09021601b8171010a15cc07a812f022e141405b8679032203ca05bc17b093a0b6409580b7045105ee24e817b05b21c1414486d682f704ac14486de82e701d42d04171806e05c4097808482e305c401b873705b21cac07a808482e300dc28385870ae603d424c81d505b21d1c28e874c825f12642b94117822e1d32095c499093a1c32088c2d5059e107207dc2cf05a608da07ac49b0ae5033e1d4858e810b02140188740812300c40678780804305e40104045808a0242078c4151659037620d8a0a81b30d3c1e9403189b200c2057c20b015d00860448020812307d404840d786260b8a069c03b02e5031e1988660817305e408840b78b461ae435581ad0d5100c6067808500660b541698745016e1c0c0188431085e02e439b87390c96094c16c872b092a2aa438b86af050e071c1ce4031810a031c283873d0a2e1ccc01883f6818f0214283873d0a2e1ccc05b87030916033c3a283d10d32031c32580850e7a09540698717010a1cf4253817b0365034e04280cf056a1d12063c085019e1d14283873d0a2e1ccc1e6872f07a21a6406e83c5016e1c0c12a82cf01f60dbc2e8872a816f02142838b330e7a120428b87330cea021406380b70e55031e16782d3019a0edc06c40b7810a1cf428380cf0e8a00cc16a82d305b21cdc2508aa90ab61c5c0b880b70c96031c130822d034216a205bc5070ab605c4042873d04be129c0d985890d3100c6042831d061e05e406b812f0e6602e405b83c1166600c205bc08501ae10c439b803301a603d405b40d3810a035c0978733017205e4381812b006102e6218873700660b0c05bc2d90e5500c6381801f0062192c05b872b01a60eac05c897e816f10c439b82cf05a612541ba80b70d5e01bc078412b810a035c09784310e6e121c0678745085e1ce418e830f077a04f409582c304f2192c38b82530d5e0a1c1cd40d7810a035c28385170e6604be0c880fb810a19d206bc0850e79033e06780850a0e035c285873c81af02143a040cf89f602140198507019e04bc395843116950216019850701ae13ec28780cf010a04bc21880f98e9e0b643b640d78a0e03ec06b87810ef2156c2b886e704b6060407c81a1034d060612d85790c4612ec16a82d308fe075c554872482e3070c2b840fb886203ea097c2cf003e0b4c01882c3092a04bc0c98263046103ee06b8781085e1dd43b6803305aa0b4c36082d90e9e125455487250586196c12c806f0b26071c140818081eb125413180cd01ea08b206bc1ab0066035c07d81b50a1210c409bc77105b21d4207dc5070a360b442cd86f5056e1d4c35a8257038610bc218875b0eb204dc17482c317aa193c2fc857901f5035e0d585070a3605c437a869f0d6a141c2cd82d505a610bc3ad84ab026e0b0c24a864f1552035c037871b040e0a9a0b8c1ab036a05c4218828d006610bc0d486f90d72095c2018b330e1906a6243844705b206a20dac2cf05a612540c983c306d906a637886b10e96095c0e181a907f6103a0b8c1710355064e16782d3076e064a0b8c033003e009c0b882d10b4105c603a82c302e21b5c24982d90dbd06ae2838519010a06ac15a87208357141c28c85070ae2075c371417b8382141c16a82d1085215240e48570826f00cc3a3843105b21d6208bc2d90ed103662518374819f166c3a287410a1a1cca04cc1b515f102162c585190a261e02019c08504f60214019801f013212840dc40998a0e045c04c80cf01b204dc04282d505a6) (ReplayFast.packedGroup 6 0x57c49e413780be04460f6811082530e341f840e583e204da015c8f3113200ac0728a3313ca047449e40e58056068450d803907d628cc04889e5005b189429b85690a72149c2b7803903d6065c3288613029e061454a818300de1a8401681ae811f137404782cd059611a2015c0e5025223cc0158898824b10dc56a402b805628cc02bc1610c4900ae01c81a107d600ac198827c8057068402b86250a6e17741d3832b14360fac0358a0914762f440928a39005609bc0c78266825323cc09c81291465052601c824302d504e60448a33034202e40db83eb066200e413e40e581ca04e40bc80a701ca04e40a488f9017223da0a4c0e50272052405c8bbc8293228411186250a72180400e8405147610ec0f9844a82730e9c0a4813911a905260a48213124e270c1b189c084270e9c09cc2af0272133c2aa84f08293052404f88768293088c01c8215013e00744e0840503e6151a072c8f301ca28cc0a48861007202444bc41498662153a072c8f301ca084c1988149013e04a20a4c3a7138225944c4814903e62c1c1c7866716ca14c2109c213042b027c4e1421392ee00fc51d894103e604c451e40e581ca04a40d0c09f137904a609481a112ea0d8c48e41a195820586298853d164224f2094c85706c6227a072c9bd013e04a44bb81a112820ccc56085310a7a00fc51d88a1128207cc0d580e50f2e05843c6405b867e2b5c034805a841b008447e41db865e076a105c4f504da13c2104c0211285081e0108a4083eb008452241db866618b2032c33b07c60e345e880650bb210dc1f8406582ae0e345e885d90bc214f42eb83f10ad62cdc0aa8097079610e40c2806509fe0ac415c400787ce0cbc0ae827d03d2111400341d589660bc20e8c0ed12e104964cd8125141106960108a42800f001c0d240e7804223ea06ac0e7097e03520dfca9f037d070625c88a880eb076c03a41bd867a2d4a0dcc15109d5066e02180908327026c486418b86020dea095c05f025505ce17d884e82bf017c1018bac81eb01ec07a406387ce018a093c33106a9043608680c503e903fe1bc80fe823f12d415440db816a057c08f40c381da017c59f4099959e0f84272408587d61182033c3eb11ad01861f5894c8097012c015405b8096072c015404587c20e345778bdc8067085c3328045018614d2015c07b016a00d2010c2f9006600840158335115a016c0338033005600840308343074605cc45940618056019c030832d0592021429c85310a6618042de80db019e2f7a02dc021005600cc19a806700b60cb41648099115a106c1a182e1111e216c0e08311024e0c2c4384099804200ac0198335115a00ac0338061010a14e429885330c0216f40338061065a0b2404c808081b7219c04cc0cf17a50216431803f17d1019e01588b080670be4015818a8063027c42d402b80c20084015803300ce0d0c0188235074500c6033802105ce029407d803306860cd40158061065a14cc2de8661074600c4532406785ce0214033407383e6057202ec363146500ce17380670042021420d856115b203ac00e8215009a06e40ca80db057e140c5ec84a306a606a4039805d0056018419681f31526020c01982690a6214d4299853d0a9a16f419b80030cc2053c2b28962810b018401582f5065a07cc17b808280e7008404e802b00c20cb4039841b17b2158400e835315b2085407581f3010614d4299854d0b7a000c330892080e70bd40424031846a14dc2ee81fb07d60262015c073006200841a1841b005500c653680610062260c5458ac080e70bd45184067814a03ea030c06100420cd403981bc80c3019c173817900c10586100822a824b0e3c0df406785ce03ec03982f900cd043600d8bb881fb214404e88c881e707544444081916602744a9402185f20b9c01080fd00e6019e052884e80430bd4010806713ee2dcc19685330b7a19844fd406780420b9c07d82f9014a221a010c02101e6019c0408041065a081204cc4e90cd602641084081808207ac19680810a6616f40cd406783d60b9c07d82f91792010404085310a7a0cdc0a785390a4e019c19682c9014a065c21d85211726163c0548269021a0e2c092887082630fa417540f380420be4079813103a202740c988b28263027445640f392a225340c98952815f027c07d402183d603cc17380fb040e082402080810a6214f419b814f166a008403382070a6616f429c8601065a0b240b088b30f7222c44388131015e218a0b0c161080a082c53680c714dd082e330858314e1082602080810a72180410482f903810826036809d02c208741068952840f010404085330b7a0cb415e40f3840e07ac17c820900ce010416480810a6214f419b8605014a1ee44588863116602be02080810a6616f429a854d0a6203cc29c86010a760e9c1078bd3078e02ba104c2f9014a062a103c2f9013e155a0d2c5b1051d02be5d2858308be1304203840b040e02bc0d2420786921732102c3eb04f907d62518370819f10ec0678aa4822f0f941754099880a0262039c2e7022e08140fa80a3014201ca102cae303eb0b9c051807d01f907a61c683e1075e2f720eac09d126d071e1a58854832304fc0bb411780fa0b9c051806080e707f402980fb04360d740e3807305ea08140c88116838f03ec50a81c705f222ec439886514fa09ac0a880ad048d)) (q (ReplayFast.packedGroup 6 0xddc202817b00aa1e54571822f086e01141d18933129e07dc172404580be1224509898113ea011c0e44029814600a201cc0230072298c4a683bf17a616ec29e815914bd00e605189c8804700dc19f805500ee0ddc0ef82dd080a00e40bc80450f2a054c1cc8361171a2c1426584d509a2008c1d1805703e20cc419f8583074a17ec1ef83ef0a7a2b940a7861712a9015e4d58985008e254a022cae314c6253409b89f28073028c57180288047077c193813505e60eb45bd82db00462eea014c9cf125204dc4d8402586fe23ba00fc01f004a28cc04f8a31017226f2012c01f1466015c479401f8052007c04f8024805700844bd402581f607d401080b91485007e0148013003e027c4858a6d007227340488a6e803f00ac01b801f020210941a08079055a00945c68bbf087e11d41c380e90c25007e01b809f068201e41568025171a10d40808425083e2efc3028335064a0f1421f801f008a00e404281f315ba14d42a689cf130a03b430983cf0ba603bc1de408580720cc405c80e115a22b7429c85330bce16f422a8bd30a1a2742022c90d0172235a015ca6114c602e456d4029802600a40158209034a008405b802100be240c088833511cd00ae1068021149a25141b18a4a80530214009802912a2004c0428029017e00ac5368335015d00ae014803700560ccc0788044805302fc014894d066a254c053832507e610dc01c893303f22e0c568853909b2149c5648199027a248c33f893a805302fc01b8099014e0d8c1cc833f07e60f5c192805f066607cc56e85310a7a024c0a78ae507b20e04014819d09a22c1421f82e1084a2e1204cc099017d00ae01580bf9186242c05f8906810b021407381a50412008405bc363148902160098037010a031405b80cd129e076c19a893312aa2e0c1f28b94819b031405b80cd06c629a2066c36300720cd453889f903f2045a062c0b7118602fe4868335019d02de483894d01330d8c531408f896a0752022c045142900ae4a6802b14c50216042808f064a242c06e816b14d9023e53b891312b2047407889fc810b076c50a8045064a242c06e85ef15ba14e429389f714da06044a8404594ee244c4ac80390a4500ae08e89f28027004c015804480fb139c047406582720192016c53d0059011601088a28057004c0158045013600ac00980451166027c458806f817221ea022c8b300de0114051845d10f6216c1248870808b01bc1988045014601f40428099068a16f42ed8ac3039902660e38875049221a2042c85d10fe0924439404580de01141d38327067e0e840d3837703be104c0c7404581460cc40ef8353010a0e9c1a285bd0bb6011443a814702f9011602283b309d222da016c157005a04a2037c06f109d01f61f5887a80df22c4035c36310b50166444802f887a042a016c18d174d004e015813101ee026c015813101ee01f401b802f00fa03dc04f82e7002603dc02c83eb006e01f407b8059074e00b202cc09f139900b64858039012203c401640138172004c46b402d805a27da017c02f0172027c05f812511ad00be01780590c26053c4858983016e26a202cc09f02060e9c0a6861302ce02641fa80270f0900be04f806b055a01e41d38059019a052c0808bbf142a01bc3098275005e00d411f80c502e900be1ea80d9084a016401781cb01a20374584831309ea135a037cbbf01320fd423185ad0f1e01bc3c240d181a205b408380e2819b027c03580f501aa04040e5817f0836033400e40d580d603d402c82ad15be04045df842703960ffc23180d504420dac0b180da81ef03dc09581490146117449483310bd216f42ed83eb124605945bb414981ee04ac4a88331014624a41f585e90b7a176c56181cd127504ae07b832700ee01f41bb81df082e104c1a9812b014611740c88045074e04241b88149087e0d340ad41499396093c4d3412b8256028c0ef835306ee101419380dd074e06140af81490662062a0afc3770826077c193815f031f2d641334185886e0e9c04c8bd30b7a2b0c22484e9008a284a0afc055064e04b4043414980be0e9c4c4838f13720c7c23381f7076104ee5e98aed0cd504ae1938077014604ac0c8837703be105c209835300be0e9c4e6810906e22d5c1a68a67067e06ca095ca15064e037409589f681ef03dc0c281491186057c09d80be82bf14fc0af4185921603dc4a88039066210f4101856d03de02fa07bc18500fa00dc17383a7002603c446180cf80be04444744013886e0cc401c81f317d22b440c485390a6214cc27384dd0c02179c29385bd095207641a28bdd019e004c16682cb03c2074c2cf85b303fe18d42fb80f7084211520c2c07d006e0e9c078890b02d72544057c11d13ed01f60b5829300fa026c47d407d834a01f405c80ae82d706140108943066205ac07d818b8bd216ec29e815e830b06940108363128505ae01080a311f504c6098819314da00e40b58a70827313840f44131805604e44a9890d14da00e40988a7081e3037418980f1083606a40bf830d068600742b0810905da128c579413183e604c20b8c1fb037d05ae1f484e1031606aa09cc0a30272254c12789ce827329b44d581bb03e213a421d813906ee077c2028353089e17fc2ee84c713a104e61f581b48057226401580a3027105861988170827300ac519809b137a0cc42f485bb0a7a) (ReplayFast.packedGroup 6 0x4c04e89fd005e256201ac12f0025008e00f8039004600d201bc02f136500d600f800b1399008e19880230026027400f800b0a9e0814020801312da016c49b82491321008e00f8013014200a419f809d00160cc40098ad7083e0d142e185e7118e10f401a401f814a004a005c0230026007c023800b072227fa005c01f0046011c53a89d50056256c0ab83e71082004c05089151072076c034806d170607e429885370a7a15a40aa8b37174e002c56c80eb006e061c20282a70361011e00f80130142008c015806900962cf401b8405008e01541b1892a80ab10dc02a81f305c901561b189568097015400f80230056004c0348ad9006e1014139804a80ab007c00980a1004600ac023c91111b22314018c15709fa0a4200fc0130056008c00f83911072076c00980690062009c49789d70ffa26d41f0838d170605c4298860915b200dc2028b830a72149c300853103f210ec0cb807f17262d94227820100f900c600980a1008e237a00fc023003e0e44009401f805600c401384ef003d011e1f581db002601a403680a115b2246407e80eb02ae060c2b483928063008c018804680a702840704047802601a40508ad911b600dc5ee84050b7a2b0c2c888e0806300ac01181db0bd216f42be8ac3002601a40508ad9006200dc2028591016100de03483648063004c0508189006d008e0188a630062273c011802783e6020c29985bd07d60d141808303004d008e0098023121a00c602380310056014c0fc80390095014e015801f008d012e1b18934808f00c4198843700260cfc56b841f004600ac01488c5008b2f4c2e185e7006b080c22b4031806a00c4015801f007213ba00fc01f01562f4a00fc363003d00d6018833100e500c60098023006200e407080350073004c0348019167a106c034833f05da0e04047804f17b203e400e80cb021100d60188331086e004c19f8ad7083e008c0148bd30b86179c22a84fb08ae17142b585bd158601a417683810056013c0e5803900f60e84025803501620fe42c883db080a053c08c811b17b20b041af8075053e090201cc43706622f4c2dd803903ae29ea01cc203117900c6198843700260cfc56b841f004600a45e985c30bce115422b82b1078a06242de8ac308be022c3198597074a10145ec835309d213742be85db00562ddc1388031006f232c58588ea80631ddc18a8bd900d20cfc1768381009e043401a819503c900ae04e80128053019c48340278026013c1ad8082804701a419f82ed07020ddc0ef849f06e22b640648176803f01844944017833e10ca009c013003e22cc01880390046009c01481fd028a005c3ca801b09f2053c00f885b003e0934443401780aa005c02280270052086c00f804710e1005e2d08027003e00a40298399008a008c3ca8017028a07f41948039006e01dc047833f10e2221c17682ef033a05442068381084a035c1e7842b0f1500a600f88ad008a009c011802b026600e421b8029003e0cc4163887b07d617a422985bd0b760e2c2be853d040613ac5d6814f0016100409040458062007c42d4039803e22c2018c09b004f00a400f8013008a016442740238062009c1948039026a2bc400f801300ae071c44a8883040628541e4840d0af6008a02bc09b065204d457888b1110e07dc20685a708de216a013c029003e004c4478045004d011e43188af0f6a1ee40314039803e00a40238871111e026c43d826b10b6054401c88b2808f004c00f8029008e015a02cc2d7177a01ac459405780ae21d4434884d10aa22545c8815109ee14c202bc057108e2124428884504d6054401c4057972214c429e80570b4e216c0dc887080af214c204888080ab007c029c02910f5011e014801f00260116458806f0b4d00c600f88ad008a00a400f809b10f600c40ed8047117622543e187c11172019442f40478bd216ec02381c7005a284a023c053005a058445b40318026169401b8013003e00a4018804510f601541d182d700ae0d5c0238bbc80af0584432405587422dfc216816904ee2dfc09680b500a20b5c2388aa301a1014e0b0885c808f0fac09d4045803e22b402283a30026007c013c027109d0116014801f008a21d444a80b914290116009801f011200a443d804501720872022c3eb10a222ec5c881fb09d214dc10885dd054500e621e820309d614fc2ae857d0cde044a018c0130057007c01482d7058e169c438887b177a049c45640298146004c16b8bbd0ab205ca013c8b30812216a011c5fb0905007e17d80138026007c44c40138046004c00f88ad1162026c459805506ba1e5421b83a310b621c40f8820304d6073c0f14023803e008c458803110b601bc4594023803e004c456802311660ccc427833500b1008e00f884f06c622ca00fc01f0136007c0098023004e00842ce4027840e00844a180a301f60154302835d00560084023899c8047007c0098023146228b4014893d0666028c4de81d1004e014c0fe835d12e228144cc803b02a22d4c056853f0a86152c2ae856901760304089402986520504578893d004f017c519811113c9008e0118a6112a2028c0148605020601543ca80a315c605ec50a8027045e260c4fb8047042e070c4d4402981462732011c023007201543ca80a315c605ec302822f020600a402280550f2a0e8c02b89f9130a04d40768bc0808b))) (q (q (ReplayFast.packedGroup 5 0x4e003801f1399002e00980a1000e242a000c007000228c2003c0070032005c0218013013a002c009806d01022fa429985bd018e255200cc013000e005c2ac809d001624a200bc00b0026027400c400b800e0ccc00580430ab206b40b7802117d1002e003800100b9001e00980a1002602740058007118600c4486400b803e235a003c909002e004c003801f013a002c014832111860cfc1998ad7121a107c21b80448033000449e400b8026002c00c80490f29006600580230026013400f801901ce01a419f811f08f6140456b8381070610942768025020a050c11182a0804b10ac10f4023921a007c00388e9081a235c48783ef03b9002e00980a1121a004c04e83a3118607c4101800b0bf60094487400b8a7a15ec2618bac800f23cc000c001066a004c003806d0102002c003801f066629b44e789f91706008629985bd0cc229c2005c0010026013c003800b0f2a2432005c0130142000419a80070026000419287770c0a101448683a30026013c000832505be0d4c0038985000e00fc01989f8800f004c00080a1014a001c009809d06620cd4005892d136600bc46e400b80260c9419a8777080a0274005827306c62492005c43700260cd41928777080a027445f88d301be004c19a8052800f00040098335013a0cc4003800b12a200bc4fb400b80260c943bb84050c0a09cc580896a800f004c00080a112160e540098325066a1ddc202808d07490006015800b040e002c000801f01f50006000800b03e900060058001002e00840038a4f129200b42dd8bdc800f008c0108947000e2302011c3eb17a616ec010802d06c623fa000c001002f028400940018016008401180011292009c460400186620fac1a285bb0a7a005c10280010afd005e009841b0eee0c44186817f06a60cc41f583450b7614f42e185e70b7a176c0108901086e19ac10184eb08ae1164476814f083e13ec1a1801707b9008e19883eb068a16f42be8021006a230401188e6806b18740ae4023840600bc1e489008017007c005803713a600d401b8023003e002c53b8013013a25645398157072202cc4fe4035806a00de011801f001600e401b89d900260274034895f14f20a941a9810f061a03fc1764037808200e4009809d0046076c00f800b002602744968391006d010601c8013013a008c0ed801f001601b41c8804701e6010410240478026008c1c88039013a076c00f800b0bd208142dd8041005a280201cc0130142243400980a1003e002c46e80230026028400f863d0016004c04e8069122e231c01681570ace2b6407581828047007c0058a6d0046007c01c4023804600d400f800b0662) (ReplayFast.packedGroup 4 0x4401480370062017c163843d0035007600683a3027e088c1d3801d00820a82006c00d005600d410181f10f21004601580090071003601a802b025a0cf4072803880130024006833d002200261c78437067a006c10780090ac618a2008c0111629003e01d80ed000715f42a58003017a010c054800f03ce09a4142803d0245008e0228022800b00d4002802a8087152c2be8b5f0179007e00f802b006a027c005809b0171010624c820a800b080c17f81f3000a0714041403d82660e8a00dcb6b0a7e2db200bc33d0081005600b80070142008c00a8039043604d40118179020600fc016803d0f2a006c02384f8807b04d41d1804317810056010805f02a206f429f85410a5e086c2ae854b004200f401f802d00e202b40698abd03460c1400a4047829e04d4022826906ba006c5bd4045867a10f4101819704ba025a021c329045e1274251831a8083080c54e830680030004228403f8002070201cc001133d00de00088aa806b000452a40338002294a018c001145500be0008a24805b00044be402b8002295a014c0011345009e000898c804b00044374023800227b2010c0011151007e000894a803310dc19e820303e209ac2ef8094802f00044e380a3000d004e0008a50801700044e34007920a00060058013000e0004536819b14dd)) (q (ReplayFast.packedGroup 3 0x7f41d180050056000c00a8329006a02845788021026a017c00c803880030004001c005000d0006051800b000600ac19e80a100020e3c0568151022a157c2a186170041000600080388007002401640018012002c00080a1001d0006005800900560cf41d38003005a00bc0008203087a0b1c00680a10041000e004802d0742002c015833d040610f40508021007e017c01d80950a7e0594001400f805a00cc0618020801b017c04a853f0c22003a004c02b00a200341d1813f010e0284188800b0022002405a812316fa09a40a78022801300ac01a8009004e009402f80168023002c00683a301420644015833d003a) (ReplayFast.packedGroup 0 0xf8001002600140158003002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16997 : (runProg 6 (evenMask 217) (s16997,get4 s16997 0) p16997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3911 := (m.poolC true [19] [4, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h14 h21 h24 h36 h38 h44 h72 h85 h88 h108 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u116 (R u88 Z2892 88) 116) 120)
  have u118 := (R u120 (R u116 (R u88 Z2898 88) 116) 120)
  have u128 := (R u120 (R u116 (R u88 Z2903 88) 116) 120)
  have u104 := (R u120 (R u116 (R u88 Z2904 88) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s16997 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6364,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1162 21),(R Z7558 u118 118),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u121 Z2532 121),Z3816⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z6791 u119 119),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,Z1501,(R u57 Z2947 57),(R Z4168 u14 14)⟩,⟨⟨Z612,(R Z7006 u118 118),Z612,Z612⟩,(R u37 Z1879 37),Z3234,(R Z4416 u87 87)⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R (R Z7273 u44 44) u108 108),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,Z2207,Z3563,Z4732⟩⟩,⟨⟨⟨(R u65 Z24 65),Z6546,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1347,(R Z7738 u118 118),Z1347,Z1347⟩,(R Z2618 u52 52),Z3862⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z6846 u119 119),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,(R (R Z1552 u86 86) u96 96),(R u121 Z2981 121),Z4242⟩,⟨⟨Z668,(R Z7052 u128 128),Z668,Z668⟩,(R u101 Z1902 101),Z3317,Z4504⟩,⟨⟨Z883,(R Z7371 u104 104),Z883,Z883⟩,(R u101 Z2317 101),Z3614,(R Z5437 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6667 u119 119),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1380 91),(R (R Z7776 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2758,(R Z4052 u14 14)⟩,⟨⟨(R Z484 u14 14),Z6892,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1629,(R u57 Z3111 57),(R Z4308 u84 84)⟩,⟨⟨Z715,(R Z7135 u119 119),Z715,Z715⟩,(R u101 Z1997 101),Z3385,(R Z4548 u96 96)⟩,⟨⟨Z936,(R Z7450 u118 118),Z936,Z936⟩,Z2379,Z3692,(R Z6021 u119 119)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6754,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1423 91),(R (R (R Z7820 u44 44) u108 108) u118 118),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u57 Z2921 57),(R (R Z4126 u14 14) u84 84)⟩,⟨⟨(R u91 Z544 91),(R Z6945 u128 128),(R u91 Z544 91),(R u91 Z544 91)⟩,(R Z1761 u100 100),Z3172,(R Z4358 u86 86)⟩,⟨⟨Z760,(R (R Z7181 u44 44) u108 108),Z760,Z760⟩,Z2148,Z3447,Z4666⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z7522,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,Z2437,Z3749,Z6214⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6375 u44 44) u108 108),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z7695 u119 119),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2551,Z3830⟩,⟨⟨Z300,(R Z6803 u118 118),Z300,Z300⟩,Z1511,(R u57 Z2952 57),(R Z4184 u14 14)⟩,⟨⟨(R Z617 u108 108),(R (R Z7017 u44 44) u108 108),(R Z617 u108 108),(R Z617 u108 108)⟩,(R u37 Z1885 37),(R (R Z3262 u119 119) u128 128),Z4444⟩,⟨⟨(R u72 Z805 72),(R (R Z7300 u44 44) u108 108),(R u72 Z805 72),(R u72 Z805 72)⟩,Z2222,Z3570,(R Z5061 u14 14)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z6574 u44 44) u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1355,(R Z7743 u104 104),Z1355,Z1355⟩,(R Z2646 u119 119),Z3873⟩,⟨⟨Z406,(R (R (R Z6856 u44 44) u104 104) u108 108),Z406,Z406⟩,(R u27 Z1559 27),(R u57 (R u27 Z3012 27) 57),(R (R Z4256 u84 84) u86 86)⟩,⟨⟨Z700,(R (R Z7075 u44 44) u108 108),Z700,Z700⟩,(R u101 Z1940 101),Z3337,(R Z4518 u96 96)⟩,⟨⟨Z896,(R (R (R Z7380 u44 44) u108 108) u118 118),Z896,Z896⟩,Z2332,Z3619,Z5966⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1385 91),Z7782,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R Z2774 u38 38) u56 56),(R Z4078 u96 96)⟩,⟨⟨Z498,(R Z6899 u119 119),Z498,Z498⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z3132 121),(R Z4318 u86 86)⟩,⟨⟨Z719,(R Z7142 u118 118),Z719,Z719⟩,(R u57 Z2070 57),Z3412,Z4600⟩,⟨⟨(R u27 Z954 27),(R (R Z7468 u44 44) u108 108),(R u27 Z954 27),(R u27 Z954 27)⟩,Z2404,Z3708,(R Z6070 u104 104)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6768,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1447,(R (R (R Z7825 u44 44) u108 108) u119 119),Z1447,Z1447⟩,(R u57 Z2929 57),(R (R Z4134 u14 14) u87 87)⟩,⟨⟨(R u91 Z557 91),(R (R Z6952 u44 44) u108 108),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u36 Z1773 36),Z3178,(R Z4366 u86 86)⟩,⟨⟨Z766,Z7205,Z766,Z766⟩,Z2161,Z3472,Z4684⟩,⟨⟨(R u21 Z1100 21),(R Z7528 u118 118),(R u21 Z1100 21),(R u21 Z1100 21)⟩,Z2449,Z3757,Z6254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6498,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7712 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R Z2565 u52 52),Z3839⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z6833,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,Z1532,(R u121 Z2973 121),(R Z4196 u86 86)⟩,⟨⟨Z637,Z7022,Z637,Z637⟩,(R u101 Z1891 101),Z3270,Z4464⟩,⟨⟨(R u72 Z818 72),(R Z7317 u118 118),(R u72 Z818 72),(R u72 Z818 72)⟩,(R u37 Z2291 37),Z3578,(R (R (R Z5088 u14 14) u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6618 u104 104) u118 118),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1364 27),(R (R (R Z7751 u44 44) u108 108) u118 118),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u120 (R u116 Z2684 116) 120),Z3881⟩,⟨⟨(R u1 Z417 1),(R (R (R Z6866 u44 44) u108 108) u118 118),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u27 Z1571 27),(R u121 (R u91 Z3038 91) 121),(R Z4280 u84 84)⟩,⟨⟨Z704,Z7085,Z704,Z704⟩,(R u37 Z1961 37),Z3372,(R Z4526 u96 96)⟩,⟨⟨Z906,(R (R Z7404 u44 44) u108 108),Z906,Z906⟩,(R (R Z2354 u14 14) u38 38),Z3661,Z5994⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6729 u119 119),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z1395 27),(R (R (R Z7797 u44 44) u104 104) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R Z2779 u38 38) u56 56),Z4098⟩,⟨⟨Z507,(R (R Z6925 u44 44) u108 108),Z507,Z507⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z3142 121),(R (R Z4326 u86 86) u96 96)⟩,⟨⟨Z726,(R (R (R Z7155 u44 44) u108 108) u118 118),Z726,Z726⟩,(R u121 Z2106 121),Z3432,Z4620⟩,⟨⟨(R Z1013 u52 52),(R (R (R Z7473 u44 44) u108 108) u128 128),(R Z1013 u52 52),(R Z1013 u52 52)⟩,Z2418,Z3716,(R (R Z6143 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z6772 u44 44) u108 108),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1470,(R (R (R (R Z7832 u44 44) u108 108) u119 119) u128 128),Z1470,Z1470⟩,(R u121 Z2935 121),(R Z4144 u14 14)⟩,⟨⟨Z586,(R Z6993 u104 104),Z586,Z586⟩,(R Z1815 u100 100),(R (R Z3205 u118 118) u128 128),(R Z4388 u87 87)⟩,⟨⟨Z772,(R (R Z7250 u44 44) u108 108),Z772,Z772⟩,(R Z2166 u108 108),Z3508,Z4692⟩,⟨⟨(R u21 Z1104 21),(R (R Z7543 u104 104) u118 118),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R Z2460 u44 44),Z3780,Z6270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6510,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1329,(R (R (R Z7717 u44 44) u108 108) u128 128),Z1329,Z1329⟩,(R u116 Z2582 116),Z3858⟩,⟨⟨(R Z352 u87 87),(R (R Z6841 u44 44) u108 108),(R Z352 u87 87),(R Z352 u87 87)⟩,(R (R Z1548 u86 86) u96 96),(R u121 Z2977 121),(R Z4212 u96 96)⟩,⟨⟨Z645,(R Z7029 u119 119),Z645,Z645⟩,(R u101 Z1895 101),Z3277,Z4486⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z7355 u44 44) u108 108),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u101 Z2304 101),Z3593,(R Z5115 u14 14)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z6645 u44 44) u108 108) u119 119),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z1374 27),(R Z7761 u119 119),(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R u37 Z2708 37),Z3888⟩,⟨⟨Z475,(R Z6876 u119 119),Z475,Z475⟩,Z1618,(R Z3074 u52 52),(R Z4292 u84 84)⟩,⟨⟨Z709,Z7118,Z709,Z709⟩,(R u37 Z1972 37),Z3378,(R Z4536 u96 96)⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R Z7437 u44 44) u108 108),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,Z2371,Z3670,(R (R Z6003 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6740 u104 104),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z1400 27),(R (R (R (R Z7802 u44 44) u104 104) u108 108) u128 128),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2830 u56 56),Z4115⟩,⟨⟨(R u27 Z520 27),Z6940,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u36 Z1726 36),Z3158,(R Z4338 u86 86)⟩,⟨⟨Z738,(R Z7160 u118 118),Z738,Z738⟩,(R Z2138 u44 44),Z3437,Z4652⟩,⟨⟨(R u21 Z1047 21),(R (R Z7486 u118 118) u119 119),(R u21 Z1047 21),(R u21 Z1047 21)⟩,Z2430,Z3742,Z6194⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z6784,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1496,(R (R Z7846 u118 118) u119 119),Z1496,Z1496⟩,(R u121 Z2943 121),(R Z4156 u14 14)⟩,⟨⟨(R Z590 u44 44),(R Z6999 u119 119),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u36 Z1825 36),(R (R Z3210 u118 118) u128 128),(R Z4400 u87 87)⟩,⟨⟨Z777,(R Z7256 u128 128),Z777,Z777⟩,Z2170,Z3515,Z4724⟩,⟨⟨Z1114,(R (R (R Z7550 u44 44) u108 108) u119 119),Z1114,Z1114⟩,(R (R (R Z2487 u104 104) u108 108) u128 128),Z3792,(R (R Z6322 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6366,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1164 21),(R (R Z7565 u118 118) u128 128),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2537,Z3817⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),Z6795,(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,Z1502,(R u57 Z2949 57),(R Z4178 u14 14)⟩,⟨⟨(R Z613 u108 108),(R Z7007 u119 119),(R Z613 u108 108),(R Z613 u108 108)⟩,(R u37 Z1880 37),Z3237,(R Z4428 u96 96)⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R (R Z7275 u44 44) u108 108) u118 118),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,Z2214,Z3564,(R Z4908 u14 14)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z6550,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1350,(R Z7740 u128 128),Z1350,Z1350⟩,(R Z2619 u52 52),Z3864⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R (R Z6849 u44 44) u108 108),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,Z1553,(R u121 Z2982 121),Z4246⟩,⟨⟨Z669,(R (R Z7061 u44 44) u108 108),Z669,Z669⟩,(R u101 Z1904 101),Z3319,Z4506⟩,⟨⟨Z885,(R (R Z7374 u104 104) u118 118),Z885,Z885⟩,(R u101 Z2320 101),Z3615,(R Z5507 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6678 u118 118),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1381 91),(R (R (R Z7779 u44 44) u108 108) u118 118),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2760,(R Z4062 u86 86)⟩,⟨⟨(R Z485 u14 14),(R (R Z6894 u44 44) u108 108),(R Z485 u14 14),(R Z485 u14 14)⟩,(R Z1631 u24 24),(R u57 Z3112 57),(R Z4312 u84 84)⟩,⟨⟨Z716,(R (R Z7138 u44 44) u108 108),Z716,Z716⟩,(R u101 Z1999 101),Z3386,(R Z4550 u96 96)⟩,⟨⟨(R u27 Z941 27),(R Z7451 u119 119),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2380,Z3694,(R Z6023 u119 119)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6757 u44 44) u108 108),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1424 91),(R (R (R Z7821 u44 44) u108 108) u119 119),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u57 Z2924 57),(R (R Z4128 u14 14) u84 84)⟩,⟨⟨(R u91 Z546 91),Z6948,(R u91 Z546 91),(R u91 Z546 91)⟩,(R Z1762 u100 100),Z3173,(R Z4360 u86 86)⟩,⟨⟨Z761,(R Z7187 u128 128),Z761,Z761⟩,Z2150,Z3449,Z4668⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z7523 u104 104),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,Z2439,Z3750,(R Z6222 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6378,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7696 u128 128),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2559,Z3833⟩,⟨⟨Z317,Z6829,Z317,Z317⟩,Z1513,(R u57 Z2953 57),(R Z4186 u14 14)⟩,⟨⟨Z618,(R (R (R Z7019 u44 44) u108 108) u118 118),Z618,Z618⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3265,Z4446⟩,⟨⟨(R u72 Z808 72),Z7310,(R u72 Z808 72),(R u72 Z808 72)⟩,Z2276,Z3572,(R Z5067 u14 14)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6582,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1356,(R (R Z7745 u104 104) u118 118),Z1356,Z1356⟩,(R u120 (R u116 Z2674 116) 120),Z3874⟩,⟨⟨(R u1 Z408 1),(R (R Z6860 u104 104) u118 118),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u27 Z1560 27),(R u57 (R u27 Z3014 27) 57),(R Z4264 u84 84)⟩,⟨⟨Z701,Z7076,Z701,Z701⟩,(R (R Z1957 u104 104) u118 118),Z3339,(R Z4520 u96 96)⟩,⟨⟨Z898,(R (R (R Z7381 u44 44) u108 108) u119 119),Z898,Z898⟩,Z2341,Z3620,Z5974⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6717,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1388 91),(R Z7784 u118 118),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R Z2776 u38 38) u56 56),(R Z4080 u96 96)⟩,⟨⟨Z501,(R Z6900 u128 128),Z501,Z501⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z3136 121),(R Z4320 u86 86)⟩,⟨⟨Z721,(R (R (R Z7145 u44 44) u104 104) u108 108),Z721,Z721⟩,(R u121 Z2093 121),Z3413,Z4604⟩,⟨⟨(R u91 Z977 91),(R (R Z7469 u44 44) u108 108),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2406,Z3712,(R (R Z6074 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6769,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1455 21),(R (R (R Z7826 u44 44) u108 108) u128 128),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u121 Z2931 121),(R Z4138 u14 14)⟩,⟨⟨Z565,(R Z6958 u128 128),Z565,Z565⟩,(R Z1812 u100 100),Z3181,(R Z4368 u86 86)⟩,⟨⟨Z768,(R (R Z7208 u44 44) u108 108),Z768,Z768⟩,Z2163,Z3475,Z4686⟩,⟨⟨(R u21 Z1101 21),(R Z7536 u118 118),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2450,Z3762,Z6258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z6506 u44 44) u108 108),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7713 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u116 Z2570 116),Z3840⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z6834,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,Z1533,(R u121 Z2974 121),(R Z4198 u87 87)⟩,⟨⟨(R (R Z639 u5 5) u14 14),(R Z7024 u118 118),(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,(R u101 Z1892 101),Z3271,Z4468⟩,⟨⟨(R u72 Z821 72),Z7343,(R u72 Z821 72),(R u72 Z821 72)⟩,(R u37 Z2294 37),Z3579,(R (R Z5089 u14 14) u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z6620 u104 104) u118 118),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z1365 27),(R (R (R Z7752 u44 44) u108 108) u119 119),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u116 (R (R Z2697 u84 84) u100 100) 116),Z3882⟩,⟨⟨(R u1 Z424 1),(R (R (R Z6867 u44 44) u108 108) u119 119),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u91 Z1591 91),(R u121 (R u91 Z3040 91) 121),(R Z4284 u84 84)⟩,⟨⟨Z705,(R (R Z7088 u44 44) u108 108),Z705,Z705⟩,(R u37 Z1962 37),Z3373,(R Z4528 u96 96)⟩,⟨⟨Z908,(R Z7408 u118 118),Z908,Z908⟩,(R (R Z2355 u14 14) u38 38),Z3663,(R Z5998 u104 104)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6733,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z1397 27),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2821,Z4100⟩,⟨⟨Z509,Z6932,Z509,Z509⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z3144 121),(R (R Z4328 u86 86) u96 96)⟩,⟨⟨Z728,(R (R (R Z7156 u44 44) u108 108) u119 119),Z728,Z728⟩,Z2117,Z3433,Z4624⟩,⟨⟨(R (R Z1014 u24 24) u52 52),(R Z7476 u118 118),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,Z2421,Z3722,Z6146⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z6776 u118 118),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1483,(R Z7834 u118 118),Z1483,Z1483⟩,(R u121 Z2939 121),(R (R Z4146 u14 14) u96 96)⟩,⟨⟨(R Z587 u44 44),(R (R Z6994 u44 44) u108 108),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1817,(R (R Z3206 u118 118) u128 128),(R Z4394 u87 87)⟩,⟨⟨Z774,Z7251,Z774,Z774⟩,(R Z2167 u108 108),Z3509,Z4700⟩,⟨⟨(R u21 Z1105 21),(R (R Z7546 u44 44) u108 108),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2465,Z3783,(R Z6282 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6514,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1330,(R (R Z7734 u44 44) u108 108),Z1330,Z1330⟩,(R u116 Z2583 116),Z3859⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z6842,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,(R Z1549 u96 96),(R u121 Z2978 121),Z4222⟩,⟨⟨Z656,(R (R Z7035 u118 118) u128 128),Z656,Z656⟩,(R u101 Z1897 101),Z3280,Z4488⟩,⟨⟨(R u65 Z859 65),(R Z7360 u119 119),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z2307 101),Z3596,(R (R Z5116 u14 14) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z6646 u44 44) u108 108) u119 119),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z1377 27),(R (R Z7766 u118 118) u119 119),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u37 (R u21 Z2710 21) 37),(R Z3911 u84 84)⟩,⟨⟨(R Z480 u14 14),(R (R Z6881 u118 118) u119 119),(R Z480 u14 14),(R Z480 u14 14)⟩,Z1622,(R (R Z3076 u44 44) u52 52),(R Z4302 u84 84)⟩,⟨⟨Z711,(R (R Z7121 u44 44) u108 108),Z711,Z711⟩,(R u37 Z1973 37),Z3380,(R Z4542 u96 96)⟩,⟨⟨(R Z933 u84 84),(R Z7445 u104 104),(R Z933 u84 84),(R Z933 u84 84)⟩,Z2374,Z3689,Z6006⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6741 u44 44) u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z1401 27),(R (R Z7805 u104 104) u118 118),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u57 Z2914 57),Z4116⟩,⟨⟨(R u27 Z522 27),Z6941,(R u27 Z522 27),(R u27 Z522 27)⟩,(R Z1737 u38 38),Z3160,(R Z4342 u86 86)⟩,⟨⟨Z739,(R Z7161 u119 119),Z739,Z739⟩,(R Z2139 u44 44),Z3441,Z4656⟩,⟨⟨(R u21 Z1051 21),Z7512,(R u21 Z1051 21),(R u21 Z1051 21)⟩,Z2432,Z3743,Z6198⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z6786 u44 44) u108 108),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R Z1498 u85 85),(R u121 Z2944 121),(R Z4162 u14 14)⟩,⟨⟨(R Z591 u44 44),(R (R Z7002 u44 44) u108 108),(R Z591 u44 44),(R Z591 u44 44)⟩,(R u36 Z1831 36),Z3211,(R Z4410 u87 87)⟩,⟨⟨Z783,(R (R Z7258 u44 44) u108 108),Z783,Z783⟩,(R Z2193 u44 44),Z3517,Z4726⟩,⟨⟨Z1115,(R (R (R Z7551 u44 44) u108 108) u128 128),Z1115,Z1115⟩,(R u57 Z2490 57),Z3810,(R (R Z6323 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6370 u104 104),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7690 u44 44) u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2541,Z3823⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z6796,(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,Z1505,(R u57 Z2950 57),(R Z4180 u14 14)⟩,⟨⟨(R Z614 u108 108),(R (R (R Z7009 u44 44) u104 104) u108 108),(R Z614 u108 108),(R Z614 u108 108)⟩,(R u37 Z1882 37),(R (R Z3259 u119 119) u128 128),Z4436⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R (R (R Z7276 u44 44) u108 108) u119 119),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,(R Z2217 u108 108),Z3568,(R Z4914 u14 14)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z6558 u118 118),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1351,(R (R (R Z7741 u44 44) u104 104) u108 108),Z1351,Z1351⟩,(R u116 Z2623 116),Z3866⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z6850,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,(R u27 Z1554 27),Z2998,Z4250⟩,⟨⟨Z670,Z7068,Z670,Z670⟩,(R u101 Z1936 101),Z3321,Z4508⟩,⟨⟨Z892,(R (R Z7376 u104 104) u128 128),Z892,Z892⟩,(R u101 Z2322 101),Z3616,Z5954⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6713,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1383 91),(R (R (R Z7780 u44 44) u108 108) u119 119),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2762,(R Z4066 u87 87)⟩,⟨⟨Z495,Z6895,Z495,Z495⟩,Z1659,(R u57 Z3116 57),(R (R Z4314 u86 86) u87 87)⟩,⟨⟨Z717,Z7139,Z717,Z717⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3388,(R Z4552 u96 96)⟩,⟨⟨(R u27 Z944 27),(R (R Z7454 u44 44) u108 108),(R u27 Z944 27),(R u27 Z944 27)⟩,Z2382,Z3696,Z6046⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6761 u118 118),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1430 91),(R (R (R Z7822 u44 44) u108 108) u128 128),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u57 Z2926 57),(R (R Z4130 u14 14) u86 86)⟩,⟨⟨(R u91 Z548 91),Z6949,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1763,Z3174,(R Z4362 u86 86)⟩,⟨⟨Z764,Z7192,Z764,Z764⟩,Z2152,Z3463,Z4672⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z7524 u44 44) u108 108),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2443,Z3752,(R Z6224 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z6390 u118 118),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7698 u44 44) u108 108),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2560,Z3835⟩,⟨⟨Z318,Z6830,Z318,Z318⟩,Z1515,(R u57 Z2954 57),(R Z4188 u14 14)⟩,⟨⟨Z630,(R (R (R Z7020 u44 44) u108 108) u119 119),Z630,Z630⟩,(R u101 Z1889 101),Z3267,Z4448⟩,⟨⟨(R u72 Z812 72),(R Z7312 u104 104),(R u72 Z812 72),(R u72 Z812 72)⟩,(R u37 Z2278 37),Z3574,(R (R (R Z5073 u14 14) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6590 u118 118),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1357,(R (R Z7748 u44 44) u108 108),Z1357,Z1357⟩,(R u116 Z2675 116),Z3875⟩,⟨⟨(R u1 Z411 1),(R (R Z6863 u44 44) u108 108),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u27 Z1565 27),(R u57 (R u27 Z3015 27) 57),(R (R Z4270 u84 84) u96 96)⟩,⟨⟨Z702,(R Z7079 u118 118),Z702,Z702⟩,(R u37 Z1959 37),Z3341,(R Z4522 u96 96)⟩,⟨⟨Z901,(R (R (R Z7382 u44 44) u108 108) u128 128),Z901,Z901⟩,(R (R Z2351 u14 14) u38 38),Z3635,Z5986⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6720,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1390 91),(R Z7785 u119 119),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2777 u38 38) u56 56),Z4094⟩,⟨⟨Z504,Z6907,Z504,Z504⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z3137 121),(R Z4322 u86 86)⟩,⟨⟨Z723,(R (R Z7152 u44 44) u108 108),Z723,Z723⟩,(R u121 Z2096 121),Z3415,Z4612⟩,⟨⟨(R (R Z1011 u24 24) u52 52),(R (R (R Z7471 u44 44) u108 108) u118 118),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z2414,Z3713,(R (R Z6141 u44 44) u108 108)⟩⟩,⟨⟨⟨Z141,Z6770,Z141,Z141⟩,⟨(R u21 Z1461 21),(R (R (R (R Z7830 u44 44) u108 108) u118 118) u119 119),(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u121 Z2933 121),(R Z4140 u14 14)⟩,⟨⟨Z576,Z6983,Z576,Z576⟩,(R Z1813 u100 100),Z3194,(R (R Z4378 u87 87) u96 96)⟩,⟨⟨Z770,(R Z7212 u118 118),Z770,Z770⟩,(R Z2164 u108 108),Z3491,Z4688⟩,⟨⟨(R u21 Z1102 21),(R (R (R Z7539 u44 44) u104 104) u108 108),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2451,Z3763,(R (R Z6266 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z6507 u44 44) u108 108),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1307,(R (R (R Z7715 u44 44) u108 108) u118 118),Z1307,Z1307⟩,(R u116 Z2571 116),Z3841⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z6837 u119 119),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,Z1545,(R u121 Z2975 121),Z4206⟩,⟨⟨(R (R Z640 u5 5) u14 14),(R Z7025 u119 119),(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,(R u101 Z1893 101),Z3274,(R Z4470 u96 96)⟩,⟨⟨Z830,(R (R Z7346 u44 44) u108 108),Z830,Z830⟩,(R u37 Z2296 37),Z3589,(R (R Z5090 u14 14) u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6630 u44 44) u108 108),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z1371 27),(R (R (R Z7753 u44 44) u108 108) u128 128),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2700,Z3883⟩,⟨⟨(R u65 Z437 65),(R (R (R Z6868 u44 44) u108 108) u128 128),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1592 91),(R u121 (R u91 Z3041 91) 121),(R Z4288 u84 84)⟩,⟨⟨Z706,Z7089,Z706,Z706⟩,(R u37 Z1970 37),Z3375,(R Z4530 u96 96)⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z7409 u119 119),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,Z2367,Z3666,(R (R Z6001 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z1398 27),(R (R (R (R Z7800 u44 44) u104 104) u108 108) u118 118),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2827 u56 56),Z4110⟩,⟨⟨Z510,Z6936,Z510,Z510⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z3149 121),(R Z4334 u86 86)⟩,⟨⟨Z729,(R (R (R Z7157 u44 44) u108 108) u128 128),Z729,Z729⟩,Z2126,Z3434,Z4628⟩,⟨⟨(R (R Z1015 u24 24) u52 52),(R Z7477 u119 119),(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,Z2427,Z3724,(R Z6166 u128 128)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z6782,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1494 u85 85),(R Z7835 u119 119),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u121 Z2940 121),(R (R Z4148 u14 14) u96 96)⟩,⟨⟨(R Z588 u44 44),Z6995,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u36 Z1819 36),(R (R Z3208 u118 118) u128 128),(R Z4396 u87 87)⟩,⟨⟨Z775,(R Z7254 u118 118),Z775,Z775⟩,Z2168,Z3510,Z4704⟩,⟨⟨Z1112,(R (R Z7547 u44 44) u108 108),Z1112,Z1112⟩,(R (R Z2483 u104 104) u108 108),Z3784,(R Z6286 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6534,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1331,Z7735,Z1331,Z1331⟩,(R Z2592 u118 118),Z3860⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z6843,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,(R (R Z1550 u86 86) u96 96),(R u121 Z2979 121),Z4226⟩,⟨⟨Z665,Z7043,Z665,Z665⟩,(R u101 Z1898 101),Z3283,Z4490⟩,⟨⟨(R u65 Z866 65),(R (R Z7363 u44 44) u108 108),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z2310 101),Z3602,(R (R Z5127 u14 14) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z6650 u44 44) u108 108) u128 128),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1378 91),(R (R Z7768 u119 119) u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u37 (R u21 Z2716 21) 37),(R Z3915 u86 86)⟩,⟨⟨(R Z481 u14 14),Z6885,(R Z481 u14 14),(R Z481 u14 14)⟩,(R Z1627 u24 24),(R (R Z3101 u108 108) u128 128),(R Z4304 u84 84)⟩,⟨⟨Z713,(R (R Z7130 u44 44) u108 108),Z713,Z713⟩,(R u37 Z1974 37),Z3382,(R Z4544 u96 96)⟩,⟨⟨(R Z934 u86 86),(R (R Z7446 u44 44) u108 108),(R Z934 u86 86),(R Z934 u86 86)⟩,Z2376,Z3690,Z6010⟩⟩,⟨⟨⟨Z88,(R Z6745 u118 118),Z88,Z88⟩,⟨(R u27 Z1402 27),(R (R Z7807 u104 104) u128 128),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u57 Z2917 57),(R Z4122 u14 14)⟩,⟨⟨(R u27 Z531 27),(R Z6943 u118 118),(R u27 Z531 27),(R u27 Z531 27)⟩,(R Z1759 u100 100),Z3166,(R Z4346 u86 86)⟩,⟨⟨Z747,(R Z7165 u119 119),Z747,Z747⟩,(R Z2140 u44 44),Z3443,Z4662⟩,⟨⟨(R u21 Z1053 21),(R (R Z7515 u44 44) u108 108),(R u21 Z1053 21),(R u21 Z1053 21)⟩,Z2434,Z3746,(R (R Z6206 u44 44) u108 108)⟩⟩,⟨⟨⟨Z247,Z6788,Z247,Z247⟩,(R Z1499 u85 85),(R u121 Z2945 121),(R Z4164 u14 14)⟩,⟨⟨Z593,Z7003,Z593,Z593⟩,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3219,(R Z4412 u87 87)⟩,⟨⟨Z787,(R (R (R Z7265 u44 44) u104 104) u108 108),Z787,Z787⟩,(R Z2195 u44 44),Z3519,Z4728⟩,⟨⟨(R u21 Z1160 21),(R Z7554 u118 118),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u57 Z2497 57),Z3811,(R Z6343 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6374 u44 44) u108 108),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7691,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2548,Z3824⟩,⟨⟨(R Z298 u86 86),(R (R Z6799 u44 44) u108 108),(R Z298 u86 86),(R Z298 u86 86)⟩,Z1507,(R u57 Z2951 57),(R Z4182 u14 14)⟩,⟨⟨(R Z616 u108 108),(R (R Z7016 u44 44) u108 108),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u37 Z1883 37),(R Z3260 u128 128),Z4442⟩,⟨⟨(R Z802 u8 8),(R (R (R Z7277 u44 44) u108 108) u128 128),(R Z802 u8 8),(R Z802 u8 8)⟩,(R Z2219 u108 108),Z3569,(R Z4922 u86 86)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z6566 u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1352,(R Z7742 u104 104),Z1352,Z1352⟩,(R u116 Z2630 116),Z3868⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z6851,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,(R u27 Z1558 27),(R u57 (R u27 Z3003 27) 57),(R (R Z4254 u84 84) u86 86)⟩,⟨⟨Z698,Z7072,Z698,Z698⟩,(R u101 Z1938 101),Z3326,Z4512⟩,⟨⟨Z894,(R (R Z7378 u44 44) u108 108),Z894,Z894⟩,Z2329,Z3618,Z5962⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6715,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1384 91),(R (R (R Z7781 u44 44) u108 108) u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2771,Z4072⟩,⟨⟨Z497,(R Z6898 u118 118),Z497,Z497⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z3118 57),(R (R Z4316 u86 86) u87 87)⟩,⟨⟨Z718,Z7140,Z718,Z718⟩,(R u57 Z2067 57),Z3390,Z4596⟩,⟨⟨(R u27 Z945 27),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u27 Z945 27),(R u27 Z945 27)⟩,Z2386,Z3707,Z6062⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6762 u119 119),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R (R Z7824 u44 44) u108 108) u118 118),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,(R u57 Z2928 57),(R (R Z4131 u14 14) u86 86)⟩,⟨⟨(R u91 Z554 91),Z6950,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1765,Z3175,(R Z4364 u86 86)⟩,⟨⟨Z765,(R (R Z7195 u44 44) u108 108),Z765,Z765⟩,Z2160,Z3469,Z4682⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z7525,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,Z2444,Z3756,Z6238⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6494,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z7705 u44 44) u104 104) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R Z2563 u52 52),Z3837⟩,⟨⟨Z319,(R (R Z6832 u44 44) u108 108),Z319,Z319⟩,(R Z1525 u14 14),(R u57 Z2955 57),(R Z4194 u86 86)⟩,⟨⟨Z634,(R (R (R Z7021 u44 44) u108 108) u128 128),Z634,Z634⟩,(R u101 Z1890 101),Z3268,Z4460⟩,⟨⟨(R u72 Z814 72),(R (R Z7313 u44 44) u108 108),(R u72 Z814 72),(R u72 Z814 72)⟩,(R u37 Z2285 37),Z3575,(R (R Z5081 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1358,(R (R Z7749 u44 44) u108 108),Z1358,Z1358⟩,(R u120 (R u116 Z2678 116) 120),Z3880⟩,⟨⟨(R u1 Z415 1),(R (R Z6864 u44 44) u108 108),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u27 Z1566 27),(R u121 (R u91 Z3029 91) 121),(R (R Z4272 u84 84) u96 96)⟩,⟨⟨Z703,(R Z7080 u119 119),Z703,Z703⟩,(R u37 Z1960 37),Z3353,(R Z4524 u96 96)⟩,⟨⟨Z904,Z7401,Z904,Z904⟩,(R (R Z2353 u14 14) u38 38),Z3656,Z5990⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6724 u44 44) u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1393 91),(R Z7788 u118 118),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2778 u38 38),Z4096⟩,⟨⟨Z506,(R (R Z6910 u44 44) u108 108),Z506,Z506⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z3138 121),(R Z4324 u86 86)⟩,⟨⟨Z724,(R (R Z7153 u44 44) u108 108),Z724,Z724⟩,(R u121 Z2102 121),Z3417,Z4616⟩,⟨⟨(R (R Z1012 u24 24) u52 52),(R (R (R Z7472 u44 44) u108 108) u119 119),(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,Z2415,Z3715,(R (R Z6142 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z6771 u104 104),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u21 Z1467 21),(R (R (R (R Z7831 u44 44) u108 108) u118 118) u128 128),(R u21 Z1467 21),(R u21 Z1467 21)⟩,(R u121 Z2934 121),(R Z4142 u14 14)⟩,⟨⟨Z577,(R (R Z6985 u44 44) u108 108),Z577,Z577⟩,(R Z1814 u100 100),Z3203,(R (R Z4380 u87 87) u96 96)⟩,⟨⟨Z771,(R (R Z7241 u44 44) u108 108),Z771,Z771⟩,(R Z2165 u108 108),Z3495,Z4690⟩,⟨⟨(R u21 Z1103 21),(R Z7540 u104 104),(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2455,Z3776,(R (R Z6267 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6508 u44 44) u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1324,(R (R (R Z7716 u44 44) u108 108) u119 119),Z1324,Z1324⟩,(R u116 Z2581 116),Z3854⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z6839,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R (R Z1547 u86 86) u96 96),(R u121 Z2976 121),(R Z4210 u96 96)⟩,⟨⟨(R (R Z643 u5 5) u14 14),(R Z7028 u118 118),(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,(R u101 Z1894 101),Z3276,(R Z4472 u96 96)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z7354 u104 104),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z2299,Z3591,(R (R (R Z5091 u14 14) u86 86) u96 96)⟩⟩,⟨⟨⟨Z35,(R (R (R Z6642 u44 44) u108 108) u118 118),Z35,Z35⟩,⟨(R u27 Z1372 27),(R Z7756 u118 118),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u37 Z2703 37),Z3886⟩,⟨⟨Z459,(R Z6875 u118 118),Z459,Z459⟩,(R u91 Z1598 91),Z3052,(R Z4290 u84 84)⟩,⟨⟨Z707,(R Z7092 u118 118),Z707,Z707⟩,(R u37 Z1971 37),Z3376,(R Z4532 u96 96)⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z7434,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,Z2368,Z3668,(R (R Z6002 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6738,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z1399 27),(R (R (R (R Z7801 u44 44) u104 104) u108 108) u119 119),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2829 u56 56),Z4114⟩,⟨⟨(R u27 Z518 27),(R (R Z6939 u44 44) u108 108),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1712,Z3155,(R Z4336 u86 86)⟩,⟨⟨Z733,Z7158,Z733,Z733⟩,Z2135,Z3436,Z4642⟩,⟨⟨(R u21 Z1044 21),(R Z7481 u119 119),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2429,Z3739,Z6190⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z6783,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1495 u85 85),(R (R Z7840 u118 118) u119 119),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u121 Z2941 121),(R Z4154 u14 14)⟩,⟨⟨(R Z589 u44 44),(R Z6998 u118 118),(R Z589 u44 44),(R Z589 u44 44)⟩,(R u36 Z1822 36),(R Z3209 u118 118),(R Z4398 u87 87)⟩,⟨⟨Z776,(R Z7255 u119 119),Z776,Z776⟩,(R Z2169 u108 108),Z3512,Z4722⟩,⟨⟨Z1113,(R (R (R Z7549 u44 44) u108 108) u118 118),Z1113,Z1113⟩,(R (R (R Z2486 u104 104) u108 108) u128 128),Z3789,(R Z6318 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6542 u44 44) u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1344,Z7736,Z1344,Z1344⟩,Z2594,Z3861⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(R Z6845 u118 118),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,(R Z1551 u86 86),(R u121 Z2980 121),Z4228⟩,⟨⟨Z666,(R (R Z7046 u44 44) u108 108),Z666,Z666⟩,(R u101 Z1901 101),(R Z3285 u56 56),Z4502⟩,⟨⟨(R Z878 u85 85),(R (R (R Z7370 u44 44) u104 104) u108 108),(R Z878 u85 85),(R Z878 u85 85)⟩,(R u101 Z2311 101),Z3613,(R Z5210 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6654,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1379 91),(R (R (R Z7769 u44 44) u104 104) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R (R Z2748 u85 85) u118 118) u119 119),(R Z4050 u14 14)⟩,⟨⟨(R Z482 u14 14),Z6886,(R Z482 u14 14),(R Z482 u14 14)⟩,(R Z1628 u24 24),(R u57 Z3106 57),(R Z4306 u84 84)⟩,⟨⟨Z714,(R Z7134 u118 118),Z714,Z714⟩,(R u101 Z1995 101),Z3384,(R Z4546 u96 96)⟩,⟨⟨(R (R Z935 u84 84) u86 86),Z7447,(R (R Z935 u84 84) u86 86),(R (R Z935 u84 84) u86 86)⟩,Z2377,Z3691,(R Z6018 u118 118)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6746 u119 119),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1403 27),(R (R Z7818 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u57 Z2918 57),(R Z4124 u14 14)⟩,⟨⟨(R u91 Z541 91),(R Z6944 u119 119),(R u91 Z541 91),(R u91 Z541 91)⟩,(R Z1760 u100 100),Z3169,(R Z4348 u86 86)⟩,⟨⟨Z752,(R (R Z7170 u118 118) u119 119),Z752,Z752⟩,(R Z2143 u44 44),Z3446,Z4664⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z7519 u118 118),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,Z2435,Z3747,Z6210⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R Z6790 u118 118),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,Z1500,Z2946,(R Z4166 u14 14)⟩,⟨⟨Z602,Z7004,Z602,Z602⟩,(R u37 Z1878 37),Z3233,(R Z4414 u87 87)⟩,⟨⟨Z796,(R (R Z7272 u44 44) u108 108),Z796,Z796⟩,Z2196,Z3524,Z4730⟩,⟨⟨(R u21 Z1161 21),(R Z7555 u119 119),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u121 Z2529 121),Z3814,Z6362⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16997 ok16997)
