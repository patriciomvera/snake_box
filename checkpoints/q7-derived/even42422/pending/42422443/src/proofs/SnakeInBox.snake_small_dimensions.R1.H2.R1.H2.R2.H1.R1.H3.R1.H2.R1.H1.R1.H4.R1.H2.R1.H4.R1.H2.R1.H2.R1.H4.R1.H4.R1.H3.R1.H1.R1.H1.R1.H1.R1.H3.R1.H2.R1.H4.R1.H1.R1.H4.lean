import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s35324 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293473) (lf 8560280156475442823248) (lf 57349)) (node (lf 15503515783) (lf 8265096193911231774748) (lf 15503515783) (lf 15503515783)) (node (lf 128107132035271) (lf 806234502648332300) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579048063144) (lf 8707745985290935238668) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13490004103) (lf 3260753) (lf 13490004103) (lf 13490004103)) (node (lf 61026049810447) (lf 9371783751342576058408) (lf 61026049810447) (lf 61026049810447)) (node (lf 696403) (lf 891811143516471332) (lf 696403) (lf 696403)) (node (lf 2023669) (lf 9445615749340171108366) (lf 2023669) (lf 2023669))) (node (node (lf 14429659287) (lf 3383707) (lf 14429659287) (lf 14429659287)) (node (lf 16711622837) (lf 9298167914032467279916) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 1112511167710609488) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114833147) (lf 8560172045895129923620) (lf 17114833147) (lf 17114833147))) (node (node (lf 86441664369572064459407374) (lf 139654084100222) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9298023808194401697948) (lf 131956429357152) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 64328477483045) (lf 8707800026287440527368) (lf 64328477483045) (lf 64328477483045)) (node (lf 14167680481138641207360) (lf 8707746011679214305340) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 1204359) (lf 3309867) (lf 9445732885811436437596) (lf 1204359)) (node (lf 101716168319113) (lf 9150620974244193681436) (lf 101716168319113) (lf 101716168319113)) (node (lf 12175328519692063621130) (lf 990890333708189708) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1639378441399517284) (lf 8191345237617185357836) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1206988890263601156) (lf 3162463) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 167130062766124) (lf 1144024267790204968) (lf 167130062766124) (lf 167130062766124)) (node (lf 6376054855) (lf 120958292295722) (lf 6376054855) (lf 6376054855)) (node (lf 8121131061) (lf 8781641049076476379150) (lf 8121131061) (lf 8121131061))) (node (node (lf 85232590831888008332066826) (lf 783712107270357020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844221082) (lf 131954818531374) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139653010940062) (lf 5239505895649074839560) (lf 139653010940062) (lf 139653010940062)) (node (lf 141304224768237) (lf 8560289139485441769508) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1297089473536049180) (lf 7822176177757792567324) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12819325103) (lf 8265105231896812109908) (lf 12819325103) (lf 12819325103)) (node (lf 134705543946405) (lf 8707502790911056789516) (lf 134705543946405) (lf 134705543946405)) (node (lf 141303956119745) (lf 8707854098070271393852) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 8265096195010743402526) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 806234502782550030) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 7674539167076483022862) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11745353871) (lf 3457387) (lf 11745353871) (lf 11745353871)) (node (lf 134702591025317) (lf 9372080988917983051816) (lf 134702591025317) (lf 134702591025317)) (node (lf 189122443133012) (lf 936856480001851443) (lf 189122443133012) (lf 189122443133012)) (node (lf 16443416757) (lf 7674728324857902694426) (lf 16443416757) (lf 16443416757))) (node (node (lf 6241361947) (lf 1008900884732313644) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311925) (lf 9298023806540972556346) (lf 68723839311925) (lf 68723839311925)) (node (lf 794717) (lf 7231817306008113594376) (lf 794717) (lf 794717)) (node (lf 2089087) (lf 1044942872669356074) (lf 2089087) (lf 2089087))) (node (node (lf 88255274378863047984037892) (lf 1080958479038251036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 1117024664285020260) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108608643271) (lf 7231862344203410636812) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227913) (lf 8191345268403510935620) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 8486285992607378423848) (lf 59926403915789) (lf 59926403915789)) (node (lf 1843409) (lf 1062947927880466446) (lf 1843409) (lf 1843409)) (node (lf 141303419363565) (lf 1044913185855193102) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5570256915) (lf 3424627) (lf 5570256915) (lf 5570256915)) (node (lf 1564839) (lf 9150449846254446313516) (lf 1564839) (lf 1564839)) (node (lf 68725718605853) (lf 936857586157355078) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956283625) (lf 8781641055673546145818) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121508719730843) (lf 139651399745662) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021045) (lf 1080989267780206656) (lf 139100906021045) (lf 139100906021045)) (node (lf 6913040483) (lf 8191201120230085984264) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099733975230) (lf 999920069864292394) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6641602578041397330052) (lf 8264979100320919928860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15369674949) (lf 882803942382665736) (lf 15369674949) (lf 15369674949)) (node (lf 1621353597059760168) (lf 1062926485121482764) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3178773) (lf 8781587036667273412678) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548869) (lf 3260709) (lf 8560289163674697580624) (lf 548869)) (node (lf 2751782921) (lf 8265105201110486532124) (lf 2751782921) (lf 2751782921)) (node (lf 128106595131529) (lf 846775145632071692) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 8117459182130410602508) (lf 7449976939) (lf 7449976939))) (node (node (lf 92919001325701) (lf 3408215) (lf 92919001325701) (lf 92919001325701)) (node (lf 104465350049934) (lf 8412580081105698816040) (lf 104465350049934) (lf 104465350049934)) (node (lf 761941) (lf 990890335318802468) (lf 761941) (lf 761941)) (node (lf 2007219) (lf 8707754993589701623822) (lf 2007219) (lf 2007219))) (node (node (lf 14429642887) (lf 3309953) (lf 14429642887) (lf 14429642887)) (node (lf 12416524441) (lf 1117024660526923820) (lf 12416524441) (lf 12416524441)) (node (lf 69825364451359) (lf 1062963873282097232) (lf 69825364451359) (lf 69825364451359)) (node (lf 2072701) (lf 8117459195324550135844) (lf 2072701) (lf 2072701))) (node (node (lf 122608365592731) (lf 6420178592157042720796) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592315) (lf 1035953272043389028) (lf 4362592315) (lf 4362592315)) (node (lf 59930162274341) (lf 9445723832432693313544) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304359002305) (lf 8191246184813662093372) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 872488965) (lf 3178801) (lf 9445804943405474496604) (lf 872488965)) (node (lf 828755251310133384) (lf 9298275991627431346204) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712269) (lf 999876091076919308) (lf 1712269) (lf 1712269)) (node (lf 139104396091621) (lf 9445723834631716569100) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11611119757) (lf 3293535) (lf 11611119757) (lf 11611119757)) (node (lf 434227) (lf 1080987067146305576) (lf 434227) (lf 434227)) (node (lf 118211661586583) (lf 140749501890602) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564565) (lf 8781650056275731136526) (lf 7852564565) (lf 7852564565))) (node (node (lf 102815008792731) (lf 963856092365504540) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026805) (lf 8265096203806836424750) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338141) (lf 7305541231908302716936) (lf 6510338141) (lf 6510338141)) (node (lf 141304224719037) (lf 8781695104366632828964) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1335331) (lf 1080956280014962716) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 9298185950421209350228) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 693631311247785996) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 9482770506747171569856) (lf 7674737355146901635140) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1105927) (lf 3391803) (lf 1105927) (lf 1105927)) (node (lf 7315234859) (lf 6641602578033813061672) (lf 7315234859) (lf 7315234859)) (node (lf 6375989263) (lf 882803942785318926) (lf 6375989263) (lf 6375989263)) (node (lf 13503584176538449985582) (lf 7305649321597894688782) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14026924169) (lf 3260781) (lf 14026924169) (lf 14026924169)) (node (lf 1098981675520925874) (lf 8264925065921484406828) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6241869907) (lf 990899676335603763) (lf 6241869907) (lf 6241869907)) (node (lf 1040503) (lf 8117459189826991996954) (lf 1040503) (lf 1040503))) (node (node (lf 237581) (lf 1144008873553674284) (lf 237581) (lf 237581)) (node (lf 33538661785629) (lf 1080987068354265146) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657838161) (lf 8117306057544056471560) (lf 8657838161) (lf 8657838161)) (node (lf 115457138711704186634747998) (lf 936857579513495594) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 125905424130211) (lf 7084333436405832597532) (lf 125905424130211) (lf 125905424130211)) (node (lf 565315) (lf 1144052859924365436) (lf 565315) (lf 565315)) (node (lf 131407143526599) (lf 8191093036038052151308) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178765) (lf 9445723865418042146884) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 6862999535715749363752) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079633) (lf 98416625795098) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363537) (lf 7674692289463813898254) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 945853788618670227) (lf 3375481) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 2023575) (lf 963880282963492908) (lf 2023575) (lf 2023575)) (node (lf 68725718556701) (lf 990900777659367494) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315284712) (lf 936838887815594020) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 990895282651873420) (lf 1117009266021957716) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557138605) (lf 9298276011418640646208) (lf 106115557138605) (lf 106115557138605)) (node (lf 15369789603) (lf 7674728314962298044424) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841377) (lf 1153042459476590634) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8412526040113556504708) (lf 7822284264148849655836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504854511682) (lf 936847137911209992) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108608659625) (lf 7305757406889440149516) (lf 128108608659625) (lf 128108608659625)) (node (lf 3293461) (lf 8707854103567829532742) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548871) (lf 3375401) (lf 8707908152260916215888) (lf 548871)) (node (lf 57727112224777) (lf 9150593952646429409308) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 891789696731340812) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8255299691) (lf 8781541968785162420236) (lf 8255299691) (lf 8255299691))) (node (node (lf 110512261243017) (lf 3277145) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176664227982) (lf 9371810772940340330536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120960574963908) (lf 1062947929356861476) (lf 120960574963908) (lf 120960574963908)) (node (lf 2056403) (lf 8191291195521168441358) (lf 2056403) (lf 2056403))) (node (node (lf 12349284502) (lf 131952938418187) (lf 12349284502) (lf 12349284502)) (node (lf 1531963) (lf 9372062976718496792620) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 999920075568562268) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492541) (lf 8191291207615796346916) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 999903581552459926) (lf 1080950782456741916) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228341807) (lf 131956832010342) (lf 4228341807) (lf 4228341807)) (node (lf 128108474425509) (lf 6051171644292049518604) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358904001) (lf 9445624781828193304636) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 106501) (lf 3326257) (lf 106501) (lf 106501)) (node (lf 1044936279962452104) (lf 9150341752166807830558) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1941725) (lf 1062926485121556492) (lf 1941725) (lf 1941725)) (node (lf 139104396091565) (lf 9445732841830971326476) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 43433863667727) (lf 3457381) (lf 43433863667727) (lf 43433863667727)) (node (lf 1532083) (lf 9150611973642008690728) (lf 1532083) (lf 1532083)) (node (lf 1108003719927611542) (lf 936852088599216188) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114405) (lf 882790193923702810) (lf 16712114405) (lf 16712114405))) (node (node (lf 102265051635858) (lf 783713206781984798) (lf 102265051635858) (lf 102265051635858)) (node (lf 33539064504365) (lf 900822192135553076) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338129) (lf 8559919828922833928200) (lf 6510338129) (lf 6510338129)) (node (lf 139104664527037) (lf 999902477677985834) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11208532131) (lf 6420241642551826022428) (lf 11208532131) (lf 11208532131)) (node (lf 532543) (lf 1080990369439334496) (lf 532543) (lf 532543)) (node (lf 61029942616135) (lf 7674539165976971395084) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162371) (lf 8707755023276515573828) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3195197) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723179) (lf 8412490009113151242280) (lf 59927477723179) (lf 59927477723179)) (node (lf 184724396580942) (lf 1112497969141694478) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735727) (lf 8560027918612425900046) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13959807116) (lf 3211631) (lf 13959807116) (lf 13959807116)) (node (lf 1515699) (lf 7822230229749414133804) (lf 1515699) (lf 1515699)) (node (lf 8255168603) (lf 1044942872669356083) (lf 8255168603) (lf 8255168603)) (node (lf 2089207) (lf 9445624763136495632410) (lf 2089207) (lf 2089207))) (node (node (lf 6241361933) (lf 1116988375301029934) (lf 6241361933) (lf 6241361933)) (node (lf 95509714830349899919622172) (lf 1135017070146060352) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 141302345490653) (lf 936823494652805128) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358985967) (lf 1062958370958917674) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 99517413531813) (lf 7084360458003596869660) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 806221308240166920) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 9445471633052583362572) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293453) (lf 8707908145663846449220) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188972292462395396) (lf 3162443) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 129754989961356) (lf 9150395800859894513704) (lf 129754989961356) (lf 129754989961356)) (node (lf 102157552558725185994768402) (lf 936847139119169562) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419314385) (lf 9445579720543152078862) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1243039680132431876) (lf 3187075) (lf 1243039680132431876) (lf 1243039680132431876)) (node (lf 3825639465) (lf 1144024268058640428) (lf 3825639465) (lf 3825639465)) (node (lf 12839492372788973043740) (lf 1153030368271532102) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153058410315186360) (lf 1062939679261016100) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2080595991) (lf 1117010365533585494) (lf 2080595991) (lf 2080595991)) (node (lf 139101174472877) (lf 1008922878186094676) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930430972003) (lf 8707745983091911983112) (lf 59930430972003) (lf 59930430972003)) (node (lf 70927023611969) (lf 1153049056546455594) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6912598055) (lf 954873082634993692) (lf 6912598055) (lf 6912598055)) (node (lf 127008023060679) (lf 1112516660436992008) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608430249) (lf 8707709956493916209164) (lf 128108608430249) (lf 128108608430249)) (node (lf 3277083) (lf 8707863110767084290118) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 9445804936808404729936) (lf 77978150488493595035746308)) (node (lf 89464347826474012186542088) (lf 1080989265364287516) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 745551) (lf 936847138179645452) (lf 745551) (lf 745551)) (node (lf 109412288176133265261609002) (lf 8560226075896518934540) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 221195) (lf 3244381) (lf 221195) (lf 221195)) (node (lf 4362444841) (lf 1035937876733116456) (lf 4362444841) (lf 4362444841)) (node (lf 134155184283844) (lf 135802839924778) (lf 134155184283844) (lf 134155184283844)) (node (lf 1728691) (lf 9445669792535699652622) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 131956696973379) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 7084387489496965791790) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202833862815) (lf 1062977067421630568) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658419772) (lf 9445669804630327558180) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6510092319) (lf 6641584557038233780252) (lf 6510092319) (lf 6510092319)) (node (lf 12953575611) (lf 138554572865660) (lf 12953575611) (lf 12953575611)) (node (lf 134705812644005) (lf 7674485122781442850828) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304224686305) (lf 8707800054874742849596) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 565253) (lf 3473717) (lf 565253) (lf 565253)) (node (lf 90067113590792198824411146) (lf 1080958479172468766) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 1071955127001006092) (lf 5436465223) (lf 5436465223)) (node (lf 15906676909) (lf 8781713105571002810380) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961593105864873598986) (lf 3457383) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4094074917) (lf 1135039058768003112) (lf 4094074917) (lf 4094074917)) (node (lf 8120885333) (lf 891820483057057843) (lf 8120885333) (lf 8120885333)) (node (lf 16980549845) (lf 7305757414586021543962) (lf 16980549845) (lf 16980549845))) (node (node (lf 1946378253) (lf 1026913084218572840) (lf 1946378253) (lf 1946378253)) (node (lf 68723570860077) (lf 1135017069340753972) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338129) (lf 7231763262812585050120) (lf 6510338129) (lf 6510338129)) (node (lf 9445872513900345000124) (lf 891820483057057834) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29140078370853) (lf 900814493943431196) (lf 29140078370853) (lf 29140078370853)) (node (lf 1056833) (lf 9298276029010826690656) (lf 1056833) (lf 1056833)) (node (lf 108203214782563847118798886) (lf 8781343810401557757964) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 8560226106682844512324) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 4764917767) (lf 4764917767)) (node (lf 7315234853) (lf 6641611585233067819048) (lf 7315234853) (lf 7315234853)) (node (lf 184724396580942) (lf 990869989521514510) (lf 184724396580942) (lf 184724396580942)) (node (lf 139654084812974) (lf 891790796242894862) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 188435) (lf 3342703) (lf 188435) (lf 188435)) (node (lf 2023609) (lf 9297996777246626889772) (lf 2023609) (lf 2023609)) (node (lf 1810525) (lf 1062957276212330564) (lf 1810525) (lf 1810525)) (node (lf 8121131113) (lf 8707800036183045177370) (lf 8121131113) (lf 8121131113))) (node (node (lf 6241624093) (lf 131954281480256) (lf 6241624093) (lf 6241624093)) (node (lf 106115557187741) (lf 1080987068756918336) (lf 106115557187741) (lf 106115557187741)) (node (lf 140752589668572) (lf 7231970428395444469768) (lf 140752589668572) (lf 140752589668572)) (node (lf 140204578824415) (lf 1044949469739221034) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 125905424130181) (lf 9150395794262824747036) (lf 125905424130181) (lf 125905424130181)) (node (lf 11953940565910645915652) (lf 806234502379896840) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500755045) (lf 936825693676060684) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244303) (lf 8117504250012521594950) (lf 3244303) (lf 3244303)))) (node (node (node (lf 145138219294726) (lf 3440975) (lf 145138219294726) (lf 145138219294726)) (node (lf 4228243499) (lf 8264979106917989695528) (lf 4228243499) (lf 4228243499)) (node (lf 117661972979858) (lf 1153019921233346586) (lf 117661972979858) (lf 117661972979858)) (node (lf 1153054011731804368) (lf 8191237152325639897102) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 2080563219) (lf 3416479) (lf 2080563219) (lf 2080563219)) (node (lf 8120639529) (lf 8265105209906579554348) (lf 8120639529) (lf 8120639529)) (node (lf 139103053717661) (lf 1112510068198965328) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389615675) (lf 8560136017098110894116) (lf 8389615675) (lf 8389615675))) (node (node (lf 6375596055) (lf 1144037460855996512) (lf 6375596055) (lf 6375596055)) (node (lf 139100905971869) (lf 1135023667752697940) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930162520101) (lf 8707754990291166740488) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926620958785) (lf 7674728343549600366652) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11745419427) (lf 131954818383900) (lf 11745419427) (lf 11745419427)) (node (lf 1035945575462789254) (lf 1112467182681440268) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136904835899561) (lf 7674728317161321299980) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178785) (lf 8781713137456840015942) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 90117) (lf 3326241) (lf 8707854109065387671632) (lf 90117)) (node (lf 8486285992611741450374) (lf 8412670146501176623132) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455614601) (lf 738667312688955404) (lf 114912455614601) (lf 114912455614601)) (node (lf 8855486620552901755048) (lf 8781532961585907662860) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 92919001325703) (lf 3293521) (lf 92919001325703) (lf 92919001325703)) (node (lf 91277957943849737030778894) (lf 900825489865179176) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6241820755) (lf 936838887815667748) (lf 6241820755) (lf 6241820755)) (node (lf 2056437) (lf 7674737325460087685134) (lf 2056437) (lf 2056437))) (node (node (lf 10671546515) (lf 3408255) (lf 10671546515) (lf 10671546515)) (node (lf 12953526441) (lf 9371954890327439704108) (lf 12953526441) (lf 12953526441)) (node (lf 53332690001951) (lf 1044949469739221043) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980598971) (lf 8707745998485074772004) (lf 16980598971) (lf 16980598971))) (node (node (lf 87421577519247) (lf 1135043455740772472) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401632412) (lf 1117015866312949856) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 57731139018789) (lf 8560280116893024223240) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304359002361) (lf 9445615774628938547260) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1335431) (lf 3326251) (lf 8781695135152958406748) (lf 1335431)) (node (lf 128105521160357) (lf 1117024659453181980) (lf 128105521160357) (lf 128105521160357)) (node (lf 1712325) (lf 990868891822161932) (lf 1712325) (lf 1712325)) (node (lf 1639370194860933164) (lf 8560280119092047478796) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1206988891270258698) (lf 3211615) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 167130062766120) (lf 8265096200508301541416) (lf 167130062766120) (lf 167130062766120)) (node (lf 103367511432038389123694614) (lf 127555362160682) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566565) (lf 9445723835731228196878) (lf 8389566565) (lf 8389566565))) (node (node (lf 85232590957989897477251082) (lf 864776900563173404) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126004373065261234) (lf 1117002670428586030) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1144037465621446814) (lf 6051162634893771505672) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224768189) (lf 8707863092075386617892) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1297089473536049180) (lf 8264898035527627112476) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12819325087) (lf 8412724220483030745172) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229124) (lf 8781289767206029213708) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141303419248833) (lf 9445723861019995635772) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11074117765) (lf 3473719) (lf 11074117765) (lf 11074117765)) (node (lf 3020251173) (lf 1135039058096914462) (lf 3020251173) (lf 3020251173)) (node (lf 7449731143) (lf 98415820488718) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538450182222) (lf 8191048001141289992206) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 95668115988614) (lf 3178861) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702859460773) (lf 7084333445201925619756) (lf 134702859460773) (lf 134702859460773)) (node (lf 189124053827670) (lf 936856486645727300) (lf 189124053827670) (lf 189124053827670)) (node (lf 9298276040562678857908) (lf 8117450182627737239578) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 33537051025421) (lf 131952939302956) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221912093) (lf 1135017069743407162) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010313297) (lf 7305604282303086018568) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023824991) (lf 1062957271447273514) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 88255274414894044026257412) (lf 9150359765465805717532) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922748) (lf 1117024664419237990) (lf 140750441922748) (lf 140750441922748)) (node (lf 131407277777095) (lf 7305649320498383061004) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260681) (lf 8560280149878373056580) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723149) (lf 9150368779262130241576) (lf 59927477723149) (lf 59927477723149)) (node (lf 1974481) (lf 1071955127135223822) (lf 1974481) (lf 1974481)) (node (lf 132507192107217) (lf 1071934784022069262) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10403111059) (lf 3473779) (lf 10403111059) (lf 10403111059)) (node (lf 1564823) (lf 9298023798844391161900) (lf 1564823) (lf 1564823)) (node (lf 68725987057749) (lf 1112503470458011718) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956283577) (lf 9445777885523826507802) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121508719730829) (lf 963886878691082324) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399599773) (lf 1117024661869101120) (lf 103916399599773) (lf 103916399599773)) (node (lf 7181475939) (lf 8707709954294892953608) (lf 7181475939) (lf 7181475939)) (node (lf 9445881518900173848766) (lf 1044956066809085994) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8412526040113757855906) (lf 1080966175619760156) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15369543813) (lf 882780301741817864) (lf 15369543813) (lf 15369543813)) (node (lf 1621361843598311464) (lf 1071933684510441484) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3195157) (lf 9445669823322025230406) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 90119) (lf 3309861) (lf 8707863116264642429008) (lf 90119)) (node (lf 7046766631) (lf 9371909845535072895004) (lf 7046766631) (lf 7046766631)) (node (lf 128107132035209) (lf 882782497342382092) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742819) (lf 8191246158425383026700) (lf 7315742819) (lf 7315742819))) (node (node (lf 11342651529) (lf 3539287) (lf 11342651529) (lf 11342651529)) (node (lf 130854635823270) (lf 1080969474959999016) (lf 130854635823270) (lf 130854635823270)) (node (lf 696389) (lf 999889283538378788) (lf 696389) (lf 696389)) (node (lf 2056439) (lf 8781541969884674048014) (lf 2056439) (lf 2056439))) (node (node (lf 7895918115861830975622) (lf 16107372611) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 1135039059036438572) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 1112518864292118608) (lf 69825364418591) (lf 69825364418591)) (node (lf 68727732019293) (lf 8191246171619522560036) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122606218043535) (lf 7084261378811794538524) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592303) (lf 131956697792612) (lf 4362592303) (lf 4362592303)) (node (lf 107598678076773038304280644) (lf 8707863076682223829000) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358969585) (lf 8560181066288524214332) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 73733) (lf 3211569) (lf 8707908159957497610334) (lf 73733)) (node (lf 1044936279962468516) (lf 9372062967922403770396) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1810629) (lf 1044912086343639052) (lf 1810629) (lf 1810629)) (node (lf 16175177957) (lf 8560289126291302236172) (lf 16175177957) (lf 16175177957))) (node (node (lf 1286285) (lf 3318163) (lf 1286285) (lf 1286285)) (node (lf 483379) (lf 9150593959243499175976) (lf 483379) (lf 483379)) (node (lf 122609976533143) (lf 882808893070671932) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564533) (lf 8707908115977032499214) (lf 7852564533) (lf 7852564533))) (node (node (lf 837756402579759250) (lf 1008892088639291420) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738222026797) (lf 8412670156396781273134) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690051153) (lf 7674476113383164837896) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224653533) (lf 882808885621522474) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2885984291) (lf 9150341751067296202780) (lf 2885984291) (lf 2885984291)) (node (lf 17114325151) (lf 1080987070233313366) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041038983332) (lf 6936669403027247153164) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9482770506746634698944) (lf 8117459212916736180292) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1006706695) (lf 3440955) (lf 1006706695) (lf 1006706695)) (node (lf 24741897609229) (lf 6862963506918730334248) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731087) (lf 882783600276701198) (lf 7449731087) (lf 7449731087)) (node (lf 13503584176538181550126) (lf 7674584203072756809742) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14026907785) (lf 3309933) (lf 14026907785) (lf 14026907785)) (node (lf 1098979476296319140) (lf 1080959579623637036) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8255152219) (lf 990899682174271556) (lf 8255152219) (lf 8255152219)) (node (lf 974951) (lf 8560181047596826542106) (lf 974951) (lf 974951))) (node (node (lf 499741) (lf 954858788715397166) (lf 499741) (lf 499741)) (node (lf 68723570810925) (lf 1008916280579457088) (lf 68723570810925) (lf 68723570810925)) (node (lf 794705) (lf 8707601867903835865096) (lf 794705) (lf 794705)) (node (lf 115457138711704186634747966) (lf 990900775847247914) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 99517413499043) (lf 7822203199355556839452) (lf 99517413499043) (lf 99517413499043)) (node (lf 581699) (lf 98415686901772) (lf 581699) (lf 581699)) (node (lf 131407143526567) (lf 8560027917512914272268) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195149) (lf 8560289157077627813956) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884109) (lf 7084360464600666636328) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728595) (lf 846775146571595802) (lf 1728595) (lf 1728595)) (node (lf 141303419347177) (lf 8117414147233648443406) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1243022086335774724) (lf 3408249) (lf 1243022086335774724) (lf 1243022086335774724)) (node (lf 9076653869361316282518) (lf 1008916279237279788) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861204) (lf 1044943977214443590) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445854497302812360888) (lf 990882084149346340) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 990895282651873420) (lf 1135023664531472468) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557138589) (lf 9372062987713613070400) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504007331) (lf 8117450172732132589576) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841345) (lf 1044957166320730154) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8412526040113757855876) (lf 8265006121918684200988) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12027664488512300269574) (lf 990866690986631176) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789404841) (lf 7674692288364302270476) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326229) (lf 8781641079862801956934) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286739) (lf 3408169) (lf 9445777915210640457808) (lf 286739)) (node (lf 3825541129) (lf 9298167905236374257692) (lf 3825541129) (lf 3825541129)) (node (lf 1044949476249747592) (lf 891811141905858572) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449960491) (lf 9445624755439914237964) (lf 7449960491) (lf 7449960491))) (node (node (lf 7379454317793297612932) (lf 3342681) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3154485289) (lf 954873083440300072) (lf 3154485289) (lf 3154485289)) (node (lf 134155184283858) (lf 1153019921904435236) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056371) (lf 8560226076996030562318) (lf 2056371) (lf 2056371))) (node (node (lf 101165338640520) (lf 131952938606636) (lf 101165338640520) (lf 101165338640520)) (node (lf 33539064422427) (lf 9372080991117006307372) (lf 33539064422427) (lf 33539064422427)) (node (lf 105785658228184424395685918) (lf 1044956071842349148) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889361469) (lf 8560226089090658467876) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 999903581552427150) (lf 9371657643955939688476) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523341883) (lf 1117019164847833190) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681061) (lf 639588115719241740) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224751857) (lf 8117504244514963456060) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2483134469) (lf 3375413) (lf 2483134469) (lf 2483134469)) (node (lf 32438747504683) (lf 6420241643651337650206) (lf 32438747504683) (lf 32438747504683)) (node (lf 1810573) (lf 1062947927746248716) (lf 1810573) (lf 1810573)) (node (lf 16175177901) (lf 8707908114877520871436) (lf 16175177901) (lf 16175177901))) (node (node (lf 9961448981879698046982) (lf 3359079) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1466531) (lf 9371972902526925963304) (lf 1466531) (lf 1466531)) (node (lf 1108007568553853078) (lf 936852084572684348) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114389) (lf 936833390257455130) (lf 16712114389) (lf 16712114389))) (node (node (lf 102265185853586) (lf 864778000074801182) (lf 102265185853586) (lf 102265185853586)) (node (lf 33539064504349) (lf 9297996781644673400884) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838175) (lf 8707493781512778776584) (lf 8657838175) (lf 8657838175)) (node (lf 139104127525053) (lf 1044938474622779434) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15235063971) (lf 6641602571436743295004) (lf 15235063971) (lf 15235063971)) (node (lf 532541) (lf 1117024664016584800) (lf 532541) (lf 532541)) (node (lf 57731273252903) (lf 8117261023746805940236) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195139) (lf 9445624786226239815748) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3277117) (lf 1543626759) (lf 1543626759)) (node (lf 59926403964941) (lf 9150359772062875484200) (lf 59926403964941) (lf 59926403964941)) (node (lf 184724396580942) (lf 936826793187762190) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773452463) (lf 8707601871202370748430) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13959807112) (lf 3260783) (lf 13959807112) (lf 13959807112)) (node (lf 1564857) (lf 1080962878158569516) (lf 1564857) (lf 1564857)) (node (lf 6376087579) (lf 1044942877702815812) (lf 6376087579) (lf 6376087579)) (node (lf 2023655) (lf 8117504225823265783834) (lf 2023655) (lf 2023655))) (node (node (lf 6241624093) (lf 1135002773810544686) (lf 6241624093) (lf 6241624093)) (node (lf 95509714830349899516968988) (lf 1144024269400817728) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 141302345490641) (lf 990866690986557448) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358887647) (lf 1153030364848504874) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 95119098552453) (lf 900818891990007836) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459221260487139394) (lf 630578722608611336) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9076870068535266164902) (lf 846753699786473484) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326221) (lf 9445777908613570691140) (lf 3326221) (lf 3326221)))) (node (node (node (lf 145136138895364) (lf 3195211) (lf 145136138895364) (lf 145136138895364)) (node (lf 1062952877763625100) (lf 9297969753449839362088) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430150867) (lf 1044933530176258074) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837160) (lf 7305793436785970806798) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10182981059645553131524) (lf 3219847) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 8120639541) (lf 8265096202707324796972) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441811996) (lf 990906273405468723) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8523849851) (lf 1071946878649974820) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080595983) (lf 131956428963936) (lf 2080595983) (lf 2080595983)) (node (lf 139101174472861) (lf 1035944475950366804) (lf 139101174472861) (lf 139101174472861)) (node (lf 57731139264581) (lf 8781532959386884407304) (lf 57731139264581) (lf 57731139264581)) (node (lf 70926889590881) (lf 1071986461069115434) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88859811084653856798556166) (lf 1008916278163537948) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044231) (lf 1062947927477813256) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803301) (lf 8781496932788888633356) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293467) (lf 9445732873716808532038) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 8560289170271767347292) (lf 1106053)) (node (lf 92919941079177) (lf 9150611967044938924060) (lf 92919941079177) (lf 92919941079177)) (node (lf 876623) (lf 936825696293617676) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 8707800028486463782924) (lf 1941613) (lf 1941613))) (node (node (lf 352267) (lf 3277149) (lf 352267) (lf 352267)) (node (lf 1369129474180087848) (lf 131954818482216) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1761367) (lf 108863664209962) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 8191345238716696985614) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 32437539397651) (lf 711654513232298012) (lf 32437539397651) (lf 32437539397651)) (node (lf 94905178124558541550665754) (lf 900825490267832366) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699579551) (lf 1153049059969204328) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792889672658288700) (lf 8560280132286187012132) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6510092317) (lf 6862945485923151052828) (lf 6510092317) (lf 6510092317)) (node (lf 12953575599) (lf 139654084493438) (lf 12953575599) (lf 12953575599)) (node (lf 128108474179749) (lf 8117206980551277395980) (lf 128108474179749) (lf 128108474179749)) (node (lf 141304224686273) (lf 8781587031169715273788) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4630814725) (lf 3522869) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 9371720695450234617886) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 1071933685114978316) (lf 6376005711) (lf 6376005711)) (node (lf 16980484269) (lf 9445795892225754628108) (lf 16980484269) (lf 16980484269))) (node (node (lf 81605370723245044522893318) (lf 3539303) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 7852171301) (lf 1144046258022760488) (lf 7852171301) (lf 7852171301)) (node (lf 8120967255) (lf 891820490371940420) (lf 8120967255) (lf 8120967255)) (node (lf 16980549813) (lf 7674692296060883664922) (lf 16980549813) (lf 16980549813))) (node (node (lf 4093878299) (lf 864785696656195628) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860061) (lf 1144024268595511348) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838175) (lf 7305550239107557474312) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513899808129212) (lf 936856480001851434) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 55528894308389) (lf 7822194192156302082076) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197728441) (lf 9372063005305799114848) (lf 141300197728441) (lf 141300197728441)) (node (lf 108203214755541699262988326) (lf 9445426597056309575692) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3383707) (lf 8707800059272789360708) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 4094009357) (lf 7084333443002902364200) (lf 4094009357) (lf 4094009357)) (node (lf 22549364817) (lf 990890333842407438) (lf 22549364817) (lf 22549364817)) (node (lf 1144046262788341934) (lf 936826793187688462) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 221203) (lf 3482023) (lf 221203) (lf 221203)) (node (lf 1564851) (lf 900825490133614636) (lf 1564851) (lf 1564851)) (node (lf 53332555817045) (lf 1062957272185798724) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034793) (lf 8781587012478017601562) (lf 8658034793) (lf 8658034793))) (node (node (lf 51131384569869) (lf 116561655562324) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472891) (lf 9150593972437638709312) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214564942032) (lf 7305757404690416893960) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 140203773386943) (lf 1062963868517138474) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 99517413499013) (lf 9297969746852769595420) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295834821) (lf 98415417835528) (lf 14295834821) (lf 14295834821)) (node (lf 57731273498665) (lf 990868890009813004) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260687) (lf 8191291226307494019142) (lf 3260687) (lf 3260687)))) (node (node (node (lf 145138219294724) (lf 3178833) (lf 145138219294724) (lf 145138219294724)) (node (lf 3154468879) (lf 8412553059507934543912) (lf 3154468879) (lf 3154468879)) (node (lf 1744981) (lf 98417296883748) (lf 1744981) (lf 1744981)) (node (lf 1153054011597586640) (lf 8560172033800502018062) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10268893331) (lf 3441021) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 9371909854331165917228) (lf 12953526453) (lf 12953526453)) (node (lf 16980353181) (lf 999913472794427443) (lf 16980353181) (lf 16980353181)) (node (lf 8523833435) (lf 7674728330355460833316) (lf 8523833435) (lf 8523833435))) (node (node (lf 4228112399) (lf 131956697399396) (lf 4228112399) (lf 4228112399)) (node (lf 139100905906333) (lf 1144030867007455316) (lf 139100905906333) (lf 139100905906333)) (node (lf 64328745951333) (lf 8781541966586139164680) (lf 64328745951333) (lf 64328745951333)) (node (lf 14167680482238421467232) (lf 8117450201319434911804) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 15503515811) (lf 1117002669220626460) (lf 15503515811) (lf 15503515811)) (node (lf 126458200121478) (lf 806229005090111500) (lf 126458200121478) (lf 126458200121478)) (node (lf 136905372803273) (lf 8117450174931155845132) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211553) (lf 9445795924111591833670) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 8781641085360360095824) (lf 155653)) (node (lf 1384489) (lf 1080980469271134236) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 98415686270988) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579047833768) (lf 9445615748240659480588) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10268778629) (lf 3342673) (lf 10268778629) (lf 10268778629)) (node (lf 131403384938639) (lf 7822284270745919422504) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241820741) (lf 936847139790258212) (lf 6241820741) (lf 6241820741)) (node (lf 2007267) (lf 8117459183229922230286) (lf 2007267) (lf 2007267))) (node (node (lf 14429642899) (lf 3441023) (lf 14429642899) (lf 14429642899)) (node (lf 12953526425) (lf 8486529189186280128556) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701855) (lf 1044949474772582480) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816699) (lf 8781532974780047196196) (lf 17114816699) (lf 17114816699))) (node (node (lf 105014032031887) (lf 1144050654995529848) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298010295745849426076) (lf 1135030264822464608) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 64328745918533) (lf 8707854069482969071624) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304359002353) (lf 7674737350748855124028) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1335443) (lf 3440943) (lf 9445777921807710224476) (lf 1335443)) (node (lf 128104447385737) (lf 1135039057962696732) (lf 128104447385737) (lf 128104447385737)) (node (lf 1810641) (lf 999876089398845452) (lf 1810641) (lf 1810641)) (node (lf 1639378441399517228) (lf 8707854071681992327180) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 9887652997285959254020) (lf 3244383) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 167130062749736) (lf 1080980470076440616) (lf 167130062749736) (lf 167130062749736)) (node (lf 122609976631495) (lf 129754385449002) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566549) (lf 8560289127390813863950) (lf 8389566549) (lf 8389566549))) (node (node (lf 85232590957988797898440714) (lf 109961633005596) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126004372998078618) (lf 1135017068938100782) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139652943757470) (lf 630578717441228808) (lf 139652943757470) (lf 139652943757470)) (node (lf 139105067180221) (lf 8781650068370359042084) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 158336117375006) (lf 8412471988117571960860) (lf 158336117375006) (lf 158336117375006)) (node (lf 17114325179) (lf 1080987070099095636) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229092) (lf 9445372553860781031436) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 9482770506747171700960) (lf 8707863105269526151228) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 13221601413) (lf 13221601413)) (node (lf 4094009387) (lf 1144046257351671838) (lf 4094009387) (lf 4094009387)) (node (lf 5302181903) (lf 846775145766289422) (lf 5302181903) (lf 5302181903)) (node (lf 13503584176538450182190) (lf 6936714440123032567822) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9597722761) (lf 3195245) (lf 9597722761) (lf 9597722761)) (node (lf 846777897163571364) (lf 900815594528817196) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 189124053827668) (lf 936856482619195460) (lf 189124053827668) (lf 189124053827668)) (node (lf 2023543) (lf 8707745992987516633114) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069837) (lf 1116987275789402156) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311917) (lf 1144024268998164538) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510321745) (lf 7674539163777948139528) (lf 6510321745) (lf 6510321745)) (node (lf 70927023726687) (lf 1071964470836232234) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88255274414894044227608580) (lf 9297933718055750565916) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140750441922744) (lf 1135043461646352504) (lf 140750441922744) (lf 140750441922744)) (node (lf 131407277777063) (lf 7674584201973245181964) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293449) (lf 8707854102468317904964) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 103915460010125) (lf 9297942731852075089960) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206729) (lf 1153019920428040206) (lf 15101206729) (lf 15101206729)) (node (lf 141303419363561) (lf 7231970431693979353102) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161207443) (lf 3539315) (lf 14161207443) (lf 14161207443)) (node (lf 2023615) (lf 9371810775139363586092) (lf 2023615) (lf 2023615)) (node (lf 53332555767837) (lf 990900775847247923) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905641238713) (lf 882795691481841700) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 120956816408716) (lf 1008922874964869204) (lf 120956816408716) (lf 120956816408716)) (node (lf 139100906021037) (lf 1135039060378615872) (lf 139100906021037) (lf 139100906021037)) (node (lf 106993846205060452603936802) (lf 9445579717244617195528) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 2105473) (lf 1062970465587003434) (lf 2105473) (lf 2105473))) (node (node (lf 8412490009117514285188) (lf 9297996768450533867548) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276696404100) (lf 1112496869227397128) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1621361843598295080) (lf 1152998479011069964) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3227925) (lf 8191345269503022563398) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155655) (lf 3326245) (lf 8781650092559614853200) (lf 155655)) (node (lf 2751766537) (lf 8412724189696705167388) (lf 2751766537) (lf 2751766537)) (node (lf 1044949476249747652) (lf 882803942651101196) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8255283307) (lf 8560181039900245147660) (lf 8255283307) (lf 8255283307))) (node (node (lf 13490135177) (lf 3211609) (lf 13490135177) (lf 13490135177)) (node (lf 130853629116558) (lf 9150449844055423057960) (lf 130853629116558) (lf 130853629116558)) (node (lf 958549) (lf 999889285216452644) (lf 958549) (lf 958549)) (node (lf 2023603) (lf 9445624756539425865742) (lf 2023603) (lf 2023603))) (node (node (lf 101165338640520) (lf 864783491928686632) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711622809) (lf 1144046258291195948) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664186958) (lf 1071971072536854608) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 68727732019261) (lf 8707755005684329529380) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 122608365592719) (lf 7895918118056491204636) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592287) (lf 1117018065336205412) (lf 4362592287) (lf 4362592287)) (node (lf 107598678076773038304280612) (lf 9445804897225986129928) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358969537) (lf 8707755018878469062716) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 8781713150650979549278) (lf 2483101701)) (node (lf 1044928033423917192) (lf 9372080982320913285148) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1941701) (lf 1044933529236733964) (lf 1941701) (lf 1941701)) (node (lf 132507057823917) (lf 8707863078881247084556) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1417357) (lf 3309923) (lf 1417357) (lf 1417357)) (node (lf 417827) (lf 9298167911833444024360) (lf 417827) (lf 417827)) (node (lf 1108007568553951430) (lf 891816092325429308) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852433461) (lf 7674584209669826576410) (lf 7852433461) (lf 7852433461))) (node (node (lf 86871888846994) (lf 131951865561116) (lf 86871888846994) (lf 86871888846994)) (node (lf 35738222026781) (lf 1080980470479093806) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329693) (lf 8117197971152999383048) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224653501) (lf 891816085010481194) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2886000675) (lf 9297915703657241051164) (lf 2886000675) (lf 2886000675)) (node (lf 9371810785588751483038) (lf 1080989269927690336) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892455) (lf 7231817308207136849932) (lf 1892455) (lf 1892455)) (node (lf 9482770504547611443392) (lf 8191246189211708604484) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1543577607) (lf 3522875) (lf 1543577607) (lf 1543577607)) (node (lf 59926403964965) (lf 7084324435803647606824) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929432590) (lf 891811142040076302) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735783) (lf 8117306060842591354894) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9530605704) (lf 3342701) (lf 9530605704) (lf 9530605704)) (node (lf 417831) (lf 6862999537914772619308) (lf 417831) (lf 417831)) (node (lf 6241869851) (lf 990899678147739716) (lf 6241869851) (lf 6241869851)) (node (lf 974935) (lf 8707755000186771390490) (lf 974935) (lf 974935))) (node (node (lf 761885) (lf 1008901984243941422) (lf 761885) (lf 761885)) (node (lf 68723570810909) (lf 131954818678848) (lf 68723570810909) (lf 68723570810909)) (node (lf 1056865) (lf 882780298319052808) (lf 1056865) (lf 1056865)) (node (lf 115457138711704186634616894) (lf 999907975236206634) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905692565667) (lf 8264925057125391384604) (lf 125905692565667) (lf 125905692565667)) (node (lf 680003) (lf 135803645329459) (lf 680003) (lf 680003)) (node (lf 131407143297191) (lf 8707601870102859120652) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244301) (lf 8707863109667572662340) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3293511) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103365704188044) (lf 8264952085320225423400) (lf 103365704188044) (lf 103365704188044)) (node (lf 6107603027) (lf 882803943590625306) (lf 6107603027) (lf 6107603027)) (node (lf 132507057856721) (lf 8191201123528620867598) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1243039678521819140) (lf 3449251) (lf 1243039678521819140) (lf 1243039678521819140)) (node (lf 1515577) (lf 131954818514988) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 1062958375723958342) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153058410315284664) (lf 999889283538305060) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120958896808076) (lf 1144030863786229844) (lf 120958896808076) (lf 120958896808076)) (node (lf 139101174472885) (lf 9372081002112122585152) (lf 139101174472885) (lf 139101174472885)) (node (lf 126459139874978) (lf 8191237149027105013768) (lf 126459139874978) (lf 126459139874978)) (node (lf 70927023808609) (lf 1071978764487606314) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 3154452519) (lf 1080969474154692636) (lf 3154452519) (lf 3154452519)) (node (lf 12027736546106338197510) (lf 990866692798906376) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835915977) (lf 8117414146134136815628) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162395) (lf 9445723866517553774662) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548883) (lf 3457321) (lf 8781713142954398154832) (lf 548883)) (node (lf 7046897705) (lf 9371954881531346681884) (lf 7046897705) (lf 7046897705)) (node (lf 1044949476249731208) (lf 891789700019830796) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7181459499) (lf 8117504218126684389388) (lf 7181459499) (lf 7181459499))) (node (node (lf 106507) (lf 3178845) (lf 106507) (lf 106507)) (node (lf 4362461229) (lf 1008916278968844328) (lf 4362461229) (lf 4362461229)) (node (lf 134154714497220) (lf 103366105989162) (lf 134154714497220) (lf 134154714497220)) (node (lf 1859795) (lf 8707800029585975410702) (lf 1859795) (lf 1859795))) (node (node (lf 101165338640520) (lf 131956428505099) (lf 101165338640520) (lf 101165338640520)) (node (lf 34638576050203) (lf 7084360467899201519662) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862871) (lf 1071977669606621276) (lf 140202833862871) (lf 140202833862871)) (node (lf 68727329366109) (lf 8707800041680603316260) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4362330141) (lf 6346436651858344083484) (lf 4362330141) (lf 4362330141)) (node (lf 8523341871) (lf 1144040762612105318) (lf 8523341871) (lf 8523341871)) (node (lf 125909316706469) (lf 7231763265011608305676) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304224751841) (lf 8191291220809935880252) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 4630618117) (lf 4630618117)) (node (lf 32438747488291) (lf 7895981169550786134046) (lf 32438747488291) (lf 32438747488291)) (node (lf 1941645) (lf 1062926485860220940) (lf 1941645) (lf 1941645)) (node (lf 16980484325) (lf 8781695091172493295628) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961593097067773902854) (lf 3408231) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1466515) (lf 1080990365681238056) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 1112503469786923068) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114357) (lf 990876586591207450) (lf 16712114357) (lf 16712114357))) (node (node (lf 1286173) (lf 774711505085366312) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 9298023803242437673012) (lf 68723570860085) (lf 68723570860085)) (node (lf 794719) (lf 8781280757807751200776) (lf 794719) (lf 794719)) (node (lf 9445872513900345131228) (lf 1062952873400696874) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1017911383462019235) (lf 6862963500321660567580) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8657575997) (lf 1135039062526099552) (lf 8657575997) (lf 8657575997)) (node (lf 61029808365607) (lf 8559982881516640485388) (lf 61029808365607) (lf 61029808365607)) (node (lf 3252619) (lf 8117504248913009967172) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617368583) (lf 3309885) (lf 2617368583) (lf 2617368583)) (node (lf 4094009381) (lf 9297933724652820332584) (lf 4094009381) (lf 4094009381)) (node (lf 22549241934) (lf 936847138313863182) (lf 22549241934) (lf 22549241934)) (node (lf 139654084813030) (lf 8781388847497343172622) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 13959790728) (lf 3285391) (lf 13959790728) (lf 13959790728)) (node (lf 1515687) (lf 9297969755648862617644) (lf 1515687) (lf 1515687)) (node (lf 6107586587) (lf 1044942873676283972) (lf 6107586587) (lf 6107586587)) (node (lf 2023639) (lf 8191291202118238208026) (lf 2023639) (lf 2023639))) (node (node (lf 4093878285) (lf 954868684320047168) (lf 4093878285) (lf 4093878285)) (node (lf 106115557187765) (lf 8265096213702441074752) (lf 106115557187765) (lf 106115557187765)) (node (lf 1153045214564942032) (lf 1071931485487185928) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358887615) (lf 990906273405468714) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125905692598437) (lf 8264952078723155656732) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459212463387459588) (lf 806222407751811080) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9076870067985174806694) (lf 882782497342308364) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162383) (lf 8781713136357328388164) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1188972292462395396) (lf 3293515) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1433647) (lf 9371756729744811786280) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1062947928685772826) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919587536) (lf 7674728318260832927758) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1243039680132513796) (lf 3375485) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 4362543145) (lf 1080980470344876076) (lf 4362543145) (lf 4362543145)) (node (lf 15101304989) (lf 990906279244038224) (lf 15101304989) (lf 15101304989)) (node (lf 8389615723) (lf 7231970443788607258660) (lf 8389615723) (lf 8389615723))) (node (node (lf 6375596059) (lf 1117015863091724384) (lf 6375596059) (lf 6375596059)) (node (lf 103915996946589) (lf 131955624050772) (lf 103915996946589) (lf 103915996946589)) (node (lf 57731139264549) (lf 9445615746041636225032) (lf 57731139264549) (lf 57731139264549)) (node (lf 70926889590849) (lf 1153052355081388074) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11745435815) (lf 1026930676673052700) (lf 11745435815) (lf 11745435815)) (node (lf 117661167575174) (lf 1153019920025387016) (lf 117661167575174) (lf 117661167575174)) (node (lf 132506789388489) (lf 9445579719443640451084) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326235) (lf 8707908146763358076998) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 8707863122861712195676) (lf 1204357)) (node (lf 128104447402149) (lf 9298185919634883772444) (lf 128104447402149) (lf 128104447402149)) (node (lf 647179) (lf 1112503466565697548) (lf 647179) (lf 647179)) (node (lf 68726792478821) (lf 8781587004781436207116) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1155085) (lf 3293533) (lf 1155085) (lf 1155085)) (node (lf 1369129474180087848) (lf 1117002670025932840) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6376054867) (lf 114361222430762) (lf 6376054867) (lf 6376054867)) (node (lf 8389599349) (lf 8560280120191559106574) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738724379) (lf 756690509506084892) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001528627387) (lf 8265006131814288850990) (lf 138001528627387) (lf 138001528627387)) (node (lf 139653010940118) (lf 1153051258992459884) (lf 139653010940118) (lf 139653010940118)) (node (lf 114852675792889672121417788) (lf 8707854084876131860516) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 158333969612828) (lf 7084306414808068325404) (lf 158333969612828) (lf 158333969612828)) (node (lf 12953575583) (lf 1144050658216755320) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079461) (lf 8190993956846249820172) (lf 134706081079461) (lf 134706081079461)) (node (lf 141303956250849) (lf 9445669817824467091516) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 6862972508620426952734) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 1153019920293822476) (lf 7449747535) (lf 7449747535)) (node (lf 1135039063399366828) (lf 9445804899425009385484) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10671480967) (lf 3228009) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337380) (lf 9298275998224501112872) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967253) (lf 891820486345408580) (lf 8120967253) (lf 8120967253)) (node (lf 16443547861) (lf 8117414153830718210074) (lf 16443547861) (lf 16443547861))) (node (node (lf 6241361947) (lf 954857689203769388) (lf 6241361947) (lf 6241361947)) (node (lf 35738221977645) (lf 1080987067951611956) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321745) (lf 7674485120582419595272) (lf 6510321745) (lf 6510321745)) (node (lf 9335178535360133824700) (lf 990899676335603754) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88253503491431971867082756) (lf 7895981168451274506268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115624304824) (lf 9372081019704308629600) (lf 106115624304824) (lf 106115624304824)) (node (lf 108203214782563297027211302) (lf 738667307521572876) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178761) (lf 8781587035567761784900) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 7315365933) (lf 8264925063722461151272) (lf 7315365933) (lf 7315365933)) (node (lf 16174948553) (lf 990869991333789710) (lf 16174948553) (lf 16174948553)) (node (lf 139654017630382) (lf 990869989521440782) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 679955) (lf 3359091) (lf 679955) (lf 679955)) (node (lf 1466535) (lf 8265006130714777223212) (lf 1466535) (lf 1466535)) (node (lf 68725987057755) (lf 1071964475467087940) (lf 68725987057755) (lf 68725987057755)) (node (lf 8121032761) (lf 9445669799132769419290) (lf 8121032761) (lf 8121032761))) (node (node (lf 103914386186381) (lf 123158725328992) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399665325) (lf 9298167925027583557696) (lf 103916399665325) (lf 103916399665325)) (node (lf 140752589668560) (lf 7674692286165279014920) (lf 140752589668560) (lf 140752589668560)) (node (lf 9445881521099734106334) (lf 1071971067906097194) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229502117) (lf 7084387479601361141788) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369576645) (lf 846775145363636232) (lf 15369576645) (lf 15369576645)) (node (lf 66527500754985) (lf 999876089398771724) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293455) (lf 8560226107782356140102) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10268778631) (lf 3211601) (lf 10268778631) (lf 10268778631)) (node (lf 7449468971) (lf 9150422822457658785832) (lf 7449468971) (lf 7449468971)) (node (lf 6241820755) (lf 846775147242684452) (lf 6241820755) (lf 6241820755)) (node (lf 1007733) (lf 8707745986390446866446) (lf 1007733) (lf 1007733))) (node (node (lf 10671562903) (lf 3539325) (lf 10671562903) (lf 10671562903)) (node (lf 12416622761) (lf 1080987067414741036) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266232471708) (lf 999913478498795600) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8523833403) (lf 8117450188125295378468) (lf 8523833403) (lf 8523833403))) (node (node (lf 6375596047) (lf 136355549216888) (lf 6375596047) (lf 6375596047)) (node (lf 7084401006900703232156) (lf 1144031966519083094) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 59930430971973) (lf 8117504215927661133832) (lf 59930430971973) (lf 59930430971973)) (node (lf 14167680482238421270592) (lf 8191237177614407335996) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 11745419399) (lf 1135017067730141212) (lf 11745419399) (lf 11745419399)) (node (lf 128106595147973) (lf 1112473779751305228) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 8191237151226128269324) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244321) (lf 9445804931310846591046) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 9445723872015111913552) (lf 286725)) (node (lf 2751782949) (lf 9371900838335818137628) (lf 2751782949) (lf 2751782949)) (node (lf 128107132035269) (lf 135799081615372) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052578913616040) (lf 7674737324360576057356) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13490004101) (lf 3195219) (lf 13490004101) (lf 13490004101)) (node (lf 131404458745999) (lf 8265006128515753967656) (lf 131404458745999) (lf 131404458745999)) (node (lf 7852499029) (lf 936838890433151012) (lf 7852499029) (lf 7852499029)) (node (lf 2007251) (lf 8191246159524894654478) (lf 2007251) (lf 2007251))) (node (node (lf 14429708439) (lf 3539327) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 9150611975841031946284) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451415) (lf 1044949470746050640) (lf 69825364451415) (lf 69825364451415)) (node (lf 139654890217658) (lf 7674737337554715590692) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 122606218076303) (lf 1144052854018785404) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808193998979228) (lf 1144037464077221984) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 64328745918501) (lf 8781641045777941495816) (lf 64328745918501) (lf 64328745918501)) (node (lf 141304359002337) (lf 8117459208518689669180) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 89070240841860) (lf 3522863) (lf 8781713149551467921500) (lf 89070240841860)) (node (lf 128105521160329) (lf 1144046257217454108) (lf 128105521160329) (lf 128105521160329)) (node (lf 1941713) (lf 999897532962947084) (lf 1941713) (lf 1941713)) (node (lf 1639378441399468076) (lf 8781641047976964751372) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 11610988677) (lf 3277151) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 8412724196293774934056) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 130853897093162) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566517) (lf 8707863079980758712334) (lf 8389566517) (lf 8389566517))) (node (node (lf 87421711769747) (lf 954848893110747164) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548349) (lf 1144024268192858158) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 7231754255613330292744) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 8707908128071660404772) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 158336117375004) (lf 8486258964412544385052) (lf 158336117375004) (lf 158336117375004)) (node (lf 12819226783) (lf 9371954912317672259668) (lf 12819226783) (lf 12819226783)) (node (lf 8707908163813707907236) (lf 6051225687487578062860) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 9482770506747171700928) (lf 9445795918614033694780) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 13221798021) (lf 13221798021)) (node (lf 3020251149) (lf 6420241649148895789096) (lf 3020251149) (lf 3020251149)) (node (lf 7449862223) (lf 1112492471583473678) (lf 7449862223) (lf 7449862223)) (node (lf 13503516619794991923246) (lf 7231862345302922264590) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026924173) (lf 3244397) (lf 14026924173) (lf 14026924173)) (node (lf 9002857885867424759972) (lf 7822203208151649861676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376104027) (lf 1112503470323793988) (lf 6376104027) (lf 6376104027)) (node (lf 991351) (lf 7674737332057157451802) (lf 991351) (lf 991351))) (node (node (lf 51131384569883) (lf 1135001674298916908) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311901) (lf 8265096210403906191418) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657838173) (lf 7231862342004387381256) (lf 8657838173) (lf 8657838173)) (node (lf 69827243663455) (lf 1153029265336860714) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 95119098552483) (lf 9371720694350722990108) (lf 95119098552483) (lf 95119098552483)) (node (lf 140750441906360) (lf 1144050660901109880) (lf 140750441906360) (lf 140750441906360)) (node (lf 128108608413863) (lf 8117306059743079727116) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326217) (lf 8781641078763290329156) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884133) (lf 9371729708147047514152) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948553) (lf 806234503587856410) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074449) (lf 7305757407988951777294) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161240211) (lf 3252619) (lf 14161240211) (lf 14161240211)) (node (lf 1368215) (lf 954873083708735532) (lf 1368215) (lf 1368215)) (node (lf 68725987057693) (lf 990900781685899334) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956185273) (lf 891802890870800420) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120958896808090) (lf 131955623657556) (lf 120958896808090) (lf 120958896808090)) (node (lf 139100906021021) (lf 1144046259633373248) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504023779) (lf 7305793433487435923464) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841401) (lf 1071977664975962154) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8412526037914533249156) (lf 900825489059872796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 891811141637423112) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 7231970430594467725324) (lf 132506789404901) (lf 132506789404901)) (node (lf 3277077) (lf 8560280150977884684358) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286727) (lf 3162407) (lf 9445732879214366670928) (lf 286727)) (node (lf 7046766629) (lf 1080987066340999196) (lf 7046766629) (lf 7046766629)) (node (lf 936859236700815496) (lf 882782500765073420) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315742763) (lf 8707754992490189996044) (lf 7315742763) (lf 7315742763))) (node (node (lf 13490266249) (lf 3227993) (lf 13490266249) (lf 13490266249)) (node (lf 130854635823246) (lf 9298023796645367906344) (lf 130854635823246) (lf 130854635823246)) (node (lf 6241820741) (lf 1044933530847346724) (lf 6241820741) (lf 6241820741)) (node (lf 2056419) (lf 8117504219226196017166) (lf 2056419) (lf 2056419))) (node (node (lf 10268885128) (lf 1008900880973791243) (lf 10268885128) (lf 10268885128)) (node (lf 9150449853405299277976) (lf 9298276000423524368428) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105784551419033653416149022) (lf 1153035865829670992) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889492573) (lf 8117504231320823922724) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 855771350710796430) (lf 8264852999531353325596) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523358271) (lf 1144039663100477540) (lf 8523358271) (lf 8523358271)) (node (lf 107598678058756990325784612) (lf 5682236762817187397644) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 141304358904033) (lf 8781541995173441486908) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630585349) (lf 3309873) (lf 9445804952201567518828) (lf 4630585349)) (node (lf 1044936279962468488) (lf 6641584558137745408030) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1613965) (lf 1044912087350706188) (lf 1613965) (lf 1613965)) (node (lf 16980517101) (lf 8781650055176219508748) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171471) (lf 3391845) (lf 1171471) (lf 1171471)) (node (lf 1482931) (lf 1080989266169593896) (lf 1482931) (lf 1482931)) (node (lf 1108007568553951382) (lf 936852081955274803) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980582645) (lf 8560027925209495666714) (lf 16980582645) (lf 16980582645))) (node (node (lf 102265185861787) (lf 774706007527227422) (lf 102265185861787) (lf 102265185861787)) (node (lf 68723839311931) (lf 7084387492795500675124) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338141) (lf 8190984947447971807240) (lf 6510338141) (lf 6510338141)) (node (lf 141304224522429) (lf 936852081955274794) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6644129827) (lf 9371702679952213475356) (lf 6644129827) (lf 6644129827)) (node (lf 1581121) (lf 9298185957018279116896) (lf 1581121) (lf 1581121)) (node (lf 57731273482311) (lf 7305604284502109274124) (lf 57731273482311) (lf 57731273482311)) (node (lf 9482761497348356702400) (lf 8560181070686570725444) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2617319431) (lf 3178813) (lf 2617319431) (lf 2617319431)) (node (lf 33538124898317) (lf 8264916056523206393896) (lf 33538124898317) (lf 33538124898317)) (node (lf 1712209) (lf 891790799531458574) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 8191093037137563779086) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 114358739894408) (lf 3162479) (lf 114358739894408) (lf 114358739894408)) (node (lf 93696104730989123072213014) (lf 7084360466799689891884) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376087635) (lf 999906881429028932) (lf 6376087635) (lf 6376087635)) (node (lf 2040055) (lf 8781541976481743814682) (lf 2040055) (lf 2040055))) (node (node (lf 4093878285) (lf 131953073520686) (lf 4093878285) (lf 4093878285)) (node (lf 68723570745373) (lf 1117002671636545600) (lf 68723570745373) (lf 68723570745373)) (node (lf 8657838161) (lf 891787497708011528) (lf 8657838161) (lf 8657838161)) (node (lf 115457138711701987074490430) (lf 1044943972181000234) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 125906229436579) (lf 6862999529118679597084) (lf 125906229436579) (lf 125906229436579)) (node (lf 811075) (lf 630578718045208584) (lf 811075) (lf 811075)) (node (lf 9076870068535266394278) (lf 8781388846397831544844) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260685) (lf 8781650085962545086532) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 129753983254668) (lf 8412526037910170271784) (lf 129753983254668) (lf 129753983254668)) (node (lf 6107619411) (lf 891811142845382682) (lf 6107619411) (lf 6107619411)) (node (lf 141303419347153) (lf 8707709957593427836942) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1243039680132513810) (lf 3539321) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 4362543157) (lf 1117002670294368300) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861148) (lf 1071965574978715718) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1121531563521933496) (lf 1044925280483098660) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1302559) (lf 1008923974476496982) (lf 1302559) (lf 1302559)) (node (lf 106115557073053) (lf 963886881912307796) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876069) (lf 8560172030501967134728) (lf 1876069) (lf 1876069)) (node (lf 70927023808577) (lf 1071984262045827114) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6912548903) (lf 9298023790048298139676) (lf 6912548903) (lf 6912548903)) (node (lf 12027736550504384708614) (lf 1044933528968298504) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835915945) (lf 8191201122429109239820) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195163) (lf 8560289158177139441734) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548899) (lf 3522857) (lf 9445795929609149972560) (lf 548899)) (node (lf 7046766601) (lf 8486529180390187106332) (lf 7046766601) (lf 7046766601)) (node (lf 647235) (lf 936825693676134412) (lf 647235) (lf 647235)) (node (lf 8255266859) (lf 8191291194421656813580) (lf 8255266859) (lf 8255266859))) (node (node (lf 122891) (lf 3195229) (lf 122891) (lf 122891)) (node (lf 4362461225) (lf 1026930677478359080) (lf 4362461225) (lf 4362461225)) (node (lf 1098999269653364932) (lf 107764152565802) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1859763) (lf 8781587005880947834894) (lf 1859763) (lf 1859763))) (node (node (lf 12349284488) (lf 131956428505155) (lf 12349284488) (lf 12349284488)) (node (lf 67623924883483) (lf 7822230230848925761582) (lf 67623924883483) (lf 67623924883483)) (node (lf 123710025162911) (lf 1153042462899437660) (lf 123710025162911) (lf 123710025162911)) (node (lf 68726792364093) (lf 8781587017975575740452) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6509813789) (lf 6420223628153316507676) (lf 6509813789) (lf 6509813789)) (node (lf 8523341855) (lf 136355549610104) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132901) (lf 7305550241306580729868) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304224751809) (lf 8560226102284798001212) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 303109) (lf 3424565) (lf 303109) (lf 303109)) (node (lf 58827831894059) (lf 8264916051025648255006) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062970472298741900) (lf 1071933684510515212) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 139104127590573) (lf 9445777877827245113356) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593105863866925062) (lf 3424615) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1482805) (lf 1117024660258488360) (lf 1482805) (lf 1482805)) (node (lf 6510272597) (lf 1044938479656304700) (lf 6510272597) (lf 6510272597)) (node (lf 16980549861) (lf 1044919782924959770) (lf 16980549861) (lf 16980549861))) (node (node (lf 237595) (lf 954855490180513832) (lf 237595) (lf 237595)) (node (lf 33539064438813) (lf 131954818580532) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329681) (lf 6936615357632695353352) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872513900345131196) (lf 1153024867290284074) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351717) (lf 7084324429206577840156) (lf 1351717) (lf 1351717)) (node (lf 532537) (lf 1144046261780856928) (lf 532537) (lf 532537)) (node (lf 61029808136231) (lf 8707556834106585333772) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 8191291225207982391364) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 3020201997) (lf 9371720700947792756776) (lf 3020201997) (lf 3020201997)) (node (lf 184724396580942) (lf 936826795805245454) (lf 184724396580942) (lf 184724396580942)) (node (lf 131957436235950) (lf 882783596853936142) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1204243) (lf 3309935) (lf 1204243) (lf 1204243)) (node (lf 1515671) (lf 7084387488397454164012) (lf 1515671) (lf 1515671)) (node (lf 8255135771) (lf 1062957271447273523) (lf 8255135771) (lf 8255135771)) (node (lf 2039929) (lf 8560226083593100328986) (lf 2039929) (lf 2039929))) (node (node (lf 6241361933) (lf 1008911879848591424) (lf 6241361933) (lf 6241361933)) (node (lf 106115557187757) (lf 1080980471687053376) (lf 106115557187757) (lf 106115557187757)) (node (lf 123709958095056) (lf 1152996279987814408) (lf 123709958095056) (lf 123709958095056)) (node (lf 141304358756543) (lf 999913472794427434) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 125906229469349) (lf 1080962877084827676) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459221259480481796) (lf 806229004821676040) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 891789696731267084) (lf 1908841) (lf 1908841)) (node (lf 3211535) (lf 9445795923012080205892) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1188972292462395396) (lf 3342667) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3154468903) (lf 7084387486198430908456) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 1071955127940530202) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837136) (lf 8117450176030667472910) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (node (lf 8120705081) (lf 9298113870836938735660) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218653) (lf 990906275217506384) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615707) (lf 7674692301558441803812) (lf 8389615707) (lf 8389615707))) (node (node (lf 2080563215) (lf 1135030261601239136) (lf 2080563215) (lf 2080563215)) (node (lf 139100905971885) (lf 1117009269243183188) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930162520133) (lf 8117459179931387346952) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926889394241) (lf 7305793462074738245692) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 15503532199) (lf 1035937875927810076) (lf 15503532199) (lf 15503532199)) (node (lf 126457260597382) (lf 806222408020246540) (lf 126457260597382) (lf 126457260597382)) (node (lf 132506789388457) (lf 7305793435686459179020) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440927) (lf 9445777909713082318918) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 8781650099156684619868) (lf 1335429)) (node (lf 128104447402121) (lf 1080990364875931676) (lf 128104447402121) (lf 128104447402121)) (node (lf 876635) (lf 990868890009886732) (lf 876635) (lf 876635)) (node (lf 68726792429613) (lf 9445669791436188024844) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1206980094170578948) (lf 3342685) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 167128854790184) (lf 1135017068535447592) (lf 167128854790184) (lf 167128854790184)) (node (lf 5839151175) (lf 135803645329450) (lf 5839151175) (lf 5839151175)) (node (lf 8121131109) (lf 8707854072781503954958) (lf 8121131109) (lf 8121131109))) (node (node (lf 85231410240267290920763402) (lf 774704908015599644) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 138001394393243) (lf 8412580084404233699374) (lf 138001394393243) (lf 138001394393243)) (node (lf 123160269340830) (lf 1153052358504087662) (lf 123160269340830) (lf 123160269340830)) (node (lf 114852675792886373586534460) (lf 8781641061171104284708) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 158336117096476) (lf 900812294920142876) (lf 158336117096476) (lf 158336117096476)) (node (lf 17114341567) (lf 1144052857240010876) (lf 17114341567) (lf 17114341567)) (node (lf 130307497435301) (lf 8559928838321111941132) (lf 130307497435301) (lf 130307497435301)) (node (lf 141303956250817) (lf 8191345264005464424508) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 131954818400286) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436465167) (lf 806229005224329230) (lf 5436465167) (lf 5436465167)) (node (lf 1957999) (lf 7231817309306648477710) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 3309929) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447589) (lf 9372062974519473537064) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549304248956272724) (lf 1112497972765573188) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16443547829) (lf 7305793443383040573466) (lf 16443547829) (lf 16443547829))) (node (node (lf 1946378253) (lf 963864888458526764) (lf 1946378253) (lf 1946378253)) (node (lf 35738221977629) (lf 1144046258828066868) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838173) (lf 8117206978352254140424) (lf 8657838173) (lf 8657838173)) (node (lf 9445872510601273245884) (lf 999906875724562474) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 88255274414894044227608610) (lf 8264916049926136627228) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1153027620231151800) (lf 1080990369707769956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407277777123) (lf 6936714439023520940044) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211529) (lf 9445669822222513602628) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 7315234829) (lf 8412499016312405999656) (lf 7315234829) (lf 7315234829)) (node (lf 1712329) (lf 1044933529370951694) (lf 1712329) (lf 1712329)) (node (lf 132507192107241) (lf 999877188910399502) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1812127763) (lf 3391859) (lf 1812127763) (lf 1812127763)) (node (lf 1466519) (lf 1080969475228434476) (lf 1466519) (lf 1466519)) (node (lf 68725718605909) (lf 1153029268759904324) (lf 68725718605909) (lf 68725718605909)) (node (lf 113643749955258445950943288) (lf 8560280126788628873242) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506572230797) (lf 16107765912) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399665309) (lf 9371954901322555981888) (lf 103916399665309) (lf 103916399665309)) (node (lf 140752589652176) (lf 8117414143935113560072) (lf 140752589652176) (lf 140752589652176)) (node (lf 9445881521099734106302) (lf 1153035862406725674) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229436549) (lf 900822190524940316) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 882780298319126536) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500738601) (lf 1044912086343565324) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326223) (lf 8707800060372300988486) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11342520455) (lf 3244369) (lf 11342520455) (lf 11342520455)) (node (lf 7449468943) (lf 9297996775047603634216) (lf 7449468943) (lf 7449468943)) (node (lf 5704933445) (lf 882803944261713956) (lf 5704933445) (lf 5704933445)) (node (lf 111830139851395718072385586) (lf 8781532962685419290638) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893319) (lf 3359103) (lf 10268893319) (lf 10268893319)) (node (lf 12416622745) (lf 9150593961442522431532) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 999913474472263760) (lf 1826911) (lf 1826911)) (node (lf 8255266875) (lf 8191237164420267802660) (lf 8255266875) (lf 8255266875))) (node (node (lf 6375858207) (lf 138554572472444) (lf 6375858207) (lf 6375858207)) (node (lf 9298023808194401697964) (lf 1026943873765376096) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 59930430971941) (lf 8191291192222633558024) (lf 59930430971941) (lf 59930430971941)) (node (lf 14167680482238152835136) (lf 8560172059089269456956) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 15503581351) (lf 1144024266984898588) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 738667308125552652) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063176) (lf 8560172032700990390284) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277089) (lf 8191345275000580702288) (lf 3277089) (lf 3277089)))))))
set_option maxRecDepth 524288 in
private def p35324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f420d84191ff23fac312854502a6461e464906f09dd460e8bb843323054616189823ca307113c1d9916711e620ac8c0c2a122ff09d48bec0c300b603528b3c41b118a18948b3517b8ea645e62a88520a2ef45d47c682491e5945d612e82451ea145ce0a984ee89ef106c27b91718c4a2314479887d22dd2156014915089ef10fc7448f8d076a050c27b87650786153c0568adc82873e34707916711e620ac15082a504ea081406180210036008c02d8d79005208340508f0d0fa222ac42a9171026a050c0968ecca2e30d4c15b827103c145be2a4845aa2cf383c20e87cb22d913de7c68765083a149c8b58fe922ce0f0c46584f71156383c3e8916d829e028a8b5cf8d02b21064277916991362354440845aa2cf149c20d86251f1a1d9420e83c309ee383c0a791658146458e3e9915f90ae221422d44f78a4e0ed48af84f722c302a4571515f887e3a2422d8883110a22ac42b882f10060a840d382750276030c7668021025945767c887531f1d456e20d8ff11f1209743125159805202828abc45b054a45568948882a2a721f422d5151883644ea8a7c6d50da214928a6c6d50da214728a5c2dd0d2e173a45fc8bf07ad1b96372869aa2930adc0f35147805201d2875c13921d644823f8c8d50fe145166fb8fb104c6028c3e488f10fda048c1898f38a2871d4c29047298082024a391c7230e521a6a8a0c06107fe0fda89fc20f210144f60ff828aa1c7230c46588f111561fb43e890e2a27744c405051398e2e098c0ad91378c4a41040515135a2322272899c2b50566009a898d0410c4944be45588cb0c4941fe014821720fd44b62e183fd07ed44ae3d786510f5144a6455882ea24f221444f8453083213b2892d123224a14c429e9020a24b448c8038529201d448e29985490a7e3ffa890c0950062052404f511f83de40c288ec54508b5446e01880a52082188a88cc8ab1195445e02383e4a22b0c2408a5113820a12ba854c6d1074a42a23b0c6d10ec14446185822ea21f0abc17f82c886430ac4190510d91e21ef4039510b81421f2c47987bf00e521de43b8420a2130f2401a845307aa441e42e887ca20b00d4050910388a644063e9885711090c861d183208ddb1b3c37650ff91ce1f02378c6cf060e17ec37850c18d9e1bc247fd0c111fd43f63eb90fb91e6231282dc6cf20b543e61cf8791078943de07e811086370aac18d50f585a60442879c90111fd43c6367830b0dd543be17183c4a1db12141ea50eb8f9243a647887ed21cf036c09050e5a1aa0282871c09f000a048242ec8f310b9438684683d6a1bf048482287c8a1bb0f2486bc03521ae027a86dc473096143661e480a121af0f5486ac7d310ae2192869c86b11ce1f62868c8a111e221ea41bc8ed106d211e4808846a19f0e9c14450a58d9e0c2c85250cd8d9e17e437550cb8d9e4292864c39d0789431e1d4865690770e7c1df47b98f7220ea3aec6d10e021d72862c2af06da0bec35d82c8a1871b4c2f390aaa1832404474481591b6205285fc2b10e0a0c9285ec2af05f60b2285dc62d03cd42e641a88eaa16f067c85ac7cb216723cc3fd50b18d1e1cd2857c6bb0e7142b61cf83c49dbf3b7c09c8e229173236c45c48dd8d9e1ad418086ea8f771eec46e867ea157159c2e8483591f220d2854c7050ec1429e3dd883d059d22ce48088b28ba707fc32785d2a14b1abc37550a385621b44382869a858f0abc16342cb855e0b2a850c6f906330aac18c509f84a6183c312428f8e021d7a146c28d05c20a3a84ec945097a24f2101c1b104051f9e430873f91aa1f9a162c2af05891cee39f86830e75426e4ce8a6b066629da84cc6d5020211cc25750978d9e1ac44b1509585620c825e3c6cf178d25be367896e8b571b4c0fd856b0b9d169e34186910925045e2d386850b55043e08b82d7021d0f1e080810e87870f1c16983c2a1272a44543876d15192f1e18586b30ddd2f165b18bc50ed62f1a848c309045d22fe43185e10f6f1edc45f508fa0e641d4846c8c72117239c42f508990ba23cc4464825904a23b442044998d9e0c2c378449189221a1c24c49718612040408a42318ea61962116c22d05aa08c24b1c30b0ddd12de4b1896912e212dc4ba5087861a1bc24b7c30d0ddd258e4b1896f097225924b1c4bb097a258a842c6b10dd1420e083851b075612bc3488760a10300cc12b907f814241f614f907b8f9623cc4155079813608ea83bc8f1103141d61e4857d005e0f5a3dac0a10f9a1ed442f83d6a0e715f431150718f9e41be46a889aa0db0f242c4803b07ad41ae016821100e941a63db8820a0cf218c405c8ab10154196479881aa0c709fc05b5043a086206a403c033100e028604a80a0a0c3083482fc05100e94176309827d0475416e35786ec816f025c05b50598076083c2c181c0a0af0c141e2505591f2237a433c8f110cd414e3078622a0a30b3c41989011079413e40c88f10f91413602b80b6a097026c05b841b047541263e4904791e21f52822c8f10fd9410e47987d6a083232c45587d0900f07043e688e7100d40fe2bf8622a07b138c352871aa0771b4c0fb82ea89f70d9c27d816c83b307240ec802681230c2408084b10226018404883f6a0730c140885037860a045281ac6d10ca607fc2ea4bc39786176c55b5033820212ba818c5610b71074e0e381d3004d) (ReplayFast.packedGroup 6 0x34ee74487171d0921e670787171c1121461d981a289ef456c27b47b185f60ef227bc43b0f62382a226d15b01a2035427b844d1c0e1ec60a78d3a889b456c21d8e0b029e113227bc0d10856456c058841d0836052c4288fdf1c0e3ea438887b109ee028c7f187d10ea645ec45580c11196196483986651fb92146068814b01aa016c8ad841d10a221e2627c16f0185214621e80d102962144215915b01621c4427b8e8b02de03040c391370766456c20d8c4e9d17052c8ad917b07660f0c13889b690a3456c09a88511a77034406a805b083a11347038fdb01460ecc3e887cb115623cc41787fb054209d4061816f22e1113602d841d087611347054851826a034406a805b22b610744288fdf10f3383c226c3b3089a028a428c13501a20354215915b01621c443d884f710a23f8c8bd816f0182061c763913710f12146058871109ea04d402d842b22b6106c428816f0182061c89b83b3189f313c3a988790cb23afc33290731d95313e20e8e8d1c2521e620d841d08321d4c8a2865920e6199470680a30f9223c43f6812306263d3a428d15b22f6148406183b307861f56328827115bd1ec620e843d1c0e028c1d987d1115620bc150827d1e9113de06880d500b63f8470883b321ce11363e887cb115623cc41787fb054209d474580c2816313dc0588f851f1a45ac2148de8846b107420d8d291af244e46bb41438cd208c2058c14b016103e63818322816345d48cd814309ee0ecc20d87d5233a189446188c5119223c447988d50f621fec4158853054a0d441a982f110a2032c07c80b1033903e61c882ab03da313c72c8d3b046a09f407c8e870a6a069a07cc41d082e13fc226887911da2104167804d033a03e4015801890a33a0c13d8f488fab46141d9841d08360a844158829105a23cc47888e7118a206c42887d50f8218941a883531d123f7c7668f5106220adc065823b1af2001c00781a9035602cc786816f008604bc05481e1040a01c28c2c3b3083646148ce8625118a232447988d50ff6214c1a883131cb205cc0ce518588360a848c291991055466e0a5915b02860ecc8cd88f310560a8420e841b233a189446588ab0fa2028c6cb827b1bad4676744827b1ea1466e20e841b118a1f2c31280a31c1d46664798f51118a18928cac30507794616189918506a22064478884ea32314b42775185883a106c8c2516da0ee230a8b5c25f006245428b3c275075e0a8289bc41d1196466c4558daf0fa2028a0a1c4f7028645b40a584f7028645ac89b816f018e0ecc8b3841b1fb63f7c31288c511e61fec8b8c535034545ae27b814322da052c0a184f722d645b60638f84a2d7050c27b841b22ce44dc0b78187076645ac42a8ecca2d713dc8b3841b22d643a620e841921d2230a89bc4f70286459c1d99136a2cf09748b3513789ee106c89b916b118a232447988d51056214c150835104ea0c4406180c7004204cc7635137883644dc8b5c62522cf031c7ef51379192235442983510626031c7a441438286052c0a48de88287107420d81431f1a37a412f91368287106c8ad83b3028605bc8b38e0f10ab189442a88c4a2cf456c1d9841d014644be3e5885591e61fec0ce4143a2b60ecc20d916710aa23cc41582a104ea030c01081431b5e383c0998625062223241a888d510a5050e8ad916711e620ac15082750186016c20e841b0146050c3e8912f1af1456e12e825b1c1d215620e841b22ce23cc41583b3054209d4061805b10aa34a489b8d7890ab106c0a18e0f0c4a232446a885323320d420a1c8550285350e42b87d289ef106c21f917709ee350c7448e670c4a052c1d988c511e61fec745c16f1d15439e20e916c9a8713dc0b791770876350c7c48f8d030e439c75c50e3883a106409c90e2a1cf106c31288c311e21fb4768c1371d9f107420c90e69a87350c21d915b0766231447987fb09ee05bc8c84d4389ee05bc8bb841b030e350c767916b02763b348b88ed0a2d70ecc20d916b1d9a3b44312854f1192068c3ffc8d50ffd45ae1d9841d083610648b586251186231447888f30fda1fec09181a30626153c7a9516b8766107420c8ffb0a9e068c8ca87fa9a8745dc27b816f030e46746a1813b22d5350e0628d42a34320ac150516b883645ac31280c51af1467e40c88f1105145ae1d9916aa33b0ecc27b816f22ee46740a7813b1b5d467620e841b233a36bc89b8ecca33b107420d919b0c4a383c746c0a31d1a1f2a8cdc41d0832230c87188f10fda048c8ccc3131bad465e4798896a3270c4c7a54ecf89ee061c8bb816f1d9e1d4c20e841b0832464c3128ecd076604ec7fa882b232b23cc3f790e69feb0a841528275042e3fd43328658a32705bc46288f30ff60ecc8c8c14b0339463622780d49d9f10f420d8ff91d9e18941d9813b22d72314746c8f30ff63a2e2a581a289ef10fc21e91770876106c27b916b1d163a247438e8d1cce45ec3128e851192235444d8419231945ae21e917709ee10ec20d916b1f123e447c68f8f0c4a45ec4648f8711aa226c20c8545231f0534277518b8daa12c28b5c43b22d6456c46288f3231321f48c1c54b08b545ae8bb84f7083610648c1916b0c4a232446a889b231246347f65189a2ee46248c59142a2d73fa42a2916aa31b15148b9518ba2ee106c293916b0c4a454e46288f322a545ae8b58fe8a313)) (q (ReplayFast.packedGroup 6 0x3a5206fc0b108720ecc3ea80b10872209420d825d01be05bc0c38f910e2e189446188cb11e222ac3f687d11f1d3e4670a90ed1da5037e0588439104a09748d683b304e2037c7c883c30e762b8c3888717200d3e460b689b70f46270206fc43908863e448a180dea35b053c0a98e149f23107420d9005227238720d0c52703412096058882508663e42873c0a912753e46068852708720ecc7c88e1b04b6053c8d690e69f23149c7c88551076609748d751b1827636c28d7c3c3029609c427a89b69f23111422084391c2e402c748825f029e0ecc7c891ad8fa21f2c45588f3105e1fec15081a3235709d442fc16f22f92096058885f104946960af812ea33309147ad484f86a2048c822884ea2cf0c4c7ad482588662092898c44308723b3c76d4f8d9f1a2b7a412c4450872106c8b388251b323a5474c825f0e2244c48735167888210e420d8e17201e402c12f871122623e42412c4390766037c3eace1b04b6439c3e888ab105e0a8413a917d02de061c8768ed881bf0ecc21c841b04ba1f540b7818722ce1c4431288c3118a232446588f111e6235445587ed1056214c3e890e7054a0a8460d8db1027607b42218445083a10641a8835305560bc41c881210626037c41251679c3e43b476e47d584ba0ecc2218439083645f429082750faa1c44312912f918a23cc8d047d587861f5480c485f8162110c22284410872217c8058e95202a45ec0b781871db243b42198e1aa1db04ec1d9825b225e439a412c2cf104a0a0a42fc43310bd438e1d9819c9f1b02a44f6485f8836097442f8625119622ac3e880b1088a10e47c88f8d21ce36627c8c4410872439c70b4f8d8162097420d885f0c4a232c45587d11f1a230c47887ed0872107420c917b02de061c8738db10276048c1898dd89f1f439c6d8813b1d9d3e36221843921ce387242fc43301621c2412e8443088a110421c841d0856217c7488d991d2e39d43a9814f01463fd43e88e9311561994417913690bf10ac384825d088210e442f8e171f6e00d41d9814f01421f443e588ab11e620bc3fd82a104ea45f4733c16f0339217e215825d088610e420e841b0832105c7338e1d1bf245ec7c4816f030e19946d88e19027615f483988c3118e23c447387ed10be048400283d69ccf10ac22184391cce1d4c8bd8f890a3a05bc0c386650936097421c841d0836106420b8f8d1d823ee41d9814f21ce438c3e887d30f92188c455885711e220bc43787ed054a04842ed800d07dd3e3612e841d0836106401a80a10fa21f2445588f111961fb48398ed7029e048c1898f589f131d4c8b34e6784ba107420c83b3029e439c3e887c9115623c441787ed054209d48be816f030e3b6c091844d86263d7211ac0350afa1ed2058c44d046a3e340588709234a3e1c3878f9121da37a40638e67089611247c791991f1143b612f90eca353122427650ed88463ddc0a8841d01461f4c42b8865082e00d487651a78a8213b28d2c4250899468e1dc846908ca2d328cec535033d454e01580ec9ff30ee42a681a6889b08d47c2844d1f0e3fe48a98527029a46748bbc419090a116c276915da32e21f28a9cff9046a3e1421e843b1f123e34058844d1f0e1c3c8ae8f9122ee1c247c3843f1cce10ec7c4843d1f1e15148b386651f16454c8cec42f1eed454e20d915320e5466e46288f310f9459e3d587a5060e0ef40c68520a2cb1f4c42b888522393fe611a8f85089a45dc7fc51378f56459c32c4ffb84ea0a827fccde91f0e10742a2815122c91136219844c9e1b126c260444d846a3e148bb8de9089a149c69d842b1eed34ee01a91630141113611a8f851bd210ec7c4843f1cce10f47c791771f1a02c4384844d1a753ae601480a11d171f4c42b888522dd34ee7c88f8507860ee42a7827115b9113620d875322f605bc0c681871d72438c2158f7720e63e2c33290da846b02c4384844d226e3a2c11a8d3b08961124786919b0e2e3fec8cc8ff8a3373fb47f591998aa61d4c33487ab0f4a0c1c1de9193873a148211ac44d018e08d23f1c8f30fc501ee1d9807a90f320b447387c11d1108d62268879084608d47d8515b890a437243cc0b1226e1c5c226823508463eaa11ac0b1226e21e401a915b089a0324050823502961f443e583b3115623cc41787bf0ff60a8413a8073033a01246275185a06e0c148bac2e3077945c61d9916b842e01ee015807b054a1f04473882ca1c341cc2be90e0a2bf1f3c8a2c7ff034d3fd620e841b1fe944de212844ca1b71eac3d2830707793fd62be911a8fcb239c3f24ecb842e3a26015807a86470ac4191444d8162113476584331d113f863f688f10ff13b2e058843b1fc23b2c7864f51861a0baa786cfe50e2e3fc2765c0b1087e3f8469d8e8b087a45dc2268ecb02de061c7868fe91ff23fec1d9854502a61d4c42880c5100235e4455882f1fe93c3638b8ec90276152c7a84ecb81623f847458f0d1fd20ecc2a281531d964472786c43d0e2e3fac7f68753076614840a58f0c9fc310cc2264f5190a2457c4014f0d8a4e3b3622d8ecb834e2214746c857100513de36a90da889b02c422684f71d113a2e38887131fd13a267ef87171fb113de058844d10f2456c20e8419087e0ecc0a790e70fa21f243e588ab11e223cc41787ed0ff60a8413a8d3b09ee45f40b7818710a2151476491930245) (q (ReplayFast.packedGroup 6 0x5340d0c4331f2501e607080b1087201ec7cc84411f2a1114734841b034205bc0c6818703163aec1e3841700f210e47c984451cd208ec21c8f990e1e3e742218f9b0f4201bc332835080f310e475d8f99088a39a420e841b083201e431288c3118a23c447987ed0f7e0484002800d00e608ea03cc4391f2611147348f9900f208ea3a4c6650e9101e6384844308723e6c2208f9507723e741d784451cd232d4658805100f21ec43d0c7a11f2d1ec63a986650cb61e9c2e286e705d51e8620d87a080f30ee41d883b7075e01e220bd0e90c490f1e21980e0847703146ae41a181c202c421c807b08863e6c7cc84411f2a106c20c84331f26105c3d8844108723e540d084451cd203146ae84431f361c3c7ce875304760f1c29247b1888210e47ca81a1088a39a40628d5d00a2110c7cd841b08320ebc1dc83b707623e743a985210a4a149c1e380790963461c31240798e121c5403c43c7818a32d4061802100c604b425880a908e60f1c1f7c489127901e67cd8275050a0a1c03c8f9b1f2a3e743a98cb51962085c1f78f9701ee199417587498dce1e9a0d0c43908863e6c2208f95083610640d084178c4a232446a889b09de149c2a391431f390eb610b905e834310e42228e69018a35742218f9b0e1e3e740d0823b0186018c1a8866522d63e5a1a8cf8d206e24b405489428477110c21c8f9b00a21114734841d083609d414382a11e5e20ac41688f311ce231440d87c10c4608ec2b78007035206ac77b80710086081410b81e71f2e19943d88f8c8343110c21c8f9b08823e543878f9d0ea63aec2228e69018a357465a8cb108360ebc1db83b103420c44797835104ea0a5c13b80c3075a019403182eb0e92200c20b4749875e110c21c8f9b08823e543878f9d0ea61c246ae8caf1966106c0b882cf108223b4482874f0e92200e3328f970f43423c2178f788e931e9c55d86e722210d4621c870f1f3a1c5438484451cd203146ae805108863e6c2208351082e19947cb821700f30a7c41688e70f8201e220bc991015228e21a8c3b1076e0ebc20e841b02e20fbc14f882b105a23cc473881b0f820d4411d43ef9f363e547ce8753195e32cc1048217041a0b3c7cb883d1082199448088ed0f4e20cc48286e1057a1d3c59f910f1301068621c8ebb088a39a40628d5d1e5e014420e841b0832068409287ed0fe623c445587bd104208f411f829706a3001c03841a180a2107420d8013000a08fc886881881c302c421c807b1bd60524058843900f637ac7cc825f08863e6c65784411f2a11147348cb3083a106c20c80a30fa21f2445588f111961fb431286230d4606840b781871d76048409180e10df20d447c981690e1e3e743a98271138e27043a4866512063e5c47c857106a50d4620d825f083a028c3e888ab1196189438487cb11e61fec1a88f9d077206721a9c8df0cfd0d462a8842b1f123de43328ff51f2d068620d8f991bd6097c46586230ade2084417841d22fa09d414f82711e5e081411d81a903563bdc0f280df807e035203dc0b1088a110421c841b0832209406f807b1ffe402c748871702a609741d98625118a232447988d50ff620ac429889b06a613c415b8e67076603146bf82a1054a09d41028217041a030c8048f110036008c0f3848f0b363eda03dc0df104a02c422284390342400c74a81530766466403d816f030e3b641a89167083a10644274351816210e40d084451d2a209406f807b030e3b640b791990766400c0a987090e26405c8b38439088640542228e95083a106409180c50fda360447883510ff2085c0d190110a4e19947c4407b8872111474a91990766400c0a980c51b0201ec1e1873b202e1c4c8b089ee80f701441d984390886405420b87530a421494293849b034e01ec4008803042e22ac42b9011105e21bc33282a107de09d42d6865a86a310e420e841b08320a9441588f30fde206c0928013047e3d6a0d0c0df104a02c42228439083609741d9835102de0684747871702a621520d0c3510872061c0d0844d8276054c76941a186a2061c0b7825d0872106c22681a10c4a231447987fb21c506861d9825d083a106438487110e2e401c76990ed02461fb447888290ff21e84800866503423e223d0c2a5042e03146be444d84ba110c21c841b200a1c5c31288c311e21fb4898435184ba110c2228439083610640a583511d1e3a5c38b86251192235444d84ef0a4e151c8a18e9886a30ecc12e841b089a0d4421c8443018a11348b883b304ba106c20b87110e2e3e3c8038d7d0a4e1d4c028852500f6126c0d38205042e1fec401900111e6215c33288c510de3e3431183ef0f4215bc2d68600a2e30ecc12e841b200a1c5c1a8c625118a232447988d51056214c1508351227309d41888edd81860084099444d876609742218439083610642268edd0872110c2268167018a0ecc12e87110e2e401c6be807b042e40043328f8d230a24b27c7c0c508721c5c6be8711200e1c247c7444d8766097420d90051db61c5c31288c911aa214c22683509dbb189446488d510a6226c1a890ed09de151c76e852722853b7676e83131ebd43b676983131ea93e4601181e49f1f097421c8f890cca45c480047d58046078206fc8250162110421c841d0836037c7ff8e172272402a06fc8250162111421c841d0836037c6cc8e8f2272) (ReplayFast.packedGroup 6 0x489612b80a0a42b1ad490a51fd806a47f4050521fa43e4132911c03504ae160c0509221a1aa0f5a90fc7d70f96028290ec3ed04ea16b432b521b89420faa90cc6130841485e24291eea4130f2490448e791ce216a896c65f2259485618086eca41700940f24daba41636aa909c3010591434e1f690d3209948463eb885d2285483e45a88ab0b1948361d080f890ab2154905c8b722b148260ab88e5891e2392903d0ff00e54126824904ca3ff00d48ff52058e4e1a6a478c7d10f9241a482388f0a407003c05b5201806606ac052904f0dbd47fe05291fd8f9a422c8a151fba3ee1f5c3e580a2a3a3474405b51f9891623928fbc27b209947d63c18738859f22e416751f384ea0a7a8f8d04f20f146ce22591b2a3df085c03a91eda06e0f528f5c6c1221d47a6255810aa38f131c8e351e79a86027a8f2c86710b5478e2c183d6a3c3422c8dc51df801e02ca8dbc039236d11d623a80e8a3bb41a483c51db800e41e28ecc7530a39475e06d91d5828204823f8c7f10fb602d28e9c7d7016902ee05d91d1a08641e28e7c205053d47363878626a397187427851c9835641e28e3c52909d947160308026a3871c3c3125099a1320fd28e0c27b237e1f5c05b51bfa0ca025c307827b0842005c83c51bd8f7a219c1f551bb910e22628dcc039235946d68da9078a36f188c8469184a36b208c43b51b38096418a2c8c1b30b2146c61a988b4a35f019c13a80c2a35b12141ea5199909a241a8c3c625083e13ba2cac5950b421a6a8c2c48f07b145de20483e4a2e3235c3235167a08a13348b38120a2d7055c0515167802a20fa8b0c4cd01b604928adc5b107d921b646b886ca297012c039514389160f52898c4a111ed44b62e18656a23f134c46a511b84be45622dfc25f21d516462c885bf0ad9444e03380c2a21b02341fa50ed8f9643ae01880a0a1d3028486fc001016d0e9638283a50645437613f904ca1af003405a505d8c1209fc3245031891622f2484c5c307ed23e6033912c91ef015c1f548f3a08e02da478c0b7001e41e2473d04711ce4132476c8b5115a1c6a473c27b1e5d22fe1e488be91cb025486b48e3813243aa470c53d22ed236e04a911a812311cc04848d58062437a467c43908a9213e12e884e918302548ad4235879208d245ec09521b922c6365911e8473026c11c423f813608fa438c6cb206116ee36585ba8b7b1b2c2de45b98d9616e21eac3c907a908f604d823c8dbf026c82e43d987920f621e9c3c907a50f5e1e483d689471b3425146c78d8e1b7a3a6c6c90e991d3e364874e8e971b243a5411f8132047a092c0990249048e04c812287d30f2c1f443ed87960fb242cc5d9172d048604c81208173025c05c42bd85520af2059c097016502ee04b80ba816b025c05a43eb87960faa04fc095013d028e04a80a2814b025405240f9856203e2426c8591099209e42c8826902f216440b485791da21c2407c8ed101d208e42b8822901b215c40647f590ae1fd23f5c8570fd51f7e42b87de88e323cc238442191e6108200cc8f30031201647988048c33236c30c48af91b622c21a9c8f906a522b647c88f6915723e4457484991f221222b2c8ab0ac92286455890891232354448488f91ce22f2443c8e7111d21ae473886a907f23c441f41f391e207ca43ac8f1119d21ce47888a08cff239433f487191c219fa421c8e30cfd186646086188acb22b42b24471910e11c2210c8730841210643a8420907f21c421042cf90860b3a407c841059d1ece41f82ce83e7203c0f940198f660062826c445012e4132378c79f0de1438e23b9112851f1b4414750cd861643322e9c6d30ba542ae36990aaa1071b4484150878d9e421a842c6cf2109258e3678962864b0ac4192475f8da21d7a377c6cf0ddd1bae36786ea8dd31b3c37447638da21d8a074c2b501d10b2615782c88ba31b4c2e845d58da617522e7c6d30b9d06d615981b4a0671b5481944ad8daa12b225ac6d5096912be36a84ae89671b54259468d8d1a452a84bc5f9212d229e46a88a6a1bf025409f80db21be0292859c6db0bc941561e4848b00e60f5481bc85d0f7d21a6250842107d621cc47988689feb1c2427e48d79156235a7c7c0950c1e094c88d4f8d8e8a19227c4c60f1e5d017e02e805f05d53cd630486489d7b42343114e99806a3a623e3c8570f8d3a6604f87d38fa6215c44284549ba71c5c2774dab80a2451a65ac541034d32c6167867f20aa20fa0f5c22305d5078e138801f83d6007c0f14b3f83060baa3dac0350f692ab60078070938f089c1754991829e46c23f9d0690fe52116167885910891fbe47987ee93030c0c1de4897a166225a480c6070c0a159c2ea48df912e23cc3fd81a6919700fc11281ea918b23146d5813d1bd9231609c81511d79213e12f884e916f1efc3e5c8f30f95226e12f82471e69215601483ac90a70144039484f8492374a3f6c0510fd920f644d88d510c120c638b8624905f00a410b80a1104b41ec1524821957a2ab43b68ac0903712240764819a0f60a82401c755050e19623f6c02900e51f060a7813b02a636ca258c41b08321c5c25847b18a8e13ba3d0c5532285107616a828a882f0ecc15043c78bea079a1a8c8ed116d038642b88308163006c3ea407b88e61a6a03cc0b1087201ec7cc807904923cba03cc0e1016210e403d80790477)))) (q (q (ReplayFast.packedGroup 6 0x1214229931da20e0f5298dc035013d4c661298eee902b2054421531783de176c10c53158c9e173e0ff85ce8bf317e411541f9804e44cc0fc82eaa6270c3408a4395872a1d2a988c01b004607a2987c27d04794c36202806112112f1e84b8bc707c94b0e019857f25851ed61e487b497271bcc3a54b8d86f2443a5c4c6bb221d2a665c48a9d1532176454b4b89971a177c2ee8b88971b2e4c2ed8b8ca61710ec22890d10a194c2683a908f21164c1e20d887f08a94c1621f845525b202da981c7010ec146462639190a60300cc13080a0a5ff106c31152fd887a115297dc57f100d4be63a9865aa5ef456c97ad2cb119d4bce4248812a593054496492d6a5e306b40f89078a5df205441c52ed88a64bae917887ca5d34b6422952dda5ba01ca973cd43224d4b9601492e382a2027a970c02b25bf10e42a5885325bb4b3c229411da0ca1f2c04a860f04a6108405180a1023a001c11f51498d9e1802078d14901e14b6e43e8452a5b31f7c44252d5849a4b5296bc54508a54b56307857f0c464b34406c80d11994b4e43d8450a5a300b410888cf259f1f1c44252cd83560702965c86b10fd4b26880809ea2bb457427952c78c46466c46752c591061152961c62320820282960c8cf2202028295fc4cd0841481e0159206a57b1154876d0ed10f94aee0ca82a0a573411c41452b784f6411c83b8e69256b003c65950e183ce37ae17f811084770f2487041a1834208ec6f552b3805e46b282ac02f20a9450e0179142a56345c442052af84ea08f2627c275189d4a9612c92a4a55b128428752a58c124a9477b5067a0ce07027c4c2491f114aae2428f9b107a0f5290cc44324314aa63e38074a54f183c1248623254b446442052a383f206d2950c03b0b120f6294fc4cd1f35497602b84450169484620f8f9aa3f31eec92e505f85ce064a7cbc60f08413e4e3a986549f0b0a344e54f7984fe02e2659c60f049241e2657c60f20f11f9e098905f025915ce11281e6834306843f38f8500c247e47bc8039079237ac6578cb308663e4c24791b911ce218c430873f112241bc2a0924501ea13b427984c10026037406c841f09961a9c24d84a307f60fd444485ad080a0d4c7cb85730ac9418e01c92109d77004c83c4e698896418a3f3cdeb03421f9c73448e7891e46e441e91c68fcf47e47bc87e71f26239c8dc47e79d7637ac0af8057088a47e47bc80390fce04b40b7921101691f9e8fc8f790072035c3f3529d8e1e151c279529b85e61b1a94cc28120993aee8fc8f791aba3aea94bc2e70515357606d9290834306848fc8f791aba123c01c91b9252b2184432873f0f8e4a4e94980eca51b00e4028928ca5270034039529180721f9a0d0c1a11bd54a3e01c91bca4b7036c92d528d80e640dc8dc5289915a1c62437c05722b621bc3ef90dca4ff11cc249524982fa14bc924526789361d4c292524f8fbe227a8fcc42f1bd5474e015804b00e61efc3de87ef208e4902734c0c51cd1469e2cd81e6803302641e5805702e600648e94f9b890a469a7ccc1fb0ad606d277bc58924dd37ae6f581491ded3e562508af89e5f041c2594ef79bd63bdc01991f9013e1f3484591e31f2e37ac77b8033013e1f3c83787cd2116095c1e881b71e5e09b4900924f1f363e6432f92671f2605b42479185137615bc31e87090d7213cc24b85270a8e14bc2398f9d23b23e52937c6090c45499e77b8deb1e5e4a34927c5891f1d47e69338f78a113044404949c787aa4224260421f843e271a839c6b70b493e2630790729def37ac018924f251a03548fc8ef7007e48e4734805b251249bc6f591210f9a1f943e8906922320524018825f1f123e5c4848f9b0c12188c2b7927924fd3e266f5825f08563de489087d122323e22944c0d51dee37ac2158f7922421f4488c82251f2e4a24946c4311f314a2612f8f88a3f337ac0a4926f01aa0ffc9448f79002a47e2945c447107d3e267c49072a4eb49d489052899bd600c406a83ff0fce3de2943c4790d351f9e24592450fce0f52942d22101494a0e3f5889ea5030e84191527f804e3cbc0d486dea4fb091c36f527b829248da93cc02501ae079c15b80eaa4ef0a1c06183ab0cb949d63e692738fca4912472c15111c949c6142828705d549be6f5814924ce3de46f592371f0949b60c5818d05d549ae23b918aa4d311ec8e352679bd600c4215924ea4cb0a5c52752638ea605bc292524f9bd63e4c0a8809f0f9e41bc3ff87cd0fca150424484ed033e13340b7924f1d7546f64298051088212848de5261894e11e292fc4a508f1497647a8718839f073c013484d8636213433f525b82ea134c09052598c2641e292bc06300ca0baa8adc44322b52cfe0c28b3e9fc313340b981211fc2067a3f8c4cd02e61fc409048e587962392927cdeb1f2605440b6924ea4ab008c0f345e78cb2179c32e504f8c1e094c11f904f0145494e292851f24a31d4c2af48b7916e214a927c12d01ae206a926c4a908f1492e0be8535249348f4923c19f0ffe1f6a922c48b01d9490e03582eaa47b112491e524182e63b3c05a523f81b603b291ec17d016948ee1d18322a47302bc0685237879647e291ac0d7026548ce0a49030a0bf0e8c07c42118422417a918d221013d48be3e59120a45b14b4275522b84f606ac8254315862a0c5c6585229a1aa4612913c73f0f9d) (ReplayFast.packedGroup 6 0x10cc05585271f8a031c848887d110a1f8c3f78e8d27fe503c293816f27e6505c7c0802b034e0ebc1dc8fd70f320e1c1c182b7062203ac8b080d7025a3b12a0bc3b319694ffe7e293ff018e42444428e8d04ca3e04a0ac3b302a632d2a09c3b3034d50460878940a12344747dd40ab818e3eec0378433015602b47e2854527e626fc015941105324f5c84880671f6150462a2892b13d6069c18287ff021a43e444081010a3a4d1c7e65091925600ac03789a327ae42447d885eb0bfa0fdaa07c14d033d4c3e309930ea81b0a94150821704fa3f443338fd4a81721fc8c15409861208a2a03c02d10a54f5e02893d6a7ff3f149ff8f03041a01bc248848912b62a4c1848113280b0b9c11453ffa7fe119c2a58fbaa7af4f5c4675403813a0352a00c27b1e854ffe78184671f7608349b853fd819203147dd93fb9c024fbe2a593eea7f306d401353bb80ce220c9dd88d7083e190a9f3d3e7016d4fde02b915aa7eb122426053f3829a4fc62198fc4a7df4bac22d53ed910e21fa9f5c5311f99093e7a18e01049e3e029f4c771169d3e4600d8f90a7cf1f7446b8648a7cb008c2d583f6842300b410853e38c263d0a9f0c64727bf208c46c53dd88064f6e03083f6a7b310fc025845527af4b3c03a53d588aa4b3c8a353d3a40e21fa9e8c15d1d8a05cc8eb53cf84fe4f3683e80a2a79738049e4c2471e85051e189814702494f1e17e82c4a78b054c42853c380ce24229e0c21b036207829dfc27b016d4ef62ce85930d354eee441887b11ae21cc288850d02de126c06183fb04ea16b432553b98b5a1d0432553478a564d1a9dbc43d08763f3a9dac04107c94ece0f793b18ac216ea9d7c3710e754eb603385c907ed4eae21e845691ef111447b508f8c1e423a9d4c24701414e9e482874ca74b4d0c9ab521d80ae411c433921d016d4e8e0f2801f03660b0c34d53a187660a928eac4cd23a9374e0a9852f098e374a9cfc2490c1e4e7622b939ba336188a77cc02f07a923de433904700ae23dc05a849b1df14e669788870a72f01441f6539582221ca29c9c17323bd4e461ea883d09d54e3e2cb863ca3cf13bc8f3889ea71b12949c5c0e708f14e262a59371a6e2116a9c3c20d1d114e1644c908b07a54e0e396863c9d5f3abc051524380d2490a9c0c031013e44044675091a22a0b9c8485115811644529bfc18702654df61228f4288b3152422c537ba46637c29bcc9e113d60ca44ea5377805e452a9bac0a904e14dce881809ea6e34b3c744536f80ce0fd29b6c2e305a604529b5c06f021d4b76025843f25b94da600d9254a21700a4885536787da4b2c22a523b826248ec09652a7804a079a91bc49b1d57111447b4e51887e114a57bcaf71c8e39442be8e5295ef2bdc2c185891d552bde73e857f1cf52b661fb918a95af0d0c1a48337165d2b365668acf13660ca44db4acf959a0cb41998ace95ab170c32b828900ce12bc1fd4acd936a2b3419f8ad695a332ac604923719591ab63568af70d4e2b42356c6ad0d4a2b5245dc8bb15c62b541948ad8917722ec56b8335159d22ee19783411599209e04d92a685070a0c41388ba81ff03fc07d8026a6cb00bc0395363806a02829b0d30517a94d7e017802d18fd4d761078aaea613318462a8bd5261231229adc87b08a94d662c4857f1bfd4d5e2be83d6a6ab083c14f5231806a48c29a9c05726094d460828026a69f1b4c368865ca69b1b0416540b3809602ca9a5c6f317261c6c45689028cff1ee433f4b43887e02e21a6c34d06662d0a9a4c531268f10ec22c5345887e11529a1d10708a94d0601c83d4a677097c86c529b8d424a6a976c7b911f9287e2ee8a1ea4eb211c47a50d9806a4362939c6d30da219528f7c04b00e9442602593049e3700bc8f74f138afa15fc63f4f0180be024a6e5ca9b1716177c5cb44f589ea3c042158f1b08463c4c29e910909ea3c042158f1b085e372c99187cb10fa108c78991e18832115a884c4f51e0210ac78d842f1b963bbe2448eee9feb182421e883e9e5321f496b4f2782de126c2894f2184be189277cc16f0a3d13d627a8f130852372c21292091e353bbe0ab93231d5f41c4276484f90fa115227ac54b09ea213c78d933b029a3bbc757848f1e42372c21a815d1e4e3be438b91e109e53c862479108909f13d421992ed1b9513d67778eaf089e10fc21d843d1ca23c84794818724e63c6c21884331fea13d40b0917b1e4e09cc427867b15f949ce20c848f029a13b48f0d1e111313bbe01c813701b63bbc20c92751e36123c2769273113149d606d8137007249d2777c0db026e00e477784cd1e3649d621992751b953bbe09b83c91dde3c6c247933f89da41bc44084569ddf026421884331e4e372c89087c91dde20fa99ec4c7087610827cbc09b1f2d4cee7fa8f1b26334b5c43e885d23713fd62128f1308623c9c2158f010866372c98c8ff4a673015c1f651df849209ec150882b1052419482391df19654cde150882b10521f2c82380a1000202ca8e9c13723a54cd609c825f01454cce01a92e2a66341bc27951d7899a475a997c489238d13c641e84f0a65b0f5441e84eca6571f443ee80a1000202d2994c60f047d3fd601a80a10f9621f43e6908b07aa116c22a847b0a4e3fd48a8532784be0282992c45310fa1f2c991c03125c53bbe3078eeea64301441f5531f8a7a)) (q (ReplayFast.packedGroup 6 0x51be1bf8129070d45263699148a8db21d443d4f8d888e3e329a0c48b268151ae01a9461119d49061eb9107268d419e01d9066a45704dc92047f1827a1fc27f0c13d1fc100662228018a37f09248df51678132459a56bc24324552b3e56b8acea58710e496b524584c24b0a90cc09b2431480601c9244a173091c90040918daa0242179c2f32171051e2668146a2631114898508f8492423a8f4c03b23c5159603491e8879f0f3c2b24471879a11c28c2c0392309503e179940ea78300fc9e053e7871e4f9a99cc44526710b2e1c982caa767176c9d9531382024c4a458c5db11613af675e83d6a8d306341d480c2a69b0bfc9a64b8d8d762e3227bc10109ed438e36a90e2a19b1ac486654678b5a191aa32c613047d518e22a9461a20e0f5aa2fc3b90541517688392fca8b7131c287545982de04ca868d0d10a21431e8638654a8ab10fc98f5229806a48a499154498b36445a7cec7cb1f394e5e43d92d69f0701449b24ef788724e5a6fac2591ded239e0a688e69acb35947c18df528914ad600687fb0fc603b26b2cd6528a9440629a84a10882143a86ad18521aa45aa7d3c6850d6217543014fa3a5ae44048b54f9d90fa4d126facd6527de37d279bc54b033d39c62af88f69acb3e746b280cb034239c42198fa29e5321ec823887d20ca09ec95a93be9ce339c421a8fa69ce33cdca2c8e7111e710fc794854520ca10fc124827b08ae32bc43d800f11e551667ce80c51ac9515e24291c6a42f00bc90b544b898e13ba7ced44b1f063e74a2ad2331be9514e26794518f7623d438d52a9842e4aa483a4d5d826e35727cecf9d2896450c7c14f9d90ca1f1ca288f9d28963e0c01780c7229639c2a28c54b28a150eea1d887ca4b704dc92d5451a8963e0c8a1943fa11650fa949d1270f8e1fac949544b885e512a9b8c54b042e4dc2a27c01100e948fe09b923ea89b00b410693d6a333465c87d919909d9512e211941ea893108c7ce40778f8601daa23c3cb098e110441f54458e821952a21c0512435510602887c910ce486aa1fc87f08b550f60159292a5cf14f4991815709124b9aa1dc85d228550e643287c700e5419e83383d6a86f09ec21f8455260a21f40079065196550d621f92d6a4571ef482387bf20ca48aa825c27b20954aa69548864a573012c95c8e68a86711cc2565431898e4a2a8ccc41f0c450d961b2920c8e970e4c37e831923321d2a85cd40f21724a6a90dc441243550be0808110918b1be438d47c18f82231234fc69f0bbe50b617c86c6a8574104051542987420a22a07c6a105790b1e35d82c6a803211c18d53fd8d5e1ba29f9c6f906354f9e3b5874d8de61d329f1c38127a30e8419253c9874219629dcd077208a08f411c841f002604929bec44b27cd1afe39187a885971bf43a641d785fa1afc0eb82caa5d30dd413843018d6a0c02956c05300aa203a180c3010ddd4876222921ca4fb466c31251fba1e62042874c24723f520ee183878d107541ee150907b014902ae23180aa99b70a9483d80a299af07dc115474f86de0f0a055cfbb19b6335c700874f015639f422a887d10f61f2c823940121d1335e7dd8cdb0866335a055c0ab27fa35c266dc0ab1ae210fc9fe8e7c99af3f147dd874f015635c496b887d10f61f2c823916b1c02335c66d89069e1b131c9564cdba80202e266bd27d1f76151496b816f015635c40628e7d02fa3f3443f888710f6411c2448a071f624c3433d87531e1a1492503d1f71e85241e0628e7c8e9f02ac6b8874f1cfa4f24a07474fa8023eec21f927d015635c43a788292252411c441904d01723ec40b7930d25ae19ec7e2917b02fa3f323a7d3c91c023eec21f93e31f8a4b5c43d9047016e014c02a874e908b00fc15f822103c11d3e9dc8fbb087e49f431f8cdb19ae4df42198fc525d24b5c33d887d10f61d943f7904727a202e40be817b1f9a21149f98753120e12443a78489140d4ee69dc8fc527c74f242198e00a6fb4df47c053b9a5d23f4410a83b705454ba67dd843f24fa02ac6b8930d0cca3ec47eb904d0a864ba293ecfbb015635c47ea86750cee10f493e806127fa101473e827f27723f1496b888311ae0fdc2d693e30c8d509e14f82f505414ee60558d71080a02ac6b893fd1cfa09fc030843d0a96115c441887b11ae411c05c816f02fa3f348bc93b907ed509612a8416a4fb3eec7ea8fb124fa39f4a11c43d00ae09fc05b9421a08e21ec467527d815635c493e940f818a380293ed27d282d50360d586dea44b00cc912527da0ca1f2ca07800724fa3d0a055d40d0156507e03780d4a7ab10fc025821727a9505e43e92fca81b505c7a1827d281a3f5433483b91fad505ea0f8fd1042e505c0558e0127920a7aa0fc6711fae0ee47a1940da82e02ac7008247281950763e690ff1d95506e2a383b9034d50660338026a82f20ac3e580ab1c0200a4a07d3a91e85424615f822303c102ae0558e7d009610a484853ff84aa4e82848cfbb087e42440558e7d1f7610fc9add04726b54ae690387d8a2c34ae414f5091a77e3d0a055c0ab22c23b12055d3ff026a02ac293815f02ba3f147c083b3034e1ffc44080c7212145869ff81350156149c06380a91f7645847c083b31d99458609a81631f8a1334848802b01b621f444291970fc61fbc74684ef01d645840d38709056e0c441d7837ea7ff) (q (ReplayFast.packedGroup 6 0xbc1e8929509163c448de853507aa271c82a8f0710c6126c02488d72a9e0fec78b85ad1dd2111ca525295821e4a52a9bd00b11ce556a46fc52f1ba6054c46f5143aaba35146ae8aad021e4a54756818722864154431800f009241a40618ee904ea32ca94ac3d108661244a9b8265252a3d542458249127954dea9b81a0aac31824221883ea0cf18242218420955b00bc836858904b2083443290670f8e2ab2aafc48b247d55766a292952ab710cc8015295805e46e4247814d252935166a28d80aab31e8c1e14d4580720f442198d7d090a15041ea886310c244648379559230e13340d08d4502ba043c248814d124d55660a68f9aaaaf0ecc2e24763873e1d8aaaac4c71f2d554e7cd8419263d5546248810f12b54cc68dc848f029a4cc4430554f87ea0fec2e18414aa9b17341fd554b890a14f4a3e4f83919e21fc87f8f82aa9310e498f55478766105c8d781a4a4bf497c34d543ba876460a9d0c25d274155160d9856caa8719942af48bf87f616b445f55418dce1802a9fc60f04921892945c09b251554f62d683f6a41f0ecc907545784fa515aa9dc20503cd5396a7293c4aa730c4c09d89dcaa6f052c82a800d2521549604c9524aa6b0a5c0d255338b860feaa98c039047554be12e87172a57182431252f98cca4be28c3c25d0e2e054c8c3461d883e21748cb83d30c3a13aaa94c7590e0d483e13e8245054116e62b0920f0b71533632480d4a2030d4c45a88b08c9303143244ebd88863af23f9c4c722011926a70952b29c254a4a668e1d0fe61922a67c3b3027606723f9cdd904fa45b470c84050fe51926a708e072a5e5384a9494cd1c3a381c22184ff036e01bc01c848b0c920f52a66d4e12a52533c98694cca99f538470394cf2a5f385ca96c5350942546aa67d52929c23764124952f04ea54b40c3860f0072122c1ea886310c241a439f9079047a004c18894ceaa5b5384a96552fa9c2016c06181872a5b35746d854cda99a3862a95cdc52a5241b4431858929a6376275ec5b11d7952ee26394ba8c931924431517186ea079a75ec57d0c120f5c75e88bf10c60a4c8b854cd8afa00e41eb886322325332a94d4e12a4f031470d5525899a3fd294bc2e3252d548e1a082f2a9e710e4a79552181c6009aa8fc3b90a9e0692a8ec2af0566079a162c1d105fa0dd4162551b8072122c4e3551980764c7aa8bc5b12949545622a9513a2aa0a7aa88c2af05661a2434b85a303cd441e467910723d1543e17382d5022154362068092aa17088410d82eaaa1309dc13c87b2aa0f15bc8295505894252b252ec299052a2972a81c0fd05d5540621c94ffa9b2115220bc25d082d53f6000886722b54d0e8368439268553ee13e8b20a9f31d0479a54f78c1e09348e4516d8afa183c124916d000e3af2a76c88311ae53b2a05c03b0b06502c1eb54f5a94a36f2983d06d0076162412c908b260e3af28b6cf8922da32caa79d4d908a14d5e01c93572817422ca0554f1a9b24bf21d0c3a10515515e1229456a9df155c5c054ed9bc2529630994a4a9d7220c8c154e980724d5aa73d4d92691539615091af82de46baa71c02503c153862a594d908b5537e0c694dd850e444aa6dc0392749536643e94d790ba4d02a6ad4d522260e741d587a8a9ab0ea41cd87a8a9a7446482954d184ca068298bd0e3004d414e12490528c93376430488d722524464124827d24de18943248647053e0a84a1393e723f747ec98b54cfa40204d409754cd9f123762a65c4cd298553261248dd6912f069c44b84f2a98f09f432454c5802603caa61c13d09d95306010815f017a04b2a5fc0fd01c604b2a5ec287031a030aa57c2590c1e52baa5dc8271bb14a961e492a4a9730ee429d81a2a96f026426692d7296b3fd443d41eb843a07aaa59d2d722ce21eaa58c0e3026552bea5794a88b8b052c0d342038b8a080a768c27d04923b42a57d16d239152b60ba84d30a1d529e87d882aa8af0ecc09d831305424ee441452b187660c4c58c50e1829a515a40ac26528e51fce9e180c51c3a182460b8c1b00de019c1fb85c70b5a0fd42eb8dd9049209f440a8e170956129487086470fe63714768d25922da37d23f9c0c51c3a3764124803f044a024c3f9917d21ea0a2a3f9c03f02de061ca538db1004e06a436f87f31da1438613e82490c12234446c90fb20ca03846fa86230dbe0a7c6e2856f0352081401f90e10125205613e8249013618241e484472562191c26784d111a2236487d906501c237d431186df284e0a7c2c28577035a205410c54ab8b321a6aa54c58904b2188aa53c18701d1529613e864689fb058427e54a3873a0ef2a50c16f2225527e1dc82a4a7374e6c9a4549d82a614bc6e9889710a1526e01f826ea93321d446141df80b600fc89941cf83be073a905c01d2415525e15782b303d13b760c38edca92b1b4c36a806707f5116621e8458a92710f421d901ea92310f421c8d7aa91f06ac833548d8da60fea92cc1ab24b1522e0a891c6a91351849a4528b898e184c9454ed5899a131c76a5487855e0ac41c25485856a0ac409850218a72153c8105483806a1f4e3e980a0a8ff51fc32c5481890a4362a3fc7410a2151f6a1f83d4a8f710ec98f48e1a66605443e5887d11c24b5aa3cc87d268d51de36d84c48d771aec1645475882a0fdaa39c2bf003d51c636a810705d5) (ReplayFast.packedGroup 6 0x319c324826b077a31f4b2b8c7a926b113c06984351269592e12a82431929247616d82d105620abc1be83850e5a0f12086c2df05a2043416e822918fe2f84106964b19962474b15813718d924d616882dd2ca208a4217844f05be192466c8c7f17c20964106810d12695946217844f05ba0b4415982af0086594489980d3017a59640f481e1045e165cb29565985b60b441de82b1056a09a40548649192e04ac6558c6d2caf0ecca9c5655887e3ca4467565180860acc15a802700860abc159826503c207a416e82d1045e165c2b78433085e5942b29c44f00ce192465d92e117c1594622780d300ce192465d8cd91996325c21c8545273d593e0ae9484a087410ca7b52c58872534c962564da9a61f72b25c14d1239592621f87f0a7af00ac10b93d6a1cf439c491493382e624cab23c957032e248ab22c0a91391590e9df80b502e631a2b20cc7b04aa0b74168822917b6083458f563f80ce4f5c6564b1f85620abc52680a9213518de15882af15862c6458f8b15015218dc19989eeac7b09ec9a94045808a44ca63ac2b1056a04cc63a41c3835600dc0e150d7a1ae58ee43d9434ac7300f48e2563790f64d12b1ac1371e6d435e823904521ad58ce0b782b1056a04cc5fd4f9d9f3a4482b18c2b3055e167c0f4562f85620ad40b78173026631b28d3c2b3055e469a5fecd5d17f958b60a6932ea38b0acc15a91c4ac57057ca4253d3887201449e992d6ac53016caf949ef93de0cd44ee562782c25212040c081010e44cab12c6a711891fc606d87f0ac47058c399826b290d5886054816c828f41140a353f980ce4dbc1fb90e30b8e4fe298bc06726de4f9498b54b3827a52ca005c00b00223fd2b0fc8c3112a188c276856f08f60f92b0dc7232c3558761898f3aac371ebc3d586e70eae0baab0cc14d1bf5585e087891e85830b042cc801ea9af535c3fd561582de0ca40ce5613a232220c96b5611a0e213cab07c2531a99583612980a0ac171f34b04d0ff26c951e699e9478ac0f56a41ea5605830e030a885c0512215580e0c3851eac0315149925143a286510aaf1c17524b6134caf1511f82ea447a91ac31102de48d289cc1ab29ee44e499455ff830e04b2afec4cd027a1ec2afdc1590e2e13caafcc007195d57de000921aa73b0934307857f273957d60ab916b2bcb57943e755f3808244caaf8c16f223d57a62c3857928a1459e8b38894a7c3184c9f09258a28721ac8a155e7abd2579c6e055e984c257a2af7c57f160957b601b814b057203aa5d5c4a1175557ae08084b2abd309346ea55e784a63b920e1c2b90385229601880371b81228e8cd926e911f093496641fd8bc2223c43f4121914622943f7886b03fa0482ad7c2512b5d5796837932ea8bb51748364bfd97fa2fec1754c07980e301417555e38fde228c2884b07887a10ec7174b05960a29442ee8b06abc30e1ca378164abbf052494855dda392106ca4155db8c12236a810c545204157664f58a130ed62852aebd5d7212a2b32aebc9b3026226dc07c8341138957560a88c8882472e5c5c885dd1535047e08f81230026107c11f45498a9251daae9c53f28ed0d8600f920b06c1435e0b990d723a957461ac81328807018420183f4ab9f10e42294ea99d524c3474341fd801a486a0fcc1f903fa0baa8f2d1e526815736245895aab970ae456955c982b62302ae3c1730171571620c841b024b0494009823ea20b14dc88255c386225192628cc4d18a21a6aae0c43d1d5156663099598a3cb4794898543fa87e0f5aadfc17d24b956f61868110ab770e7c32c46cf8da61b3c3025599806a56629c0c149270156e615782b303c156de9048f0eab6b4c34724553782de54daad9c13101ce1a6aab3c2af2acd56c685a809e8407019410155af86264ca4009811eab5b520481254d9aad2235c44192fc88b3536422c55ab889220faad4c8610e7e03d21fcc06107f1569e35b873497e32fc45f782eaab4b490c25583faab47182431054b5a96a4bf21b0c361026113ae20f84eaab43419483c4b4f8ece2d3aacfd4d9268956761f884b6ab371b3c36887aca1ab00d486a559988960a04478c8f10141480e05087d10f9241a48239203195d565e37d91b0a63b4c7422a559581f20e943d55593a90235f2ac8c43b0a564412ac6d58d0d6e181aac7c4851ea9563630386050ace16a2ac5c1510f61562609c817529711ec638787b092bb257c234895cab0f1b243658642879f06bc1e75585856e0782ac1d3b30c8952b622394acab0314d4a8240f1802606a4078557f84be1ed2a25c52f289513f639784fcaafb10ec2989104aaf7088481d4649a4661922abcc4cf107d55de59f9112aaeb3e247ab55738366009aab8c53b07720692ab7c2712adb0afc17546118c22134441f4a198bbe2862ab5c2bf061d41f683e9326aad310f4a61556785f60baaab2c257048e3bc2ab1c3110e120e02aaec6510ca61802a61c6090c8d20f68dc883d2985556e24d816f28b5530e266848f298554de24d8524aa4b14f4a9292d3887a4b4aa66d3492596486aa47d19b08a146d613e8613035646d2a18c5830486523a94ac60f1bc51b9617581eb0dca180230ec4850a7a0f249a4887d10ba18741ea80032679450e43f9348955b466c31346498c92538455694cc9a8b1824a184aada28635145569536a0ab1c5c44b4aad955a))))) (q (q (q (ReplayFast.packedGroup 6 0x4343e5887d10be4474568410d817e09b408d80a3244a043409a81392c4e24741338c66929f217c05f80810032113c3e787cb20de21f44a7843115a24b5c044c43d087202246778cdd00ce57cc06a4ad19a2a09f4650485f810209b400c844f15a2198458c917d10be589c0c3810d0f9621f49a4911d1a212c66227801901a12b4605f826d02360b6c16882b1055e0f1456887332c4e0e0409a80a30f92411c58c8ca918f22c7c632843f04f6571a58fcad1017e046c16d82d1078a0ac4157826d0e660e0409a80a31632589c63c87c9208a02540408019089e45f4216816f19be3b3c74c4b19823602fc74580a295a304343e5887d1d16447468b498988ae4b5c2a78d1690bf0b6c16f917d0cb21d4c0c8408982a200d4aa940838112020c013410d817e09b408d8988817f00640868c3d0772153c05f8ecc821b0064040844f021a253c00c826d10be589c5fd810d05b60b4416f82dd180e020413e8c390cb21d043a98c27087614e4af1485f821a0b6c16882df00320b746038081089e30842a2894f04f609f45fb8c390cb21d043a98c270876131c9a3887b10e6217c288494f81aa034402d9133010a253a086c2db05a20b7c136801905ba301c08d8661187210f413e843118424b5c43e906524b2043460040bf803204d4a42813717f50206136811b003209d404087090e6602fc2a7945f105644a48cb888315a2308496b8419231d2b4608d8275017e517c41587cb04da020439989898146489409a95d504ce247205fc26d01021ccc39687090236006461e8d170a8a05448b587cf0f9641bc43e84ef08324b5a040c2dd04da0b6c145827500320b4415882af0102197c33083c506fe099c05f8c93187a44fc68d40bf84ea046c4c4408181022b4416e826d05b60a2408d8019089e0b4416f8c07017e0436133810c817f30b413a8c010356083c14f882b01aa02fc40295f320b23032568c26d02360ac41578ad10146489409a8139070a099ca428c6695a30204136827502360ac415787d10f9644a4834887d05420a7c1d7837f04ce10c4568820f223a3222568cca3191e2b448e4841b25ad2c56675820f190102060408431162926262a7945f22aa116a040c2db0032113c16889890eca0ee41e280d501022d324c4c54505ba0b6c145842d0236006458c8cdf181a26248b58cbb0f9610e496d4b198a8a046c00c8b191a7630f258cc2dd05b60a2c08d801913122c6431b8c129633151469d4b1585ba0b6c145842d04ea046c00c8c21199600d405087d12252517c68b89892582339a568c4311a2528f62508ba093130b7416d869905be2622519c47d10ad232e15882af13de274241ecc6304f6329a136c019107a09b422788cb139300648c648cb83be034241ec019107a30242278019107a034446580d49313170c7c98ad49197046c0a488cb0032016c8e295f315a1232e02091fd195520f6227801902360b6c16883bd076620f406a411b8032046c3f8c7f1048e096c64a47f185ba0b6c16882df180e0914604411b8482006416e82db05a20b7c08d8c0704863004086c019021a303416d82d105be0b7448e87f1184205845fe47f180320434606891d026a151401c826ba632123c20c932c8237090448e8135048e095c63d810d192e4c6c3e6908b086246e4650410d808e099cb18407f84ce165c4654019821a58e400c8c9b00fe0314621407f8872015c9ad82b1056a02d4a2c9642803310bc0868019018a58e408d826b2c9e588c03f8cbb189231b4665843900ae1fc203fd639131210fc03f93191911262634b86930d121a646288c5b0c6f10e498c426b82360b7416d810d0032031414482d1077a09ac13d8c41188a09a412283b3107909ae03f8c7d0766020458d407f807a0acc157826903c201fc899411b885e043400c80c52c7200f416d82d1023602ec1de826b05ba0b6c14482b119da3134656843f04f63ca495892d718de58ac673426b85660abc21c963d18c2311422a887d110643ec8949053274215bca9d411b99023244b2a8c40817700f434b868905660abc13281e903c208942d14019821a031416e82db051210bc08680bb0c6e00ec12181ab2c7209ac58f827b003202a4519401985b60b441de82df05620abca42818f00320ecc58c8b150666272200cc2b1195a31ac0b98019147a046c4c44b1f85b60b4412180bb085e043431b826b077a31141d9883d01520ac4a429539187d20f60408ada84d70b7416d8289021a593c1359623163e30fc62d854510792c7e13d8a3381022b1231bc2432c720b7416d82df19760314624828904f658bc82687dd225218dcb27826b031e28ca31bc2db05a20abc1de8cab07660a6c58a81bb0c6d02ee0869639085e2c7c66c8cbb0c1e10e405d80c5189102ee12181ab04f658bc02b80ba963f113c324930719da58f4630493584f652ba086d651085e113c16d82d10562034c49a80a9290a04345eb8be10c9209ac1de8bdd2cae5902086c44f085e5944069893501525214b29824105a20b7411482db041a043413583bd2c8258fc63583b3163d590616d82d1077a32541d99640821b113c217965101a624d40548649021958fe227842f2ca2034c49a80a9014e5214b29820d26be090416882dd04520b6c15982b5077a5964b1f8026acb30ac41578313163e266c19f8a68aca70b6c16882b118fe) (ReplayFast.packedGroup 6 0x6fe0e28007037d048629a84d302ea110409095048ad315a40da4bbf8a2e3cba55ac485270a13ca557cbbf155e176455a4bbf8bbe17745df43f3a1c6009c1f98109096532ae0378114911f00bc9544125824a2332406c88f101a414a5e4c125113d2f1621f90d69667196432a81ff0ba12cbe00093a495f73fd49694a3ba5ca1f343f290ff02921224a1e471f8912259238ec8a3275519f60a68caa869f0a1c061434b8df21c641a4d27506350bf62ef81bb184d0b1e17e82c686731c7433e871e866f0cdc198834b0692279219bc337139e0d3c599433786720cdc4ed4a3786960ce45974a35946a2be451b850b160528d657d8a350a0228ea57dc5030a0a2bea195c32b068a0cf45994b679d9e2f145e48b66a47b48f496c9348a5d701041ff806101254b76106821709e94b6e2c484f49137096c44d4ecf8e823b3a5aec76f16b949e619a96248407087410152198796486282ec44b20b949ae121940c8adb164c2b651ed818e19228d3c047234d4706023963097f70e4c5fd4573807e15ca160c22305810f3e30a83cea35304149354d098032342218ac2ab0629452e22393baa1a754749d14f81803a49e2757c249238139be326851c9be315047574d639ac63e046f884230341358e9bd90d31cde358a869cdf101960682737c48b1be2068486980c71cdd434e01791ed22953e8629e91a89be3434c7c0842b21a63e047d0842f1be14b06020859b044a0f9400f91eb0e514916015853d25b9324e21c8c9321b93e869738fa0a1a7113c324959f1cdd426602b87530cb2195413a85ad21a5412e29493f49c8b18242238646988f0f2cab04c459c8a311c62285949bdf0004003904a9ac335846f792eb248a460c0d04f9f806a4b027bec3ff00c208942cd87291cdb42649da4d619ac210cc7cf4d619efa358492281a1018a39b421f93189efb10bc7be4fa58076160ca1f4d619ac23e9496d84351bdd15b60d985c90ad93cc605780d29ac3358492281a10c364cb47be86491e614cb696d842f1bdd4bd61069388a5df09fc98252dba48a500a798ce6d00963cc49824cab805632aa949c6950b4949fe12c81c0a4b343f486e5255a18e0a22924c3b91ac93c863048f20a48b108c7be84291bde109c7d2825f084a52047cf52038d2a1a142494f7988963de28f7c06901c60fd4083812c9e6309ec79851b5887e4e940009304a33f097cab2518f8d2a03a28b8c25f290145869fb886d0b6218242218646a20345c40f25081a6b237025b7cb7116de12ec5bb5049a092489278ec25704be3c7282cc58921a93e4e24584891bf53b3e5e28ecf17931dbc5e44ecf8ece2d925e4c77517913b363b48b5a96bb1d9c3b68b5c9d3337dc02b8d949d173a2c055857f1b813a2e2be85831b99347e2228d17a2c202da68ac14d24913446b0487d899df4c8c0ab95e499d7131c2988eee99cf054ca094147828e225266ec65d0cae1d4c33d4cd9825e0924188930e999f1f2c2df4ccb84be09ec9014cb580020534006881a995b05b40974cab8a8a12249494c93a08e4e5a647d0471cd1322613e82470fea0ee440c4c81a2520a8263fc1870a4131f60b791de98f3151496b887d232e43ec8c34c7784be45ac3e887cf223241bc8e1841f2b1531be124827b2386529ca2f4c6d8a823bba45bc029116e4c9a633c3b90f9e1ffc65a4c638052029262dc05b018515ae0fd856b0ba131460b9925c987f090c8da46b38d6649fa613c7752a452b3e182942e959b0af4977821893bb1b2c2b0910088eb2b345678475139e0cac4e84475867a0cc44ee412793aa0cc41a489e08207040c0938474984339a496c845a981305340a48e2297fb00fc92a809297f71bf418c4145828a027a5f3c477020a03a23fac24722d504963fa882302492f7600c8cc297af4bd477b411d8f965834004811c9743019c1fb4ad7841a2b5a58fd2fd10fa1f4c8328b19800e1b7a56bc04b15ae47ba58ac6ed0c012b46107943093930acc157804304d207824c4c2472b31253e1238ca2923b0acc15a9418810f02bc13d8087261a326a2b9c2b3055e165c2b948d584f631ea42fc27b194920f65f3803125811cce8cf829e8103095c1238c7a8033113c00c8081163219243998cd92c520352399c081089e2c643248733139258a40ef8c7e8e67006422780d50e6648943e5887d0102113c58c86492c5220f464b860f248a334c98688cf197520f63998081089e2c643249629244a1f2c43e9349199e20f402d80c3030e31b409c8cdd2172325a41ec733244a1f448348081089e2c64324827529ee20f4b148c96907b1ccc13a9081041a48943e8906929ee2f6a399cb19003202042278649181a58a44e4426d84f6301a08dcbf702e658ca086c249180d02fe61982471949022622780d081030064227808101a1021e41e827d04fe310a040c10d0f9621f442f80bf010209b408d80870e660224b1388d508ae153c654827d1a3d235620c843d087233bc63b94a111a902260438733021a1f2c43e87cf20de217c05f8019089e26240448ad08e670b6c16883c5021a1f2c43e87d120d244a442f826d02360ac4157945f1952347c21e92591312324c399826706fd021e08687cb10fa1f44894885f04da046c00c844f05620abc396894f0cd61a34467891d05420a7c1d7837f04ce2c54033913307ee021c06a491d8862)) (q (ReplayFast.packedGroup 6 0x2092463cca907720a94917882a82370b7416d82d105be046a1fecbcb0cc619a41fe885f05ba0b6c16882b305be0abc463803f03c2079c2b78933023730f45fb811b0772477c603493385a20b6c1e2883d126609c241ec83d20a524ce16d82d105be32a46218c7707723284b138111031e24cc63448c7810e2f2c331866910be108c46384f5188230047898cf118f5231e0438bcb0cc619a442f86890d2e169421182d105b60f1463a88c718be334c2c48cf11945231e10788c698eb1a2434b85a5187a30b4745820f07722a2246acccb1945217e6198c611a3a217c1dc933702de05cc63a43fd8cd2198c5e5808707fa30cc68c80bb18c2217c83f43fd85a20b7411788d507fa2f445ea8bdb97b633c682988c3119a411c83b8d4318e737bc9934c4d84f62f6a1fec3fd17ee446c3e8911920a6310a1fec3fd185a446c3e8911920a6328a1fec21717e232a41fe8c0497e309ec82994a7053d235662488d517b315bc16e82db05a20b7c5f8857f0afa2f646268be091ab012c46a8c2d22361f443e4911918e6183c6514c498ade317c2bf857d188231346244c73a08a411c31288d51a36470c3888d13196e589c9158c7291ab15bc2bf857d11aa3134606907f04f6325a46acc0111aa41fa626c0472a392f2e0438bcb0c36198c33080191a1e341460c8c9d189a02ec00c83fd183132ee41590652391313600c9629198600d45f983b910492fce00c82b3055e08141078c85007e42ec0f04bcb88c6192406a962917b9231e789826f14a120f64668d4321d50ff61dc882e87d72ac45538ab30eda1d2a153c6492c52330a05dc01917d2198c5f940b7a5ba0b7416d82d105be2fc41078bd88167010ca8e40878032197c3338665010e02ec6848d0f17d202cc3248c9d1986183c0228049016e33d48e19207118d045615882b5099a4dfc63840b7808a343c16d82d105be530408a83c518e20ee409b90e68167021c3338be90cca343c32f80bb05660abc62a8f29009602cc05b8d170fba08141069129190a0a8402183b529a20782059c6671e5231540438be90cca343c32f80bb1a120a9c43183fd0fba33d41f580b287fb4acc2178cc287d705bc15891a502e631c2153c41b05620abc88c91290c4a470c15087090e2233d41d781a102c60e0205dc0cf1a1218fc32480bb27860ff45f08c0d19863ae466f40bb81763064670910b17d102ee2eb82dd05b60b4415382df0176304c5e58c0717a20f2c21c805117ae233c307887d10f64b1c87d90651f2e219c9cc85612a7e1bdc1f588b50d4611bc1a940bb907a45643e5887d119e45bc67840878cbe199c6848665286208948d380bb010e19245ee4087807e0894a8e856f234e4c3465d8f29010e31345fb946b1891021e043827b180a51ac64b4f2998aa09ec64e4cbb997630646708c55193a330c01a8445199532ee7948c9b1826313465d860f006a10fc4784f2985ba0b6c16882df08724ac47cf845517ee3ca460352b19892325cb26904ca25f1c441da912f0c4d02ee159803f055e08940f091a705ba0b6c16882b1056a02ec06283bf051202a400c813118aa32740d08c7104f64ac2a18d30d0cbe199c684801919c2321464e94312c523154821c27b208647da824cc1919c232148248c54a86334246428cc3193a1924a57827b18a950be5da8767176d0f7e1ef8490a833092412f8dd4a1cb00d487283d89783283c5e08a22a8270e6c1e24a17942e095c1238eeaa81b0e7c3c683c4a80b00e48c2848f2b5136ce0a4961898df05240a681371b652ea601f8ba88fc3411c3f04b798c1e31ba4f9cb7913e5489e0648648975f09645d750598f4619ea78ec64901a1280e0188a0284c3098482c4ba3887e536a4d3cba3134d3b7e78e8e2504b2371a5d7c2491b7908ce540823314cd2ea610d8aae943b3b7c50e81511b69287609e8ede827f050409f8e28942f371c1218dda941b151480d4a0382ae4c8c91380f4904b4ea41238824934f287450184e314190d2637c83491189141617c850514350be617c89a50bb2269a17cc5dd0bbe285a0f6c2f903da08624fdc7730ed228aa4fbc9f713f527d629c8fb4931f263c4fa4b8b942228342ef89a290b321645c54b7996f213942748b8496f32dc42738b7897472e8c27284e717512e8e5d184e9175d4fde1ce8190945b1db451653bb9422284c3b38a14a74b01acaa64bc3944a1d9c5134bc18ee62892557c1b103c926464c881a0943f165c30349f393e227f427189f29417288c50f89a888bb0e7422e45238a4614046b049f7933e17744fb4a098e0e1a6a4c9c39b0da607fcab3445d8262063a21bc62b07ba117421b485990b22e424c7c99f0bbe27ea4c6c68701d1141651085db1355140e5578bc31781140628085031412142c50a45038a0a140c5054501931e26342808992a7470fc48c5424f849e097412f8de6a7430c2488a808b28090e5637e884721e62fec13e8394a72f233c9658eaa8bf30c2c2fc5385807651529bdc15104d54d6e20c8eeea3231c3c8c853598c9e444a451c8a325f94ad60be924b256a4672972d1a90259412e448904aa44300bc9109158a2bf4b940a8915ea65b10fc7948456a5a702d4954d0472c7549d68328f9704fa457600b8cb2a1af05f47bc42c783a20b1a767c3c92515134e2a2915d25ad0716350929b251223aa038c02d00e1) (q (ReplayFast.packedGroup 6 0x9fc82e8e6901720a84a13838f0016142495686fb274d02de01f951c81671584053c8b51156163a01ec019014e01141578d0d007a2fa410b820d1a0a32148d38cc30166192433589c90b2e343c60c801f193a43ac133827d0fa2068489483b5054102ce5f48c5523661f5c3e590fb22b2306421a80b31a12541c64e403d808a029c05b803d18aa0b6c68682dd0516327413e811b054d00f602280a7016e343416e82db05660abc057827f08960a4401e8cf5023634243048261190a469c01f8cc303ce00e42b780bb24de496467042619a121824225827f015e0b6c16882df036e00dc130962b022231c40c781731261098605780bb2091046e0228d0d085a15cc6618c85193a06ac36f881d2116122c66186890d320abc1e981bb092a2c5a01ec2dd05b6011405782911a1a09fc05380b70d121a6415784d9007a10b42b98cc3092e32142478ac7162e18b40dd8b2a807b342408d803d008200fc60c8cc304c2321208dcd090c12112c13f80af0236330c8d38c85006e02ec2179048823746dc2b785892a3a321205dd639183223c464e40b78cea2fcc68240a7803202ec1d981a1075e011405b8d0d014e0ac4157811b07021cbc3cc8cf50a8205344d1411b826a09b40b1811a84db1a24168869905be33d40888493091224da08dcc19279e315415380d48177011405b8675014e02ec08d85fb0f3e2a0a08dc5d7023606840228d0d0eca1a2434c82b1055e09b45358a77121a2a3437c929b11d223ac456927909b20a74548878f150e40f42498a84853b43cc423839517f60b2c14e928b105109b63b282df05620abc15a87910f4609b45248a6914da29c453a836f0df21a744cc84e7032e1c6c51788f508ba03041ca8a5884db0b7c15882b50d4e09b45298a7d15562afc1b786f91356139c0cb871b146223d422e80c1072a298a136c6a7253623a447590f3115a09b45258a8114f20dbc379899b09ce1c6a136d279029a0ccc1b78a5704da293a199c9a3135e09b629783930e99046e0d0876505620abc136811b0f221e6c5608a7f14e6295455e86fd07260dbc94d89ad11d204dca00411b84da06843b282b1055e29345358a77151e2a34397837b0f0a4a6c67a899d152223a40a086fd0726500205dc0a70176046c136c79f0f262a3a08dc0a7016e02ec19386930d120ac4157811b21362a3c54687990e7a2a1c27c84bd1509046e19382db05a20ef205dc32705b60b441de82b1055e29ac19a8a76816f011468680a70cd6341464e80450cd61a3434482dd05b60b4413e828b148e29843168a5f0bb21bbc53140a7808a1a4c16e82db05a21d7c33b80191a1a343c1458c9d04fa02dc5238c8504ce0efc05381a0816f011416e82db04fa49ac1458a4714ce41dc318882914ca1dac14e4087a252527a022c045086a046a036c3b914990116136811b010e0b7416880451a1202ec68c8669045e01b410b8ced016e324468480c7194a00b456b8c60816f347416e82db05a20acc157804303c2247465282650512318413d83bf1ac6029e1da8a5a808b021c1f5804500323412022c3eb04da021c08d82d105ba08bc15982af014e010c05981e12a2215bc054826507fa01140248217055e0ccc3df80b721f6414c64a4333805601d205bc7bf0f8a43ec8948627054a0d041a38998814f0b4416e822f0d2e1a2415882af016e1694053804500920ff400c8c850afe41ac5288a6f14f61efc3e280a921f644a44d28627054a0ccc38483af070206821fec01917d1029e16882dd045e02dc34486970b4a0ff42088f1314a2029c899891d00924c243888be9189a4d82388d35f111e4f6466143fd885e3c4c54b43eb85a20b741368087045e046c31f86970d120b6c15882af0cd21bac1fe8469018e119c1e28711016e169454c842f0c9a3c4c5598a89154e2ac45378a7b0eda0ca41f58bf5211e337a388c2d105b60f1416e822f0d261a2415982b1055e06dc02180b303c2544405482650e6e1c445fa8d65042e0ecc84d4711856a0ac409882af0772217c38888cb16820ccc59a485f8d261a6464a8c45272631aa1fec669010e346c16882dd04da08bc08d82db05660abc0638c5f078a0ee41fe804301660784651856f04ca09ec8978cb687fb1a5c34480b70b4a13d4544842f0b12334a036c2dd07ce0b4434486eb045e1a5c16e85d10d120b7c063846700da2a6402285a284db046cb1c808704da02bc1fe885f003234146708f2917e6015c68f485f815e58e401e82b3055e342400c8ce11e52015c222904d10be345c3ee82052252078420b94d090bf02bc6828f29190a083c68b43fd8196046a136c11b0032032c0628c5482372f2c08d826d00323152136c087023609b41fe885f04f6006468288c719c2015c22291f71a2e1f5c5f987cb20ca3424afc9326918f021c08d826d07fa217c00c8d0504f644fc642803f2389217e08d8c9d02360ff4876934487fb006460c426d82362f2c16e82db05a20b7c1fe8c1917a22fdc136910887fb046c5e5808707fa006405d8d051e5241fa1fec11b1796021c1fe8d051e5241fc5f443fd810e2f2c1fe8bef18be00a421f88d487fb021c5e582d105ba08bc1fe8bd517b22f6a1fed11b00524f543e887d31892446497f411b8cd2198c5e5885f07fa081408d88c7126609ec14f882b10521f2c832904718e524ce63283b90062) (ReplayFast.packedGroup 6 0x6e65a98b8703720b6e0cd89fe83732e7417b86a1067e23ac41a82bd036e258415b877905b62a8417a81b917362e3c578862d015209ba19fc33f068227fc5cf833d897a2dec25d84f90d720cf2089c4bd0d3e2dec5c781dd2699020e18480ff0106044a163c377058d0d960e893c6867b124c2398b7c85eb2cec0dd8b9d0bbe0bf45cf833d05e61d943bc8b8717360bd414b8b95164e193c14c8af10c6211a433b433d85fa2e7c194833d168a2bc41b28297164d16ee17d83690779163614b8b4506ca2c9a17ac2f50ac207bc0dd86ab057a20cc41c88b3115e22c42dd858d052e182422182991e6a526431243c7a4860fea1dfd257018502f605680bc86af4cb475840bd817a118c4d689a4817b02f423180ad01a102f64cc8651073e1e441e2830305ae415c4cd836f06ae0efc05e83c70ec2146428d8edd132e118c05686330cf6035478e949b012624a420489ae932f266432680bd073e1e441df899b06ae0dbc82b83c505ae0c0c1e387610ca23b741938463015a18cc33d80d51e3a526c03785d7060e0c0c17680930bea10244d78a211356286c4cb89d913671aac0dd8acc935f052409b8dac878f1d640c88131003a009423180ad0c66035433d826f078e024a4ccc791133126b63c88651133126968be80d093371e441e14929925212ec495499783de07c44cb499988c618cc33b43bf85f60da41df494f8da607fc17549378caa07fc32c49338ad6009a498c65f0ca924761d9814f19b5243612f827b1996183c003800123a123be12b82431ba923562be92da919709ec13f8f448f3f1e7c8cf8de104863732463c039047522d619a89b28f3f467c5d747838f3e1e0a455c543291e4732453c7d12449223e01a9326910306a4a9d4877a2c64892437cbb3176a1dd45ac486da206489242fc531106120fe32687a88fa7097c3e94831a2064c9a008d0470c1220fc0088e688a671b6c29984c2904340dc765481797762ef43ba8b5e8fe31cb4335863c83270b5c16981928f3f1e7c571876715c11e7e3b7876b161d1e0e5898ae50eea2c423afc2fb0606079a39bc4c70e1e48b2399ccbb053d17ee12185fa8e230b84169822e8dfb160c966423b8c1e092411d43f98e8a3e34325841f0b5a143424d83f88df710fc969411b84be046a375c52b2649144628882750d6b1d0432c469980c21014049469790924fca349d42124b91a3625283fa8d131a24515877114211a263b787791429190601c954a8c5309ec8b6406b80d617341fb45fd8cc619622fdc27d27c117ae21c84a10a62143a2d2c73324d5002e13f88c3119a4464005887501c2220c82e82a10ee24eaa2d1c0ff0221163e3078251106115ce1238b192751125e392869a892b155c2af845d8cc208c21fec0972b550fae154838d20a20cca1cac78326050e4e18386ea871f0e9ca8143338d4e0d0415e42dd86f242ba16dc3092742022c88a81b705ce0bcc2eb822e85671ad4909410982124d42158c47315b10abe250841f083614c415788a70a1a19049a492cb07d10abe4409348850310fc21e8da28467036c7f041ed8c12112c43b41e9850200cc12588f0822b520467a410d899a3bba05fc2b1056a4dfa040c115098e33f201ec081007a043400c80bf0486328c3368c9c817f043400c80bf010213d43368c84821b02fc01e810d04b2092463d410d817e00f41c98c90817f00f405f8435003204343368c19048e3272086c081007a253c61640bf807a043404e80be821b07b4119803d04820b7416d82d105660b7c15783330bee04340f44333807a090416e82db05a20acc16f82af03c20436021810d186508ce01e824105ba0b44117833283db00f4120803f2b720894040803d0032253c68280cb1859020601e85d703da08cc00c8247193a198c3468ca701024f740648c9b10de310a040c03d048208cc0f680812382091c64b809d0fe2175c16e82d1055e08bc00f856f0c5248c409a9486846707b404e803d017f097c05f41ed8bae0b7416d82d105be07b4119838f180e0e5400c8c9c872b00f412082dd05a2032c117833318f50e3e1c7824900790e3e01e824105ba0b446848c9118660ccc065822e846708cc21a8c048467175c1c786630d1a10d461c823327ba03246098bf7088616c402b915b10da5292119c5d703da0e3c3318435187209f4600866f187a0b4434486eb05b61a4c3af803d04820b7414582b1055e08bc5e8801f042e18a41198a630ece29921c7c019086a30620f6c03d00320e3c0f6824319390e3eb25803c83db0b441c7866f05b600f412082b1055e0f141bf86290bae0e3c331868d05a20b740db822b0d1219bc37581ec871f00f41c78393848632921c7c25900790cce34b868905660abc0f0801f008e168a14ec06728e909b6014913a84c3424c410876b0eea1ddc5dd403d88c600f20f6c4671531046e3048623118623348238d431cd2000405040bb8d3a07b43b3881711de50b2022c27f0896345a01ec045007a09b408d8261017509b62f5868c84c30b7416885fd011e08ba08dc019008a343401e820518aa09fc2258d17053e0004025805710562fa467087cb2c72028460c40bb808a006401e82051742338405d8be9023636ac60c411b886a10bc3248cc28177343405d829f10561f2c87580c5183102ee13e8c9c801710f430488c310ea561c46680e1208e)))) (q (q (ReplayFast.packedGroup 6 0x1bdc8d84b3ba5c23522589c27d196523a631b88e8961f185c21048e9968a233c43e885d1f0641b46c246f5a58600eca304563919e21ec82388e8879f54045878b13086a10b421c92d7110a3a3443d887310ce15146e08dff0ac637f467383ce8ac7131c250850d07d21d042d68930879f10e496b887b0cbe48746ca887d20ca465c22783cf1b5a061c4778dd5134a36cc0d582751f42107c83c43cf88724b5c43d865f243a36546058c0f10fa465c44185450c360f2c09e84cd1612532c59d84ef08fa121c70286f50e321d4c47d893110ae37542d68563079d2e561dc8b589627540421a8b7a961f10b4a808b0f086a15147018dc11626116a5c7d2e11a4507160a684891f42001426984c52836132c15c81c4971b122491f4b7d818a391a5bdc42d1bf52c3e2168b0f23052d7e1d99248968b3e0c6a44b3b8a8a113c1dc92d7110622148948e8d034605bc8be827511de517a595cf99004d2c6696192cf280d2c5e22b8b1390fa4194588d26b1ba92c3e43e90651f8e3bf49358f3c91eb09d4a2f4619a32e04f42668b0909de1bd43dd884311ea186438c8243293d2c2604c92be95e349ac6a94ae98c1e40fa572c7531ce12b5e32c80c10a412b362b4810895831d4c2ab411384b2044a26ec25908720f2c9358a3120d241dc44188c308ae1374a954abf84ea316a55ec019089e49b48be4ab385ce37ac9e04ab1aba204b2556c267271d2aae2d685db23e6195a550c4392a312a7e2af851e952f233c2bf8aac95231d4ca9b45b987aa16e41eb4a8f90fa465c4454a8d801a39a2544c87d10f6419482386df001e39a2523c661148d29ee2bf820f14f52a16b09858e909f3e5c4274a81a4a2149253fc39f0f124c0a53ed26d077d029e2b080a7273116e635485b894f7189c0df8341054929e63b98a9e9257113ca0145a584fa083412185a48bd307dc2f490aa8d7b591c0cc8195125501ee35e807a81eb2e842e093f881df11ec9da400581ea00140774201a5b2435a0fdc1fb0402009a0fcc3a903f107f62bf81fd119d29de21c93668247372c855812290d30f2c2638868907f20fc3d74a7587fe4dba539c34114cd23fe3e59188821703040854263829e098c051469d8a8a4cb47a2400b8c12002c31142f78d3a0bda0b3c16702ca02a41bf46c78872573c96583ec85ef0bdc36388ff27cd29c61b7962083eb07d432b4a6f981248c471186411c3129b616b917494d70684a738d6094d356dc6e24a678d4e0ccc9768718889b11340d04a6584fe00d490f49b385e226ca531c21f0c0d2986045940894bf4a8484694a894b70c0c85642e58e021abc8fa42d985b20b941de4a59806a4a121a5c3890695295e3248fba94ab09fc13e8e5a94570b5c173822e86331be41c4832f06310b7e16f8a2a94a701841fa4a37868a28da528c4412b01293e3b29020949b0c1487b4a4b860e5032101c2850405187e357861e94930c9caeb4a47888a4262126c24d227128c604d8c3e945f00e4b034a2b85ae5692480c6cf1201288620492c09037053440d4611888e184250dc0392abd27fe1e5906693df04c463743c18c92034a1ccc2fb07320d541e049ab85c226aa4f2c5db03de0ca44d949d986c60e924e4d419279526fe1cd95ba935b11a42af49ab85aa0f1220ec39b083a504a4cdc0571841232e0d0961d1d8116362c688cb04fa395a199c2ef066526661238f52932f091c01a827b243d25c61228de492c31fbc83295ae92530c0ca0948fda6c61f3487f803510a52146627885083b7072c0ed802691d70b5c87748e9a532376a462d32d1bb522c64f783290682279225dcaeb15d212ec577488b899a05047d04839891214f42604835a11621fcae747b9a0de438235cc5970d7210c471146b98b2e15bc2cf8dff230a0534430906f1f36106421386b88f2f124423c42b5856a48ea3c8d4e71c551ae670c93191bfd0ad615a80e72779049e09389be8d5704d43f387c08d3f05b44fc833982960ce2316c9372156195230fc797072516364658e7e89f3096c6b244eb96122c343b68afc89cf05ac25ec7c113f10d4617085d1218d0d1e22484c71d5d0d0e12f804504fe000483e433f887213049f68452867b43ec8cb85430e1e13ac8e142cd8ac20d4442b82cd10e10ce60a4814d1bd9017602e9520865b094c8ed960c85eb040407e852485b70c141cd838f05d6040429242c788120ffc2e842c586724bb415e41b98f72222a089c60f0e6502465a98091167625840dc8af102260c9c1638b9f068e0cbc4ff8b45221e0b143418aa1052e4a0459342c7971a0b1c4ff8aa1065a1632089c1b915e2024459d8961173a2e1c089837723d60bd2089c1b915e22e740488b3b022623ac4568b53170e1de45cf87a90d3a35941ae8375168a27fc27388c4837325845ce80911676044c47588ad11d2211c5a98b870ef206e416d8b9f0f521a746b2833d13fe0d7c5a283890df242841248718867b139c19c82990c3e2a840eb8b8e85b72e3416d41b9868a0d0c5cf8b8d13fd044e4b08b53170e1de40dc8aa102260a6457841b9897606e45be4091973a2e1c04882f5897a2dea0dcc08b12e102465ce8b53170e25843bc81b909762df4080929b067e1a8417b80910f7223f40cd854113fe0cf488a8b9f0f522a844628d6505322d141b18af08123175c15e81b7041e2a841848cd70121) (ReplayFast.packedGroup 6 0x30b42a28459038a27fc21c83cb0b6e26cca5b93ab10fa220c46b844f0b36011c06a840900b608949da809308f613dc55f818718b6149461fc27529f12afe61c8da89367166c023854508724f4c69a8409044a4ed423d92d71bc621f4442814d0fc64194746819f01e232cc0b78abe8b6f151430d84390796113c61e86090c9252dc9d58dad110631e40c388d71b664b846938c5b04ea191c2db93ab110644a443e90650fc643ec6ea9419273e49d4a9f89b3162530f622786491c0530b622c861b038a27fc2278e231c4e19246fd80470b3630b46968409044a4ed423d8ddb282e30e63f19065162603c600380f0985b233c43e906525be001c5bdcb131bb511660e289ff08b22dec6168c39085a38ca61cc545036e166c2168d3308124ed422d847b10fa22140a691970fc63a34a0d81a709da13cc0028c2f899629ca616c1c513fe4f4c22c4b7b838a27fc22c854508720f2c9e98b7b1c0638046ff8d270d7208946ea845b0c2621f44418b09225236b490781871bce316c1338ba924160e840994b7b838a27fc31b84599c4e389422c8b7a98534b8469644599c46389421c8455110644a46ed920f1bda165c13387f108b238a24ffc9ff085e30a4616843918f210e430d844f0c924b5c43e9065079630bca5b8c33187203140c3815d19b2353261cc0c51a8130ce0628d58985f03146b94c2d985210bc4ff861b089e192458b4c2993fe4f4c21784390a963e0c96f84531f8e001c43e906516263cf2612c54b0872114c43e91972bf621fc443814d253a1fac5a2c2f309892c5e0628d6a93ff54049708435085e2c620e2c1c513fe540458b842b1bfd2c5e4ff8b1701112cee2a58b3b1b392c5e0e289ff162e3094a808c290856152c21c845310f6219c43e863f1b82303c6058dfd09420fa45a28dd4985310ac2a5843908a62214746888322523704a268d2704b230a46038e04985319948bd80c104613096a808431184310ac7004c078772517c13a8c5b02de061c4d781a297e710c43244b17838a27fca808bf5085607144ff8bf32a0210e42a58b16980b555c6f34bf5885637025f9d5010856380a2fdc5fb1ba92f3e2168e02975f10b46e04b8f818a39e259dc4a1067d2c660628d70823f1fbc832811e95cb113c06949ff88660712487c41f0f610f3e387927d25ad0ac65728524838b0ac41e781c509b92136a1a887b208e4a646f044dd815e0222158c3cf038a10e45f98bf50a8a0ac427a8c2f185631e459d8dde85630f3c0e2808916322e3c2048bf50a8a2fcc1e781c509ba301420485450872115c43d887d18f20f2c2278baf04de0ac42ab8bcf180e243c42684c713fd0ac62a2843908ae220c46b887d18f2016c03783cb030e316c13a92971842213438e95691e6a15bc2d68741276a0ac42924c218a8a10e422b88832252509c14f82a111ae21f483290fb1b9e36f438e952b2ad2486498789e509c21faa26ec54508121374602c44f175e301226ecc210a8a10e422b887d18f20f2c42694b709ba36a2426cc37187621346f14c2188720f2c6e794b71b4d304e0b7947e980f30a4612884d1bb92fee6de95551b912f4e9da814d24d12f3e6e78dbd251637225c7cbf517e60f3c0e28b8f1b221bd46ca4b8f889e0f3c0e28bf50a8a2fcc21c86491b82303c6058c791676375258ccbf517e60f3c0e28545087231e45c78b19179e2f4c59d8d2497eb0f3c0e2844f1b36388c5fa8d2d0c9237ec76f840917f6152c602c26f18032bacaa18aec97f7389c6e38ddb24d641a4a754bf5a89a371a5f9c3cf038a36847198bef1c022fcc71c8bf51c4a3734a268d33081215142278de104de1e7c0d58bfb1c4a151421c844f030e45f413a92d715d621f42af90650ea608e42928311235204ca5fdc55715d52fd67128dcd289a34cc6db879f027a1024137816513712fce7128dcd0a8a116c43e906524d637825f7c44f0c912e7e7b88f6f1e663dac0ae8753025a46a42924aa18a8a4cb475b41c5885e0712155c0c51cc107165508b9f038a0aac2a2843918f2115c996887d10f61f8c823925d02de2f649c28bef1e56057409680d7006e206a5f7c54500ae4cb4b248eb097b3151499686371dc91bd62c486f48557151421c8c7908ae21f45ec930717d24c1c12c906508720f2c0d59329055621340628c4a97d3031472b4bdb818a38fa5ecc0c50c6e391a5e8ceff0c92393a550c42f15410d0643e8885232e1f8c74684f3000a0d040d34aa1973e2a845e8938500ae10e47a192a9277d2f5631b8fd497a318dc7814aa1885e2e7c0e2844f17a22a844834bd19ca619247814b9f973e10bc5de8bd1260e410c79e4bd1a86e3baa5ded63d1ec92e7e0e28bbd085e2e7c9a18bcb818a39da5dec0c51c992e7e0628e9e967710e41e58457109a21f23f5c5450912449c3f5800491d3113c79841c5967623a49e981c5085e2e7a4d9c29f000e004c26f89b301e52eee38b91728d9b1b2c36683e8909b419487d82590356183c829953f29ee3e5c9948b090af2161c3858279099221325dac10f12592e7e2a2843908a621f487d84390796113c6a6953f1f2e137c2079550838b2cec9e98d4b0a8a10e4229887d10fe22148cb87e3110e3a340e24b9d855608fa59dc8e9167651342178d6a968b10e41e58f97099e419487d825908720f2c9cf953f0c1e3e5c9cc85790b0e)) (q (ReplayFast.packedGroup 6 0x47a47a14a8384b22ba21bcc08d17010b3630d844f059a19241bc4a21886610bc4cd95011d864b846b588cf10f6411c6288bca940f15c4a28499b93fe281c4cd950127ae10bc7628d411d6250dc5ed4a0793fe233c43d904727ae54044cd842d140e350211bc243046d281e0628e3f23ee3ac211bc237053d27fe04e83e7014d266e21c8a8f08a9186623e861891e743ec1248f972a7e13844dc48e99702023c554421184223bd46a383b3042e2a0c54d955915290846108820f27fe3562438cfc5107750dc79e46b9919e4b6450344df8afa461222cc66107850de69708d36859b4b846ac40e785262c72053c1c508b2029c0738705059a0de40db843907964b5c43e90fb085a38cc26f8dde86f3113c068859b08124ed423d805b06f20c9c0db92c3110a3a3443f88870a8a05343f5941b16890de6216827114410b3638280e7038a116405382cd0c6e37fa166c4dd08724b5c43e83790c7e1ae46ca82cd1b251ae630d90fb036e10e41e5844f0c92375426fcf972a7e137c612437990761ae41bc483b9b42489c70043799076197c2a2844f10e2099c03f8aad0fe20de42ad814d141d21c62a2844f02da0ce424885571f26280241dc65f10f6219c11285450872113c41d8d95263e00041f685ad0c0224c452587531b4a157c5ca483b844a197c8a485910032080c41d826700fe2ab490582c3057e1c9434d8abd24e2129c3cb483b910a3a3443d8867044a151421c844f02da0ce441d85ad07da0004aa48c049077197c300893110761d4c2af884d96be27aa382c1c508b2029c8c640e7838a116405380e71b3658dc8238d9b0d6b47dc6ed40e7838a11640538e23089e039c11285071c4a19246fd859b08124ed423d8ddb0492460c43f88870b7238a433286070dae152c26245b9910a3a344419129089e517c8d5951e8a0f10e42a5845310fa217421693411bf5039e0e284591852029e2dc8507014e1514073932d00ae59242a2861b0c7e10e42278c791542115c91e888310f62284823904d24ba09d40b78b9f0eca1c3c1dc867b0d6a1df2073c8e911e6039a155c6530f4d039e02b96490a8a10e463c845710f6411c433925d02de015c91e8225085e164400c8eab093618dc7588c991e7e3cac132815d0a4a04bc096870501ce52ac90540a7885e16e4283863f109a029c15582cd018a39ea053c43925ae18fc0db8871059a029c6b748718c363d0422786491cc121362dc843925ae21f428383cb109a21c43078f97161218dc43e90fb18f254fc124870f09c22f6c0628e811cca1994132815d13810b361e5843925ae21f47cb84c90996183c584887b10ce419487d854518f2414ca9f82490b0a137ca3e800700024ca483c83ed07224fcc36582cd109521c631b8be8909b16e421c92d70a0e213454286370a8a18fc0db844f0492029c6ac8265081e3002053c3cb087221f47cb860f21f6414ca9f82490e2a137c43d886710fa21748328ef71df2029a426c637109916e628385b9085e21c245cd4371ec521c6a1b843908aa21f442e93411e7916e621785b88d8f309c0d345b98a0e16e4a808bca8b7318fc21c83cb0b7233346648d6b119e3cf45eb887d10f6183c12490fb20ca3e5c43392f10c4a4b1c99086a30ac221c445c86f708de210a2dcc61b089e19247c18d3e8a0f10bc28385b9086a10e496b887b208e18dc50345b9885e10d431f81b70a96015c7e28e510d8e21f443d885d208e41340f880390b71141e217899b0a0e10d431b8e7c933710bc4ff85068ac7113c32493d31ae1141e28384351d3d141e217843523da3f1222cc1c508b2141c044842f0ac521369708d4c8ac72c642b19423286e3d9a2b1c563109a10e41e594b70c6e38fc63c8e6504ca057472b828d0b1a09240a689b0909b18dc73f45639cee53c4750450788b2141c2b1842d1c7238944268da08ac7116428385631336324c31b8e02933718dc6ca45639c4e158c6cd4507885e141c21a8bd50c6e324c73e45078a96141ca79899b1ced141e750963d1ecd11660e28439079611642838abf0a8a2f3c61693d3187a4eac43e887b232e30e49458ddf0b3634942048bd29873011c7158d2f0b36102411293b508f630e46ee4c3d8a8a38d47178d350b36131c20493b508f6053499f4c2d8c36151421c83cb089e30f43248dfd098e4eac43e8f971ba92f3e55f8545038a11642838c2d07a22f3c62084c7085a116c43e92191bc131062168e2c979f2f3c71c4c2d957e071422c85071882310c2638545185a116c43e92191ba930b621c8c2c988718dc6fe4c41887238bc7018c2da58621ec43395f7263d30263248e00957f071422c8507089e388c7138e210a722afc30d93ab0c9221f46fd80470b36450c6968409044a4ed423d8c391bb52afe71286b90a72388cae788832252235c6ed861304fa483c7c68ded1c52099c3f845078a0e2afc58cc1b70912309255fc42f0a0e27fe9e9844f086a192458c4507885e27fc30d844f157e19247e0934910fa220c43d88d710ce2c5c21c83cb26423cf413e8f970a0e3cd255fc44f0c923f1a4ffc42f089e26ce21a85b78c923f1222cc439079627fc22c8c2d0a8a16dc71a94b71b6a061c60492e11a62316c13a8ddf2756220c46b86090c8e44a443e90650fc643ec124939f24ea2c4ca9f930f05420a7ca1380070026137c4f280f28b6f) (q (ReplayFast.packedGroup 6 0x15c410a84e10f7620cc15e87ea8d6b4b5c4428e8d10fe221c43e87e3232e15140a684892aae15240d380051f42134c350c4cb14cd1a4e30d864107ce029c21c92d7110a3a3443f888710fa151402c81b704220f2c6ea8db31f26026c24f95570fd6134c2a48a67034d18865b88b750bd719842af45d9a5ee389a2d8c7150af61882156c2ad1739085610a83b7054913a60b79180897f026c2688b0e8907099c38c43eda86e3752151c2112c7a10b46f0420b90f6411c35a41c5890638020dfc01d254d05fe30994c680b307141089381037e01646e688cf10f6219c44188a110fa43ec8cb84390b6205fc6e4820b1b221a4c9cb933902de126c292851f0e821d4c2938dd1032a371ca6d8bf4832b1c3c3bd877d0bb206544878620841708440df938100b2113c3248dc1054606fc9c0821102fe37240e280591b9a233c43f8887110644a443e8439089e15143cf820b1b4e061c8be8dbd04ea4b1430c85df053d082e6e683cb041505fe1089381037e0164467887b208e113cadf8d910c9237040bf82a38856371a0bfc1bf2702084402c8dcd119e13fc0bf887c841713347cb8dbc82ff10e41e58bfa80b34e0410881bf00b210c46e34059838a4f5c10881bf270205fc0e2843907ce4e0410881bf1a464b5c4428e8d110644a42a285b100b237242eb820b054637445d783b9038a10e496b88851d1a220c450887d10ba15141f685dd0bb61e041e984e928350fb621c92d710f6219c43e885d07da00048d642a3837e4e04108843925ae21ec433887d0fc616c402c8dc90cc21d4c32a85ad196a0fb2105c20b07720ecc6e88dbf0cc211743a982750c5a0a7c120871884170a8c13a8c5b02de061c0d1813d1b4d05fe36e8d9080b31fcc0df938104221a846e881c5268e21fc443887b10e6219c263852b17fe300c21c82150416533425086db0bd601641f4850d097e05fc3d985af0e86121c23e83528fe706fc9c08211268e21ec43387f32886348a3f9c1bf270208443508dd1268e2214746887b208e220c89495bf1b22016c1dc82a304ea030c0b7814d29711b76b1e8dbc8d4316c433081c50a5613fc26c85d7089e0f9c2ab8b81085a10322d8c1bf2702071410884391b9e16c497e888311ae53d230cc489098915d636e86d91961127e2658b0e837f084422792390aea20d40e28619087214f4229888322521a840df93810422083c421849f0fe638146fe845d04ea23bc14f4575838a186421c853d08a621f483286a1270208442ba8843885a06fa41ac21123191fce0df86192702071410884390a56131c9a386a1110621ec6ca912910e6016c10787338dea198424f8e048deb23bc14f82751826030a350c83523d118660df8211270207148838581885a10c46fd45759622380a24fc8ef293d07f66ea88ef0e6506fe0df81fd2702084424f8da12c7a378224fc1c504224e04467887d100a083c24f8de10f3e06ac01b81c0893f08449c081c5119e220c894820f087221ec439853d093e4ffc43e9197186a30c422783cb0aea16043cf829f04ea45f40b787f31c5a061c6db86192995127e0e288cf10fa1f8c238ccb525ed07f60df86f5038906fe9c081c5042206fc71281c5037e4e040e29107042230820dfc20f119e15fc12c8a9703fa21f444186cb0b5e43ec40291290f6e29ec31181bf0bca107c30682a90d421b6ca28849f0902037606e84708563219c755849b208e49740b782b08fa7333c43e47198cc24e0a37fc3ab069d162e15c81550009120e3248da0838b4e040e2423980621f4a0e1c1ab006608e48e486ff083e18548f384ed0d4a120c42b884311f622bc38c858b03851c160c1917c8d731fd477245b7815e0844044433da43638b2077c87d11560cf42b780ee838b0f9c0e24563a65a3cfa166c7dd04f63202108c433059a0844227842f0ac610d42db8e9e8ac710d4166821117790b36a808211013a0f9c05382cd085e39dc9eb8b16859b084430d842f10e108463208211059a10bc2b180c5133d158e21a86b884230b342178211013a0f9c05388cf133621f442e84df119e21f42eb8563087201bc22783cb07ce31e4382826502ba031472b840d11e51c166198e648ac7233c43d8867208e175c05795bf26a64ce413a85ad0b1a186c227943719ba3cfa166c42f059a2b9421a8562859b10bc108809d0872113c1e583e70e0a4b0c2eb887d0822266c4d993d329b631e41668d4d04ca057447949b38872536c9eb94371a9926c6a9f84e113611a763ad8658842327fc51082110d3a2a14062842f0d3a084451089ff150a113c4d988cf0afe4b4444194d31aa52a16883842f1ced288634e82111c9a4b840628d488c6f3a34aab4211885e1a744ff86370422031421c92d710fa21748f486f5133f10d473e42118c6e175c5108439089e0f9c208822d0a8a4b5c43e888310fe217489490ff23d208440ae814d041e267a31bc4390c6e4b5c43e885d018a46e47234637a7a618dc6a346f58afe1514467887d04b20534547469d87ce0274053869d085e10d454241fb83f60b1a34ec09d07ce029c02b8439247a4bdc9828a7704ea16b4217869d0dea4d0c7e38abd1f811bd6a6d8efc8d3b151402b8a770b5a4c1413a92f7247a10e45ec86f5273a3cfc34e8abd8c36175c2278cdc9543096481f4a8f89124662542c8cf26a621f413d885d1de2) (ReplayFast.packedGroup 6 0x2e0230acf0f24463ed22f1c20f0356201c91287d122522aac3e488730f6e00cc04e8059104a0a7c2f183af04ea1b5c11887af1f6e149c22084c70de911ae0a88cc1198a1d9493980950c360f9c19384830c5a1d4c3a88fb7277a512ca45944708d61a9430a861723f113a61d984e927891b360a8916b0fa21f3c89487ff03470ee41508c4f034511c630d833d08e201648008f59048e52042168fb888e311c4330861b067a10b436646dd82a237c2366c0590b6d11c630d847106791ad624290d9048e396a238c42d08e11a4e42a95931ad11a2602c8d511e760144ac78f1a88e3198402c862108e2139693d8fb488e3027402c83e7081a11c226dd4811f7d11c62af84910d262bac573868909b6138c27284711f7d1a4e133863102da27ca344c54715d5188602c82471eaa239479d45b984ae091c77445b78b6e02742dc8f191e1e3bec99981510a8e0ee43e887cf22521ffc0d1816f22fa3ba413a8247054117660c1818517522cfca8594728b7339d49118e4a8b6f095c9119225041e3efc043c0870fa116ce12387828b5f1e0c14c8b691d9a2daa2bacf571eaa239c79d4573815e03322b0c7872605141e2168506859b0b349df450780b238542838df88a93495432b450780b246e442d904723ee3762278c541029a1b6ca0d8619110e1ff224fc5bb077a0c1c0f3856b0a0511c624784f123710eb61228f3a867b11c4037849f067a034c213842f1b410cf628380c7084e3894719802b075a1ef43e188670ffe0144037814d283638ec334810f067a15042a989728a0f0164217842d1c35127e238805100b2127c28384291b2a367c90b8d9a8a0f3a4c74792171ce9127e028849f018e109c7128e01242e38ca269c2e12156431a24fc05100b2127c21a8a56893f38646fc92171c2911c602c8471093e108c2178d98893f127c269842d1b01134e216952688e3016423884d31d1e366c0658d3e89a7134c06380c91a59134e6be80c51c2911c602c847109a610a42138da089a7366421a8e9488e311c424fc0c9018e109c699447180b20f9c248840d08e235a4087848f12b511c624880c51c3637e424785410c410cfe1238d4c855f1f9415b800485371f2c8328572842b091c58f42118d1227aa105c15721d107161238e5c82ef4f141d9816f22fe0a6a053c9c91f4501669c085b7042a084419f80a702ee084402c81c51c0637f49a4887d20ca53340078b131ba9071630d8bee80b3029c0bb80590422113c60495011c0637f40e28597055e53348c1800f10fa220c6ea90652252235c13e920f0dbe3e346f382410fe238120e2c21102ee380c29c84391bfe116c44188d70415029e108833f038a186c227864923062214746888311ae44a410881771c06152c053843907ce4b84aab8d271bce11c47028551093e26bc79b816f22f230fc62d449f830e580c0b092e488e35064603420baa2e37520bbc0a7085605dc108820b00ae48f4a808dfc87d350dc6ee420b842205dc0e29501087211541058dfd0a72302c43d88670d9a2214746887d21f6029c26c83cb1baa12fc42790532a7e133c35184a12aae0fa4158c56128a1082e1088d95038a0844a0c85b882ef05dc10582b1042254041f6420b838a084421c8455110622148948e8d04160cfea808d94841705dc0538211089e1924a0c92e11a4e082c0b781872c6a36b20e2c1770422113c0e242b18422540470042a39f12364a10ac42b014d082e8bd8c5b11ea38120cac87314a105ee01c943e82ef10c4053c3e7014e085402b82110546065497b8e3914ee16cc2d784391c4e4b5c43f88870df605ec0bb887d0a8a30dc61d80970796082c6f142a3832a085402b83e7014e084415185d8832b085402b8211089e48f40ca8e21119e0ac443d420b893e3e5c26485750c31065610a83e7014e10e496b887b10ce3aac24d93391106228443e90fb232e015c37d85450422082c91e963d1bba05bc29287410ea637840ca8de48417085402b8211054648f47108a471c52082c8b742a3842a186c1518692842b0f9c0538211087208546cd92d710fa1f8c19f84711b450cfe10882151b360cfc6d0843925ae2214746887f110e21f48cb854b042205342448f37253a130459d816f24ce369219fc3e7014e084410a8d9b0c3610e496b88851d1a21fc443887d232e152c02c81b7029a12243f58fa1034e134c2a48c2e842b084410a83e7014e10e41e5833f1c4a152c22d88851d1a21fc443887d21f6308c60f95571bb63e5c9cf82492a7e1bdc2b8857b0b725144236846f09810cfe10882150a0d0af63308654842b0af41f380a708724b5c43e87e3042208542388de2842b10e496b887b10ce1b3444188d7225221f487d91970a8a01640db82110796026c24f833f2a2e461c7cb860f273e0924a9f8c37099216c410a433f88724b5c4428e8d10fe221c43e87e30a8a01640db83cb0136127c244814d0a92069c0028a7309a50af61f380a708724b5c4428e8d10fe221c43e91970a8a084422782bd0aae053424486191e6e4cbc2a481a709a61b5c0b78e31075e1c24895917c857b0f9c053843925ae21fc443887d232e1514108848929960af46d481870a920cfc9338de4857b10e496b887d232e15141e58059036e1ad487d918710f6219c36688832252419404d849f1f2e183c9cf82492a7e13242d882ad042b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19541f8852486630d140acc15502b238a2195c32b117628dc59a833116810d164fe89b9068a279a310c7e70c790cae1d7832b11751736a38924307e9160e19c816d17811606727827b1dd9047e21a811e8a230e949e483228a0f198440190da895f4b7454d43d9a9be52542e6864f14f90d2e2a482e7095e4e9219ed5c9034109ae21d90d108a5095e4ec81328417544c22d41fd893614320e1c43f208e21cc2888b42823f035430b80c50862047c0fe820b006a09ac0e18f0f1d5a05443c341c38416047c0e181fd261a1e040fe820b023e070c13592250f9e41bc986815104ae4a7c76b425782a2095c283426b841607f40e1811f0c2e29a49868781244a1f3c83787d120d2095c9868151067a0f6480481871eb245f40d5826a867b48943dc87ce8417047c30d8177038607f46e2930d1c3238542c1814d230a123c430906f238e1df20fec1fd0386047c2168fb51df610b49868fb9041e095c0198151014a1f44894949f1f7e082c7db845d04ea44fa105c2572be907f608f820a838710c408f81771e0e185c70380331fb24b8c0a887cf20de07f476384cd038507f60bb8e070066095c7ec92e30f9e41bc3e8906902a207f47ed81871e9210b48be81ab1f5209ae13a833c83fb05dc0198fd925c61f3c8378151098e070e2168f9b1f51047e30b80c50862047c0e181fd11c2285c11bc54b1a7507f63208dc6838710c42168efd11fe1ae46e0417588764af208fc617018a1a240ba930d0386047c21881fd2816388a0fec03b0a8a1dec50e826a823f05d4986811f086210b46ff8dfb223a220c894820f11de07f4a4f8718823f070c0ba8581261a047c2168dfe823f10b46d68dfd041e23bc08f8dd482eb05d411b854b04ae34ea11bc1750076185c0e181771b5e2fcc37a8e0882eb05dc34487b2823f05d421d813d29664b5c43e8883023e44a411b41c38c2e05dc21881c300760d2c0c3917d04ea188498686a50d26285c9b187d10f9a41a484591e32bba3d8a352c4310c82388c5688dda8c4309d421886210d4a48943e890692906520420d91c91e951a9621886411c110d2e0e1843106964c3435286b52036388c21d825729051ad601d854526f64c3401d947b1c551a9601d858323c6422c43f922329124474710434b8862070c1a5825702ee0f443498fe508761ad2349c54500764dea1a5c431038605dc01d8e0b28f638220e1c617086205dc30d834b030e10b48be82750d264c340fe8dff1f86334466a8f41244a095c2a28151038507f610788ef227e07f414f8dfb08361d0a349c42d0862186c34986211e7237dc65e8cb90a8a05448b5913f03871f443e79129101641a4837945f03850d2e30b843100b61fac986842d069637fc37b86fd1f850d2e21881190c36083c3998033244a095c3e887cf0f962474894906920de21f4152949f26923f042a281511f46106420d8f3f23ce13b40d586a5069608fa399c431041e37ec6fe85450876131c9a3888310f644a443987328fd710c40bb87b3244a1f2c43e9349223a3f923d9c42d1bed1e1e26692aa8f030f64800477da3d22184448873f00764aac26484cb0a82160c55a877d057250123bec5412402546c30c80d909461b6c36c928911111dee2a28fa48e87455496b471984ea117470246fd806610ec96446fb8a420e9465646f7885a3f2a37ac545027a09aa35ace0929063eaa350c54104651a4e2168faa8d13152c43b462184ae090c6eb4617886a034230ac3c30aba21320a3cf771e723eac0a38ebe87b3083c12b8035244a1f443e6880b21160f622f1d0d51d1d0f662c186fd2b1e0f622dcc20f216516de9d282ea828f036c0a3458b887610fc743405f80be03940134487890e28ca0a3c1471115141e2c18a5889d3099ca3944e58ea21e9226dc7ff23390aee4cb8f5682ef10c415d805902ee10b47da4177a4f605da262c12d026605b427d83630c79111602c90611ad10aee0bb93230f9a1f940188059085a111415d8b8d1d810aee21693230f9e41bc3ff87cd0fca1f44834803102ae186c02c8119098a095c244854110361b742c58a032836069c2798013083e0aec1a5823f1e75131621693230f9e41bc3ff81570c363cec12384890a821b74501941b034e555c35084f2888b23940bbc43502ee016421684451bf111c62968e1e888b015c2228dd920c64efa0bbc05902ee10d470a4177886a05da235c0c51ce905de02c81771b6201642168d5d1bf105de0bb843500b234ac946820a82ef05dc02c846b086a3662235c42d018a37e48dc886310c241a4837848f1b8a05348e38e17030e316c6ec8275048606ac19ed21120f1082e2168df882ef05dc02c842d086a37e40db814d091e175c8dc88610e7e1ffc448854128361314002955705e505de216843500b2082c7da8177067a141a105c177086a141c904805904163cea19ec9971ea905de216861b067a01640bb90011f7252041238f5882ef186c19e805902ee3a3c35a8e7482ef186c19e817708d6091c344446b80b21a4a0bbc4710c360cf402c846b0b72185402c94811e76016477d820f244a1f4489487cf0ffe016c04e85b70a8205dc0d0872d0bc511ae30d833d00b2139430d833d03be18841f3840d08e2027402c84db0c2e3cec8b585410fa21f243e791290ffe41bc23584e90341185e30d94810679136e2af84db0a7e) (ReplayFast.packedGroup 6 0x2b5c3ac93bd094a4e94936851e83bb047c01e8159024e00fc03091330c6a18ac21a859d085a099c2b682d30442211415f821103ba034414c8ad70eb20c9424886888533061c55841dd870e0dfc24895e102ca14849c690a2824f155c08f859d05320564377862b024e26fc01f8061226618d437a842d078a1e940ee8751061d0a66093803d07760c1414c4379a85e2eca14cd1250ab618ac4b94127823e056401f8061226618d4315859d0dea10b409386ef053215543d381dd0ea21d54187c491004a06c49de924d05d50b1608484b68533047c2ce8127007a0564377862b0c6a1ebc892806105320764871808f07e90a661338378824f155c08f8159007a18d413382bf04420bb416a82d7007e0184899862b086a1bd42168327036e186c1878765024e124424b857506f225641628299048e3e4c55242c58d5a2c2c56982c515e9125e2a5837996b22bf414c8aa8861f047c0ac803d057e08843159125210a0de418742c589c60b1223ad2730c7a1cc424b44598d6a1d6c29243df860613a21ecc1650705063ea37818e866f237424c801e85a3283c511877913d90ad646e90f1003d04fe352813f141d09862a185371ec2091c710413f827e05246dd41e1874653720efc7830dee09842d7829916ba1dcc5b641dd8ea21d549de9243004e039423b85b682b310d406a403d886a056422c8159137e465408f803d0b3a42f406a8061007e167c2b7856d02da0f0c53683bd01a218e41688221060e078404983df03ba425434485570322444c0ef87892b3a19520efc16d06720cdc3d28653141629bc7bf41dd823e034403086f503be0ad43f584e482b300f4315811f02da0ce401e83d90566077423a855f0c6a160c0ac44758c6a0aaa1ecc03d0c560ce40b689f901a2114c08f816d0672035401e808f07b242142af86390c6a08442c18d6509f229221ecc03d0c6a00f4068845302da0ce431c87eb2b2a283c195854b03410d9603086f5007e024c1fa81c90212542a190c47503410aae3d78ac10f4d084600e94e283eb1c4418181f482b313e44e040f994da40e205bc06b0b9900f608f80b702b20354045803d0c622e2400f403d816e03e40ac80d500c20234843855f27b61934327806b023e022c37a816d067203444d2803d06420f0c4c787191aca3b8cb2b8f70807b00f4abb82ff0fcd056605b80d5011a1a7a07cc0b7023e19840ac80f90e4e443c06a808b069903e63309273023e035401f8061238a02349ed806b07ea040407c812683bf198408f856d01aa00fc1b24159a32a200c06841278f561ebc3aa8f5081f304043308acf2b7a0aac24a40b782da056431780b702b20f6485280d501a2018404783f527b6047c11086bb0436077c229903b28e20f0c19c80f90956041437e91252606074c0938210865327b44f1832913ad0f6605b8159023e15b406a803f011e12f41b2d1c5066902de0ac862f02b202dc9fe80b7023e056406a803f085a0184049849107b242bc380865507e2157c25b40b7823e03542168061007e024c0ac80b706ca1f041ec86bb05a60b5c86292730e4e15b4390869b0922034431d920b08f21fac35e84a50322246a1ecc11f069a05621b2c63b241618821a6c63b003d0cd693987270e421444ad9415982da0562198cbe7004d056619a866107860f6415983350cc203540ac8365011e4f6c327864d06621e0c1a68b51169e1d0a1a6c2950e861dbc5914331866235920acc3d905660cd433080d500c2047c01f842d012605642f5834d067226943288718869b1dec19c871882b3359427c878702b2141432683f10abe2e2c28e912486771e041a68b3106762ce21ecc11f01aa0cd4330803d07860ce406888070fe6088404793db0c9e19341ec89a50ab60c843be81a11aca153caec480781a200f403086f5023e1fcc110808f04362cfc9ac93da8fe7047c3f3c633003d0cd619a863d0482035408f842d067205b406887e70566074434987870abe160a3f3c4530786047c01f806122661bd43f387fd0efa157c0d08d650a9e283a229c6b529b90cd60b687f3023e18f412080d5007e018489986f5085a0ce40688a6d10060ef4a8585bb060e024c3f386930fd61ff42838753066a152c76b8d5d1f710cd650989d513c20cd422947f38fe603523fec3a527924252229c1a11ac210ec229887d0f96028c5358de68fe718f4030811f007e0ce406887f3056607443d787eb01251fce4018765023e18f401f806122661bd40db861b0fce42543be81a10fe61fac2a58a1313d627544f086f914e51fce0308bfd26de2f9c0e947eb8aae12543a980c106891f9e3dc83a50cb21954060812d037e038cabd47b9825e04c40c1950b037d1ece71b902525ce404a38cc7192bb11e1e7e995ad1c6d1e064fe89df066a274a3bec8b1139e276c19789d08eeb2c0457f877515b91dee030877a8177268c5098a11142a2e2c05d89cc8ef7193484183fa8e872c9c14a8b5289f3359427c89708e674eec38cc9fb145a28a237ec5650aa906160c2834e8def205c5ae8bb90ed62d6a37ac6d52919084610881a0851324dc14486588d731ebc3a8920483eb28ac0fa822e8d6b0eac1d3865883eb40ec0fa44719c2a11c470b4337866e271445a89b48d4b2edc5d9876f16b11a4e4d48a19144508466b08d650a6e0842344d273004a18d4a94925e868b)) (q (ReplayFast.packedGroup 6 0x4540e3950b00ba05aa08ac2b51b960452144c03d126e195414485d105c6116434a918a866f00f408f859f081a18ac05b861702b2016ca5e8431023e167c01f803d02ee49cc31684350eb20cf49de805f0126543c842855f02460c3c437416b82d602ec3e089df13fa0cbc4f342698ba6194454c8e0d1fee16cc7a741159fee3e2c7f38713173102ee6f48f8724123dda05bc03d023e05dc08a8661017609041348267066e00fc1bf8431085a02dc4df8981093e3f747068fef1f5e56447f340b7885a00f420680b6870f0904b1083390d260d121c1c1bf0d860e0a05bc11f066e045421880bb016e19844018177007a09041348267085a0b6c939803f070e071c0e8950b00ba588419c90950ef90e1e05b81150cc210c4155811f0176099c159833700b6047c01f811506fe10c405d8177007a09041348267085a0b6c0df8933057a58841d2833a870755cc943437f8c7202ea05bc11f016e02ea19bc33701750d966e583459c1a3f9ca408fae866f047c13480d481770454330803d023e05dc218863d085a15bc21a832b24e6134c3a893bd02b2017c05d83450f1a0ef416a90ab066d0d1608f81150cc218f4939803d09a60cac3a893bd02b2017c1a240bb823e0454330863d24e600f4269832b0ea24ef40ac805f086a15bc216843102ee0d943c683bb081a00fc78080bb1566048a05dcfdd1c1a3f9c7f780bb1f5d017e01f82210392017ca854365807a0d16216840d023e056401f81150cc218f421a843101a2016c04982ab023e16744b74337867205b45058336822b10c408a42b591ba103424c908717f9045621a811f022a099c1e1842d022a44940bb803d0482047c133831d0ab60ad41da863316b10ad67bb81a11bd223847c3412b837e04aa08ac15901a2016c08a811f056a0f0c1ef9413078a0e7406142b582ee00f408a842d01a2056419e91250ab6047c02d863d068a1b44854865101860eac3b08683056a1dd412283830bb205921a2c33d224a156c37b88dd003e023c1dc8b4a848b09141a243519c26266418e43459bd2091c79641158c720d14854811f0b3a167c2c9856f02b200fc01e8177022a034402d855b224a0cf4315835110de0f1482b82212a190d2e206803f1e02024c17d87d4848b091412d8dd6868b00f408f859f081a00f408f859f02ee42142ad9125024e0cf67f18fed1c2623847d9418f88ee063a19bce0d1fce48a47d7432b8c5618b218ecfe31c263eccabe8ff2825704ac3e0430f9fba150c7f342db834237a46b0957d1eed09867c58de920fe356a0f0c11f086a033c49b8659222203040df813309cd077e048812716ba4fa2093cb87170a1d9c5c1411591ba0e4c093837f0229063e08484b4824f23741c9832a822b06846f48f871ac23ddc05dc035248100f608f803d085a10d405d812700322f7460c8c9d048e10c408a41278b8624c4380865f218e49cc2cb856d024e0b7c3a981eb0c02485435793690d1a1a6a093c65f0b86431c49892730b2e44b42b693030ac20e543c4955d0d72088c0f584a9078d02ee01e865f023e10d42168aad086202ec00c8bdd18320cf467a40bb807a197c08f85970b8624c48639273086a4c342b680bb05be1d4c3ac81eb0c0248549b483fb094a1b9410180ce817700f432f811f0b2e4e3c2e18931218e49cc21a930d0ada02ec3a880cf0b86019c10183fb21c6074c30086e70dc20bac254869a8177170c86387610d221a0c1a585c3218e019c10183fb15aa438c16b81d3162902de13480d0807b10c408f803d02b2049c24180b70abe02ec1ef83c5073e464a05dc11f0906157c01f8267292e018437a856d01761d6c130818f0d36129428e418f84ce0b0c398837f0746148205dc11f0906157c05d8221007e099ca4b8ba900c21bd4216856d05d612ac16f818f0e621c941c3869a831f39bc31e40bb823e00fc1339497175213a4905843500c21bd406894df24da0bac2b284ab221902de08f803d024e063c21a83df090644942ad815900de504c05d80b7073a269205dc3df0906099c0db801f24162374862835506d610d431e813121f231bc05d418f807a049c0ac81df031e023c9ed81e10c5e114c30b41e1823e099c31e864f023e00fc133949700c21bd421a80d1134a17640f083d8831f047c01e81df024e0b4c17182db09060564216830f0922063a187c11f007e0b4c1718061211201841f8843524ee03420efc03d024e05640ef80b7823e00fc133949700c21bd4a8582210ada023c9ed83f5016e12a423a864f086a26920efc11f007a099c0ac81271752018437a803f292e13a417581df020244320efc11f02b210b4093803d007e099ca4b84911752018437a84e905d60b6c241855b096e049c08f803d04ce007c16d8483224a156c0ac803f292e018437a856d020e12a423a90d30e4a10d44d2865103be1c1c3d9835f063e31bc5c542db823e00f4133812709060cda130c725063a54a20eec26108e2091c7ab852d1ea9063e2ad8111096d049e08f859d02b2018437a803f0c5618d4899812703ba12542af8753126e063c37782ab137e0b6c1b2834524da433a0c7c12702b2077408f803d0c5618d401f80612266157c3a9826705ae0b4c15f83bb05560c341b283450fd6063a0eec159024e07741874387895603943cb430f823e00fc03091330dea18ac21a811f01a2) (q (ReplayFast.packedGroup 6 0x264c4c081bf0182149424d84c52a36051c7d440df8ea6080c3a487a705d617bc2f682f501aa00fc78040bb8122185c01e8177086210d405d824507862d7c2af80df022a04ae0c386fa822b05a43e0863b136d037e02f865f023e165c30b803d02ee02dc218855f01762d7c1e18435048a024421680d502d6160c1128ad701ca49cc1018591242a037c046830d0c0640d453e40df844a2ff42f6865701821bec0b687c10d7a262a05dc05f0cbe185c04880e5007a05dc05b92730862047c10185910b2e099c23a80df01750396143869c81bf062c2538a9e8177165c17581eb09d1024602f865f023e165c04889bf0176120c06f83bd06060bec1a640df80be047c01e8177016e185c21a85970176120c32f8091137e49cc218938f077a29b44c085bb060e4da42ab8507074a557406180d5032229c43dc40bb80be197c048811f0b2e037a048c0bb0c76017c30b803d02ee02dc32f92730862047c05d85970122120c2c8842d02b2016c11280e505ca55740618f2f0e4e1c8434d920b0f2d039602f8617007a05dc05b865f24e610c408f8159044a02442cb8557007e02ec3938721090614444018203086a0af432c87ad0dce17b4780894f071e57ac07d910f02da1aac29193790a02152c7ed40918176017c30b8431023e10d40ac91250ab60984048816d06721852048c2250cbe10d42cb82670e4a024403f82dd06c204fa05dc11f00be164430b803d02ee02dc32f9273086210b410184350b2e4e3c55681151006056402d82250556155c37386e10f56565417587510d3603940ed81c717fa17b432b80c102da04ac3be80ba838f57ac0e34115823e185c02f865f155a0ad49c78241007a05dc218842d086a045402d91250ab62d7c37f87610d0605ac43786ed061a255a08ac05f0cbe00f4218842d081e045215ac11f00be197c9c78241007a05dc218842d086a0ad45b3816a856b017c49885ed0cbe10c408a41fb808207ea0c7c5410c31048e2eb8122803b00740c7407b8daa01ea159c76f05ed0a2621c858a84d3111c1fc4011812e0042111c24917e1088612d891c84370bbc1f541f580be33720f6c2f113c90786307832c83bf025c0f641dd8b163f6c2248e82838f0acc24881bf08f105ae7f68e1329023eca048c5970cbe099c0488aac819f03949304091a42a416c111801e80bf10b430b809102ee00f405b805f02d61e243968661023e200c31686550ad6033c01f875f0779033e01e809102ee02dc02f816b0f12198431684350c3e1cac20880cf1f5e3f9c9048e0c82d710b408f8177007a02dc048866100be1cb40b587210a2210d4122872b081a2bb40e880bb02da0ce4194416b838e05ac0ee842d023e02443308177007a02dc02f872d086a09143958345007e140c2b5838703c907762168177007a02dc02f80910e5a19840e38435048a05ac395841106c905ae0bb803d016e017c048811f038e1cb4159834c8123047c0bb803d016e017c04886350c5e037e4df816a819f07d46e54091886a10b42188091038e05dc01e80b700be047c06a803f01a2016c067833d01be0774317821b0442016ca5e80cf007e49cca85926d14fa023c42c856b0ca6042429241dd8c5e140c2b5863b03c9037e7a78e0d048e0c3a067c8dd214a0d32048c435085a10c40bb803d016e017c06f90a5023e024412082670c620c74067855b03bd033e18e82db019e0ed40478b4c8123156c06881dd01be05dc01e80b700be0d44892826102ee00f405b805f214a023c04841dfa24a098435241dd82ee00f405b805f06a2037c85287112606155420881df03ba02465c18b4b0ede024206fc177007a02dc02f862f01bd039e52e80e7150d077e2088aeb15de1de456d40df838e05dc01e80b700be047c21a842d03be037c0f08261126e19542e886850d1e10c439c4261a6060eac1d4917c83c310d413384310e4a007c19e855b05ba0d8463782d081bf047c21a8177007a02dc02f88dd219606fc9b482d32606195406f893283bf10d421681df038e00f408f8177019e07841208267063a0b6c13083b516c22d8c2ef8a8a84c33f747f78faf1c1a162c88241e1807e482c7c88ba9126615220efc177007a02dc9fe805e838f05dc01e80b70c6a017a08ac55b224a2e0205bc01919c1017e01e811f02ee02dc08a805f0cc211743a989bf04ea18b449b8655086a10c4241863d0ad61744120868f064626042dd81e702da00fc209833b04c1017e0ac8115016e047c02f861700b652f40b5c3c307be0f1202fc42d023e056408a80b7007a0cac31c86d10eb61d649de805f078a0c141a54115816e00f408f81150cc21d4c3d587a70c5a24dc32a85510602120c2e8842d0d0a1a3c206896f12c614445fe81e0822b047c0ac816b0436088405b86170862157c02d94bd022a0cdc21a803d02ee10b48a681c70ca229f20e3c55f081a0cf415a81de82d702dc30b843102b2157c02d94bd023e045419b8435007e00f40bb842d0c66453420682b51752007c049826905fe29f208ac11f066e10d40ac803f016e00f40bb92730c7a10b421882670512016ca5e8115038e542c02e808f0ffa05aa08ac03d066e0564216840d02290c3e7068fe7061e1b3208ac11f0c7a099c218842d007a05dc08a428982ee00f408f8337086a10b431e80b702b249cc218826705121d6c1d2840d007e) (ReplayFast.packedGroup 6 0xe5602c860f265a51e47424393a5ba4e22001c003001251e21c3d05d0a123de20acc55702b108e617a804704720cb41c3438f922a245c7fa438788564d2443e80590a7210ec70484c71bae0dfe7cb83658aae245a196c0d5008e10ac1ff832c86c3083c2bf927e81530ffc0308041015108e6023823905e90d469b7955b22250d3621d834b8fa6115a11cc43b04710bd621782f4868b09ec7ad42f588560bd4023900319de386a17bcd9900960bda15ec21705790b6e747844905b50cf6343929285ef385417b8d9885b70b6c70a42f5885e0bd219dc57f26b90cde0be949c859b3a3c1668f5485eb035421582f507fe011c196c5570a6a2e0217ac42b02f7011c0bd855728660bd4294832d1756381a196d43305ea11ec12f832882f7011c2ab817b0a520cb219ac56b03cd0cb62448ba482f7155c0bd85352bd625ca190c37d06410cae1d988de8653131c36e431d888e21cc43a850f235e391218ccd3d089224346a842db85b63a3a187d44122350bde1a38dd88327064c87b42f58aae05ea178c8271cb50b6e4868f5482f73f6429a8baa82b3043c4b940f5921a3cfa054d14107ea3e641f9404782b203d402380a920560b6c2178fcd018a567c75340a981ea011c17a80a905e2034c023864926e235b2054c15905ea011c17b80c5061e152c219855702f6358412e8afd0152283c0a98e9b265a3d820bdc26515fa092479f857d02f50c3e062854b061e3e94727858123690c3e2b18e7885ef0bd402380f505e33f2c32482f0859b0ecc307827b059a105c00795a110550bd6217815885cb283417242f19d4a152c172d32d1ed50b6e9b88d8a82b3011c0ac93ef1c59056616d804727de0fa40ac42db81aa0b6c02342dd84be083c97d42db85b60ffc2a5842b29dd0b6e02c93ef1c150aee73c94371e7d05666fe86491b3903d60ac843301e909867688e5e82b3056413080d2801709642c4800a84c3011c0ac82bb04c10b3e13f9568856b407c2a282b4857710142ab854b17010ad69968f6c84c301647f28ff11d0e07f62a2932d1e99056607a84330c9203d402381591f9a3f040fe8eff04c24edc63c8d6104ca3f042a2855715fa092479f4261808601647d680c51ada019c7e085450b86155c1fd8f3f2712438c1248973040a009c57e9313039a18020fec0c525ea35b20acc42f01eb011c07a80d100b23fc471686491f9a23e4816843d02b210ac80e415980b23fc42a2815110da4dcc79180291efa362a07ac04701ea034432480d500b23eb46fe930d02b1047e8b2916a81eb10ac06a80d1008e010408f84091efa03d208fc0591fca382c07ec54504be458c8b5404783fa011c07e410384be182413f844b02360d0c734905d21ba3de4a13864703de4ecc0298397059d03f60818fb708661924748900b1c2e00d412f80a10f9a43fc08f900d01fa4ddc6bf41039ffe040c80582611f6e3ffc247814d0aae12442a08af301522802081cfb7201645c470b40fd9d22385c98682bb1fb5011e215842f03fa03f47ff900b1c2e097c8b587d1223249bc2b787cd0fca41a40818f1101aa011c8058e1704be089420491171eae11ec07886de82073ffc70b825f22d61f4488c8f210e2a1c2ca9781a124de15bc0a890b90af2035470b8fff008210241f2847b0aae040c2a08afc82073ffc0a88cfb19fe155c2a086dd141e13241b7836310ae2d645a4884b063103f680681fd201e034480580fd01aa3ffc70b900b04be45ac3e8906922320544204805b00823c448058e1704be3d5c137860f20a647244e0856f04ea0f9406181031656195a07ec0d11ffe385c12f916b0f9a43fc3e8911911f23f6c7ab909f0e1203f43f68d7e81fb080c2cd80471ffe45ac3e8912902a2340467e822500b61024049860707ca200c2ab86e708f6150489b82eb0dba2bf450789d901fa03ec0998ed483fb40240fe82b51f6e10cc805857d2afe385a15ec879053d0ad621581fc848b507488d41df8fbe077a0fec1fd1f6e1924748900b20123edc3148f5683fb07f47ff900b0e1210bc70b825f22d61f4488c953f1ead07f60fe824520163ffc6b0871702a6289412e9375161509162ab824484d34d6c48642459ffe0914804842f2016385c12f916b0f9e41bc3e8911902a206dc67d8cff1eae414ca9f86a30ae21c2c2a08a0f15fa1504193836f06c60dd45ac8b49167a0ec41998833108e1eec9f9847d2995091680590091e2215fc10782691afe00b41224269a0123c441078fff0a8223a20fec1fd1ffd09861248f56848b20347ab41fda01640247db857d090a0f4c43191192ae9076e0a4814d1c4d05060a48e27028236e20e3c27d048e0a6c8d04177a32e43820b5c88310f6235c4398268827f019c3a2843b0a6e21ec09f914b10e609d42d691131e4e0fea0acd3b71f9e085479f41479bae49ac6e1413f80ce14dc2238745110621ec8a588d710e616b47c683fb083e07f208fc9891ead045612d881926c5039684e894081bf00a401a8d68817744942aa86a4816f2f0c5114091972e2e6c3b38b9880bf2d343bb8b98807b037c08f805f0b22185c32f803d02ee02dc04880bb0c76165c2418435048a1d4c21880d515ae08940b68795143e0cd404687c1123d037e0bb803d00be047c2cb865f016e185c04880bb086a120c3a982bd046203949398431085a141c29380df14da)))) (q (q (ReplayFast.packedGroup 6 0x370470183870e3a54ac308832a863301641a58df71baa4c34840939e84c710ec13188a50a62115c9b982fb910a18dc6f34263887614c422b887d0f96098c0a58de684c7098c4368ef485ef03442198002832b029c11c82f71cea03140ca8239014e011c001831905f50cb60d79450863337e479d825f0632447c760431984be05840a490eb1f1e27043e7856f0ffe46740b7892d025e04b4045835d037d0bee6fc825f0342053c139c0a30f9e1ffc18c41958472029c17b8e75018a08e40538efb04b2011c00182f71cea330466284d91bf2025491287d10f92446446b819504e60c9c17d930d080a3ef45d084470c1249bc79085ad0b0e15e4321874728a20f34abc41958472029c77d8df9008e0bdc73a92250f9e1ffc3e487d120d23ea40ca8ec1029246740b7824d1e750cae26795e885f73bec7dc81170afe0cec045897a84e73bec1398df903420ecc91287d122520964a128adf04ea45f40d094a305f6572a17bc239014e000c023843305ed0c6629a955682ef14e40bb42db8546367a158d4db1c69088e26d87da814f029c00141c3844a1a620acc60914bd029e2198f1c805b183c52f40038472011c001802d1f8a3eec29580a702b105ee9b88fd0814f3f147dd843b02f639f406280a71c0105ee7e2852b0876131c0be81771faa115c0e1887a805b000c023802d29ce400a0bbc20108b5037e0008e68805b011ca7386490006011c74a844902fa0d140bb80b880232a9c0478b7e800708e402380df005a10ec0bd8003199a33244fa934910fa220c43f90fb2252235c87f8f3d265a4e7ca9f8e770d4603146b58ecb1f86004493a94a5241e134426782b0802310ec4fa939f269221f487d953f0d4601647d58cc91f8e170c2ab8bb1122e4e247cb84bf099e2772001c17b005a08e406f80470446131c295843b268e21f419580110632000c1b2934710f621f402c84c70a5610ec7cb8f3900ce0b6c7a285c307f6126ca22930a800710ec9a3887d18f221fc87f84c700060994196824912263e5a196cd4d1d963d02001d34710fe43fc43e84c708763cac6ac8f7f0c1e3e5c10b8003289d0cae9a3887d098e10ec00880c5063343ec72b82491f2e163c48982651cc90bd6739932d1e71088e02384c7005a14ac0bd82390876037c111934710fa155c48b8f971a9a0bc697a8ee485b7131c2958557071d0b3697a8f048447088c263843b00b24d1c43e8011018a395c739927503b9088e263843b002203141114011a68e21ec263852b08764cb40088f4502fa070a111c1171cae2bdc48c882683bb03149868e7e82f700b4023864902f60f041e4843b00b207741118c5918ba3a1429c9349261a21f44418ea121f644a472e939f1f2e12fca9f920f0aee1614a294223a86e01647a59349261a21ec7b3904721ad07760ee8e9d118e39720eed437087607747b141df9d0a50dc7a541dd965e48f20bdc3a5005b037c11c804702f607740168f3b04923ed42978557065606841329410805b088c0bd823903ba35a47da80471df6077c1068f3b0136183c0168fa9059a16947de42cd80ce170c1fd849b1d12412c3e1402d9ad200b4a2387bd0889088e0bd823903ba35a47da80471cea012c1a38f3a83bf08b408b82da83bb05ec1e0417782ee1f5a0bdc0df0472011c0bd846b1f6a131c224817d065a3cea0bdc64901be011c0ee817b1d1e11240be81df044606841328f55049209ec51c8acb219e0e9c82f422384ba0b320efc6491d1e3c3c2c481df261a401417a90fd21ad077e7879001041e088c7aa417b83ba192406f8239008e05ec17881a103be14bc1328e5b0492155c57e41df898e0dfc18c930d089205f40ef832d1eb90dfe22484c7079215f4413852f0aae563c19bc4911749077e1e481de86331124263817d065a3d62178c3371ba6227444c9119211654bc74b930d09be3a4a0bdc2f11c960c64749930d1d2e111c0bd43198b1200ec107880d1cb50bc6263809708920c6498682f107923c5c0efc1df21ad0bc695282f11eb90c6608b88d50aae14a45d641dd8c92011c0ee8e8f23ca3f620eec649008e131c18c81dd1d0605f47a4832da37e09ec3eb80b8863354b402342f18b120f24413417b898e0f24725858905e1037e0bd80df0472011c18c832d00b237da196c43b00b21bac7d5431982f6011c06f864906320f2402c8e091b2e14ac04b83951bad05ee0bd80df86fe0cb432480df008e0ea46cd853111890ea619680df074b1874023437f865a037c18c8046865b037c0238239065a37ec9a3887d0a5610ec1bf8dd4870f244c4888afa86ff131c1bf432d81be011c11c8ceb087627d41a54319887600d442f42f59e1e37d480240df81be08e402382f5080a4c3478e8318863b0e1c00843199bf23ed47de825f098e03448b5852f17424dbc3e485ad09360c7217ac239008e0bd432483c9063238646cc8e150afa1124a5d431984be0c6411a90008633131c12f93630f9e41bc3e483c906320ff40ab9229091e472a18cce930afa178a17bc3a51bf10b6e7dc833b1df5037e11c8047065a037c17b8d2a81bf0ea406f93270f9a422c16d92b306310ea66fc8e75074b11244868f3a865b08e4023864905eb37e46778fb4847310ac217804705ea08e4196843b00b23fa43758e0e865b10bc1964239885e08e20e0d53503810e7e724932d1dcd) (ReplayFast.packedGroup 6 0x12d2195c17b268e21f483290fb098e14ac21d82490c1e414ca9f884f238616c42b8870b002e0f34659835304ea09e44819113172611d218cc5d702f6113c12c857f041e17841ec829e85e32a840bd4217885e035200cd18d046e016400c842f0cfa10cc7d5401995ca4dc411b842f0032085c2198fc284370974178417182e2086a10bc42f00ce085c227954f0583126c88e82c110fd0b7e4a482b31289085e219938900320b7c33e81b7046e01640bd8217204610f497e887d110643ec83288d7096a3d8a16fc019072508561ef8e12803300648c640b3894e2b22021d12515f90066572801902f6186c22780b3085e0fa4021843302f608dc02c8fad269221f48cb8fb3081e3eaa021c433003202cc033953321c608dc227817b0c3610bc1f4863f042a21f444290651d1a0b7c0218027035208dc0bd867d1f923cf4a8f91af19650b7e11b817b0c3610bc00c80b30c7e085443f8887088a019ca99849b046e4e2410684c109123bf2059c43301650b064438838803346342198019085e08dc0bd82c110764914160c2370cfa39da089d0fb20ca235c25a4019895208dc0bd8067292a006421780b30b862424a6f953305be044c10181eb05d608241608f7b0a960c6422d42f198f20b360a984b0858308dc0bd832b0b86152c88e887d1106221487d91291d1a0b042478f2a8583183c2c79053238615bc6b286652a8108262c884a504ca205416085f508f1044e059842f041208dc106817b0952019ca9985c305e2044c13a91130a361972104c42f046e19f477e40b3885e175c11b805902f602cc0db8209087a19f42a5845b10fa220c87d906511ae12d479e4209846e19f47e340b384124bd411b8efd01660bc2104c237059902ce11b827d02f6092421e8059223a228ca8a94d910fa082405990fb0d4654fa25ad0532a7e1a8c58994a5035a02ca254d18d086612a411b80590cfa3eaa254c42f1256016425a444582f6186c2278a4f07be4492059c0b327610856227821507d2449422d42159f8e4d1c7e7417b82f612a42228059095205ec11b8d67085e113c01e84a902f635eca488d29042a353a254c4a9046e01640bd84bf08563ec225fc05902f612a433e8fe8895346342198435089e00f402c817b09523fac25ed2e71c2112a60bd8059095212d633e8e08895310f402c821525ce3d2a24fc24315124bf2023c0471a9905ee24f817b231a08dc2178d70894f499456e449784fa39720bdc17b082310bc8c640bb80061d942aa80bb260621ba0bdcae5093e05ec11b80ab089e000c1dc876527d615744b98b5926da415a0bdc49f046e05ec8c1887f110e08dc24b849f08223f540558067292a00642c885c32a664e2424d84a5040a152c26186d70c02166423cc69b0eb211e2208c237093e46347a18067087a460c441887f11ae221ca5285ad08660fec2088fc4893f10d48c64499887a085224bc237231a10d497a8f0288db09d41a843c18a8a14e474d4237846e113c1e0409784922b1a02ac27f236a025c02c843d07924bf497794b529b2220c000805511ae518c98e905d0b0a15dc9d8846d2b2d04561d98114846f10d411b4495a8da529211bc44f007a50eca788d35092a113c01e943b29e208dc69a4495848e3552247c3b329c9120e36486cb0c9511f6a34913c88f3170c32a41f98da207e2128c60f04a111de7cb8e5888eb05bc1354471887e10f4750446b849606ac8f8936288bb04fc001445980b2359a223c311255d111602c8d78862714e47104251827a13341288312827f04fc8b744398d0a42c2209d169111507a630981e88823126c41c440f89121cda1fec43b0a56516a189c31317750fe6a6583f1a50648fa189c31317910fb6b228ac287d754bc13f88cd01c2105a1f4c76507bf1994001410382063a121ecc2750b5a07d21e9c0591c110f1e13185be876b089490540a78876029a1d4d069114d0e9e12f90e4874b009c1cac69503690e3e2d68387a94a3752081cfe9264e1f2482387d111ae44a467281031fd1028612f826301410dfe33d803d0cf1098e3e882630f910d9610792d486bb096c40c80a282ab096c018815520f5051e43e9065028d0d3613f9160869710fc21d8d9c868f01646cb94371bad0d1613d827f1ecd040e674810286770fb46ca4331ab36586a081c1031fd508e61fa93e50661065602c8fea82eb016470840a7887e5702023c27f0896184c123829b11e21f5c06f4003808e08e400180a7032a10cc7dd8e01139205d2195c25d04923caa18cc883110a44a47469546832b000c219819501a9098e89488d7208e040a0cac00308660652127ce65265a3caa0cac263032a011c21d80a7000608e4127853108ae21f43f7831906560cec92d8dac867710ec22b887d0f96097c4d780a2865710ec298845710fa419487d832709b205841a68c0f181637549cf953f0d460cac7018b13002e06bc1a2432b8d4615bc02c8df71816303c195805b0032136498681851bfe15c419d8345011a242a1a2c43b097e514c7cb433ba3de257ca8595bd1b950caea4a8cbe86330d3417bcd95265a3752127c195008e029c11c80d100b6093c21d853108ae21f444188850f9644a474690eb1bce105c0a5885084c70bdc0628195014e000c11c804704c60c9caf3843b09b209bc48889130a724d2443e887b21f60c641a58c0f1816)) (q (ReplayFast.packedGroup 6 0x2c08e820b1c064c1c6e7420b889e082c324945d04710476004811d0a96380c84095e70e390936615805483ff00242a58dff03fe37520bac009089e05d402c8df71822305432480551b2d08e66018bff00aa3642105c43d003210149ed85ad001217ec6e0411d889e3c72005c009089e05d402c8dc31bee3044324800b1b2d01e6252872307761ea43d385170415002600492e70499002602c824d001201e42278019007a047402d823907fe0b041fa424da7de01e42278009007a006408e842b018a389211cc0c51c1d01e603c825f21da460a10ac83f06fd082e98a911280f301e400c806107fe0fd4160801900f20474215854b08b621f443f90fb110e031403083ff07ea126c260847b276a15bc8298dda82e3126c9fa40ef890e241203cd3ef085e113c02c8009007a532421583d31bae183c03c80ef1c16085421d83ce81df113c00c805901de370c03c84092892082c6cb805b044a1ca427b847b001210ac1e98dd7182a53240bd81711b5d05ee0c38a812c0505c60a6860f0a96006402084cd01b6222c0bd961f113a226444f8007208a41dc88c87e51d1a32cc8ea953f000a069c13b817080f3016421583d300f203bc6eb860f064e30546088e0d223a21f443f919721f61f8c4439053046f54fc2d885710e1605342448fa1031e0014264867f281d03be227801908560f4c02c8009299200f411b84090472382c10a843b01de4d2211cc01900b2152c1058d9708560f4c11b8dd70c1e1024a648041029a00dc0bd8daf030e0934834907711064784b0f417b89120fc44454079889e0164004803d00f205ea11bc42b07a6016410580092992152c31f8e0d223a15fc107887d1106455c87d91290f6e0ec4541903f053e178430581f1050616f2105c44f041310bc91c42039e0215a407f41c3800e0656009881a828f0d7c0994009885600240a3819500b204740e180c50031070e00481471c12152c22d887d05363d2a0a3c059003204740628009028e12f20bdcde918f2383a0a3c05902f604740048147085a0064062843d0a8a383c22d887d110643ec83288d7038638346eb81ff88b6220c46b843d04fa5294124939f0bb6082a0e1c3d10bae12d46eb4147801204740db8019018a15140a3845a827f2a3440d4009801210bc216813f204e389421e854b08ae21f414d8f64827f0024216813f03863dcc47f87f4838704fc0bdc43d2c0104fe2168019085e152c8a085ad001238e421e94ed08b5047e03083ff1cd90026004811d889e10bc06840fd8eca000a004c019018a002408e8b0701fa524a08ec01907fe0314004811d04be00641ff8009018a113c08e861b1f46047c24c8f610a7204fc43680031dd63df433a411f801200641ff8041018a04747d1901f0a7221b40bd8f7d262d04765d085ad023a389c6ed8313092a4eaa08ecba10b5a151422b888310f6235c439811d0c125294323846d1bb9047622b887b10e621f48328de31c5e026c307947904120d42004c42f001210f408e8de301fa3d9a08ec009087e10f42178249023a368c08f8470823b152c1248009087a00641ff806107ea12ac8a0811d26b60f34770960504ea07fc1458149279a0b4c1029394823b0924004843d003210bc1ff806107ea12ac8a080411c4e04740e1960504ea07fc14582d329d6044489491cf0e51070e21e8019085e092471382cd1be6106c20c83ff00c20fd425280411b7204f4b0f904520ee571418894eb2232414ca9f856f0e124ed4249823902ca0b0c0e18acf0701047620d84191f32373c01380d7023a36e40c3824d029a078683b961e823b106c20c813d2c3e411483b91d5235e53da004c019085e45042d680610012047412f8ddb1bc64b5c304888311ae0b3c3238d9304ea316cb02816f296636a208ec42f089e152c068800908ae21f444187cb232e235c8758019085e45042d6806107fe376c6f186090e3a191c2b78275276a581423d94cb1b510026217844f01a2152c30782490136006421791410b5a01841ff804108ae4e7c43e88830ade1f2c8cb90fb0fc6419446b93b50c4a529423d820302f608dc418811d014607840048275084258142708ee0846f11ec00c8e27299636e4b02920304ea173c659822501e1080e91294f71c4e09d4a6596051b7105ee6e78fa31e3d006611b8019082211648c68433046e00642088d6b0a7a104411b80191ad6104400c817b046e080c69c932d1a99080e208823700320f9c5ef8be300ce080c6b6934710fa21ec1c988731ae60a7424d95331ade0cac6a6429da0ca08dc0bd843b098e104400c83fd02de35348898f97041309d48ae4203889e035411b841100320f9c1c98d7300ce2f845f2817b089e553c104841b053a351c6a68249059a35641328202853b104400c8237053a35bc22d919b05e10a760bd823704b2104400c85c31a9a116c43e90fb20ca470c1ec91c88413113c0338411046e00641f383931ae6553c5f08be502f6115c63c887d1106356483291290f6e0c646a382651a9a0924101c203053a10545758aed0a2e4d62101c4ab29be4f0c10181eb04120baa18cc411046e00640bd8259063235bc2e18d4d0c1e47241e783d984ea4be46ba4393882208dc00c843d275621f444190fb20ca44a446b83931a990f368b19334863b411c18e439382f608dc124827d273e49aca52829f0bb6) (q (ReplayFast.packedGroup 6 0x36cc27f8f9310fa21fc97783410fc6221c02981b8823b10cc26e40f190fa21ec3e5904721be027a008cf9d2b3e0044053c44f001600f400484351c050046acf80a700aa0042053d59f014e03c4089c435001503c6004849f1ba9029e0058009086a3702044c009230608046fe40558862002a008c009087e00440f48055264a3cf2008c0091dfa00449924055887e002400881e90a7a3cf2008c0090a7a3bf2005d4e1001600249fd800900160064483854b087e115c0058009110a3a340088bc51d8a136400580090a9602ac24895571ac60574244814d14090046005800927e1002e9f780090032002c008811d00aa05d408980f107ce4c3420280c5014e0a3404481770136183c12483c126924e6c43e90fb2a7e1a8c0b581dd1d420f2499e416b8492183c43e9065055a43eca9f888311ae44a413e92751626483cac3816b098e1344267832c82ef002472e861d1cad022600480191cf23aa474d8e5f07920f04a9293ab0112026c124827d1c8621f46b08afb21f609940ae89b081e3044c0ba800b089e047407883c90c920f04144805908ae3a1c742887d098e11da0bac0190022002c08e80af00b2044c0bb81a30a7205f49a4887b208e2d0c0e0930d068a18740ba41c18a724cb402c80f10c3a3d2a0d1c01903464c3415a4177803205dc0d18405286e00640308177087e3d8496b888311ae54f416741a380b207f47f241138866047202ac0550016006408e8011089e016408981a30c923aa49a4887d21f607042c490531cb24c3473141c1ab6a39520d1c059001200640ee81a28227002c08e80550226539c227800b023a01540898649001209845e841138032044c9a4887d20ca070493580c50012395a0e0c00916fa0062089c009171e006202ac01100aa14e40be923d2692003c000887d10f6221440290471d1a2d0c0bb932d03be070412c81128383016405781c083bf0154008817d269221ec8238b4300b214e4057817483830064779930d073d05d600480190b1a4c3417a41138b12070202ac00b0022006408980550016004408980591e1624d47a641138032002477f825900b23eb498684051f9e044c2d693da80ab4c3421f845510fa21748368c8d19160154792411d8016113c08e8649069653fa08ec0110016002400c8dfd08764d2402c888310f637dc46b930d080a380c18e8d95071e2e82008c00b00220474a73844f0c9205d4752843305c905d622786491746231c72f411d8022113c324800b06960474298845110fa21743c894e9002104761a594db1c5503c600c800900b23eb429c80590012031417a40118016006400880c5086603c42a581df08ae21f48cb962d047103c600482ba81bb20141b04011889e002c0048dff181e302c6fe854b230610ec43e887f232e43ec3f1888701ba37ec2ab8089002206dc6ea860f046e4e7a008c019001237fc08b8dc12102083c00840dd801201646fb8dff23062214746887f110e21ec4398883114244a443e90650fc643ec0058dfd0876152c6058c0f09b2037410d8175064e093431f811d1baa4e7ca9f85710af603c41dc95710db614cc285877e81e310ec9cf856f0c1e006401f824f053e32bc11e820501e21be42409450849f10ec13a827922264d2c0b7851304d612742689450849b002422780591bee002c6fe867508ba380a10dc009067503760048dff2306220c3db912910fa43ec6058c0f1b82579c84085b9041e2a849ff86270bca107c305860d0db25144240849d01b9077e004843b087e39e2044c5450435002e005824d01121904227800b049a0224324801903be0184986840507ee11c42d6824f1d42125ca6c424fa86e115444188d7059e3d9a0efc05903bd022600c82810a7a0224062800900b200646fb930d080a380c5d0843d275616b444188d7070d022600c853d001202241278061261a10141fb85ad0506077421e93ab1106235ca52800917d20062141c009087e4cb422b888311ae0b3c7a24281803200246fd854b00b23eac030930d080a03141fb8fc71cee16b49d5946d059d0936126864100160934227864926ae22e474e424f80b2002417a424d8016093c00c80c5049a006429e845b10fa43ec43f8887110644a43f1800900b6104c6d6960504ea50646ea8f931b660a8414f91992a7e001417e818e849f002c1268281003200241278283092205740a6848904ed0a0e29e80090506104c71f42838a7a00245e28356849f14f422d887d232e43ec8c38009049d0a0629e800905ed09de4f8808d124d093600c80091bf6031411cc009107639da105c4892bf506e60048dfb0a7a3e4c6d9818f27ea001499f940f08de06e4251400b8866002a0d1c0c51ce5002e0058019089e068c3248347261a567c6cf918310fa43ec15141a38016002400c80591bee01842a5845b10fa220c442906522523a3408e8dd50c1e4cb46ca8175034607feb028161030e111c09741a38012006402c8df70a9601846d689af2c6a068c0b7917b1c0905d6004854b05f6116a08ec0092831002e219800a822710f413f82cf11b2235c07087df11060a847bc819908ad002e004844f001606dc0ba83e7023a175c78e854b1c06116c21e887d1106044c6ea411d8012113c08e8e030c920a04158411d889e10f430481ff0c924bf443e888321f6235cac382db04fe46d4126400b8012) (ReplayFast.packedGroup 6 0x5dc08d81a104ca0a3404b8282823709fc20b8829256e0a0a070c0a100320f44242849101c2032c08ac10f0207150426840e1803212140ac844b0a82182425183eb014209fc31f80af0342038413280df02060a4456382490581040e2428967020619d2070c019090a09fc225863f015e088c06fc14d09cd028600c860904fe112c05780a109b2012c01a888f0236097c1a181152276299407087d10b0a530c82e912927661bcca2f88ec8143006413f92b9089618fc0578263009611bc01a825f14ca038406f80a084c700641e884910a82121478e826308ca11a45ba4263974a119c5b841038bae0bca06fc103298616b49ee4047829222f200cc019008e015e26c809d015e0fb2023c01909ea120c95c80cb0922043c6b584bd0912131200cc019084e13d2022cb2908d22cb200cc4f5084a120c0578db30032012c6668cc9078e3f1200cc27f09ea120c95c844b0c7e02bc2a0804700ae12241988e0104c6006402293dd00c200fc2d685ab2986009c46888d901ae1f8c3ef80df10350cc601893230f921f3482387e5027d098e13f844b015e182413183eb1bfa379c1988e991cd24df43eb87db0e82465c3ff929d09e6069c7028709075e154c33887aa866330349ee8403095612942d685c70b82530c46888d3232e1ffc94e81a71c0a0ebc2a9833089eb48e424184f50a0f10d4196450188660caa27ac48309ea0cac1a0833b078e13e6219817089eb120c1a0833b078e05c413f863f015e13642a0814d091208cc1f5849105860684273c15d1f0913962a084a689c712240a68d1509c3000495a4483885e108c91c4291aa1e0a4417190f488df00c423740e191a2236446b87cb01c24cac95d80a284c7097c1314047808e349a022d5e704c637040228dfe84c709fc225916b0fa21f2446b90470906530c86e82630b5a4f7465c44dd82e6532c9278f78827b04f40a883f689b70a344a544d1898a2592267c149224205f426d87ce898b11944ad44c38a8212a225fc54122bd0d5e2a6854106ad12f62a08491021e1c7a25ac1e92b7e0d420a2c283058215040a29071299512c64a089470abe1e644a144a9821e129e253895f08ca25ca253c46712b90bce0a680390a8212148d69331145e2184387871711220bcc0c744a3827a05cc8b394ca893f154c6b6420f841e13d2105c8c920de082a00ccdf7003237fa24ec24904d50e0ea8e838280f31b4c03c44998a824fd224bc03d07d112562208f0c891f17f401e44878cc600f223cc44110d111de304929488eb2dcc2ee8b76866319c4198447199de0a7200ad32f112a226494587e5002a03b2050cd8517da2fac050446f8822104c050838688db109c01e445b925a119c49243ed8866012a190c15f029624841f694bf2071088e22d82ac841f49ac127405782fa088c86b404b80aa11b402a8d9b071e389413f84231bf6012c69680571c42435c3ee87d911ae21ac72291310b5a4f74704404b8096083a02bc38f04fe182422580571c124f742d6864711a2236483287df1cd2003c5bd4057871e09fc304805721ba4df43ec874110d60c847558553093638a429283b918fa376a236c427071d11762a69476841f34448d94055884a0342022c20f04b20154000804480ab083c13f825900a9116e0b98a1b0fc202e2190c60904fe015c86e937d0fb21d0443592370a3900260048320875b00241d6445980123b5222bc00914a91136004844c88ab0024465408180120202228c00913210a9e00482a6889f002480a44478012341a222c0091a1510fe0048cf8834300240d0443d8012305a21dc0091c3910860048c1a8837002470d4413801233da208c00919e5103e0048c5687fb002464143fb8012321a1fbc0091b610fc60048dd887bf002470f43d9801234021e9c00920210f3e0048d80879b002478a43c980123f7a1e0c0091eb50e7e004900a8727002480b438f801238521c3c00920050d86004900086af0024803435180123ffa1a6c0091c2d0d2e004900e868f00246b443418012330219dc00919890cb60048fba865700247da431d80123eda18cc0091f7d0c4e0048fb885fb002473a42fb8012331a17bc0091f790bd6004900c85e3002480242e58012406216dc0091dad0b3e0048bcc859b002464f42c380123b02160c0091d650aee0048e40856b002476c42b180123b6a156c0091d590a8e0048ed2853b0024804428b8012404a144c0091a050a0e0048f54850300247a4426b80123cea130c0091ead093e0048f58849b00247af42398012396a11bc0091eb9086e0048f06840300247ee41fd8012381a0f4c0091fb1077e0048ce283bb00246be41c180123bea0dcc0091e21068e0048ee882ef00247874175801237120b8c0091bf105ae0048e18823b002460e411380123a5a078c0091d25039e0048e4a81bb002474740b38012314a053c0091a7902260048d9880b3002474a4055808a0a7c00780dd10550066700834d1b2900461dc81c6801739749078e6a80134fbca7080a729e24fbc005843500aa01642a58019087a00440048dfb1b2a460c6fb805b110621fc46b88871baa52942d6817107f500467ce801080a7039c05940118226113c008800b007a0024acf8e028023567c00580af089e004421f803d001216349a2814901e1004608e811300b200440db843f001202242a591831bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x6406980af010905062488173124d02160a08165019a108c248817304ed01f60698429008e04ec03e80d308460064057849102e6136c2688541068901f606984230032011c069813b02fa043c057829104f6076c2488173010a023403e808b2266098c8a782330a4e15342a085210a3e409c7138fc720521d5c080825f046a0e9c08890230ade0c343388a62846700640b9823307720a2c2a98019205238f481782691ee9098e087808b011a124405780470522034c00c90f7061a098c293854d0a822dbc8138e271f8e40a428d825f046a1eb4338902284c705bc1198263077209fc145cb29052e2a8a13fc5530a2e100c7fe427b949a40e40718ab0847712440b989cb13d20a5c04589a082fb034c21480470276034c211801903b600640be817304761384925423b803240b4717901f04d23db2119cb5508d22d5a0bec5350a82407a0b9c48909163f1a09dc42501a7011c00c844f01a60bc4119823b0341034e91c8019008e113c0b981a104ba034c1d7813b05620064057828d04f505ce2198019008e10ec00c804701a60ebc89081490f9e1ffc7fc819d05ca05cc0be82b081a70064023844f01a6068413f82f10477054c2a08489047509fe06981a10032011c227827f056204ee00c813b02e60ecc0ce87fb12c208da13fd23902be0064023844f01a6068412e83b3015e052c491829104f70c8413d823681a7034c119c019008e0bc411986a1056100b6242802c8467006402382f1046608dc13d80af051a05740a68489139610bc24842338032011c2278541087609a411b417d8032011c227817d0aa210cc27e842b087611ec99d82f682fb006402382f50032133c219843a82531d6c23184610d6a148207ac82b053d02e612f824907e1011e0be842902fa02e407a80e1008e09fc2118541046612240a680190922380476280311dde4c8c20c87c90f9a1f3c82387e50ffe03b4a0d9557001a3f5c9df812884ff108c7e2417d817203840238387065a150411982b501be10bc20d40df891205342a08eef14064c8c06f84cb0f9e06dc3ff906f2836069c53984f2817305f421180b884132b6429240b982fa10a405c41298aa61d4c5008521174e04a43a58b468173011c07080f502fa36cc05c8491041215044e48dd518ee046c7a3816f0f410826244854116f209a470286690aa62e9205ccdfb006216fc3e887c90f9e44a482387ff1ff23f243a985530cd2097c290816f028644dc13a870922a202e20bec20901c2011c0578491065615040a68489046608ec16181a102fa0574135892704f6543c4e590cf285204ba0bec32b02e23bbc20c890d04d503d6070804701ea05f41a18fc509c63f320bec0e101ea09fc21180e101ea011c145817c84ff0e1c271839e81eb0384023827f01ea0d0e2178572832714d42a0835081eb03d4214819284ff0384023827f085e0a2e0658193815e0c740c9832a84ff011c0709239084603d613f8fc11bfa1504777841901e909fe27184cf1bf5093629a84a682fb3f342678e0081c31094069c4332471011e1e880af008e043c0be849101a602d6245806192b601562338966808f122c01c804707a205f424880550bae032c030838709c635748d6839f056a216c43087ff016901861e884910196175c24580391aba0f5442d88610ffe018405a82a3029a4aac179841f14bd02d682380b52aae06840ae8277029a03848fb8282816b149c2a088f701c1018624b855706ae25940468b7080ab05f40238055019600e41e983870a82053427191b9255613c4948951b073e216c20c8393001a126c8239263016901561e884910196018402a423b876641520d2c15d04ca26ea030c48b00720f5443088910ffe01841b08541029a506c24c819f15220a2a030c48b00720f5443088910ffe08ec22e8283049a15040a684990ea654dc0cf40558aae0694245803907a20f5442d904700aa103425a854116e101560308054834b0d84271829c82fb10cc0234055807215f411d8261268221843ff885b208e00e429a817d0892546c0d280b909360a5c45f4047815e0334245804700aa09fc98685d709160f442488343071e106c0fe82f320860fc21a1c40b0cce2dd213fc48b008e09fa198c3b90e1e225a13fc05504fe0f44248848b08be118c5ba427f807209fa02ac0af00a909fe20d816b04760fc20c9c17d0aae1504248848912ca064c5204263a48e4972125c489029a574c8dd929c844744d4a65413f9dc2474c6c3411ba16e028a08ad615026503861b0930d03d1037e1e68149006215049918eef0fa21f343e783c1083e41a43f287ff049606ac40d819f246a08fa050c4d90a8205b40cf836328b1011641188928033011400c40578196043a00cc019015e028200cc019008b10d402b401980320f4426c8491090a09fc31f80af051a03442a08044812f11a4399405781c2015c07080972572037c1c380cb1b09037e04b801909160f4424880e104fe18fc057854109ba045408d80df01960ad208dc0971ac60ecc2a08019007217143fd87f90fc6411c09f4115812e006424583d109224ae408a83ce81c302bc07084d90143012c050801881c300640578263009602860a4931b2bbe1f240068c8e812f028421980a101c2025c065801907a2124413f863f015e043c24584da812f00641e8849104fe18fc057848b02b2) (ReplayFast.packedGroup 6 0x77469f80b301f2354c13e82a110561f2c0638d2d26c610b46b540f981f202cc00c8d3f03ba0ecc6af8267018e34b41dc8d890cde1cb431e856f0b3e1ed46b540f98032077469f8d491aa6031c6968149217102ce00c80b301f2037406581c51b35044e1c3825f018a0e3a07cc0f9048e032414140f9818a03241c740b381f202cc69640f98032077406fc0c71a7d02ce1238d52814354ac84683d48103028c8208f2080ff2bb42328afc808f19d400140398a82094200ac039085e00e400a80dd02260bf42428491029e0aec2a0814d086a01640ac804701ce06840d282490471011eafd91352a5d00e600a80dd0112103c05981130912055c0188541264633bc77783f914061f243e687cf0992132c3f287ff20de206c0cf81a709e6004c00680d9071a06041db86a70fee20dc407885708ae0ccc10385b503e500ae24480310a820fe200ac015005600e4324842f065500e621a802b85e20e3c0a4803100720e1c304825f0b7e44ec46d87d10f9e1a8c83487ff1ff200ac193804702320a0c0e3930f07620d22023c38f070e16fc3e687e505e2052401882a302ca036c07582b704760a0a015c38f00720e1c2df87cf0ffe035402d81a100560ecc0aa955704ea58140c94039885a0e3c0a49031065500ae1c782a3070e4cd43e787ff0fa244a409c81a1082e09d41d98e6718b5005604080c500720054040805b013200ac21d80310b7e33bc3e887cd05ea08dc83487e52c0a206c13a8013196500ae00a802b0c92020401c80990c1201fc02081190a8201bc19380b90912053405780a107e209f406f817501f213cc99784ed0e16106408d80050fd2446489488d70c460a7ca1394a523f6011a08dc27d0c120adc13d8801034e0ec41998833108e43cc18d874d047a4f7c0bf40f9913a2264157827a81bf09f4304803724d6076c40e907710561f94461829f000a06ec31140a1802a020401c8099029a02e42a0805b006216fc677811b0fa21f343e7816f20d21f943ff881b01ae004c09681331626028413080df2c0a543c1d0407f865a0bdc0b8803104be16fc3e887cd20d21f9413581950dbd00e604080c50a8200e421d810d056100e600a86490102051c09f8041029a02e4244807f05820fdc07c8a03056e00e203fc4890082150426694cb1dde2264157807e828f150415a810d083504fe2a0832d09120b0ca65889f1a864cd409ec0c502e1020600a82170101037e4a089430962157c2ab86750f461e3c3ce84ff0bae0b7c49d409981be106a040c10f092212242a0896712ca020433b87a30f321e3c3ce85570bae25544b5896d12d213fc159407f8a8204f403f83f7099a0fc413e843d084202e4304809904f60ffc53a8ba1113a22a4b0f849b0b5a1ec427794cb20ee21d49dc94ad0c8a1c2c58982cb035e03ba03fc3f7099a0fc405c860904fe05d41ff81e124d5011e15093e71e6900e6051827b0fa100562168047005612240be80c5087603140b8814f07ee00e40a683f10a82186c00a818700fe05ac9a08ad125564cc42788a2f10c2132c539914480ff053c1fb81f924d605d4133813f00fe051c09641f9829e0fdc01c814d103a207c3f2908b0ffe206c8c28ff901ae15bc1ef812d01421fc200ac17107e20d3401c801482fb12242488541021e2594040855f0cd6259a0a7c14d14364a0c94f4081882a256a023c42d2806016c0a88541005631b420f84c7099a053c02382f7046e0ac499195df048e58143e8801304ea4772023c02b0a82054463684c72806053c26584cd00b6186c0238081036e05f4b028275241209ac244824719120a6c5018057105629cc150417da4120b0a040cc6d099a054401880f9013e58143e8827520d2083c904913f0381011e015854102a231b42639403029e0204023817d04ce00fc09f82250b2e2abc27487f124da157c62d8521252e07e20bec02b0a82054463684c72806053c266841f083200c404f87d111ae03e40be820b11ca08ca105c2812172086a0bec05b2c0a09d42029467174103e607c82c0829f12442ab82f504c20c7412390b9091606e41338af281f342e4156404785f6525447281de805700ac324814f0342150407c842f008e068207cc41b0876082ca974047865a09ac0be82f6805700ac06281a10766054c0b68489008e10b42484047924e03e44f4402b8a8206841d98153034e011c3fd8217068e0bdc13583ad00561224309827d03b5053e0d0814f04b6028c3e787ff2829026630483f703fa02e41f88099099a0f2c221827b108109fe1fb817503fa0fc426683cb088628c213dc27d223244a4834926f053e1b7c2b7888084d30704131c5a504d508ee13e8253038e028c1d787d10f9244649dc95631e4108ce0e090b904d5076e3f190651d7603b20bed52f294e483a0b9c409289104fe2cb83b48157121c055413b807a0cb2070cc771ae9034ea9f826a815f151c198408591aa0c4c2bf81c080af055c244961122d5011e2a094d72aad00660238435008e10b4023805701c2109c00c843b05ee4824178405788da011e0698429015e033402b80d3008e0064042813b027d05062a0916b216a555a09fc33902da108c0a0408580ae034c0238019015e0a4407c813b02da0ce4211823a80fb054408d4057827601f404280d3008e006402b80cb09ca04fa02bc0d3027601f402b8085808e)) (q (ReplayFast.packedGroup 6 0x30401e80c504de0f941d5802b00b6061c28d8753217e29d4021809320ae04440b282ff0011033e0fa950f2155010e10f85e903e9007600c842b002a00ac2158041005a016c01e80c3018a09bc142879f003a0f9420483ff0116494c2ab80cf0086000a067c2750ca228d4068408ba3520e948c5401d805a031401e826f0f3e016c06182850ad20f7400e40438eca010a00ec02d00b60104013808b01860d3c01e802b085658a404980cf11f200743679271060a0c348d4925301750076016805b01860d3c33285f30ca2157c82b8521003a449451a8b0315fe2b743b7834a819f00b402d80c304ea031401e833d019e193c3288209206603442ab8a3481a30a741a6913f0371033e016805b01860d3c01e927324e20c1418680bb01ba494a05dc003224602ea045c02d00b6030c142834f007a00ac21596290082022c04783e50bf2033c1138303067a034407180030eca156c02140e3805a016c061842b24a601041f2802b0856037601e833d005a016c56c86530ace2b5c83982ab0abd0346016805b018600ac215864f01a22b6492940d18aae0392067c2eb045617dc939402b803210ac016804105ce00ac00a80d10316033c04783e5159a494a067c019005a03142158015007a00ac137879f01ba0b9c02080cf0ad2017402c8165123d033e00c802d005610ac00a80cf0812037497580e301a2031401e818b04de1e7c17482d72c520b8c1738a7d04ea010402d9253020a042449981a901e2039c01680c5031604d4096805881e305ac20d95ef02e9039e05187d1225241a407383d326aa0f32073ccaf049e0b740d140e3803200b4215801501a2062c01582e705ae010407180cf08121bbc34281b50212494a071c041212e023c1f240d1805a00ac21580dd05ce0b5c02080a90aae034425b80e3212e45dc11540e3803210ac0168557008200ac00a803d0152034406e84b705ce0b5c067840906021bbc86086830d0a1abc3b285d100061bc43c5865d036a01749e880b281bb023404580ce81a30b9c08483950959033e17482e705c60b5cb14804104060f92015c01908560054215802d01a2062c92980d1005a58a40c580dd05ce03140678173085a10ac020805b020a0424255957303521744071808f07ba039c078812d00b2141407c82db005605aa078c0f129620592078c2e905c60c8c1b190d281cf0b9c2e8802d0316031416b8759166614841bf87990e0e03c4188868305920c7c1af80e681e30c4400f8271063e0d8c073c0590a0a0f4c0b5904f049d038e080810505d20b8c16b804107ca076478040dd82e60b5c02086ef21821a142d0875307ca14841ff879d166503460b9804101a203744b7808d0b420f9206ec0d1085a00b40b982e705ae010402d83010dde430434386850b421d941f2800307fe0b1c3c584ad0cba042c04781be81a310ac020855701ba042406840dd8856155c06e842d0082038c1f283ff011a12dc171802d00b6041c25680c30d22194407e876081c710ac016855701ba10bc0b982e705ae010402d83dd0392024c07890f70202030c53a865102450376216802d085e05cc21580dd0306038ca58812d02da13ec1ac87a9224a0dfc437800281bb10b4217817305c60b5c21580dd077a09c4228909502d200240ac837f0d761ea206ec42d005a10bc0b982e705c610ac020805b01ba01640b280e7064a1c0c399800306fe1ea41aa80ff07ba03ec049810114a603c485589f681f7022c0e482c481cf10bc216802d00b60164073817f00820f7407d40e786fa039c1c240fb83ae073c07d809282ff05cc215804107ca03c41ff808f0a0a05f62b581e482b30b4400140e791d61e6c07e40dd885e0ba417182d7085600b4b14804102ca039c02c837701fe0f7406e40ff82e610ac02083e501e20ffc04783350a09039e2178173085a10ac01696290082016c02c873300060dfc3d4836901ce0f9404781bf01e20ffc499850481e300b407c847102d5039e17482e305ae10dc06ec1cd03aa03fc78040d181fe12da02cc13702920fda016c0d1003200b421980dc805b006426c8015007a016401680f104720924307953102b100b600c802d036e136400a803d00b2175c21782f305f900b600c823909b2005401e805901ce00b40ac41678a8200dc24483f882b310bc17e414f8032037c05382170c920d1a08dc095014a03be22084a10a52131c3e487cf10e6511c83784950a1a182c30691c7232213bc1cb80ef1725037e00c803d002902ce0b393e3034211343be408184be0202005c0190c7e037c00580b3002a032400c814f1d3a03740658d9b046a046a0a7c0191cba09f431f828d01ba102c0658d9b038e0ee475186711641002e06f80b3003218fc00a80c90032037474f800b0237108c73b400b80320374005866f1d46397400c80dd019600446cd400b8032037431f8e5d051a184c13e8acb0196366c14d846b10563934133800a81f303241b040df8032077407c80df1a5903e607c8d850236352498087d120d22bc208dc11b1aa504fe33886e70c0d046e07c8d850166046c3e891191e4249bc351906911ae44a43e481b7012a18245f58bed04fa071c589930f053e509c0d681af07121be4197813f1ad615f410c8811102622cc42387bb115a4fcc26a871b188e1dacac1413f8846077208dc1dd111e108c6b540f98032) (q (ReplayFast.packedGroup 6 0xcc012950b029a122412583df008601e40df8933011a05941b18133030e155c2598a3d0699023650285050f3a280203cc1cb057e0dd42d189268087542c5d4956d003d00ce01681a104e2054c03c804280070104004856f07ca0ffc00e800102e610b4015842b005a58a40198003034209c444d815b00f2010c340868b088a0b6439e871707662b8a03cc05b069e0a1c1d5865d011e05f2021d50b003e0794180856b02da1412001c02d005600040b9801d001215bc02083e5004a00cc04a83ff0c7e10b40a880030d8a0b349a78445059e077c3fa80ef07b203048a7402587fe010402d82e1069e061414383ab0cba24cc8c782c6800700cc02080090ade0f941ff801d000205cc216802b085600b4b14805300f202e40208001005a58a4015950b02a20f941ff801d02e610b4215805b18ee028c3e688870086440401281b303620bac15f801f06de0dec1b18133030e000c2ab84b306fe4e2c046878b0dc62822046c3830ea21ea2021d50b005a016c021802703ce07948d4830106ee0da40bd85050d26155c10a407982ca02e4a85815101461f343e788870ffe010c0a8802d00b6079c0f2830106ee0da415f85050d2649c4326837f01861ea40b78527033d010e2b582f9031d00ce02080090ade0f941ff801d000205cc216802b085600b4b14805b087e044c1c381e9050615ec2b88043054604e499a81210fa20d4488c94bd213e542c0198327085600b4000842d070e0a8c99a87cf0ffe1f343f287d120d204e4307811308261044020805b02ca00c413b8ff91f021204013945103520c5c11f4043800210b421583870506183c004857b005a15bc089843f008200740b9802b2c52016c08c81852a16052405187d10f9a1f3c88c90690fca1ffc84f8033064e00c47fc8f81004e06a4657823f04f20d22019c56f034209c411083b3003e2abc2ef83012ace2b82004c42d085600b4004838f02260e1c41e8282801310b4215805301720024637803307e20fdc2a090530912088a019c03109123e3c0a24009800210b400e804300f200b40b9837f00660024015842b2c52010402d81852a1602342ab84b307ba024c3c5864d0f0a1d4458289a725d20e0a049c3dd2a1605cc2168093037e482c180827106ee0da43d44093a716542c0b9842d0082009cab981fb03620bac04983010f261b8c34d870707ba0c7c0f14093aae610b41ee8b0504e20eec35f408d805a016c0c2950b06fe1d4cb02818702f631fc0469271231646a43ce90590d2204ccab58322808700cc004802d003a00040b9842d005610ac020805b00861d9400187531666195434a9573274605ec074408b8172106a035c3250165010e019842b0abe010c89283dd1759010e016842b0066157c00e914d000258a4015805b297a542c216804107ba010c0d995450b96079cab781e4808700b4b148001003a00cc1ee842b0abe4534015805b297a542c004817316661d6402186872316494c0bd898d03f6030432b404382e610b402086e90e6a140c4d381fb0ad64404138920a806701041f28009005a00740008173085a00acb14805b00660dfc03580790086030c0fa865d09661bfc3a8819127161652021c001085a0074016802b02e6002402083e5006601e4035805b008658a4143950b091211d45494079859a111408e905320821fd2035c02d00820f9402d85e92186543c049403380b6010cb14804124e6134ca8580932a1e048a004c02d003a00040b9842d005610acb14804100b629d48a083ff292a01ac2e483e5008600cc229950b05d6024c81c82ff017612942ca875915ae157c15580790e0609c40b6800880671724016805b06fe4c5432680c30066145c2ab403382de00b4a4a805b0066542c04990390f521c2402980b90c4e23243ff814d0a82067a029c099028d00ce016805b031a0e741d194d521c60fcc38481d9039e0734004813500a6022c019852f0699022e297839e8067097ca158626803b0064215801480030064019801d085600b4020801500020f9404580c10bcd022e00c8041000200b42158015007a10bc3cf826f07ca00cc00e962900b6010c060808b0cba19640548a75275a537c035837f0a2e51c483980e5060a20fa045c019005a010400e842b002a0004060805b07ca010c01e833d085e1e7c137802b231612ec06880cf0aad010e0208bc70d6225bc049400188560074015802d08120ffc02181870001010e00c802d08561024015801d002a00f4062879f04de0ffc060808d00860b54000808b01ca2efc068408ba1821bbc343918b23b21e741184043803200b4215802b002a00f4062879f04de0ffc020805b0116010a068c93f127a12e44a2404380b205944de89bb0972247cade89c28067006400e802b085600b400a804308120ffc00085190a361d4c0628019002a00f4137879f06ae2be457984b91282421c57f40018032005401e863f005a155c25980c504de1e7c06e8001050203441304001813600041fe83fb02ee086c0dc817502a203bc3fa40018c1e026c0008365005a03e42238289040205ac14e8151023500060008033071e07f423c834c81bb0f241cf80d183263e52021c019005a10ac00a803d00560314137879f008602a425980190856155c00a803d01a21d94001878b097503468928aea80870064016801d008210ac00a86d12c52) (ReplayFast.packedGroup 6 0xb41f8808b023a19240068041054e004423d805b085652f490185a7071e150402383f702f6061cb02849b08e601ec13a84930d8200fc307823d19660c440d494b12a16079a023c01108f600b4a6583f9113a22540039069208a32bc8d591d6808b097c12383c0806700cc06a403f808a1302019c0890066192401cc42f001900ce218814e80571924215800d8066002427c800d048e09aa006c149001a0d1c014803305ee00e423d80ef18c61f443e690690fca454c91f80d700260b0c015832b06520c740c381330622011a015c00d068e00a40a48c630f9a00e423d87e522a6001491f82c30026035c3e787ff0fa241a401982f70056068401f8047a8ca09aa01fc311022900ae0b0826b2b8604c2006c00d038200cc17b803900e2186c015803f03420ecc0aa403f8c3611ec133826b005600c40a4803f048e184c05287d10f9a44a483487e500ba41e410280130352011a038c031029200340e0803f00660bdc01c847b065a097c2df87d10f9a41a43f2826b04f61b7c15b94c4806703bc01e803300b6000c0b889c9029201dc03881a1076602148be827506b90216077803300b6000c0b8813b007a272403b807103420ecc2df87cf0ffe0524733407781de0614a5e834f058657c418e4071807211ec006813b0066000c0b88149006200f42df87cd0fca09ac19389c900e203b40778033007a000c0b8813b0b7e1f4483489c90026036c65782c304ea1c12038c60f01de16fc3e687e50fa241a40188149038200fc02d833b06820bec5ee80ed01ae004c06d80d9004e413c65781b107220bac17695090d2e44ea019c039092210cc06a400d836e00e423d80ef04d606ac1218037001a05c40a48033014a04ec3e887cd0f9e0b7483490ff0fca1ffc1898cb304ea45f40b79387068e016c077923f033a0b0c1dc96050159003601c8491001a09ac01b807100ee0d1c106813b007a090c0d581b7007211ec0698085022e08b4087893881a704ec30780ef1d121efc3e187e320ca1ffc91f8cb3058609d4a6081ff01860c7424b816f2ae20c6203bc0c501dd01c60778071018a0d1a038c26305ed003601c847b034200341a382b9029600dc002873f0f9e03bc12a80a50279003615c814b006e0954106800d000a06f439f800f00ed0036404880b0e7e1f14af6800d00e102b624b8318807303ac0b8803904d610d4124832c8073034c0d0814b015a03ac0b880f90072247c0af80f281a703f407d813b015a034a07ec0ad01d605c40ae80f90866247c0a6832a81f7004405680eb02e20b0c09b800902c6585a056c0eb015a05c207cc011021d034e24e80eb02e2034c01c816301e70044195810f07dd00e6075817103420b0c135803928ae0bda01cc1a104d60b0c09d843300720caa069c2c3026e03ac0b880d3034203cc09d825d04d61154280860f0b1e133409240f383420bdca2b826a81a70b0c09b80f301d605c406980f904ca037c196832b04d6092424489ba81f303ac0b8831901be0cb400883470382083412c80f9015a27044ca8665045903e6008834704d20bda069c0eb02e2141c079832b0e1e57f444e911901a503ce27c80eb8022500a02ec29f005704ec17b827d04d5004601680010006004401e864902e200ac02e82c3007a0cb412f80a30f9e1ffc3e687e50f9241143e8911906760d0401880db24b6206c18e923f1ff20cac2468481063215448bd875302de238c0ce94cf083e135c1d781a10e5e1eac33288db0c4a281c189405d800600040168011007a19240b8832d04be00ac05187cf0ffe1f343f287d120d2016c02e832b038603cc13a8caf04d501760018001005a004401e864902e20cb412f802b01461f3c3ff805b1ff20c640798275005a00f4324817100620cb412f80a30f9a1f943e8906905f60a9c135860f239241e411e81c1002606a418880eb056e00fc02d8185004e0174938950b042209c40b0872f07760e02079c0c32c0a05bc8ce831c803300640c040f18032366a077c01905f903a600c8d8e81cf00646cb40e38032368a06ec0191b3d034600c8d20819f00646d240bb80322fe2059c0191b2502a600c8d94814f00646d0409980323672049c0191a71023e00c8d90811b006473b40898032029a03cc0190111010e00c8bf68057000c000802d002200f4324814902e1009612d8272802b2fcc016401180320044016864908620052008c011000209aa008c01100860022008c025048e00ac008800100f20c62008c0110049011eac280f2808700040168bf305ed00ae0128247001200040168765008600ac324832d05ee0a6c13e81c70ff620ac46883b3076e0ec414f81a109fa1544023831d0bae39140f7808d03820ea4a7b408d80020cec1a0806f036e08644088149233a05e48534043804a00240008431008501e69b187d120d21b7c00995de8087091c016805b0c920cb417b82c3266a09f409c87d10f9a4f34019911920d21f94102803f24de2c4c2b7800703523e040134033838242e417b402b88620022012c009005a000c0008bf302e1002600c8014800703140164001805a03140008173000600b421580f902d6054421683d304be028c2a087cf0ffe1f3444387d1223206dc127953f0912063c3638a0280070104004856f07ca0ffc00e800102e610b4015842b005a58a402d8003071e047420d81fd0a82)))) (q (q (ReplayFast.packedGroup 6 0x7400340058066002c01680cb000e00ac4608004806701bc261802c805700b40ab803a804b1094016401da466023200cc2971535005e00c80cc8023108c016400b806600dc919803300160114012400b808a000c005805d084a34b2005c05704be0524001800b0096101c8ff80168017012c00180450016154c3388425019a00ac008801c8017011406680030846005c212804b00ae00d49e1800b18ee000c21180688017000c02b8423002e223c3e6908b00a6002c21291ad1b1100d602b888f0f9e41bc3e890692232012c2eb801d02a231dc6c680812a5e4a7c01a8d5680d3005c001842524f635da025c04b00bb150425480028097012c02b80031b0608d401b4035838e00d485c930f0dbe0edc1d893f3035a4bcc10c405982ae319c9914057800600dc0298045246634ca029c4270005012e2128002808f44544af4025804a34ba022c019018e00ca01ac24704fa00d2021c4d90a823e4c4b24035853603d2005c0350052002a01fc045011500ee0658006806f108c00b4025821e093200bc01700170d1c04980c71ae2349cb078d27006e35b4005911f1a81002e1a38093018e35346b88d2704a600dc6b6800b2bea35aa005cd27004a002c0b081491769009601b8d6d068e024c6ac80c7004a349a005c03f1ad6002c6b983470cd235d4055809318ee010a01bc347006e0d1c04980171ae2031c693800b1ae631dc6ba87530aa614841a38093001635cc00b8d71018e349c63b8d750182050a01bc4251ad5005e005846d1ae5002e1a380930086005c12d803f0282002a00bcd4d007e002c1a38093018e349c01b8d7104be45ac3e8911924de41a446b87c918ee35d40a880810e121824025803b012a356413e86df047a071c9e68017075e35146b68047141e2bf43d583750e822cf40f68644806f012c01d803f00160d1c04980c71a4e05446ac805322d61f443e49069006e35d46a690b90dbe351c00b82672516127c57e4037868e024c0638d27007e00dc0054053868e024c063833f1a4d012e01f8541001500ee01f800b0a8200ec13e8d4c80770d1c01d866f1ae2024c0638d27007e002c12f916b0f92025430486711ade1f4483480531a8a35b446b81512bb64f342ed86450e82012a029c0170dbe3532025c03f00160d1c04980c71a4e11a463f810d1a8100ee1a3803f0016024c063803b1a4d011e01f800b068e154c0704043818e349a01fc425068d00ee6ba803799123532012c149004900c65128b650e9e2c2a015c75315ad009e55d8ab70ece2ae200ec00b1b0d0066214802c8027032c016400780f2006400380e70026038c01880a7007e03c400e80dd09be3af4a7e885a803b00fc0788079004e19c40678031014e1c3c00e80d10816004c07183b901660a34124827d158a2c949d78b1a804f01e400e80d10816004c02580e2803b00fc0788027000f01e400c80070062029c06e803f006e03c2003c03f01e2121400e849b0026038c01880a70a82271c2608007111a419458980b2803b01e4200801301c600fc0788031014e007402180bb08060fd4068802100d200bc01580cf0e1e00ec04c8485256614fc050886310c24e44120911920de1334ad184f301d215bc09a812d1f2206240f5402b80f2100c068802b013200ee01f80f10026038c959804710b500ae03c840301a200bc20083f500d2012400e80430176154c28e875703d6490c09f856f28720f5a009c079003201e4009802b0aa6026401f88e701e100ae01f80f1007602a400985270062029c067870f2661004e03c8019007e03c401880a7002600dc06e40138026034401f80f100f2199c2058010802700fc0788013004f4a3407340138062029c009802701b9004e0178079007e03c420080130a8e00aa01bc57d006e137a025c28d29f602ca023cecf016501064109074807f109403c403b884601e200ec0790032023c00e80a70b1241b401bc86329a602ca00ec08f007611b4071804b235a218c834801c8063109c03c402ba566121443289c70f8e126c9b2804907e9009e84780b2803b49ac0594019884602a2009c0cf00f219a421280f1002315045c0400588461094046846308c2150419b8423084a12240464003806600b40018015007a1924006842b0292001401e809d002211ec016803100561f443e687cf20d21f943ff801901da004c00e816f030e064c0cf401d807a0e1c016917d04ea32cc1414019807a052401587cf20de1ffc3e687e5006200449018005023200b4324800d0082027423d805b00a6522c12f85411036280c03e81a700ae035c06c816f071a0064013917d0fee4a8c41b81b706650016008801d0b4e027402c802d007a004423d805b006200ac3e687cf0fca1ffc8378005247e0adc15a82a304be1504777807d09e6069c22c816f0e120ebca5e806b22f900ae01680a32646044a00ec02d007a00aa00ac02d001200745f9800c800700dc0068003002a002201bc01d000700cc008847b005a00f4324800d007e000c20d817504b200dc986842b071e05340b380af07ee0f7c1f4866502f609bc27b8942806f05d40b5803d083600dc1b283f0807f00cc01680c5006600b401e8649001a022c20d83f1007e10ac1a68535005a183c04d805b071e155c0a6932f113a225488c944720a607f42b78a75023e438c4a081d325d500fe01e841b0066) (ReplayFast.packedGroup 6 0x19cc257401d803a1d94211801b0016118c22f958d003226ac041807b00a60e6c01b401d80d2006c3b284388017006c3b2801d0eba0a3c01a82e105a60154005401d8006007400d808500220084213800d08c2118c57e8adf0ee22c32010c63b04dd00763b2830313560154001401b8036004c181876513560f0c1e28003003a0154010843500ca2ab2010c0210eca004c00d8303075e43240018929040a00e4006941f054a108c415882d005a1f2c87d90ff0092008c8a38075005e3802011c069223611dc8e18dfb005e01d2010c7650026006c1818003078a00744948a5b091e00e4a0f86670cb617bc2f88090802701a400c80df0032004a00ec2e105a6015a00dc003010a017c00d8001800200f200dc03d0022000c0188765004e1d8c0338029004e1d943b180030062008c00e803d0eca009c1e1801b083a00b40108763002200c413380b107320dac039804a8053007401e801b004e1d943b189ab006219b420e803712021194043402788da006a011d2dd004d006e034803d0022018403480590eca0f0c00e8089001a0ebc001803d0022108c00d8fc526c61f4489480231fd23fec01b402387ce01f200dc0690052446c3e887cd225243fca2f8275006e006c4298fe4803701a488d87d12252517c13a802d00420ebc037802900d614ec00d8f631d6a199c096836f00fd006e014806b22361f44894945f04ea4464021820d20a615bc8de8069005a008c00d8021006e3c24764910102590166034803d0022016403040898eca1d8c01e8011000600c4044806788d2019c2a68126811301a43b2876300621564043c54d06f1007600180690eca00744d6801d011200c40438090811301a43b2851908c2156a043c465010900763b290c9060a00c4043801d011225dc4a6897505261d9c4a08979017a25ca044c01d0112260c4a9876d12fe261c05e8293128d02263b4877312fa25444c280bd05262512043c08700e2117ca0f408780622a7453c8a94810b01c4a0f403d807e004a018c06900620024018803d002700e40094083860e432202fc4632346117c02f407d80d23fa47e288fd1c4900c6231845f08c22e04213846308c2003403e803101030ebc00c4031884e00342318765010200c45b283072192065c521408188c61d943b48019060e292c864874f148a065c513407d96162bf43bb876915be292c586407b860e0f12000c069000101e6ad3801e80ef01a479e407380d204d44f74071886a00e2037c25f105d014e2ea80530b52180a035c1392b625622034c4250006507c218803880cf119ca0f40658cda507a023c8eb083a4fdc0164045884e00fe21a8012807700348fe4039802200ec01c400d801a0044006803b007e0924217826a807f00342178044801b00fc21189c92466003401f4019808e118422f846317022d340cc8a3f003a0062031c101061a32aa023c46108be118c023801d00c5017e02f8b8080c72e045a68199147d011e230845f08c6109c003801117022d345908047052a2bb40cd806513f1011e5a68b210716019c5cb806317221b2c0f8829515da09bc5cc8b4d036e074459b82a905de0ccc41990a701ee011a033cb9916422d3436b829515da019c0fb806b0056075442c806880d72c8414a8aed043a09ba033cb99169a019c2eb806914c2257a034c1b703a2309c59b406780ae0c244af406586f609c2031c5ef00c5006659080191699018e0fb830b00ad01860308013000e108c2488f9326d61342030c5410a6a388202ec0130002000c212941e8007001c001400d88461094006405b84fa0924150405780de08ba02ac06f045100ae037822c801700ac00540539f4e2402025c097016d0096012812e800f001c0054033880200ca022c03b0659010e043911a800b4dbc002403b8c92001201bd113000900d6a34800480674f0c002402d81860012015c05b000900960c38004803b0304002401784de1e7c4ca4001800a031c00280010192043c0b28c6f08b50036002800d1f261244064810f00aa5732006c0051f261244064810f020637ea000c0050192043c212842308521244230845f000257346fd810f00850006002800108c231fc22f8187001a019c889847d1741003600280c90016043c014842508461244030848b0292027c3e690ff00e6014451d8faa800300142368001019210942118429001a2724087849101690036000800d08c200140008017003a061c63f96032352095caff400d800a00040648425002e0074214810f030e1184b01812b001a46a414c401d800a007422f8ba0803b0014329846118fd005e002818701860084aff8001018e018c032802300363b74889842508da453c05f846108c6117c09486590cae580c09583bf13b2462c34a85d121221e7c576400d928224bc0cc893a800300142368649001a10ac002846d0c9200342178005002e11b40c3917d0002106c13a80b902d60af40014017813a004e06a806f00050006002846d02f6192400680130d66000406a4013800a061c8be817b08da192400688f9235257fc0998017002631fc2af86650f4e2ac40b6401786ce4832009c00502f611b4324800d11f246a4aff8187026645f401f82850a2a27643288653002617fc30283e107c6166c2b4808301c9004e20483db021e0392008c0c70009001e0648005802e001401280110026)) (q (ReplayFast.packedGroup 4 0x1a400a8fc6806b01a4674403180d23392017c0691c4100b600a8076805701a400a8fc2805301a40038f68804f01a400a8faa804b01a47044023800e01a47f6402180d23d2a00fc67100790076200803c803701a47114019808a005c01d8069002a004c00b84bf1f89005e01c800a802b108c01e4013810200f2005c06900150046031895e801301a46fd80411c49001e034801b0eca001c39d84270011002e02e8060801301a400d8765000e00fc39d4007807a006402287650036001c1b9836d06e20d6c01e80090016004435b846108c60034097852109d6005486680b1008d0046988801f125200b2005c06900360dc41b68045000e1d943808a5b00f10026034803d00360dc41b680450eca001c86480830606003400f86b70e6a1c040044007800e11b4003803d0016004400d80130cce09bc006801906e62702009c03d0036002c008800300564b74009801706f60ee44ce4017803600f4008800b000600ac96e8013001a01b2009c373002d002e003846d001600f4008826e8017002c006846d000d002e0098069007a00440058c6e802b01a43b2801b0e6a1c042318009137e01ea005c76500360d6c09a800b010604ba005c01b007a0d6c09a802514fe0026230846309d5001e0048007002900260348009084e117c00e800b0eca) (q (ReplayFast.packedGroup 3 0x446c3e690ff0fa241a412f80350062004c30790d926ca3a2491086a908fe003c026804f042615dc65793292a120e4418a884906a609b438693f2800b006430d800d003a0014003801f002a004c005911b0f9a43fc7449221040a15bc0088606800f00540008023000e00cc01d80410051004e00c861b007200040138019007e091488d802b0fa200cc8948037002600b2000c019000201c445b803e8003006430d803d00720144000802f2c16446a01ed28f00320054187803e802b006430d80388013005400440138026016a019c0330079010600981c6807f01a400a8dfa800f01a40038e288077001c0349028806f) (ReplayFast.packedGroup 1 0x180190c36005c51d80150002006430d80050012006a002d2330025000600080050042006400a8001004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35324 : (runProg 6 (evenMask 217) (s35324,get4 s35324 0) p35324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h24 h36 h38 h44 h56 h72 h74 h80 h85 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u44 (R u16 (R u10 Z578 10) 16) 44)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35324 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3473,Z7804,(R u1 Z3 1)⟩,⟨(R u91 Z982 91),Z5158,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1850,Z6046,Z1850,Z1850⟩,⟨Z2695,Z6998,Z2695,Z2695⟩⟩,⟨⟨(R u72 Z174 72),Z3692,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1164,Z5362,Z1164,Z1164⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6366,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R u121 Z2930 121),Z7136,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z548 91),Z3881,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1424 91),Z5492,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2388,Z6612,Z2388,Z2388⟩,⟨(R u121 Z3132 121),Z7527,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z750,(R (R Z5053 u12 12) u56 56),Z750,Z750⟩,⟨Z1549,(R (R Z5770 u36 36) u56 56),Z1549,Z1549⟩,⟨Z2556,Z6860,Z2556,Z2556⟩,⟨(R Z3290 u56 56),Z7694,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3524,Z7836,(R u65 Z25 65)⟩,⟨Z1029,Z5184,Z1029,Z1029⟩,⟨(R (R u37 Z1888 37) u38 38),Z6078,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7022,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3750,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z5381 u36 36),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u44 Z2175 44),(R Z6426 u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2950 57),Z7161,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z640,(R Z4907 u12 12),Z640,Z640⟩,⟨(R Z1494 u85 85),(R (R Z5547 u36 36) u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R Z2432 u103 103) u109 109),Z6713,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3186,Z7557,Z3186,Z3186⟩⟩,⟨⟨(R u16 (R Z800 u12 12) 16),Z5079,(R u16 (R Z800 u12 12) 16),(R u16 (R Z800 u12 12) 16)⟩,⟨(R u91 Z1590 91),Z5789,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2587,Z6898,Z2587,Z2587⟩,⟨Z3309,Z7720,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z5278,Z1095,Z1095⟩,⟨(R u37 Z1969 37),Z6114,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2817,Z7060,Z2817,Z2817⟩⟩,⟨⟨(R u72 Z334 72),Z3806,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1348,Z5417,Z1348,Z1348⟩,⟨(R u44 (R (R Z2245 u12 12) u36 36) 44),Z6537,(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u44 (R (R Z2245 u12 12) u36 36) 44)⟩,⟨(R u121 Z2982 121),Z7354,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4959 u12 12),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1513,Z5661,Z1513,Z1513⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6769,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3211,(R Z7593 u85 85),Z3211,Z3211⟩⟩,⟨⟨Z906,(R Z5098 u56 56),Z906,Z906⟩,⟨(R Z1655 u80 80),(R Z5857 u56 56),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2623,Z6949,Z2623,Z2623⟩,⟨Z3353,Z7754,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,Z5335,Z1114,Z1114⟩,⟨(R u102 (R u72 Z2052 72) 102),Z6158,(R u102 (R u72 Z2052 72) 102),(R u102 (R u72 Z2052 72) 102)⟩,⟨Z2887,(R Z7103 u85 85),Z2887,Z2887⟩⟩,⟨⟨(R u1 Z424 1),Z3837,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1387 91),Z5461,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2339,Z6570,Z2339,Z2339⟩,⟨Z3089,Z7386,Z3089,Z3089⟩⟩,⟨⟨Z707,(R (R Z5020 u12 12) u36 36),Z707,Z707⟩,⟨Z1533,(R Z5739 u56 56),Z1533,Z1533⟩,⟨(R u57 Z2490 57),Z6834,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3260,(R Z7618 u85 85),Z3260,Z3260⟩⟩,⟨⟨Z930,Z5131,Z930,Z930⟩,⟨(R u102 Z1755 102),Z5990,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6968 u85 85),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3412,Z7774,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3493,Z7808,(R u1 Z7 1)⟩,⟨(R u24 Z995 24),Z5165,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1860,Z6058,Z1860,Z1860⟩,⟨(R u37 Z2703 37),Z7003,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z181,Z3718,Z181,Z181⟩,⟨(R (R Z1195 u85 85) u88 88),Z5367,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6378,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2934 121),Z7142,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z558 91),Z3891,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1428 91),(R Z5503 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2398,Z6618,Z2398,Z2398⟩,⟨Z3158,Z7533,Z3158,Z3158⟩⟩,⟨⟨Z766,Z5059,Z766,Z766⟩,⟨(R u27 Z1554 27),(R Z5774 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2560,Z6873,Z2560,Z2560⟩,⟨Z3294,Z7700,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,Z7842,(R u1 Z36 1)⟩,⟨(R Z1036 u88 88),Z5190,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u102 (R u101 Z1935 101) 102),Z6083,(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,⟨Z2790,Z7026,Z2790,Z2790⟩⟩,⟨⟨(R u72 Z287 72),Z3755,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5399 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2211,(R Z6446 u85 85),Z2211,Z2211⟩,⟨(R u57 Z2954 57),Z7165,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z647,(R Z4913 u12 12),Z647,Z647⟩,⟨Z1501,Z5552,Z1501,Z1501⟩,⟨(R u44 Z2436 44),Z6722,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3197,Z7562,Z3197,Z3197⟩⟩,⟨⟨Z830,(R Z5084 u56 56),Z830,Z830⟩,⟨(R u91 Z1597 91),Z5805,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2592,(R Z6919 u85 85),Z2592,Z2592⟩,⟨Z3313,Z7733,Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z88,Z88⟩,⟨(R u24 Z1099 24),Z5314,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u37 Z1973 37),Z6130,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2830 u56 56),Z7086,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u72 Z386 72),Z3814,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1356 u74 74),Z5424,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2281 37),Z6545,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7364,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),(R Z4965 u12 12),(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨Z1517,(R Z5689 u56 56),Z1517,Z1517⟩,⟨(R u44 Z2452 44),Z6800,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3232,(R Z7597 u85 85),Z3232,Z3232⟩⟩,⟨⟨Z913,Z5104,Z913,Z913⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5871 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2632,Z6954,Z2632,Z2632⟩,⟨Z3372,Z7758,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,Z5340,Z1140,Z1140⟩,⟨(R u72 Z2057 72),(R Z6242 u85 85),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2893,Z7120,Z2893,Z2893⟩⟩,⟨⟨(R Z455 u74 74),Z3858,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1392 91),(R Z5465 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2348,Z6579,Z2348,Z2348⟩,⟨(R Z3099 u108 108),(R Z7493 u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z721 u80 80),(R Z5026 u12 12),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1537,Z5750,Z1537,Z1537⟩,⟨(R u121 Z2523 121),Z6840,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3267,(R Z7622 u85 85),Z3267,Z3267⟩⟩,⟨⟨Z934,Z5139,Z934,Z934⟩,⟨(R Z1786 u36 36),Z5998,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2677,Z6983,Z2677,Z2677⟩,⟨Z3418,Z7784,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3508,Z7812,(R u1 Z11 1)⟩,⟨Z1005,Z5175,Z1005,Z1005⟩,⟨Z1867,Z6065,Z1867,Z1867⟩,⟨(R u37 Z2714 37),Z7007,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z187,Z3729,Z187,Z187⟩,⟨(R Z1199 u88 88),Z5372,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2165 u74 74) u108 108),Z6390,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u121 Z2940 121),Z7147,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z4353 u56 56),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1447,Z5507,Z1447,Z1447⟩,⟨Z2406,Z6654,Z2406,Z2406⟩,⟨Z3173,Z7541,Z3173,Z3173⟩⟩,⟨⟨(R Z773 u80 80),(R Z5069 u56 56),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1564 27),(R (R Z5779 u36 36) u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2571,Z6887,Z2571,Z2571⟩,⟨Z3299,Z7704,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3551,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1041 u88 88),Z5205,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u102 (R u101 Z1939 101) 102),Z6089,(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,⟨Z2794,Z7030,Z2794,Z2794⟩⟩,⟨⟨Z320,Z3780,Z320,Z320⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5405,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2220 u108 108),Z6502,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2974 121),(R Z7322 u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z4923 u12 12),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1505,(R Z5588 u36 36),Z1505,Z1505⟩,⟨(R u44 Z2440 44),Z6727,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3202,(R Z7583 u85 85),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z859 65),Z5088,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z5843 u56 56),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2600,Z6924,Z2600,Z2600⟩,⟨Z3317,Z7738,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3599,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1104,Z5321,Z1104,Z1104⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6136,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2841,Z7091,Z2841,Z2841⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3820,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u91 Z1378 91),Z5434,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2290 37),Z6553,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7369,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4976 u12 12),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1524,(R Z5715 u36 36),Z1524,Z1524⟩,⟨Z2464,(R Z6810 u85 85),Z2464,Z2464⟩,⟨Z3239,(R Z7602 u85 85),Z3239,Z3239⟩⟩,⟨⟨Z920,Z5116,Z920,Z920⟩,⟨Z1712,Z5954,Z1712,Z1712⟩,⟨Z2644,Z6958,Z2644,Z2644⟩,⟨Z3378,Z7763,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3661,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5349,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2086,Z6262,Z2086,Z2086⟩,⟨Z2902,Z7127,Z2902,Z2902⟩⟩,⟨⟨(R (R u10 Z483 10) u12 12),Z3866,(R (R u10 Z483 10) u12 12),(R (R u10 Z483 10) u12 12)⟩,⟨(R u27 Z1396 27),(R Z5472 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2354 u38 38),Z6598,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3103 u108 108),(R Z7498 u85 85),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u16 Z725 16),(R Z5033 u12 12),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1541,(R Z5754 u36 36),Z1541,Z1541⟩,⟨Z2542,Z6845,Z2542,Z2542⟩,⟨Z3274,(R Z7629 u85 85),Z3274,Z3274⟩⟩,⟨⟨(R u27 Z954 27),(R Z5148 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1799,Z6016,Z1799,Z1799⟩,⟨Z2683,Z6989,Z2683,Z2683⟩,⟨Z3446,Z7788,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,Z7817,(R u1 Z18 1)⟩,⟨Z1013,(R Z5179 u56 56),Z1013,Z1013⟩,⟨(R u37 Z1879 37),Z6070,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2722,Z7012,Z2722,Z2722⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3745,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u24 Z1212 24),(R Z5377 u36 36),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2169 u74 74) u108 108),(R Z6412 u85 85),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u121 Z2944 121),Z7151,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z618,(R Z4679 u56 56),Z618,Z618⟩,⟨Z1469,Z5521,Z1469,Z1469⟩,⟨Z2418,Z6690,Z2418,Z2418⟩,⟨Z3180,Z7545,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z787 16),Z5075,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1580 91),(R (R Z5784 u36 36) u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2582,Z6893,Z2582,Z2582⟩,⟨Z3304,Z7709,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3568,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1063,(R Z5218 u56 56),Z1063,Z1063⟩,⟨(R u37 Z1959 37),Z6094,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u102 Z2798 102),Z7034,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z324 u8 8),Z3789,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u10 Z1324 10),(R Z5413 u56 56),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 Z2226 44),Z6533,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2978 121),Z7344,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z673 16),(R Z4946 u12 12),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1509,(R Z5615 u36 36),Z1509,Z1509⟩,⟨(R u16 Z2444 16),Z6738,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3207,(R Z7588 u85 85),Z3207,Z3207⟩⟩,⟨⟨Z894,(R Z5092 u36 36),Z894,Z894⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5850,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2616,Z6930,Z2616,Z2616⟩,⟨Z3339,Z7744,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1108 24),Z5327,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6145,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R (R Z2856 u103 103) u117 117),(R Z7098 u85 85),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3825,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1382 91),Z5452,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2329,Z6558,Z2329,Z2329⟩,⟨(R u44 Z3066 44),Z7374,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z5008 u12 12) u56 56),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1529,(R Z5734 u56 56),Z1529,Z1529⟩,⟨(R (R Z2484 u80 80) u108 108),Z6829,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3251,(R Z7608 u85 85),Z3251,Z3251⟩⟩,⟨⟨Z925,Z5124,Z925,Z925⟩,⟨(R Z1737 u38 38),Z5974,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2649,(R Z6963 u85 85),Z2649,Z2649⟩,⟨Z3385,Z7770,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z3683,(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨(R u24 Z1150 24),Z5356,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R (R Z2112 u97 97) u109 109),Z6290,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R Z2910 u88 88),Z7132,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u27 Z524 27),Z3875,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1403 27),Z5481,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2374,Z6608,Z2374,Z2374⟩,⟨(R u57 Z3112 57),Z7518,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z731 16),(R Z5041 u12 12),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1545,(R Z5759 u36 36),Z1545,Z1545⟩,⟨Z2548,Z6853,Z2548,Z2548⟩,⟨Z3283,Z7689,Z3283,Z3283⟩⟩,⟨⟨(R u91 Z973 91),(R (R Z5153 u36 36) u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1815 u97 97),Z6032,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2688,Z6993,Z2688,Z2688⟩,⟨Z3469,Z7794,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3475,Z7805,(R u1 Z4 1)⟩,⟨Z985,Z5159,Z985,Z985⟩,⟨Z1851,Z6047,Z1851,Z1851⟩,⟨Z2696,Z6999,Z2696,Z2696⟩⟩,⟨⟨Z175,Z3694,Z175,Z175⟩,⟨Z1174,(R Z5363 u36 36),Z1174,Z1174⟩,⟨(R u10 Z2124 10),Z6369,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2931 121),Z7137,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z550 91),Z3882,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1425 91),Z5493,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2389,Z6613,Z2389,Z2389⟩,⟨(R u121 Z3138 121),Z7528,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z761,(R Z5054 u12 12),Z761,Z761⟩,⟨Z1550,(R Z5771 u36 36),Z1550,Z1550⟩,⟨Z2557,Z6870,Z2557,Z2557⟩,⟨Z3291,Z7696,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3525,Z7838,(R u65 Z26 65)⟩,⟨Z1030,(R Z5187 u56 56),Z1030,Z1030⟩,⟨(R u102 (R u101 Z1932 101) 102),Z6079,(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7023,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3752,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z5383,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2196,(R Z6434 u85 85),Z2196,Z2196⟩,⟨(R u57 Z2951 57),Z7162,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z642,(R Z4910 u12 12),Z642,Z642⟩,⟨(R Z1495 u85 85),(R Z5548 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2433 u103 103),Z6717,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3188,Z7558,Z3188,Z3188⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5081,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1591 91),Z5796,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2588,Z6899,Z2588,Z2588⟩,⟨Z3310,Z7722,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3577,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1096 24),(R Z5308 u56 56),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u37 Z1970 37),(R Z6118 u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2827 u56 56),Z7063,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3810,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1351,Z5420,Z1351,Z1351⟩,⟨(R u44 (R (R Z2248 u12 12) u36 36) 44),Z6538,(R u44 (R (R Z2248 u12 12) u36 36) 44),(R u44 (R (R Z2248 u12 12) u36 36) 44)⟩,⟨Z2998,Z7356,Z2998,Z2998⟩⟩,⟨⟨Z679,(R (R Z4962 u12 12) u56 56),Z679,Z679⟩,⟨Z1514,(R Z5670 u36 36),Z1514,Z1514⟩,⟨Z2449,Z6770,Z2449,Z2449⟩,⟨Z3214,(R Z7594 u85 85),Z3214,Z3214⟩⟩,⟨⟨Z908,Z5099,Z908,Z908⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5863 u56 56),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2626,Z6950,Z2626,Z2626⟩,⟨Z3355,Z7755,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1115,Z5337,Z1115,Z1115⟩,⟨(R u102 (R u72 Z2053 72) 102),Z6162,(R u102 (R u72 Z2053 72) 102),(R u102 (R u72 Z2053 72) 102)⟩,⟨Z2888,(R Z7105 u85 85),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z443 65),Z3839,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1388 91),Z5462,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2341,Z6572,Z2341,Z2341⟩,⟨Z3091,Z7394,Z3091,Z3091⟩⟩,⟨⟨Z717,(R Z5021 u12 12),Z717,Z717⟩,⟨Z1534,(R Z5747 u56 56),Z1534,Z1534⟩,⟨(R u57 Z2493 57),Z6836,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3262,(R Z7619 u85 85),Z3262,Z3262⟩⟩,⟨⟨Z931,(R Z5134 u56 56),Z931,Z931⟩,⟨(R u102 Z1757 102),Z5991,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z6969 u85 85),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3413,Z7775,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3495,Z7809,(R u1 Z8 1)⟩,⟨(R u24 Z996 24),Z5171,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1863,Z6061,Z1863,Z1863⟩,⟨(R u37 Z2706 37),Z7004,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u72 Z184 72),Z3724,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5369 u56 56),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 (R u10 Z2132 10) 44),Z6381,(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,⟨(R u121 Z2935 121),Z7143,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z560,(R (R Z4107 u12 12) u56 56),Z560,Z560⟩,⟨(R u91 Z1429 91),(R Z5504 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2401,Z6620,Z2401,Z2401⟩,⟨Z3166,Z7534,Z3166,Z3166⟩⟩,⟨⟨Z768,Z5062,Z768,Z768⟩,⟨(R u27 Z1558 27),(R (R Z5775 u36 36) u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2562,Z6875,Z2562,Z2562⟩,⟨Z3295,Z7701,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3546,Z7843,(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1037 u88 88),Z5191,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u102 (R u101 Z1936 101) 102),Z6085,(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,⟨(R u102 Z2791 102),Z7027,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z3756,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5400,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2214,Z6494,Z2214,Z2214⟩,⟨(R u57 Z2955 57),Z7167,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4914 u12 12),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1502,Z5553,Z1502,Z1502⟩,⟨Z2437,Z6723,Z2437,Z2437⟩,⟨Z3198,(R Z7578 u85 85),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z836 1),Z5085,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1598 91),(R Z5819 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2593,Z6921,Z2593,Z2593⟩,⟨Z3314,Z7735,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3593,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1101,Z5315,Z1101,Z1101⟩,⟨(R u37 Z1974 37),Z6131,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2831 u56 56),Z7087,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u72 Z392 72),Z3816,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1357 u74 74),(R Z5427 u56 56),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2284 37),Z6546,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7366,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R Z4970 u12 12),(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1518,(R Z5710 u36 36),Z1518,Z1518⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6803,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3233,(R Z7599 u85 85),Z3233,Z3233⟩⟩,⟨⟨Z914,Z5106,Z914,Z914⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5879,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2633,Z6955,Z2633,Z2633⟩,⟨Z3373,Z7759,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,Z5341,Z1141,Z1141⟩,⟨Z2064,Z6250,Z2064,Z2064⟩,⟨Z2896,Z7122,Z2896,Z2896⟩⟩,⟨⟨(R (R u10 Z480 10) u12 12),Z3859,(R (R u10 Z480 10) u12 12),(R (R u10 Z480 10) u12 12)⟩,⟨(R u91 Z1393 91),(R Z5466 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2350 u38 38),Z6586,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3100,(R Z7495 u85 85),Z3100,Z3100⟩⟩,⟨⟨(R Z722 u74 74),(R Z5027 u12 12),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1538,Z5751,Z1538,Z1538⟩,⟨(R u121 Z2529 121),Z6842,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3268,(R Z7623 u85 85),Z3268,Z3268⟩⟩,⟨⟨Z935,Z5141,Z935,Z935⟩,⟨(R Z1787 u36 36),Z6005,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2680,Z6984,Z2680,Z2680⟩,⟨Z3420,Z7785,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3509,Z7814,(R u1 Z15 1)⟩,⟨(R u24 Z1006 24),Z5176,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1869 u108 108),Z6066,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u37 Z2716 37),Z7008,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z191,Z3732,Z191,Z191⟩,⟨(R u24 Z1202 24),(R Z5373 u36 36),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6398,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2941 121),Z7148,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4355 u56 56),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1455,Z5508,Z1455,Z1455⟩,⟨Z2407,Z6658,Z2407,Z2407⟩,⟨Z3174,Z7542,Z3174,Z3174⟩⟩,⟨⟨(R Z775 u80 80),Z5072,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1566 27),(R Z5780 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2574,(R Z6888 u85 85),Z2574,Z2574⟩,⟨Z3301,Z7706,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,Z5208,Z1044,Z1044⟩,⟨(R u102 (R u101 Z1940 101) 102),Z6090,(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,⟨(R u102 Z2795 102),Z7031,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z321 u8 8),Z3784,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5407,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2221 u108 108),Z6503,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2975 121),(R Z7324 u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z4926 u12 12),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1506,Z5596,Z1506,Z1506⟩,⟨(R u44 Z2441 44),Z6728,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3204,(R Z7584 u85 85),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z866 65),Z5089,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u24 (R u16 Z1620 16) 24),(R Z5847 u56 56),(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2604,Z6926,Z2604,Z2604⟩,⟨Z3319,Z7740,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3602,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1105,Z5324,Z1105,Z1105⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6137,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2850,Z7092,Z2850,Z2850⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3822,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u91 Z1379 91),(R Z5439 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2291 37),Z6554,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7371,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z687 16),(R Z4977 u12 12),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1526,(R Z5716 u36 36),Z1526,Z1526⟩,⟨Z2469,(R Z6812 u85 85),Z2469,Z2469⟩,⟨Z3245,(R Z7604 u85 85),Z3245,Z3245⟩⟩,⟨⟨Z921,(R Z5117 u36 36),Z921,Z921⟩,⟨(R (R Z1733 u36 36) u38 38),Z5955,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2645,(R Z6960 u85 85),Z2645,Z2645⟩,⟨Z3380,Z7765,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3663,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R Z1147 u88 88),Z5350,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u121 Z2093 121),Z6278,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2907 u88 88),Z7128,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u10 Z484 10),Z3868,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u27 Z1398 27),Z5474,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2355 u38 38),Z6605,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3106 57),(R Z7499 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z726 16),(R (R Z5038 u12 12) u56 56),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1542,(R Z5756 u36 36),Z1542,Z1542⟩,⟨Z2544,Z6846,Z2544,Z2544⟩,⟨Z3276,(R Z7630 u85 85),Z3276,Z3276⟩⟩,⟨⟨Z959,(R Z5150 u36 36),Z959,Z959⟩,⟨Z1811,Z6018,Z1811,Z1811⟩,⟨Z2684,Z6990,Z2684,Z2684⟩,⟨Z3447,Z7790,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,Z7833,(R u65 Z19 65)⟩,⟨Z1018,Z5180,Z1018,Z1018⟩,⟨(R u37 Z1880 37),Z6071,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,Z7013,Z2753,Z2753⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3746,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z5378 u36 36) u56 56),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2170,(R Z6414 u85 85),Z2170,Z2170⟩,⟨(R u121 Z2945 121),Z7158,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z624,(R Z4904 u12 12),Z624,Z624⟩,⟨Z1470,(R Z5532 u36 36),Z1470,Z1470⟩,⟨Z2427,Z6698,Z2427,Z2427⟩,⟨Z3181,Z7553,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z793 16),Z5076,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1584 91),(R (R Z5785 u36 36) u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2583,Z6895,Z2583,Z2583⟩,⟨Z3305,Z7710,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1065,Z5221,Z1065,Z1065⟩,⟨(R u37 Z1960 37),Z6095,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u102 Z2799 102),Z7035,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z326,Z3792,Z326,Z326⟩,⟨(R u10 Z1327 10),(R Z5414 u56 56),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u44 Z2229 44),Z6534,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2979 121),Z7345,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z674 16),(R Z4955 u12 12),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1510,(R Z5616 u36 36),Z1510,Z1510⟩,⟨(R u16 Z2445 16),Z6739,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3208,(R Z7589 u85 85),Z3208,Z3208⟩⟩,⟨⟨Z898,Z5093,Z898,Z898⟩,⟨Z1645,Z5851,Z1645,Z1645⟩,⟨Z2618,Z6931,Z2618,Z2618⟩,⟨Z3341,Z7745,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1109 24),Z5329,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6146,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2857 u103 103),(R Z7099 u85 85),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3830,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1383 91),(R Z5454 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2330,Z6559,Z2330,Z2330⟩,⟨(R u44 Z3069 44),Z7375,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z691,(R (R Z5012 u12 12) u36 36),Z691,Z691⟩,⟨Z1530,Z5735,Z1530,Z1530⟩,⟨(R Z2485 u80 80),Z6830,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3257,(R Z7609 u85 85),Z3257,Z3257⟩⟩,⟨⟨Z926,Z5125,Z926,Z926⟩,⟨(R u102 Z1749 102),(R Z5978 u85 85),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2651,(R Z6965 u85 85),Z2651,Z2651⟩,⟨Z3386,Z7771,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z3689,(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨(R u24 Z1151 24),Z5357,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2117,(R Z6350 u85 85),Z2117,Z2117⟩,⟨(R Z2911 u88 88),Z7133,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u91 Z541 91),Z3876,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1421 91),Z5487,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u102 Z2375 102),Z6609,(R u102 Z2375 102),(R u102 Z2375 102)⟩,⟨(R u57 Z3117 57),Z7523,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z5043 u12 12) u56 56),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1546,(R Z5760 u36 36),Z1546,Z1546⟩,⟨Z2552,Z6854,Z2552,Z2552⟩,⟨(R Z3285 u56 56),Z7691,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u91 Z977 91),(R Z5154 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6038,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2690,Z6995,Z2690,Z2690⟩,⟨Z3470,Z7795,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z7806,(R u1 Z5 1)⟩,⟨Z989,(R Z5161 u56 56),Z989,Z989⟩,⟨Z1854,(R Z6050 u85 85),Z1854,Z1854⟩,⟨Z2698,Z7000,Z2698,Z2698⟩⟩,⟨⟨(R u72 Z178 72),Z3696,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1193,Z5364,Z1193,Z1193⟩,⟨(R u44 Z2128 44),Z6370,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2932 121),Z7139,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z554 91),Z3883,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1426 91),Z5494,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2392,Z6614,Z2392,Z2392⟩,⟨(R u121 Z3144 121),Z7529,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z764,(R Z5055 u12 12),Z764,Z764⟩,⟨Z1551,(R Z5772 u36 36),Z1551,Z1551⟩,⟨Z2558,Z6871,Z2558,Z2558⟩,⟨Z3292,Z7697,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,Z7839,(R u65 Z31 65)⟩,⟨Z1031,(R Z5188 u56 56),Z1031,Z1031⟩,⟨(R u102 (R u101 Z1933 101) 102),Z6081,(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7024,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z272 u38 38),Z3753,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R Z5386 u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2207,(R Z6438 u85 85),Z2207,Z2207⟩,⟨(R u57 Z2952 57),Z7163,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z643,(R (R Z4911 u12 12) u36 36),Z643,Z643⟩,⟨(R Z1499 u85 85),(R Z5549 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2434 u103 103) u109 109),(R Z6718 u85 85),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3193,Z7559,Z3193,Z3193⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),Z5082,(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u91 Z1592 91),(R Z5798 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2589,Z6900,Z2589,Z2589⟩,⟨Z3311,Z7724,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1097 24),(R Z5309 u56 56),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u37 Z1971 37),Z6126,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2828 u56 56),Z7084,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u72 Z380 72),Z3811,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1354 u74 74),(R Z5421 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 (R (R Z2249 u12 12) u36 36) 44),Z6539,(R u44 (R (R Z2249 u12 12) u36 36) 44),(R u44 (R (R Z2249 u12 12) u36 36) 44)⟩,⟨Z2999,Z7359,Z2999,Z2999⟩⟩,⟨⟨Z680,(R Z4963 u12 12),Z680,Z680⟩,⟨Z1515,(R Z5671 u36 36),Z1515,Z1515⟩,⟨(R u16 Z2450 16),Z6771,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3219,(R Z7595 u85 85),Z3219,Z3219⟩⟩,⟨⟨Z909,Z5100,Z909,Z909⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5869 u56 56),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2627,Z6951,Z2627,Z2627⟩,⟨Z3357,Z7756,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1138,Z5338,Z1138,Z1138⟩,⟨(R u72 Z2055 72),Z6166,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2890,Z7118,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z447 65),Z3841,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1389 91),Z5463,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2342,Z6577,Z2342,Z2342⟩,⟨Z3093,(R Z7491 u85 85),Z3093,Z3093⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z5022 u12 12),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1535,(R Z5748 u56 56),Z1535,Z1535⟩,⟨Z2511,Z6838,Z2511,Z2511⟩,⟨Z3264,(R Z7620 u85 85),Z3264,Z3264⟩⟩,⟨⟨Z932,Z5136,Z932,Z932⟩,⟨(R Z1762 u97 97),Z5992,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z6970 u85 85),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3415,Z7782,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3496,Z7810,(R u1 Z9 1)⟩,⟨(R u24 Z1001 24),Z5172,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1865 u108 108),Z6062,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u37 Z2708 37),Z7005,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u72 Z185 72),Z3726,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5370,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 (R u10 Z2133 10) 44),Z6383,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨(R u121 Z2938 121),Z7144,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4271,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1430 91),(R Z5505 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2403,Z6622,Z2403,Z2403⟩,⟨Z3167,Z7536,Z3167,Z3167⟩⟩,⟨⟨Z770,Z5065,Z770,Z770⟩,⟨(R u27 Z1559 27),(R Z5776 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2563,Z6883,Z2563,Z2563⟩,⟨Z3297,Z7702,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,Z7846,(R u1 Z38 1)⟩,⟨(R Z1038 u88 88),Z5192,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u102 (R u101 Z1937 101) 102),Z6086,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,⟨Z2792,Z7028,Z2792,Z2792⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z3773,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5401,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2217 u108 108),Z6498,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2956 57),Z7312,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4917 u12 12) u56 56),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1503,(R Z5555 u56 56),Z1503,Z1503⟩,⟨Z2438,Z6725,Z2438,Z2438⟩,⟨Z3199,(R Z7579 u85 85),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z842 1),Z5086,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1603,(R Z5839 u56 56),Z1603,Z1603⟩,⟨Z2594,Z6922,Z2594,Z2594⟩,⟨Z3315,Z7736,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3596,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1102,Z5316,Z1102,Z1102⟩,⟨Z1983,Z6134,Z1983,Z1983⟩,⟨Z2837,Z7089,Z2837,Z2837⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3817,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u27 Z1368 27),Z5431,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2285 37),Z6547,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7367,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),(R Z4972 u12 12),(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1519,(R (R Z5713 u36 36) u56 56),Z1519,Z1519⟩,⟨(R u44 (R u16 Z2454 16) 44),(R Z6808 u85 85),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3234,(R Z7600 u85 85),Z3234,Z3234⟩⟩,⟨⟨Z916,Z5108,Z916,Z916⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5922,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2639,Z6956,Z2639,Z2639⟩,⟨Z3375,Z7760,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3649,Z139,Z139⟩,⟨(R (R Z1142 u85 85) u88 88),Z5345,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u57 Z2070 57),Z6254,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2897,Z7123,Z2897,Z2897⟩⟩,⟨⟨(R (R u10 Z481 10) u12 12),Z3861,(R (R u10 Z481 10) u12 12),(R (R u10 Z481 10) u12 12)⟩,⟨Z1394,(R (R Z5469 u36 36) u56 56),Z1394,Z1394⟩,⟨(R Z2351 u38 38),Z6590,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3101 u108 108),(R Z7496 u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z5028 u12 12),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1539,Z5752,Z1539,Z1539⟩,⟨(R (R Z2537 u97 97) u117 117),Z6843,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3270,(R Z7625 u85 85),Z3270,Z3270⟩⟩,⟨⟨(R u27 Z941 27),(R Z5144 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1788 u36 36),Z6007,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2681,Z6986,Z2681,Z2681⟩,⟨Z3441,Z7786,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3512,Z7815,(R u1 Z16 1)⟩,⟨(R u24 Z1007 24),Z5177,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1870 u108 108),Z6067,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u37 Z2719 37),Z7010,(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3742,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u24 Z1203 24),(R Z5375 u36 36),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2167 u74 74) u108 108),(R Z6406 u85 85),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u121 Z2942 121),Z7149,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4657 u56 56),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1461,Z5510,Z1461,Z1461⟩,⟨Z2414,Z6666,Z2414,Z2414⟩,⟨Z3175,Z7543,Z3175,Z3175⟩⟩,⟨⟨(R u16 Z780 16),Z5073,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u27 Z1571 27),(R Z5782 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2577,Z6891,Z2577,Z2577⟩,⟨Z3302,Z7707,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1053,Z5214,Z1053,Z1053⟩,⟨(R u102 (R u101 Z1941 101) 102),Z6091,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,⟨(R u102 Z2796 102),Z7032,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z322 u8 8),Z3786,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5408 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2222,Z6504,Z2222,Z2222⟩,⟨(R u121 Z2976 121),(R Z7326 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z671,(R Z4937 u12 12),Z671,Z671⟩,⟨Z1507,Z5606,Z1507,Z1507⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6729,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3205,(R Z7585 u85 85),Z3205,Z3205⟩⟩,⟨⟨(R Z878 u85 85),Z5090,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u24 Z1621 24),(R Z5848 u56 56),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2607,Z6928,Z2607,Z2607⟩,⟨Z3322,Z7742,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3603,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1106 24),Z5325,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6138,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R (R Z2853 u103 103) u117 117),Z7093,(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3823,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u91 Z1380 91),Z5441,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2294 37),Z6555,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7372,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z688 10),(R Z5003 u12 12),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1527,Z5718,Z1527,Z1527⟩,⟨(R Z2482 u108 108),(R Z6816 u85 85),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3246,(R Z7606 u85 85),Z3246,Z3246⟩⟩,⟨⟨Z922,Z5120,Z922,Z922⟩,⟨(R (R Z1734 u36 36) u38 38),Z5958,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2646,(R Z6961 u85 85),Z2646,Z2646⟩,⟨Z3382,Z7766,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3668,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1148,Z5351,Z1148,Z1148⟩,⟨(R u121 Z2100 121),Z6282,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2908 u88 88),Z7129,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R (R u10 Z485 10) u12 12),Z3873,(R (R u10 Z485 10) u12 12),(R (R u10 Z485 10) u12 12)⟩,⟨(R u27 Z1399 27),(R Z5477 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u102 Z2370 102),Z6606,(R u102 Z2370 102),(R u102 Z2370 102)⟩,⟨(R u57 Z3110 57),Z7512,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u16 Z728 16),(R Z5039 u12 12),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1543,(R (R Z5757 u36 36) u56 56),Z1543,Z1543⟩,⟨Z2545,Z6847,Z2545,Z2545⟩,⟨Z3277,(R Z7632 u85 85),Z3277,Z3277⟩⟩,⟨⟨(R u91 Z967 91),(R Z5151 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6026,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2685,Z6991,Z2685,Z2685⟩,⟨Z3449,Z7791,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,Z7834,(R u65 Z21 65)⟩,⟨Z1019,Z5181,Z1019,Z1019⟩,⟨(R u37 Z1881 37),Z6072,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2758,Z7014,Z2758,Z2758⟩⟩,⟨⟨Z247,Z3747,Z247,Z247⟩,⟨(R (R u24 Z1223 24) u56 56),(R Z5379 u36 36),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u44 Z2171 44),(R Z6418 u85 85),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 Z2947 57),Z7159,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z628,(R Z4905 u12 12),Z628,Z628⟩,⟨Z1477,Z5535,Z1477,Z1477⟩,⟨(R (R Z2429 u103 103) u109 109),Z6706,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3182,Z7554,Z3182,Z3182⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z5077,(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u91 Z1585 91),(R Z5787 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2585,Z6896,Z2585,Z2585⟩,⟨Z3307,Z7711,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1066,Z5223,Z1066,Z1066⟩,⟨(R u37 Z1961 37),Z6098,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2801 u117 117),Z7036,(R Z2801 u117 117),(R Z2801 u117 117)⟩⟩,⟨⟨(R u72 Z331 72),Z3795,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1329,Z5415,Z1329,Z1329⟩,⟨(R u44 Z2235 44),Z6535,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2980 121),Z7347,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z675 16),(R Z4957 u12 12),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1511,(R Z5634 u56 56),Z1511,Z1511⟩,⟨(R u44 Z2446 44),Z6740,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3209,(R Z7591 u85 85),Z3209,Z3209⟩⟩,⟨⟨Z904,Z5094,Z904,Z904⟩,⟨(R (R Z1653 u80 80) u88 88),Z5852,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2620,(R Z6946 u85 85),Z2620,Z2620⟩,⟨Z3351,Z7746,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1110 24),Z5333,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u102 Z2049 102),Z6147,(R u102 Z2049 102),(R u102 Z2049 102)⟩,⟨(R (R Z2858 u103 103) u117 117),(R Z7101 u85 85),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3833,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1384 91),Z5457,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2332,Z6562,Z2332,Z2332⟩,⟨(R u44 Z3072 44),Z7376,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z705,(R (R Z5014 u12 12) u36 36),Z705,Z705⟩,⟨Z1531,Z5736,Z1531,Z1531⟩,⟨(R (R Z2486 u80 80) u108 108),Z6831,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3258,(R Z7610 u85 85),Z3258,Z3258⟩⟩,⟨⟨Z927,Z5127,Z927,Z927⟩,⟨(R u102 Z1750 102),Z5986,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2656,(R Z6966 u85 85),Z2656,Z2656⟩,⟨Z3388,Z7772,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3690,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 Z1152 24),Z5360,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u44 Z2118 44),Z6358,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u57 Z2915 57),Z7134,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z544 91),Z3879,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1422 91),(R Z5490 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2378 u109 109),Z6610,(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨(R u57 Z3118 57),Z7525,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z733 16),(R (R Z5051 u12 12) u56 56),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1547,(R Z5767 u36 36),Z1547,Z1547⟩,⟨Z2553,Z6857,Z2553,Z2553⟩,⟨(R Z3288 u56 56),Z7692,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u91 Z979 91),(R Z5155 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1847,Z6040,Z1847,Z1847⟩,⟨Z2692,Z6996,Z2692,Z2692⟩,⟨Z3471,Z7796,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,Z7807,(R u1 Z6 1)⟩,⟨(R u24 Z990 24),Z5164,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1856,(R Z6052 u85 85),Z1856,Z1856⟩,⟨Z2699,Z7001,Z2699,Z2699⟩⟩,⟨⟨(R u72 Z180 72),Z3699,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1194,Z5366,Z1194,Z1194⟩,⟨(R u44 Z2129 44),Z6371,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2933 121),Z7140,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z557 91),Z3886,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),Z5496,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2394,Z6615,Z2394,Z2394⟩,⟨(R (R Z3155 u109 109) u117 117),Z7531,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z765,(R Z5056 u12 12),Z765,Z765⟩,⟨Z1552,(R Z5773 u36 36),Z1552,Z1552⟩,⟨Z2559,Z6872,Z2559,Z2559⟩,⟨Z3293,Z7699,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3543,Z7840,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1035,(R Z5189 u56 56),Z1035,Z1035⟩,⟨(R u102 (R u101 Z1934 101) 102),Z6082,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7025,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z285 72),Z3754,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1254,Z5397,Z1254,Z1254⟩,⟨Z2209,(R Z6442 u85 85),Z2209,Z2209⟩,⟨(R u57 Z2953 57),Z7164,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z645,(R Z4912 u12 12),Z645,Z645⟩,⟨Z1500,(R Z5550 u36 36),Z1500,Z1500⟩,⟨Z2435,Z6721,Z2435,Z2435⟩,⟨Z3195,Z7561,Z3195,Z3195⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),Z5083,(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u91 Z1596 91),Z5801,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2590,Z6918,Z2590,Z2590⟩,⟨Z3312,Z7731,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1098 24),Z5313,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u37 Z1972 37),Z6128,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2829 u56 56),Z7085,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u72 Z383 72),Z3813,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1355,Z5422,Z1355,Z1355⟩,⟨(R u37 Z2278 37),Z6540,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7362,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z681,(R Z4964 u12 12),Z681,Z681⟩,⟨Z1516,Z5673,Z1516,Z1516⟩,⟨(R u16 Z2451 16),Z6796,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3225,(R Z7596 u85 85),Z3225,Z3225⟩⟩,⟨⟨Z910,Z5101,Z910,Z910⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5870 u56 56),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2630,Z6953,Z2630,Z2630⟩,⟨Z3359,Z7757,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1139,Z5339,Z1139,Z1139⟩,⟨(R u72 Z2056 72),Z6238,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2891,Z7119,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z450 65),Z3854,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1390 91),(R Z5464 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2345,Z6578,Z2345,Z2345⟩,⟨Z3096,(R Z7492 u85 85),Z3096,Z3096⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z5025 u12 12) u56 56),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1536,(R Z5749 u56 56),Z1536,Z1536⟩,⟨(R u121 Z2516 121),Z6839,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3265,(R Z7621 u85 85),Z3265,Z3265⟩⟩,⟨⟨Z933,(R Z5138 u36 36),Z933,Z933⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨Z2674,Z6982,Z2674,Z2674⟩,⟨Z3417,Z7783,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3498,Z7811,(R u1 Z10 1)⟩,⟨(R u24 Z1002 24),(R Z5174 u56 56),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1866 u108 108),Z6063,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u37 Z2710 37),Z7006,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u72 Z186 72),Z3727,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5371,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u10 Z2135 10),Z6386,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2939 121),Z7146,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4341,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1446,Z5506,Z1446,Z1446⟩,⟨Z2404,Z6626,Z2404,Z2404⟩,⟨Z3172,Z7540,Z3172,Z3172⟩⟩,⟨⟨(R Z771 u80 80),Z5066,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1560 27),(R Z5778 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2565,Z6885,Z2565,Z2565⟩,⟨Z3298,Z7703,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,Z7852,(R u1 Z39 1)⟩,⟨(R Z1040 u88 88),Z5195,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u102 (R u101 Z1938 101) 102),Z6087,(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,⟨(R u102 Z2793 102),Z7029,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z300,Z3776,Z300,Z300⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5404 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2219 u108 108),Z6501,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2973 121),Z7316,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z4922 u12 12),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1504,Z5587,Z1504,Z1504⟩,⟨(R u16 Z2439 16),Z6726,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3200,(R Z7580 u85 85),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z849 1),Z5087,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1606,Z5841,Z1606,Z1606⟩,⟨Z2597,Z6923,Z2597,Z2597⟩,⟨Z3316,Z7737,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3598,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1103,Z5320,Z1103,Z1103⟩,⟨Z2011,Z6135,Z2011,Z2011⟩,⟨Z2839,Z7090,Z2839,Z2839⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3818,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u27 Z1377 27),Z5432,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2287 37),Z6550,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7368,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4975 u12 12) u56 56),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1520,(R Z5714 u36 36),Z1520,Z1520⟩,⟨(R u16 Z2455 16),(R Z6809 u85 85),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3236,(R Z7601 u85 85),Z3236,Z3236⟩⟩,⟨⟨Z918,Z5115,Z918,Z918⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5953,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2642,Z6957,Z2642,Z2642⟩,⟨Z3376,Z7761,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z141,Z3651,Z141,Z141⟩,⟨(R (R Z1144 u85 85) u88 88),Z5346,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u57 Z2076 57),Z6258,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2899,Z7125,Z2899,Z2899⟩⟩,⟨⟨(R (R u10 Z482 10) u12 12),Z3864,(R (R u10 Z482 10) u12 12),(R (R u10 Z482 10) u12 12)⟩,⟨(R u27 Z1395 27),(R Z5470 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2353 u38 38),Z6594,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3102 u108 108),(R Z7497 u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z724,(R Z5029 u12 12),Z724,Z724⟩,⟨Z1540,(R Z5753 u36 36),Z1540,Z1540⟩,⟨Z2541,Z6844,Z2541,Z2541⟩,⟨Z3271,(R Z7628 u85 85),Z3271,Z3271⟩⟩,⟨⟨(R u27 Z945 27),Z5146,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1789 u36 36),Z6014,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2682,Z6987,Z2682,Z2682⟩,⟨Z3443,Z7787,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3515,Z7816,(R u1 Z17 1)⟩,⟨(R u24 Z1008 24),Z5178,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z1878 37),Z6069,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u37 Z2720 37),Z7011,(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3743,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u24 Z1206 24),(R Z5376 u36 36),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2168 u74 74),(R Z6410 u85 85),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2943 121),Z7150,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z4659 u56 56),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1467,Z5512,Z1467,Z1467⟩,⟨Z2415,Z6670,Z2415,Z2415⟩,⟨Z3178,Z7544,Z3178,Z3178⟩⟩,⟨⟨(R u16 Z781 16),Z5074,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1572 27),(R (R Z5783 u36 36) u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2580,Z6892,Z2580,Z2580⟩,⟨Z3303,Z7708,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3566,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1057,Z5215,Z1057,Z1057⟩,⟨(R u102 Z1957 102),Z6093,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2797,Z7033,Z2797,Z2797⟩⟩,⟨⟨(R Z323 u8 8),Z3787,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1307,(R Z5412 u56 56),Z1307,Z1307⟩,⟨(R u44 Z2224 44),Z6518,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2977 121),(R Z7328 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R Z4943 u12 12),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1508,(R (R Z5613 u36 36) u56 56),Z1508,Z1508⟩,⟨Z2443,Z6737,Z2443,Z2443⟩,⟨Z3206,(R Z7587 u85 85),Z3206,Z3206⟩⟩,⟨⟨Z883,Z5091,Z883,Z883⟩,⟨(R u24 (R u16 Z1623 16) 24),(R Z5849 u56 56),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2613,Z6929,Z2613,Z2613⟩,⟨Z3326,Z7743,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1107 24),Z5326,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6139,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2855 u103 103) u117 117),(R Z7097 u85 85),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨Z406,Z3824,Z406,Z406⟩,⟨(R u91 Z1381 91),Z5443,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2296 37),Z6557,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3052,Z7373,Z3052,Z3052⟩⟩,⟨⟨(R u10 Z689 10),(R Z5005 u12 12),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1528,(R Z5721 u56 56),Z1528,Z1528⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6817 u85 85),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3247,(R Z7607 u85 85),Z3247,Z3247⟩⟩,⟨⟨Z924,(R Z5123 u56 56),Z924,Z924⟩,⟨(R (R Z1735 u36 36) u38 38),Z5966,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2647,(R Z6962 u85 85),Z2647,Z2647⟩,⟨Z3384,Z7767,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3670,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u24 Z1149 24),Z5352,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u121 Z2106 121),Z6286,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2909 u88 88),Z7131,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,⟨(R u27 Z1401 27),Z5479,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2371,Z6607,Z2371,Z2371⟩,⟨(R u57 Z3111 57),Z7514,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u16 Z729 16),(R Z5040 u12 12),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1544,(R Z5758 u36 36),Z1544,Z1544⟩,⟨Z2547,Z6850,Z2547,Z2547⟩,⟨Z3280,Z7688,Z3280,Z3280⟩⟩,⟨⟨(R u91 Z971 91),(R Z5152 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6030,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2686,Z6992,Z2686,Z2686⟩,⟨Z3463,Z7793,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,Z7835,(R u65 Z22 65)⟩,⟨Z1025,(R Z5183 u56 56),Z1025,Z1025⟩,⟨(R u37 Z1885 37),Z6077,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2771,Z7015,Z2771,Z2771⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3749,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R Z5380 u36 36),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u44 Z2172 44),(R Z6420 u85 85),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2948 57),Z7160,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z639,(R Z4906 u12 12),Z639,Z639⟩,⟨Z1483,Z5536,Z1483,Z1483⟩,⟨(R (R Z2430 u103 103) u109 109),Z6710,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3184,Z7555,Z3184,Z3184⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),(R Z5078 u36 36),(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u91 Z1586 91),(R Z5788 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2586,Z6897,Z2586,Z2586⟩,⟨Z3308,Z7718,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1067,(R (R Z5273 u36 36) u56 56),Z1067,Z1067⟩,⟨(R u37 Z1962 37),Z6106,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2806,Z7058,Z2806,Z2806⟩⟩,⟨⟨(R u72 Z332 72),Z3799,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1344,Z5416,Z1344,Z1344⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6536,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2981 121),Z7353,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4958 u12 12),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1512,(R Z5649 u56 56),Z1512,Z1512⟩,⟨(R u44 Z2447 44),Z6742,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3210,(R Z7592 u85 85),Z3210,Z3210⟩⟩,⟨⟨Z905,Z5095,Z905,Z905⟩,⟨(R Z1654 u88 88),(R Z5853 u56 56),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2621,Z6948,Z2621,Z2621⟩,⟨Z3352,Z7747,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1111 24),Z5334,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u102 (R u72 Z2050 72) 102),Z6154,(R u102 (R u72 Z2050 72) 102),(R u102 (R u72 Z2050 72) 102)⟩,⟨Z2886,(R Z7102 u85 85),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z417 1),Z3835,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1385 91),(R Z5460 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2335,Z6566,Z2335,Z2335⟩,⟨Z3074,Z7384,Z3074,Z3074⟩⟩,⟨⟨Z706,(R (R (R Z5017 u12 12) u36 36) u56 56),Z706,Z706⟩,⟨Z1532,Z5737,Z1532,Z1532⟩,⟨(R (R Z2487 u80 80) u108 108),Z6833,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3259,(R Z7611 u85 85),Z3259,Z3259⟩⟩,⟨⟨Z929,(R Z5128 u36 36),Z929,Z929⟩,⟨Z1752,Z5989,Z1752,Z1752⟩,⟨Z2662,(R Z6967 u85 85),Z2662,Z2662⟩,⟨Z3390,Z7773,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3691,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u24 Z1158 24),Z5361,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 Z2119 44),Z6362,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2929 57),Z7135,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z546 91),Z3880,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1423 91),Z5491,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2382,Z6611,Z2382,Z2382⟩,⟨(R u57 Z3123 57),Z7526,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u16 Z734 16),(R (R Z5052 u12 12) u56 56),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1548,(R Z5768 u36 36),Z1548,Z1548⟩,⟨Z2554,Z6858,Z2554,Z2554⟩,⟨(R Z3289 u56 56),Z7693,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R u91 Z980 91),(R Z5156 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1848,Z6045,Z1848,Z1848⟩,⟨Z2694,Z6997,Z2694,Z2694⟩,⟨Z3472,Z7803,Z3472,Z3472⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35324 ok35324)
