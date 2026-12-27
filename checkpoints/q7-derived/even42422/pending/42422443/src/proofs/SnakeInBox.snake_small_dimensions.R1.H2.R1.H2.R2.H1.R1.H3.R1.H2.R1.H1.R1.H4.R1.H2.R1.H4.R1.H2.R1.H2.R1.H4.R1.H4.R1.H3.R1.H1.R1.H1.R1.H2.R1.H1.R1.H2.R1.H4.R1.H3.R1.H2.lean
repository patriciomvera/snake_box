import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s33114 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 57349) (lf 57349)) (node (lf 4094042157) (lf 1135043458626453624) (lf 4094042157) (lf 4094042157)) (node (lf 8412670170696942895236) (lf 1112519958971924488) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9372026984762366017710) (lf 8707745986390446866446) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 110512261111941) (lf 3195245) (lf 110512261111941) (lf 110512261111941)) (node (lf 11216124835161333678124) (lf 138553766936676) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 647183) (lf 11811577904) (lf 647183) (lf 647183)) (node (lf 16712114405) (lf 1071964470836232228) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546503) (lf 878296495538143256) (lf 10671546503) (lf 10671546503)) (node (lf 8120639541) (lf 9372026945722454507560) (lf 8120639541) (lf 8120639541)) (node (lf 16711852185) (lf 666607514057605128) (lf 16711852185) (lf 16711852185)) (node (lf 2089087) (lf 129755660517446) (lf 2089087) (lf 2089087))) (node (node (lf 12953297049) (lf 900827139937992756) (lf 12953297049) (lf 12953297049)) (node (lf 9298023808194401697948) (lf 9298059835337991585850) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 127008828350631) (lf 9395535884) (lf 127008828350631) (lf 127008828350631)) (lf 3318163))) (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 59927477723173) (lf 105564391079976) (lf 59927477723173) (lf 59927477723173)) (node (lf 40136939708425) (lf 78068748419086) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577380161132323242032) (lf 792714901499183124) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 112161730035853) (lf 3473779) (lf 112161730035853) (lf 112161730035853)) (node (lf 1080969475564880044) (lf 8855193845887406506012) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132506252353737) (lf 13154803780) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023655) (lf 8707709976285125509168) (lf 2023655) (lf 2023655))) (node (node (lf 1253525) (lf 1008913529384468508) (lf 1253525) (lf 1253525)) (node (lf 16711622809) (lf 9371810775139363586092) (lf 16711622809) (lf 16711622809)) (node (lf 191323345518676) (lf 1152996279987765256) (lf 191323345518676) (lf 191323345518676)) (lf 70927023841345)) (node (node (lf 55528357437477) (lf 963877535526600768) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114341567) (lf 9372081002112122585152) (lf 17114341567) (lf 17114341567)) (node (lf 16040960235) (lf 7305793435686459179020) (lf 16040960235) (lf 16040960235)) (lf 3211535))) (node (node (node (lf 9463472261) (lf 3244369) (lf 9463472261) (lf 9463472261)) (node (lf 26941189316623) (lf 136350985551916) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490495625) (lf 891794094777851924) (lf 13490495625) (lf 13490495625)) (node (lf 1153054011597390000) (lf 8781496937186935144468) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 9298113862040845713436) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1744981) (lf 1112519963803762768) (lf 1744981) (lf 1744981)) (node (lf 17114833147) (lf 8781713125362212110384) (lf 17114833147) (lf 17114833147))) (node (node (lf 1286173) (lf 954870334661230632) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 9372026947921477763116) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821457) (lf 7674737322161552801800) (lf 17248821457) (lf 17248821457)) (lf 70926084087873)) (node (node (lf 15503532199) (lf 1135017070347386952) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744829) (lf 9150666049822886068324) (lf 141300197744829) (lf 141300197744829)) (node (lf 13429734148749317144620) (lf 140746884644876) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3211615) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176731410598) (lf 136352327729216) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1053962173398220994) (lf 114354578415652) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1859795) (lf 846773490995822628) (lf 1859795) (lf 1859795))) (node (node (lf 117110136348821) (lf 13087801408) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515687) (lf 6641611585233067819048) (lf 1515687) (lf 1515687)) (node (lf 12618104419007622332438) (lf 6493884492663606050824) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566525) (lf 8781541999571487998020) (lf 8389566525) (lf 8389566525))) (node (node (lf 1302559) (lf 1026927928967725100) (lf 1302559) (lf 1302559)) (node (lf 139101174472891) (lf 8264979113515059462196) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930162274341) (lf 6493893502061884063756) (lf 59930162274341) (lf 59930162274341)) (lf 141304224686305)) (node (node (lf 101166882300070) (lf 1035951072684589152) (lf 101166882300070) (lf 101166882300070)) (node (lf 581699) (lf 1112485874110955528) (lf 581699) (lf 581699)) (node (lf 62129856929839) (lf 936826793187639310) (lf 62129856929839) (lf 62129856929839)) (lf 3457327)))) (node (node (node (node (lf 286727) (lf 3375425) (lf 286727) (lf 286727)) (node (lf 3020201997) (lf 125354526933016) (lf 3020201997) (lf 3020201997)) (node (lf 47833655336967) (lf 792710503654096908) (lf 47833655336967) (lf 47833655336967)) (node (lf 9372022478413690945710) (lf 108861181181966) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 900812293645844612) (lf 3342701) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106114751783085) (lf 138555109113976) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448463) (lf 1062946276330856496) (lf 14027448463) (lf 14027448463)) (node (lf 16980549845) (lf 13959299108) (lf 16980549845) (lf 16980549845))) (node (node (lf 13745439023113) (lf 954870333587488792) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825541145) (lf 8412499018511429255212) (lf 3825541145) (lf 3825541145)) (node (lf 16711753881) (lf 7674512142180183867400) (lf 16711753881) (lf 16711753881)) (node (lf 141304358985919) (lf 129756331606096) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1008911880251736216) (lf 1026927929504596020) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 4362592315) (lf 8412616123096857378880) (lf 4362592315) (lf 4362592315)) (node (lf 1108012517094375590) (lf 7231916387398939181068) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3383707))) (node (node (node (lf 873787397950718084) (lf 3375433) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 130304812916909) (lf 131952670539816) (lf 130304812916909) (lf 130304812916909)) (node (lf 12101424440460528091144) (lf 936826795805245454) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132507192107185) (lf 9932406804) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1216014782356905990) (lf 3375481) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 434227) (lf 7084324429206577840156) (lf 434227) (lf 434227)) (node (lf 1080987069898670284) (lf 13288128563) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13872528070710259515448) (lf 8707746005082144538672) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416393353) (lf 878296495940796446) (lf 12416393353) (lf 12416393353)) (node (lf 12819341499) (lf 8265105209906579554348) (lf 12819341499) (lf 12819341499)) (node (lf 8523620439) (lf 96766150443016) (lf 8523620439) (lf 8523620439)) (lf 70927023743073)) (node (node (lf 88255274414894044227608610) (lf 1035935129564659776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819226783) (lf 9298239987019668127816) (lf 12819226783) (lf 12819226783)) (node (lf 16846282987) (lf 8781532961585907662860) (lf 16846282987) (lf 16846282987)) (lf 3358995))) (node (node (node (lf 13221601413) (lf 3162451) (lf 13221601413) (lf 13221601413)) (node (lf 4228243471) (lf 102266661453876) (lf 4228243471) (lf 4228243471)) (node (lf 876623) (lf 1112503467102568468) (lf 876623) (lf 876623)) (node (lf 2023669) (lf 8707745989688981749780) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 3309953) (lf 1220629) (lf 1220629)) (node (lf 846777897163571348) (lf 9298275991627431346204) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 5704818709) (lf 15838666860) (lf 5704818709) (lf 5704818709)) (node (lf 17114816747) (lf 8781532987974186729532) (lf 17114816747) (lf 17114816747))) (node (node (lf 4093878285) (lf 1080971124227833896) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311925) (lf 7084360467899201519662) (lf 68723839311925) (lf 68723839311925)) (node (lf 6913040483) (lf 9445624753240890982408) (lf 6913040483) (lf 6913040483)) (lf 141304359002353)) (node (node (lf 1384489) (lf 1026937276360065108) (lf 1384489) (lf 1384489)) (node (lf 12953559225) (lf 9372063014101892137072) (lf 12953559225) (lf 12953559225)) (node (lf 139104396091621) (lf 6493920524759159963662) (lf 139104396091621) (lf 139104396091621)) (lf 3375401))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 125357748158536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15906480325) (lf 1466404) (lf 15906480325) (lf 15906480325)) (node (lf 2007157) (lf 11811553316) (lf 2007157) (lf 2007157))) (node (node (lf 7822230218758660702340) (lf 15033172035) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466535) (lf 8265042157312772997160) (lf 1466535) (lf 1466535)) (node (lf 15101255893) (lf 7674476113383164837896) (lf 15101255893) (lf 15101255893)) (node (lf 141304224768189) (lf 8781587035567761784900) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1302671) (lf 1144021519279570988) (lf 1302671) (lf 1302671)) (node (lf 106115557138605) (lf 8486367063997741006900) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307497681093) (lf 78074720927756) (lf 130307497681093) (lf 130307497681093)) (lf 141303956250817)) (node (node (lf 101166882300040) (lf 1144037463741677664) (lf 101166882300040) (lf 101166882300040)) (node (lf 1630403) (lf 882780301741817864) (lf 1630403) (lf 1630403)) (node (lf 69826438324327) (lf 7231916388498450808846) (lf 69826438324327) (lf 69826438324327)) (lf 3375413)))) (node (node (node (node (lf 548899) (lf 3506497) (lf 548899) (lf 548899)) (node (lf 7315234829) (lf 125354795368476) (lf 7315234829) (lf 7315234829)) (node (lf 127008023060679) (lf 882803942651101196) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856946225) (lf 114358739402766) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 132504104607919) (lf 9297996766251510611992) (lf 132504104607919) (lf 132504104607919)) (node (lf 1071971074416623758) (lf 882808893070671932) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16443416757) (lf 15838576676) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330428896601853558792) (lf 1116999920173121560) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416622761) (lf 9297969755648862617644) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867253129368) (lf 9445399573259522048008) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 9445881521099734106302) (lf 130857722298476) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1335331) (lf 1144021519816441908) (lf 1335331) (lf 1335331)) (node (lf 4228341807) (lf 9298167925027583557696) (lf 4228341807) (lf 4228341807)) (node (lf 7449976939) (lf 8707655913298387664908) (lf 7449976939) (lf 7449976939)) (lf 3326217))) (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 129754989985965) (lf 98967589650476) (lf 129754989985965) (lf 129754989985965)) (node (lf 114912455614661) (lf 16577052686) (lf 114912455614661) (lf 114912455614661)) (node (lf 141303419347153) (lf 7674638249566820237332) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 113811198828687) (lf 3473785) (lf 113811198828687) (lf 113811198828687)) (node (lf 1482931) (lf 9297933718055750565916) (lf 1482931) (lf 1482931)) (node (lf 5839167571) (lf 1112519963132674118) (lf 5839167571) (lf 5839167571)) (node (lf 16712114361) (lf 8707755012281399296048) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550660253) (lf 1080971123556745246) (lf 12550660253) (lf 12550660253)) (node (lf 1126004373065261234) (lf 9298167914032467279916) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1576329145255379022) (lf 7305757404690416893960) (lf 1576329145255379022) (lf 1576329145255379022)) (lf 70926889590881)) (node (node (lf 88255274414894044227608580) (lf 1144021520621748288) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1581121) (lf 9372026969911710318676) (lf 1581121) (lf 1581121)) (node (lf 62129722712109) (lf 8707754992490189996044) (lf 62129722712109) (lf 62129722712109)) (lf 3375385))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (node (lf 97318524477583) (lf 138550545711156) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794253) (lf 1071938082557026324) (lf 1794253) (lf 1794253)) (node (lf 2007219) (lf 9445624759837960749076) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122323) (lf 13087522846) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098981675319574676) (lf 8264916051025648255006) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14295916693) (lf 16577839214) (lf 14295916693) (lf 14295916693)) (node (lf 9372081034554964132026) (lf 8707755018878469062716) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1548445) (lf 878300894926897196) (lf 1548445) (lf 1548445)) (node (lf 33538661785629) (lf 8265042160611307880494) (lf 33538661785629) (lf 33538661785629)) (node (lf 15772459235) (lf 9445669789237164769288) (lf 15772459235) (lf 15772459235)) (lf 141304358969569)) (node (node (lf 31339370061861) (lf 1135023667417153620) (lf 31339370061861) (lf 31339370061861)) (node (lf 17248559293) (lf 135802974158899) (lf 17248559293) (lf 17248559293)) (node (lf 9298240007368016167116) (lf 7674512145478718750734) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3506473))) (node (node (node (lf 1122313) (lf 3539301) (lf 1122313) (lf 1122313)) (node (lf 35737416622121) (lf 131955623329876) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465223) (lf 130849870561316) (lf 5436465223) (lf 5436465223)) (node (lf 8121131061) (lf 891816085010481188) (lf 8121131061) (lf 8121131061))) (node (node (lf 2080579607) (lf 16107044931) (lf 2080579607) (lf 2080579607)) (node (lf 2023615) (lf 9298113868637915480104) (lf 2023615) (lf 2023615)) (node (lf 15101255881) (lf 639585916293333000) (lf 15101255881) (lf 15101255881)) (node (lf 141304224653501) (lf 140750642741316) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10671546511) (lf 1008913530592428078) (lf 10671546511) (lf 10671546511)) (node (lf 139101174472877) (lf 9371954894725486215220) (lf 139101174472877) (lf 139101174472877)) (node (lf 129757741859012) (lf 7674512144379207122956) (lf 129757741859012) (lf 129757741859012)) (lf 9482770506747171569856)) (node (node (lf 7181131811) (lf 1135032463510175844) (lf 7181131811) (lf 7181131811)) (node (lf 55531042054213) (lf 9127223304) (lf 55531042054213) (lf 55531042054213)) (node (lf 110620845065368920025317422) (lf 8707655914397899292686) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3522869)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 33538393350157) (lf 94569274638376) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466154191170060422) (lf 12013633548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 70926084186193) (lf 130851414065166) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1206988891270258692) (lf 3457393) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 132504104607913) (lf 9372026936926361485336) (lf 132504104607913) (lf 132504104607913)) (node (lf 1513262256791076936) (lf 1071960072789655603) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 974951) (lf 1153051255569743908) (lf 974951) (lf 974951))) (node (node (lf 10268893321) (lf 878296495806578716) (lf 10268893321) (lf 10268893321)) (node (lf 12953526425) (lf 8265006130714777223212) (lf 12953526425) (lf 12953526425)) (node (lf 8389402709) (lf 936823494652755976) (lf 8389402709) (lf 8389402709)) (lf 2105473)) (node (node (lf 15235080355) (lf 1026927929907249210) (lf 15235080355) (lf 15235080355)) (node (lf 8523341855) (lf 9298239982621621616704) (lf 8523341855) (lf 8523341855)) (node (lf 8255299691) (lf 7305757406889440149516) (lf 8255299691) (lf 8255299691)) (lf 3260685))) (node (node (node (lf 4630618117) (lf 3293515) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877965025420) (lf 123156845821996) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912455614601) (lf 792714901700608020) (lf 114912455614601) (lf 114912455614601)) (node (lf 1153054011731837136) (lf 7231970434992514236436) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 113261375897743) (lf 3219847) (lf 113261375897743) (lf 113261375897743)) (node (lf 1482805) (lf 8855247889082935050268) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 13959618640) (lf 14698586323) (lf 14698586323)) (node (lf 8523849851) (lf 8781587024572645507120) (lf 8523849851) (lf 8523849851))) (node (node (lf 119857371906194) (lf 878297596123529256) (lf 119857371906194) (lf 119857371906194)) (node (lf 35738222026781) (lf 9150611975841031946284) (lf 35738222026781) (lf 35738222026781)) (node (lf 794705) (lf 107761266884616) (lf 794705) (lf 794705)) (lf 70926889394241)) (node (node (lf 6912598055) (lf 1026930679290298440) (lf 6912598055) (lf 6912598055)) (node (lf 11806492703664705601592) (lf 9372026976508780085344) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 62129722662957) (lf 8781587004781436207116) (lf 62129722662957) (lf 62129722662957)) (lf 3490073))) (node (node (node (lf 2617368583) (lf 3277149) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221903) (lf 139650460008506) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925327) (lf 103358119960612) (lf 1925327) (lf 1925327)) (node (lf 2023603) (lf 129752305074196) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 13087637548) (lf 46732801187861) (lf 46732801187861)) (node (lf 974871) (lf 7379472340983537303592) (lf 974871) (lf 974871)) (node (lf 1098995421161226388) (lf 1071986461673111660) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8658067565) (lf 130854501072956) (lf 8658067565) (lf 8658067565))) (node (node (lf 10537312397) (lf 954870334929666092) (lf 10537312397) (lf 10537312397)) (node (lf 95509714816837451367415836) (lf 9371972905825460846638) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1876069) (lf 8781713103371979554824) (lf 1876069) (lf 1876069)) (lf 141304358772929)) (node (node (lf 10920724719606218145800) (lf 1080981571400237142) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 17248559281) (lf 806221308240166920) (lf 17248559281) (lf 17248559281)) (node (lf 9298226494919463764140) (lf 792711602964299790) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3260715))) (node (node (node (lf 9740205152082650513412) (lf 3457383) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 62126769446957) (lf 136354475212896) (lf 62126769446957) (lf 62126769446957)) (node (lf 647239) (lf 891811144321777712) (lf 647239) (lf 647239)) (node (lf 7852564565) (lf 891820483057057828) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671562903) (lf 16913031292) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361316282518) (lf 9371954888128416448552) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101239497) (lf 78074452492296) (lf 15101239497) (lf 15101239497)) (node (lf 1153060609606975676) (lf 114362497499206) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15100797085) (lf 1135014320159031342) (lf 15100797085) (lf 15100797085)) (node (lf 139100905971869) (lf 7896071256936496496698) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892455) (lf 846753699786424332) (lf 1892455) (lf 1892455)) (lf 3162371)) (node (node (lf 1342130966965354530) (lf 1135033563021803622) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 11953940565910645915652) (lf 1062924286098300936) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132507192058031) (lf 8781496933888400261134) (lf 132507192058031) (lf 132507192058031)) (lf 3473719))))) (node (node (node (node (node (lf 286725) (lf 3309885) (lf 286725) (lf 286725)) (node (lf 3288702989) (lf 1144050657881211000) (lf 3288702989) (lf 3288702989)) (node (lf 8412670172895966150788) (lf 1153019920025387016) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8855513644349823500462) (lf 8781532962685419290638) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 110512261243017) (lf 3244397) (lf 110512261243017) (lf 110512261243017)) (node (lf 11216124835161333678120) (lf 136355548954736) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 7449731087) (lf 12013928496) (lf 7449731087) (lf 7449731087)) (node (lf 16712114389) (lf 13288128548) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429708439) (lf 878300893584719896) (lf 14429708439) (lf 14429708439)) (node (lf 4362543145) (lf 9298275998224501112872) (lf 4362543145) (lf 4362543145)) (node (lf 16711950537) (lf 6493920521460625080328) (lf 16711950537) (lf 16711950537)) (node (lf 8658083951) (lf 130855172161606) (lf 8658083951) (lf 8658083951))) (node (node (lf 15101075613) (lf 954870335466537012) (lf 15101075613) (lf 15101075613)) (node (lf 9298023808194401632412) (lf 9298122885732774887482) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407143297191) (lf 1062926485121433612) (lf 131407143297191) (lf 131407143297191)) (lf 3326211))) (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 109962437656616) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 882803942785318926) (lf 44535120453641) (lf 44535120453641)) (node (lf 13577380161132323012656) (lf 846758097832935444) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 918828892453707908) (lf 3506547) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1080969475564880040) (lf 9297915703657241051164) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8855446076609906966728) (lf 16577495108) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023639) (lf 7305793455477668479024) (lf 2023639) (lf 2023639))) (node (node (lf 101715094446217) (lf 1116999920441557020) (lf 101715094446217) (lf 101715094446217)) (node (lf 9150449853405299277976) (lf 8412616112101741101100) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 191321466372124) (lf 7231916385199915925512) (lf 191321466372124) (lf 191321466372124)) (lf 70927023808625)) (node (node (lf 55528894308389) (lf 1008911876090257472) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 8486529204579442917448) (lf 12819325103) (lf 12819325103)) (node (lf 15906726115) (lf 7674728317161321299980) (lf 15906726115) (lf 15906726115)) (lf 3244303))) (node (node (node (lf 10000343173) (lf 3260753) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060943) (lf 138550008840236) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399305) (lf 891811142442729492) (lf 14027399305) (lf 14027399305)) (node (lf 1007715) (lf 7305793440084505690132) (lf 1007715) (lf 1007715))) (node (node (lf 1220755) (lf 3441023) (lf 1220755) (lf 1220755)) (node (lf 103916265447573) (lf 8412724189696705167388) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704933445) (lf 1153035865829670992) (lf 5704933445) (lf 5704933445)) (node (lf 16980599019) (lf 7305793462074738245692) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537050976269) (lf 1008913530189774888) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 9298276000423524368428) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843409) (lf 108860778528776) (lf 1843409) (lf 1843409)) (lf 116061638510497148659695712)) (node (node (lf 15503515811) (lf 1144024269602144328) (lf 15503515811) (lf 15503515811)) (node (lf 12953575601) (lf 9298240002412830916708) (lf 12953575601) (lf 12953575601)) (node (lf 13429788193594314407980) (lf 8781713105571002810380) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3277151) (lf 13355786375) (lf 13355786375)) (node (lf 1071953480082833550) (lf 138551351017536) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027432133) (lf 114361222430756) (lf 14027432133) (lf 14027432133)) (node (lf 1859763) (lf 882802288551657508) (lf 1859763) (lf 1859763))) (node (node (lf 6641530511650192507012) (lf 13423370312) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515671) (lf 6862972514117985091624) (lf 1515671) (lf 1515671)) (node (lf 14430134471) (lf 6936606350433440595976) (lf 14430134471) (lf 14430134471)) (node (lf 8389500989) (lf 9445624786226239815748) (lf 8389500989) (lf 8389500989))) (node (node (lf 2080563215) (lf 1035935128222482476) (lf 2080563215) (lf 2080563215)) (node (lf 139100906021045) (lf 8855274923874838855732) (lf 139100906021045) (lf 139100906021045)) (node (lf 13134604257418382426180) (lf 7231763265011608305676) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 141304224686273)) (node (node (lf 96768366002312) (lf 1080987068958376032) (lf 96768366002312) (lf 96768366002312)) (node (lf 680003) (lf 846751500763291656) (lf 680003) (lf 680003)) (node (lf 69826572574823) (lf 9529753614) (lf 69826572574823) (lf 69826572574823)) (lf 3178801)))) (node (node (node (node (lf 548871) (lf 3408193) (lf 548871) (lf 548871)) (node (lf 7315234853) (lf 94568469331996) (lf 7315234853) (lf 7315234853)) (node (lf 98530627489893313900199942) (lf 806241099718197260) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974385) (lf 8707754993589701623822) (lf 1974385) (lf 1974385))) (node (node (lf 7379454317793297612932) (lf 3211631) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132503030849709) (lf 139654620758136) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714439) (lf 1062946277069520944) (lf 16040714439) (lf 16040714439)) (node (lf 16980549813) (lf 1062963868517138468) (lf 16980549813) (lf 16980549813))) (node (node (lf 31337759285257) (lf 1008913529116033048) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639529) (lf 6862999537914772619308) (lf 8120639529) (lf 8120639529)) (node (lf 1008923978503880856) (lf 81372987424776) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304358887615) (lf 130855843250256) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123158188507292) (lf 1080971125033140276) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592303) (lf 8855337980866691924032) (lf 4362592303) (lf 4362592303)) (node (lf 1108016365720617126) (lf 7305703363693911605260) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178761))) (node (node (node (lf 1089541) (lf 3424585) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 136350717116456) (lf 130304007577741) (lf 130304007577741)) (node (lf 1477220814650114056) (lf 1112503466699915278) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 141303419363537) (lf 1071938082556903444) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1216014783430647814) (lf 3408249) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 483379) (lf 7822194192156302082076) (lf 483379) (lf 483379)) (node (lf 1080987069898670280) (lf 13289021510) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1693419988264583224) (lf 8781532981377116962864) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1253513) (lf 900827138461597726) (lf 1253513) (lf 1253513)) (node (lf 138001528627387) (lf 9371909854331165917228) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510272543) (lf 8707655911099364409352) (lf 6510272543) (lf 6510272543)) (lf 70927023743041)) (node (node (lf 88255274378863047984037892) (lf 1080971125838446656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 9372026963314640552008) (lf 17114325167) (lf 17114325167)) (node (lf 1941613) (lf 9445615748240659480588) (lf 1941613) (lf 1941613)) (lf 3391763))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 105565196386356) (lf 7449600047) (lf 7449600047)) (node (lf 181426532761666) (lf 9932529684) (lf 181426532761666) (lf 181426532761666)) (node (lf 2056437) (lf 9445615752638705991700) (lf 2056437) (lf 2056437))) (node (node (lf 29138736029715) (lf 13087473688) (lf 29138736029715) (lf 29138736029715)) (node (lf 1098981675520925874) (lf 9372062967922403770396) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 7852433429) (lf 16577822828) (lf 7852433429) (lf 7852433429)) (node (lf 17114816731) (lf 9445615774628938547260) (lf 17114816731) (lf 17114816731))) (node (node (lf 1279055281468375052) (lf 1116999921246863400) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 35738221912093) (lf 8412580084404233699374) (lf 35738221912093) (lf 35738221912093)) (node (lf 7181475939) (lf 114358336749576) (lf 7181475939) (lf 7181475939)) (lf 141304359002337)) (node (node (lf 26940786663461) (lf 1035944475614822484) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197728441) (lf 9372081028500401651824) (lf 141300197728441) (lf 141300197728441)) (node (lf 132507057823917) (lf 6936642382528994508814) (lf 132507057823917) (lf 132507057823917)) (lf 3408169))) (node (node (node (lf 13355901063) (lf 3375461) (lf 13355901063) (lf 13355901063)) (node (lf 1450033) (lf 131954818023496) (lf 1450033) (lf 1450033)) (node (lf 13758931085) (lf 974884) (lf 13758931085) (lf 13758931085)) (node (lf 8389599349) (lf 1062946276330831908) (lf 8389599349) (lf 8389599349))) (node (node (lf 7822230220957683957892) (lf 15033983072) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466519) (lf 8412616109902717845544) (lf 1466519) (lf 1466519)) (node (lf 14430150857) (lf 76974940848136) (lf 14430150857) (lf 14430150857)) (node (lf 139105067180221) (lf 9445669822222513602628) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1564831) (lf 878307492130979886) (lf 1564831) (lf 1564831)) (node (lf 106115557138589) (lf 9371810779537410097204) (lf 106115557138589) (lf 106115557138589)) (node (lf 134706081079493) (lf 8781289767206029213708) (lf 134706081079493) (lf 134706081079493)) (lf 141303419248833)) (node (node (lf 7181033517) (lf 1035953271707844708) (lf 7181033517) (lf 7181033517)) (node (lf 1728707) (lf 891811141637423112) (lf 1728707) (lf 1728707)) (node (lf 61030076833839) (lf 7305703364793423233038) (lf 61030076833839) (lf 61030076833839)) (lf 3391797)))) (node (node (node (node (lf 9518817198302440767492) (lf 3522881) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 33538393350181) (lf 131951865233436) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486466157489772093634) (lf 882782500765073420) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 70926084202577) (lf 8707800029585975410702) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 147336437276676) (lf 3342703) (lf 147336437276676) (lf 147336437276676)) (node (lf 106114751766697) (lf 8412616101106624823320) (lf 106114751766697) (lf 106114751766697)) (node (lf 1712209) (lf 891816085010481203) (lf 1712209) (lf 1712209)) (node (lf 9298276040562678857908) (lf 15972810788) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1261038683667218440) (lf 1135014318682636312) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12416622745) (lf 9371756731943835041836) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867118911640) (lf 792708304429416456) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1153061709118619838) (lf 140753327095916) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 303139) (lf 878307492936286266) (lf 303139) (lf 303139)) (node (lf 4228341791) (lf 9371954901322555981888) (lf 4228341791) (lf 4228341791)) (node (lf 8255283307) (lf 8781442889593360089100) (lf 8255283307) (lf 8255283307)) (lf 3178765))) (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 129754184654988) (lf 102266124582956) (lf 129754184654988) (lf 129754184654988)) (node (lf 13490512069) (lf 1153057303823384590) (lf 13490512069) (lf 13490512069)) (node (lf 141303419347121) (lf 96766955749396) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 95668115988614) (lf 3506553) (lf 95668115988614) (lf 95668115988614)) (node (lf 1532083) (lf 6862999529118679597084) (lf 1532083) (lf 1532083)) (node (lf 5704933395) (lf 1153057307581481030) (lf 5704933395) (lf 5704933395)) (node (lf 17249018041) (lf 8781541988576371720240) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698143901) (lf 1144021518340046878) (lf 14698143901) (lf 14698143901)) (node (lf 1548349) (lf 9371954890327439704108) (lf 1548349) (lf 1548349)) (node (lf 1576312651909808158) (lf 103363220307976) (lf 1576312651909808158) (lf 1576312651909808158)) (lf 70926889590849)) (node (node (lf 3154452519) (lf 954873085252239432) (lf 3154452519) (lf 3154452519)) (node (lf 70922862567473) (lf 9372026971011221946454) (lf 70922862567473) (lf 70922862567473)) (node (lf 68726792478821) (lf 8781541968785162420236) (lf 68726792478821) (lf 68726792478821)) (lf 3408153))) (node (node (node (lf 1543577607) (lf 3178845) (lf 1543577607) (lf 1543577607)) (node (lf 131403519221927) (lf 139650057355316) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925325) (lf 1153002877057654804) (lf 1925325) (lf 1925325)) (node (lf 2056439) (lf 114359142055956) (lf 2056439) (lf 2056439))) (node (node (lf 29139004497941) (lf 11274838056) (lf 29139004497941) (lf 29139004497941)) (node (lf 516153) (lf 9371720695450234617886) (lf 516153) (lf 516153)) (node (lf 16443416773) (lf 17180917811) (lf 16443416773) (lf 16443416773)) (node (lf 2072701) (lf 8781541995173441486908) (lf 2072701) (lf 2072701))) (node (node (lf 10537312397) (lf 878304193461829676) (lf 10537312397) (lf 10537312397)) (node (lf 68723570810925) (lf 8412616113201252728878) (lf 68723570810925) (lf 68723570810925)) (node (lf 15369789603) (lf 129751499767816) (lf 15369789603) (lf 15369789603)) (lf 141304358969537)) (node (node (lf 26940786647049) (lf 1144030866671910996) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953526449) (lf 2023475) (lf 12953526449) (lf 12953526449)) (node (lf 9298240007368016167084) (lf 81373390077966) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162411))) (node (node (node (lf 40134926082057) (lf 3359079) (lf 40134926082057) (lf 40134926082057)) (node (lf 62125695688745) (lf 125359358771296) (lf 62125695688745) (lf 62125695688745)) (node (lf 663631) (lf 140754065293348) (lf 663631) (lf 663631)) (node (lf 8389566565) (lf 12616957988) (lf 8389566565) (lf 8389566565))) (node (node (lf 5838675991) (lf 16107724912) (lf 5838675991) (lf 5838675991)) (node (lf 1368215) (lf 8855446054063609479208) (lf 1368215) (lf 1368215)) (node (lf 16711950551) (lf 6493893499862860808200) (lf 16711950551) (lf 16711950551)) (node (lf 139104664527037) (lf 8781713136357328388164) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12819095695) (lf 1026927929101942830) (lf 12819095695) (lf 12819095695)) (node (lf 139101174472861) (lf 8855464075059188760628) (lf 139101174472861) (lf 139101174472861)) (node (lf 134155788370116) (lf 81373255860236) (lf 134155788370116) (lf 134155788370116)) (lf 9482770506746634698944)) (node (node (lf 1342104577880981538) (lf 1144039662764933220) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 11953940565910847266882) (lf 12013600776) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 110621361578709332567638062) (lf 8781442890692871716878) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 59927477755949) (lf 95668786282536) (lf 59927477755949) (lf 59927477755949)) (node (lf 8486466157489704943750) (lf 9396215820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 70926084186161) (lf 140747018862606) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 94568470126724) (lf 3482023) (lf 94568470126724) (lf 94568470126724)) (node (lf 864788446912544936) (lf 6346436651858344083484) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1513271052884099144) (lf 1071960073394044988) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 974935) (lf 1153052355081388068) (lf 974935) (lf 974935))) (node (node (lf 1253527) (lf 810733699330375708) (lf 1253527) (lf 1253527)) (node (lf 16711688377) (lf 8412580083304722071596) (lf 16711688377) (lf 16711688377)) (node (lf 6510256157) (lf 9127100424) (lf 6510256157) (lf 6510256157)) (lf 70927023841401)) (node (node (lf 124256760676515) (lf 1080971125435793466) (lf 124256760676515) (lf 124256760676515)) (node (lf 12953575611) (lf 9372026958916594040896) (lf 12953575611) (lf 12953575611)) (node (lf 909419) (lf 103363488743436) (lf 909419) (lf 909419)) (lf 3293453))) (node (node (node (lf 2483200005) (lf 3342667) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 125355869110316) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 792714906264010772) (lf 13490512009) (lf 13490512009)) (node (lf 1153054011731837104) (lf 7305757411287486660628) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 927837191354310790) (lf 3375485) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 33538661720085) (lf 9297969746852769595420) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698602707) (lf 16577593424) (lf 14698602707) (lf 14698602707)) (node (lf 8389615723) (lf 129754184122416) (lf 8389615723) (lf 8389615723))) (node (node (lf 119859250970780) (lf 878300894658461736) (lf 119859250970780) (lf 119859250970780)) (node (lf 68723839311931) (lf 9371972904725949218860) (lf 68723839311931) (lf 68723839311931)) (node (lf 1056865) (lf 8707745983091911983112) (lf 1056865) (lf 1056865)) (lf 70926621089889)) (node (node (lf 11342766243) (lf 1035937878545055816) (lf 11342766243) (lf 11342766243)) (node (lf 11806492703664705601584) (lf 9298276029010826690656) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 68727060930605) (lf 9445669791436188024844) (lf 68727060930605) (lf 68727060930605)) (lf 3522841))) (node (node (node (lf 4764852231) (lf 3293533) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 109964048269376) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794243) (lf 103366105989156) (lf 1794243) (lf 1794243)) (node (lf 2056419) (lf 130851816718356) (lf 2056419) (lf 2056419))) (node (node (lf 83418980732527781374738436) (lf 13087653934) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730989123072213014) (lf 8412490009113151242280) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1761367) (lf 5239505895649074839560) (lf 1761367) (lf 1761367)) (node (lf 70926889492541) (lf 140750105870396) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12684861589) (lf 963877534184423468) (lf 12684861589) (lf 12684861589)) (node (lf 95509714830349899516968988) (lf 9372026949020989390894) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 55531981545509) (lf 9445795890026731372552) (lf 55531981545509) (lf 55531981545509)) (lf 141304224751857)) (node (node (lf 97318121824393) (lf 1135024766928781398) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595545776) (lf 806222407751811080) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9298240007367613317292) (lf 846754799298052110) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3309867))) (node (node (node (lf 9740205152083657170950) (lf 3506535) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 62126769446953) (lf 138553498501216) (lf 62126769446953) (lf 62126769446953)) (node (lf 7449731143) (lf 891809491229130800) (lf 7449731143) (lf 7449731143)) (node (lf 7852564533) (lf 936856480001851428) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429659287) (lf 17047249022) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 8855464068462118993960) (lf 1515577) (lf 1515577)) (node (lf 16711950549) (lf 8707502788712033533960) (lf 16711950549) (lf 16711950549)) (node (lf 1153060609606910140) (lf 8707800060372300988486) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12953313433) (lf 1144009971319988270) (lf 12953313433) (lf 12953313433)) (node (lf 139100905906333) (lf 8265006138411358617658) (lf 139100905906333) (lf 139100905906333)) (node (lf 13208400242012121219110) (lf 882782497342259212) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3195139)) (node (node (lf 1342130966965370914) (lf 1117024662070427760) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8412670172896167502018) (lf 1062924286836965384) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140203907735727) (lf 7305793436785970806798) (lf 140203907735727) (lf 140203907735727)) (lf 3506487))))) (node (node (node (node (node (lf 548869) (lf 3326269) (lf 548869) (lf 548869)) (node (lf 7315267629) (lf 1144052856904466556) (lf 7315267629) (lf 7315267629)) (node (lf 1630279) (lf 1153057303420731400) (lf 1630279) (lf 1630279)) (node (lf 9372026984762365821102) (lf 9445615749340171108366) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 756688309476966532) (lf 3260781) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11216124835161333661736) (lf 138554572243056) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14027448519) (lf 11812134960) (lf 14027448519) (lf 14027448519)) (node (lf 16712114357) (lf 1062958370958917668) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642887) (lf 878307490654584856) (lf 14429642887) (lf 14429642887)) (node (lf 4362543129) (lf 9372080988917983051816) (lf 4362543129) (lf 4362543129)) (node (lf 15101141145) (lf 6936642379230459625480) (lf 15101141145) (lf 15101141145)) (node (lf 115457138711704186634747966) (lf 140750776959046) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 105563720745112) (lf 1008905279020490804) (lf 105563720745112) (lf 105563720745112)) (node (lf 9298010295745849426076) (lf 9298194943326812946490) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1108016365720846534) (lf 1071933684510392332) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3514795))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 59927477723149) (lf 123156577386536) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535120437257) (lf 936826793187762190) (lf 44535120437257) (lf 44535120437257)) (node (lf 141303419363565) (lf 882786895388770324) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1171471) (lf 3539315) (lf 1171471) (lf 1171471)) (node (lf 1080969475564863656) (lf 6641602571436743295004) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1008921229322191048) (lf 1071964475467087940) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2039929) (lf 7674728336952530599984) (lf 2039929) (lf 2039929))) (node (node (lf 10268876937) (lf 1134992876326379548) (lf 10268876937) (lf 10268876937)) (node (lf 1531963) (lf 8265096202707324796972) (lf 1531963) (lf 1531963)) (node (lf 191323345518620) (lf 7305703361494888349704) (lf 191323345518620) (lf 191323345518620)) (lf 70927023808609)) (node (node (lf 55528894341157) (lf 1008913531800387648) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325087) (lf 9150611991234194735176) (lf 12819325087) (lf 12819325087)) (node (lf 16846266603) (lf 107761535320076) (lf 16846266603) (lf 16846266603)) (lf 3293455))) (node (node (node (lf 13221568645) (lf 3293521) (lf 13221568645) (lf 13221568645)) (node (lf 3154436111) (lf 139649520484396) (lf 3154436111) (lf 3154436111)) (node (lf 936859236700815496) (lf 936830091722645524) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 679987) (lf 7674728321559367811092) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 3211649) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 8855464061865049227292) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704933397) (lf 15838576691) (lf 5704933397) (lf 5704933397)) (node (lf 16980599003) (lf 107764756545596) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946329101) (lf 1026927928699289640) (lf 1946329101) (lf 1946329101)) (node (lf 35738221977645) (lf 9372062976718496792620) (lf 35738221977645) (lf 35738221977645)) (node (lf 2105569) (lf 8707754990291166740488) (lf 2105569) (lf 2105569)) (lf 116061638510497148122693696)) (node (node (lf 15503581351) (lf 963886881576763476) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744817) (lf 9372026978707803340900) (lf 141300197744817) (lf 141300197744817)) (node (lf 13429788191944845590572) (lf 9445795892225754628108) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3318163) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176731410574) (lf 139650862661696) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15906513101) (lf 135803645329444) (lf 15906513101) (lf 15906513101)) (node (lf 1728691) (lf 891809487940616228) (lf 1728691) (lf 1728691))) (node (node (lf 7822122132367603810436) (lf 14228676692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2023609) (lf 7379508369780556333096) (lf 2023609) (lf 2023609)) (node (lf 14430036119) (lf 7231754255613330292744) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792889672658419772) (lf 114362363281476) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4228112399) (lf 1116999921515298860) (lf 4228112399) (lf 4228112399)) (node (lf 103916399599773) (lf 9371783757939645825076) (lf 103916399599773) (lf 103916399599773)) (node (lf 13134604257418382426148) (lf 7305550241306580729868) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 141304224555201)) (node (node (lf 101166412513416) (lf 1117015865977405536) (lf 101166412513416) (lf 101166412513416)) (node (lf 811075) (lf 882780298319126536) (lf 811075) (lf 811075)) (node (lf 62129856897071) (lf 1071934784022020110) (lf 62129856897071) (lf 62129856897071)) (lf 3211569)))) (node (node (node (node (lf 286739) (lf 3440961) (lf 286739) (lf 286739)) (node (lf 4094009357) (lf 95667980976156) (lf 4094009357) (lf 4094009357)) (node (lf 98531217785703672605851654) (lf 792710508217499660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 70926084202605) (lf 8781541969884674048014) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 900812294652502150) (lf 3260783) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 106114751783081) (lf 139654889193596) (lf 106114751783081) (lf 106114751783081)) (node (lf 13893165199) (lf 1071955129416925232) (lf 13893165199) (lf 13893165199)) (node (lf 16443547861) (lf 1071971067906097188) (lf 16443547861) (lf 16443547861))) (node (node (lf 1261021641035644936) (lf 1026927927625547800) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8120639513) (lf 7084360466799689891884) (lf 8120639513) (lf 8120639513)) (node (lf 1117015867253227672) (lf 8707529810309797806088) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 140204578824383) (lf 140751448047696) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 123158188507288) (lf 1116999922052169780) (lf 123158188507288) (lf 123158188507288)) (node (lf 4362592287) (lf 8855446067257749012544) (lf 4362592287) (lf 4362592287)) (node (lf 9076870067985174806694) (lf 7674638245168773726220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211529))) (node (node (node (lf 872488965) (lf 3457353) (lf 872488965) (lf 872488965)) (node (lf 130304812884109) (lf 138549740404776) (lf 130304812884109) (lf 130304812884109)) (node (lf 1477224663142154248) (lf 9529876494) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 141303419363505) (lf 1153002877057531924) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1216014783430770703) (lf 3424633) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 417827) (lf 8264916049926136627228) (lf 417827) (lf 417827)) (node (lf 1080987069898653896) (lf 13288529990) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1693423836756623416) (lf 7674737344151785357360) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1515673) (lf 1008913529518686238) (lf 1515673) (lf 1515673)) (node (lf 16845873339) (lf 8412724198492798189612) (lf 16845873339) (lf 16845873339)) (node (lf 8523620383) (lf 8781442887394336833544) (lf 8523620383) (lf 8523620383)) (lf 70927023611969)) (node (node (lf 88255274414891845003001860) (lf 1116999922857476160) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325151) (lf 8412724220483030745172) (lf 17114325151) (lf 17114325151)) (node (lf 62129722712165) (lf 7674737324360576057356) (lf 62129722712165) (lf 62129722712165)) (lf 3490067))) (node (node (node (lf 882786900221427845) (lf 3490133) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 7449468943) (lf 123157382692916) (lf 7449468943) (lf 7449468943)) (node (lf 1695949) (lf 12013699092) (lf 1695949) (lf 1695949)) (node (lf 2007267) (lf 108861583835156) (lf 2007267) (lf 2007267))) (node (node (lf 46730922074131) (lf 10469531676) (lf 46730922074131) (lf 46730922074131)) (node (lf 9002857885867424759956) (lf 9372080982320913285148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308434414017740820) (lf 15972810803) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114816699) (lf 7674737350748855124028) (lf 17114816699) (lf 17114816699))) (node (node (lf 1286293) (lf 1135014319756378152) (lf 1286293) (lf 1286293)) (node (lf 68723839311917) (lf 8855301942174068244526) (lf 68723839311917) (lf 68723839311917)) (node (lf 7181492323) (lf 8707800026287440527368) (lf 7181492323) (lf 7181492323)) (lf 141304359002305)) (node (node (lf 22542605918217) (lf 1080980471888609364) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559217) (lf 9372081032898448162936) (lf 12953559217) (lf 12953559217)) (node (lf 139104396091565) (lf 7231790287708884205582) (lf 139104396091565) (lf 139104396091565)) (lf 3424553))) (node (node (node (lf 13356032135) (lf 3391845) (lf 13356032135) (lf 13356032135)) (node (lf 26941189365801) (lf 138551887888456) (lf 26941189365801) (lf 26941189365801)) (node (lf 15906480269) (lf 2023460) (lf 15906480269) (lf 15906480269)) (node (lf 8121131109) (lf 1071953475719790628) (lf 8121131109) (lf 8121131109))) (node (node (lf 7822230220957885309060) (lf 15302418532) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564839) (lf 8855337967672552390696) (lf 1564839) (lf 1564839)) (node (lf 16711868629) (lf 8781280757807751200776) (lf 16711868629) (lf 16711868629)) (node (lf 141304224719085) (lf 129755526299716) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10671546511) (lf 900827139535339566) (lf 10671546511) (lf 10671546511)) (node (lf 139101174472885) (lf 8412616116499787612212) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099008066820260036) (lf 6493920523659648335884) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 9482770506747171700960)) (node (node (lf 7181033507) (lf 1080989267981631588) (lf 7181033507) (lf 7181033507)) (node (lf 1859779) (lf 1112497968739041288) (lf 1859779) (lf 1859779)) (node (lf 69826438291503) (lf 7674638246268285353998) (lf 69826438291503) (lf 69826438291503)) (lf 3473717)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 138548935098396) (lf 26941055082509) (lf 26941055082509)) (node (lf 7896134315035445444742) (lf 891811141905858572) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 70926084202545) (lf 8781587005880947834894) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 147337511018500) (lf 3375473) (lf 147337511018500) (lf 147337511018500)) (node (lf 132503030833321) (lf 8855446045267516456984) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192777) (lf 12616958003) (lf 62128917192777) (lf 62128917192777)) (node (lf 991351) (lf 17180917796) (lf 991351) (lf 991351))) (node (node (lf 1261038683667202056) (lf 1144021517937393688) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 16711622837) (lf 7084387488397454164012) (lf 16711622837) (lf 16711622837)) (node (lf 1794259) (lf 846751500763168776) (lf 1794259) (lf 1794259)) (node (lf 1153061708850118846) (lf 140753461313646) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 319523) (lf 900827140340645946) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 9298194946625347829824) (lf 4228243487) (lf 4228243487)) (node (lf 893035) (lf 9445525676248111906828) (lf 893035) (lf 893035)) (lf 3195149))) (node (node (node (lf 1409392645) (lf 3244363) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877965025420) (lf 105564659515436) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 110514274869385) (lf 81367283302420) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057660081) (lf 8707655917696434176020) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 113260302033030) (lf 3539321) (lf 113260302033030) (lf 113260302033030)) (node (lf 1466531) (lf 7084360458003596869660) (lf 1466531) (lf 1466531)) (node (lf 12470386349580669698066) (lf 13959299123) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 1153058410315284664) (lf 114361021104176) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698373277) (lf 878296496611885096) (lf 14698373277) (lf 14698373277)) (node (lf 35738222026805) (lf 8486529189186280128556) (lf 35738222026805) (lf 35738222026805)) (node (lf 1576329145255313438) (lf 8781496930589865377800) (lf 1576329145255313438) (lf 1576329145255313438)) (lf 70926889525345)) (node (node (lf 6912548903) (lf 963880284506996808) (lf 6912548903) (lf 6912548903)) (node (lf 11806208975238779568176) (lf 9150666047623862812768) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 59930565189677) (lf 114358605185036) (lf 59930565189677) (lf 59930565189677)) (lf 3424537))) (node (node (node (lf 4764803079) (lf 3195229) (lf 4764803079) (lf 4764803079)) (node (lf 105015240155279) (lf 126456320278586) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695939) (lf 98418102239268) (lf 1695939) (lf 1695939)) (node (lf 2023651) (lf 8707800032884510294036) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 13087604776) (lf 46731190542357) (lf 46731190542357)) (node (lf 466967) (lf 6420241649148895789096) (lf 466967) (lf 466967)) (node (lf 14295802005) (lf 17181335680) (lf 14295802005) (lf 14295802005)) (node (lf 8389615725) (lf 114361826410556) (lf 8389615725) (lf 8389615725))) (node (node (lf 12684861589) (lf 878307491996762156) (lf 12684861589) (lf 12684861589)) (node (lf 68723570745373) (lf 8855446057362144362542) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504007331) (lf 130851011411976) (lf 15504007331) (lf 15504007331)) (lf 141304358904033)) (node (node (lf 31338833158153) (lf 1008923977362178134) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197695665) (lf 1466487) (lf 141300197695665) (lf 141300197695665)) (node (lf 8855504637150434525356) (lf 8781316789903305113614) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3195179))) (node (node (node (lf 9740061028098481635332) (lf 3408231) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62126769446959) (lf 126458870415456) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449747535) (lf 846773490995847216) (lf 7449747535) (lf 7449747535)) (node (lf 8389566549) (lf 1062952873400696868) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838659603) (lf 16644595832) (lf 5838659603) (lf 5838659603)) (node (lf 2023591) (lf 9150593959243499175976) (lf 2023591) (lf 2023591)) (node (lf 16711868617) (lf 6936615357632695353352) (lf 16711868617) (lf 16711868617)) (node (lf 1153060609606975724) (lf 9445795923012080205892) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10671595673) (lf 1080971124630487086) (lf 10671595673) (lf 10671595673)) (node (lf 103915996946589) (lf 9298239976024551850036) (lf 103915996946589) (lf 103915996946589)) (node (lf 1099008066820260036) (lf 8781316788803793485836) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 9482770504547611443392)) (node (node (lf 1342130966160048162) (lf 1080990367493259366) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 11953868501719538221060) (lf 9127780360) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 110621361578709332299202606) (lf 7231970431693979353102) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3408183)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 59926672416781) (lf 98967321215016) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 16577036300) (lf 1646665) (lf 1646665)) (node (lf 62129722499121) (lf 8781713106670514438158) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 112160656171140) (lf 3359091) (lf 112160656171140) (lf 112160656171140)) (node (lf 8855301943827497320616) (lf 7822176177757792567324) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1513271053890756686) (lf 891820490371940420) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2040055) (lf 7231970450385677025328) (lf 2040055) (lf 2040055))) (node (node (lf 10268876937) (lf 963877533110681628) (lf 10268876937) (lf 10268876937)) (node (lf 12416524441) (lf 9150449846254446313516) (lf 12416524441) (lf 12416524441)) (node (lf 8389402653) (lf 1062924286098178056) (lf 8389402653) (lf 8389402653)) (lf 70927023841393)) (node (node (lf 55528088969251) (lf 900827140743299136) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575599) (lf 9298276011418640646208) (lf 12953575599) (lf 12953575599)) (node (lf 876643) (lf 8707709956493916209164) (lf 876643) (lf 876643)) (lf 3326221))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 3288719375) (lf 126455380754476) (lf 3288719375) (lf 3288719375)) (node (lf 14027399365) (lf 846758097833058324) (lf 14027399365) (lf 14027399365)) (node (lf 1085498367919390896) (lf 103364025614356) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 7084387479601361141788) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1062963873282097232) (lf 14430134419) (lf 14430134419)) (node (lf 8389615675) (lf 130853695766576) (lf 8389615675) (lf 8389615675))) (node (node (lf 119859250954386) (lf 878307491728326696) (lf 119859250954386) (lf 119859250954386)) (node (lf 33539064504365) (lf 9150666019036560490540) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838161) (lf 8781532959386884407304) (lf 8657838161) (lf 8657838161)) (lf 70926621089857)) (node (node (lf 11745435815) (lf 1080973874818842696) (lf 11745435815) (lf 11745435815)) (node (lf 11806492703664705568816) (lf 9372063005305799114848) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 68726792429613) (lf 129751768203276) (lf 68726792429613) (lf 68726792429613)) (lf 3490077))) (node (node (node (lf 9597689991) (lf 3342685) (lf 9597689991) (lf 9597689991)) (node (lf 131404458745999) (lf 123158187999296) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925315) (lf 107764152565796) (lf 1925315) (lf 1925315)) (node (lf 2056403) (lf 140747421515796) (lf 2056403) (lf 2056403))) (node (node (lf 83418980840616371454885892) (lf 13087703092) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515699) (lf 8855211866882985787432) (lf 1515699) (lf 1515699)) (node (lf 5839151175) (lf 5460866824533992112136) (lf 5839151175) (lf 5839151175)) (node (lf 8658067517) (lf 7674737355146901635140) (lf 8658067517) (lf 8658067517))) (node (node (lf 12684861581) (lf 1008900880973979692) (lf 12684861581) (lf 12684861581)) (node (lf 106115557187765) (lf 7084387492795500675124) (lf 106115557187765) (lf 106115557187765)) (node (lf 64328745918533) (lf 9445804897225986129928) (lf 64328745918533) (lf 64328745918533)) (lf 141304224751841)) (node (node (lf 101716705222793) (lf 1144031966183538774) (lf 101716705222793) (lf 101716705222793)) (node (lf 1597507) (lf 806225706286743560) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 882783596853886990) (lf 1957999) (lf 1957999)) (lf 3326251))) (node (node (node (lf 9740205152083657170948) (lf 3539303) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11215908654132681343016) (lf 139653010145376) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5302181903) (lf 936845484885434416) (lf 5302181903) (lf 5302181903)) (node (lf 7852433461) (lf 13153894436) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546515) (lf 878287699444989976) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 9150666016837537234984) (lf 4362543157) (lf 4362543157)) (node (lf 16711852233) (lf 8781289765007005958152) (lf 16711852233) (lf 16711852233)) (node (lf 1139548161054703804) (lf 8781587036667273412678) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15100797081) (lf 878304193998700596) (lf 15100797081) (lf 15100797081)) (node (lf 7084401006900703232156) (lf 9371810782835944980538) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13208400238163494748198) (lf 891789696731217932) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3227907)) (node (node (lf 1417261) (lf 1135039060579942512) (lf 1417261) (lf 1417261)) (node (lf 7822338331541218279556) (lf 1112518859460280328) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140203773452463) (lf 7674728318260832927758) (lf 140203773452463) (lf 140203773452463)) (lf 3522871))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 4094009381) (lf 123155503644696) (lf 4094009381) (lf 4094009381)) (node (lf 56630687899719) (lf 98415686221836) (lf 56630687899719) (lf 56630687899719)) (node (lf 9372026984762097385646) (lf 7674737325460087685134) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 900803497552822404) (lf 3309933) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318524526761) (lf 139654083887216) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040730831) (lf 16577331248) (lf 16040730831) (lf 16040730831)) (node (lf 16980549861) (lf 1071965570347876388) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 900827138058944536) (lf 1253401) (lf 1253401)) (node (lf 8120705081) (lf 7379481350381815316524) (lf 8120705081) (lf 8120705081)) (node (lf 16711950489) (lf 7231790284410349322248) (lf 16711950489) (lf 16711950489)) (node (lf 141304358985967) (lf 8781713137456840015942) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123155906789528) (lf 1008913530995081268) (lf 123155906789528) (lf 123155906789528)) (node (lf 9298023808193998979228) (lf 9298239979323086733370) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1108016365720846502) (lf 6936768482219049484300) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3547567))) (node (node (node (lf 1597603) (lf 3227975) (lf 1597603) (lf 1597603)) (node (lf 103915728511117) (lf 125355600674856) (lf 103915728511117) (lf 103915728511117)) (node (lf 1477224663142154308) (lf 936847138313863182) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 132507192107217) (lf 936830091722522644) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1215997190170861574) (lf 3252619) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466419) (lf 6862963500321660567580) (lf 1466419) (lf 1466419)) (node (lf 1080978823360118984) (lf 936857586157355078) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1693423836756623476) (lf 107763951239216) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12416393365) (lf 1144021518205829148) (lf 12416393365) (lf 12416393365)) (node (lf 11585104751533025091634) (lf 9298113870836938735660) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 191323345420316) (lf 7674638242969750470664) (lf 191323345420316) (lf 191323345420316)) (lf 70927023808577)) (node (node (lf 88253503491431971867082756) (lf 1026927930309902400) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325179) (lf 9371972920119112007752) (lf 17114325179) (lf 17114325179)) (node (lf 16040943843) (lf 8707745985290935238668) (lf 16040943843) (lf 16040943843)) (lf 3326223))) (node (node (node (lf 10000375941) (lf 3342673) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 102266258800686) (lf 7449468967) (lf 7449468967)) (node (lf 647235) (lf 936847138716516372) (lf 647235) (lf 647235)) (node (lf 111830139851395718072385586) (lf 107762072190996) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237139) (lf 3277185) (lf 1237139) (lf 1237139)) (node (lf 134702859460757) (lf 9298239962830412316700) (lf 134702859460757) (lf 134702859460757)) (node (lf 7852433477) (lf 15839158380) (lf 7852433477) (lf 7852433477)) (node (lf 16980598971) (lf 8707746011679214305340) (lf 16980598971) (lf 16980598971))) (node (node (lf 4093878293) (lf 1035935127954047016) (lf 4093878293) (lf 4093878293)) (node (lf 35738221977629) (lf 9372080991117006307372) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821457) (lf 8781541966586139164680) (lf 17248821457) (lf 17248821457)) (lf 141304359002361)) (node (node (lf 15503515783) (lf 1008922877850550356) (lf 15503515783) (lf 15503515783)) (node (lf 17248559295) (lf 9298276037806919712880) (lf 17248559295) (lf 17248559295)) (node (lf 13429788193594314358828) (lf 666610812592488462) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3342687) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715618958) (lf 123158724870216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432077) (lf 417828) (lf 14027432077) (lf 14027432077)) (node (lf 9224480056518695862450) (lf 936845484885409828) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822230220957885309074) (lf 14362894422) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564851) (lf 8855301938875533361192) (lf 1564851) (lf 1564851)) (node (lf 1108003719927611542) (lf 7305541231908302716936) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224768237) (lf 8707800059272789360708) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1302679) (lf 1135014320024813612) (lf 1302679) (lf 1302679)) (node (lf 139100906021037) (lf 8265006135112823734324) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134604253569890156580) (lf 7674485122781442850828) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 141303956250849)) (node (node (lf 828759099802173576) (lf 1135030264486920288) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1614019) (lf 882803942382665736) (lf 1614019) (lf 1614019)) (node (lf 69826572574767) (lf 1152999578522648590) (lf 69826572574767) (lf 69826572574767)) (lf 3309873)))) (node (node (node (node (lf 548883) (lf 3473729) (lf 548883) (lf 548883)) (node (lf 7315365933) (lf 98966515908636) (lf 7315365933) (lf 7315365933)) (node (lf 98531217821735768159698950) (lf 882782497342382092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856946257) (lf 9445624756539425865742) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 900812294652502148) (lf 3285391) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 132503030849705) (lf 8855211858086892765208) (lf 132503030849705) (lf 132503030849705)) (node (lf 16040714383) (lf 1071953476324278320) (lf 16040714383) (lf 16040714383)) (node (lf 16443547829) (lf 1153035862406725668) (lf 16443547829) (lf 16443547829))) (node (node (lf 1261038683667218452) (lf 1080971123154092056) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953526453) (lf 8855247897879028072492) (lf 12953526453) (lf 12953526453)) (node (lf 1117010369560772760) (lf 8781316786604770230280) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1153061709118619886) (lf 8781713142954398154832) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 123158188490904) (lf 1135014320561684532) (lf 123158188490904) (lf 123158188490904)) (node (lf 8523358271) (lf 9150593972437638709312) (lf 8523358271) (lf 8523358271)) (node (lf 1925227) (lf 96766418878476) (lf 1925227) (lf 1925227)) (lf 3227913))) (node (node (node (lf 1409359877) (lf 3539273) (lf 1409359877) (lf 1409359877)) (node (lf 103365905588364) (lf 95669054717996) (lf 103365905588364) (lf 103365905588364)) (node (lf 1477224663142137864) (lf 12013649934) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 132507191877809) (lf 7231916391796985692180) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9961593105864873598982) (lf 3449251) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 417811) (lf 8855211860285916020764) (lf 417811) (lf 417811)) (node (lf 1728595) (lf 16577511494) (lf 1728595) (lf 1728595)) (node (lf 17249018101) (lf 108863462883376) (lf 17249018101) (lf 17249018101))) (node (node (lf 12416393353) (lf 1026927928028200990) (lf 12416393353) (lf 12416393353)) (node (lf 16845889723) (lf 8855446056262632734764) (lf 16845889723) (lf 16845889723)) (node (lf 8523538463) (lf 7231970428395444469768) (lf 8523538463) (lf 8523538463)) (lf 70926889590897)) (node (node (lf 88255274414894044026257412) (lf 1135014321366990912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9371810785588751483038) (lf 9298185950421209350228) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 68727060930667) (lf 108861046964236) (lf 68727060930667) (lf 68727060930667)) (lf 3227925))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 136351522422836) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679555) (lf 1062930883168067604) (lf 1679555) (lf 1679555)) (node (lf 2007251) (lf 8781541973183208931348) (lf 2007251) (lf 2007251))) (node (node (lf 46731190509587) (lf 13087506460) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098979476296319124) (lf 7895981169550786134046) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14295916741) (lf 15973376110) (lf 14295916741) (lf 14295916741)) (node (lf 16846250171) (lf 108864268189756) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286285) (lf 878297596391964716) (lf 1286285) (lf 1286285)) (node (lf 68723839311901) (lf 9298023799943902789678) (lf 68723839311901) (lf 68723839311901)) (node (lf 15504023779) (lf 8781587002582412951560) (lf 15504023779) (lf 15504023779)) (lf 141304358969585)) (node (node (lf 26940786663433) (lf 1117009268907638868) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197728433) (lf 135802302988339) (lf 141300197728433) (lf 141300197728433)) (node (lf 139104127590573) (lf 7305577264003856629774) (lf 139104127590573) (lf 139104127590573)) (lf 3457321))) (node (node (node (lf 7305658333200028598407) (lf 3457381) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695688749) (lf 139651399532616) (lf 62125695688749) (lf 62125695688749)) (node (lf 1695823) (lf 130853897093156) (lf 1695823) (lf 1695823)) (node (lf 8121131093) (lf 882808885621522468) (lf 8121131093) (lf 8121131093))) (node (node (lf 1677910035) (lf 15436636262) (lf 1677910035) (lf 1677910035)) (node (lf 1564823) (lf 8265096200508301541416) (lf 1564823) (lf 1564823)) (node (lf 14430150809) (lf 5460875831733246869512) (lf 14430150809) (lf 14430150809)) (node (lf 141304224719037) (lf 130855037943876) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12819095695) (lf 954870335063883822) (lf 12819095695) (lf 12819095695)) (node (lf 106115557073053) (lf 8855446060660679245876) (lf 106115557073053) (lf 106115557073053)) (node (lf 134156258156770) (lf 7231790286609372577804) (lf 134156258156770) (lf 134156258156770)) (lf 9482770506747171700928)) (node (node (lf 7181131823) (lf 1117018065000661092) (lf 7181131823) (lf 7181131823)) (node (lf 1613893) (lf 936823494652878856) (lf 1613893) (lf 1613893)) (node (lf 110621361578709332567834702) (lf 96766553096206) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3506485)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 92369580261406) (lf 59926672416805) (lf 59926672416805)) (node (lf 8486430125394151096454) (lf 9395658764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856716849) (lf 129751902421006) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 147337511141389) (lf 3441009) (lf 147337511141389) (lf 147337511141389)) (node (lf 132504104607917) (lf 9298239960631389061144) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716473473078771784) (lf 12617932860) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1040503) (lf 1071986461069115428) (lf 1040503) (lf 1040503))) (node (node (lf 10268893333) (lf 756690503801831452) (lf 10268893333) (lf 10268893333)) (node (lf 12953526441) (lf 9297996777246626889772) (lf 12953526441) (lf 12953526441)) (node (lf 2056411) (lf 882780298319003656) (lf 2056411) (lf 2056411)) (lf 1148555360443678910)) (node (node (lf 811043) (lf 954870335869190202) (lf 811043) (lf 811043)) (node (lf 8523341871) (lf 9150666030031676768320) (lf 8523341871) (lf 8523341871)) (node (lf 7449960547) (lf 7231970430594467725324) (lf 7449960547) (lf 7449960547)) (lf 3244301))) (node (node (node (lf 2483134469) (lf 3260747) (lf 2483134469) (lf 2483134469)) (node (lf 129754989961356) (lf 109962706092076) (lf 129754989961356) (lf 129754989961356)) (node (lf 14027399367) (lf 98416223092756) (lf 14027399367) (lf 14027399367)) (node (lf 141303419117745) (lf 8781442893991406600212) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 113261375774854) (lf 3187075) (lf 113261375774854) (lf 113261375774854)) (node (lf 1466515) (lf 8264952078723155656732) (lf 1466515) (lf 1466515)) (node (lf 14430150867) (lf 13960110160) (lf 14430150867) (lf 14430150867)) (node (lf 2056315) (lf 8707800048277673082928) (lf 2056315) (lf 2056315))) (node (node (lf 102265185861778) (lf 783718698635870248) (lf 102265185861778) (lf 102265185861778)) (node (lf 35738222026797) (lf 8855464070661142249516) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 7674728314962298044424) (lf 1843297) (lf 1843297)) (lf 70926889525313)) (node (node (lf 6912532515) (lf 1008916280780783688) (lf 6912532515) (lf 6912532515)) (node (lf 96718788228421268288241712) (lf 9298240000213807661152) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 68727060930661) (lf 8707800028486463782924) (lf 68727060930661) (lf 68727060930661)) (lf 3473689))) (node (node (node (lf 1543626759) (lf 3244381) (lf 1543626759) (lf 1543626759)) (node (lf 131404458762415) (lf 131953878499386) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794255) (lf 96765009592356) (lf 1794255) (lf 1794255)) (node (lf 2023635) (lf 8781587009179482718228) (lf 2023635) (lf 2023635))) (node (node (lf 46732801155093) (lf 11543273516) (lf 46732801155093) (lf 46732801155093)) (node (lf 516119) (lf 6641602578033813061672) (lf 516119) (lf 516119)) (node (lf 16443416725) (lf 17181892736) (lf 16443416725) (lf 16443416725)) (node (lf 8389615677) (lf 129754989428796) (lf 8389615677) (lf 8389615677))) (node (node (lf 12684861581) (lf 900827139401121836) (lf 12684861581) (lf 12684861581)) (node (lf 95507501207548606221221916) (lf 9150611976940543574062) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8634112179769926238370) (lf 140746616209416) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304358904001)) (node (node (lf 10920724719606218145828) (lf 1026938375871692886) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 17248559289) (lf 135805658841139) (lf 17248559289) (lf 17248559289)) (node (lf 9298240007368015970476) (lf 9445399576558056931342) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3244331))) (node (node (node (lf 9740205143286557491204) (lf 3424615) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35737416605737) (lf 131956428636256) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436465167) (lf 882803945067020336) (lf 5436465167) (lf 5436465167)) (node (lf 8389566517) (lf 1071960072789655588) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838725143) (lf 16912449603) (lf 5838725143) (lf 5838725143)) (node (lf 2023575) (lf 9298167911833444024360) (lf 2023575) (lf 2023575)) (node (lf 14430052505) (lf 7231763262812585050120) (lf 14430052505) (lf 14430052505)) (node (lf 9445872513900345131196) (lf 9445804930211334963268) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12953313437) (lf 1116999921649516590) (lf 12953313437) (lf 12953313437)) (node (lf 139100905971885) (lf 9372026952319524274228) (lf 139100905971885) (lf 139100905971885)) (node (lf 134156258156740) (lf 792710503452672012) (lf 134156258156740) (lf 134156258156740)) (lf 9482761497348356702400)) (node (node (lf 1342130966965370924) (lf 1117019164512288870) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 11953940559313576148996) (lf 16577003528) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140203907735783) (lf 103363622961166) (lf 140203907735783) (lf 140203907735783)) (lf 3424567)))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 102265856147496) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120453701) (lf 806225706689396750) (lf 44535120453701) (lf 44535120453701)) (node (lf 70926083956785) (lf 9445795893325266255886) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 112161729912964) (lf 3391859) (lf 112161729912964) (lf 112161729912964)) (node (lf 1080961229026328744) (lf 8264898035527627112476) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1513271053890756680) (lf 936856486645727300) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2089207) (lf 103365904662576) (lf 2089207) (lf 2089207))) (node (node (lf 12416393365) (lf 1008892084880957468) (lf 12416393365) (lf 12416393365)) (node (lf 16711622825) (lf 9298023798844391161900) (lf 16711622825) (lf 16711622825)) (node (lf 8389304349) (lf 1071931485487136776) (lf 8389304349) (lf 8389304349)) (lf 70927023841377)) (node (node (lf 29140078370853) (lf 954870336271843392) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 9372062987713613070400) (lf 12953575583) (lf 12953575583)) (node (lf 1007723) (lf 8781496932788888633356) (lf 1007723) (lf 1007723)) (lf 3162383))) (node (node (node (lf 4630814725) (lf 3211601) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 131952938975276) (lf 7449485359) (lf 7449485359)) (node (lf 114912455598217) (lf 882803943187972116) (lf 114912455598217) (lf 114912455598217)) (node (lf 1153054011731607728) (lf 8707709960891962720276) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10109185075051545919507) (lf 3359103) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 93091568025198314593337364) (lf 8265096193911231774748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8043744303020015894674) (lf 1071971067906097203) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523833403) (lf 140749300564016) (lf 8523833403) (lf 8523833403))) (node (node (lf 119859250970770) (lf 900827139132686376) (lf 119859250970770) (lf 119859250970770)) (node (lf 33539064504349) (lf 9298239971626505338924) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838161) (lf 9445615746041636225032) (lf 8657838161) (lf 8657838161)) (lf 70926620958785)) (node (node (lf 11342766215) (lf 1117002671837872200) (lf 11342766215) (lf 11342766215)) (node (lf 11806492703664571351088) (lf 9372081019704308629600) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 13429788193594314408036) (lf 130851279847436) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178789))) (node (node (node (lf 10134560903) (lf 3162463) (lf 10134560903) (lf 10134560903)) (node (lf 855780697969049742) (lf 131954281152576) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925339) (lf 108863664209956) (lf 1925339) (lf 1925339)) (node (lf 2056371) (lf 8781713109969049321492) (lf 2056371) (lf 2056371))) (node (node (lf 99516339658901) (lf 13087752250) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564857) (lf 9371720700947792756776) (lf 1564857) (lf 1564857)) (node (lf 5839052823) (lf 630578717038575624) (lf 5839052823) (lf 5839052823)) (node (lf 8389566573) (lf 108864805060676) (lf 8389566573) (lf 8389566573))) (node (node (lf 103914386137229) (lf 1008913530458210348) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187757) (lf 7896044232040197341236) (lf 106115557187757) (lf 106115557187757)) (node (lf 64328745918501) (lf 639588115316588556) (lf 64328745918501) (lf 64328745918501)) (lf 141304224751809)) (node (node (lf 828759099802173576) (lf 1026943873429831776) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 565315) (lf 98415417786376) (lf 565315) (lf 565315)) (node (lf 62129856929895) (lf 891790796242845710) (lf 62129856929895) (lf 62129856929895)) (lf 3440943))) (node (node (node (lf 110512261111943) (lf 3178861) (lf 110512261111943) (lf 110512261111943)) (node (lf 11216124826914795126824) (lf 131956697071716) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 909391) (lf 936847140595564592) (lf 909391) (lf 909391)) (node (lf 16980582645) (lf 1062957271447273508) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642899) (lf 878294296514854936) (lf 14429642899) (lf 14429642899)) (node (lf 3825639449) (lf 9298239969427482083368) (lf 3825639449) (lf 3825639449)) (node (lf 14295834777) (lf 9445372551661757775880) (lf 14295834777) (lf 14295834777)) (node (lf 1153060609204256956) (lf 9445669823322025230406) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 15101075615) (lf 878307492533633076) (lf 15101075615) (lf 15101075615)) (node (lf 9298023808194401697964) (lf 8855337977568157040698) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407143526599) (lf 936825693676011532) (lf 131407143526599) (lf 131407143526599)) (lf 3252619)) (node (node (lf 3288703013) (lf 1144046259834699888) (lf 3288703013) (lf 3288703013)) (node (lf 8412634141899923931268) (lf 1071955126732570632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9372026984762366017742) (lf 107761669537806) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p33114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8d451f8a4320b609ac131823d145d40de22490449b5b112477d90371b5941de061813ca0eb1b1c198507387da199a838c041013941860a79060a0df14ec292506d857206c2834c3c70319351e7b9887e8fcb3b3c6a3846f0fca05a40a080b5003a0054830c09d08a204e23f2c1690fc941762a3901ca09b151c25447e588e6351c23780b5002a1f94768c4671d9b053c04e47e5a0c6112477d87e50b860ec4442888f10b2149429b905c9a8f11cc6a38ed11b323b3410e9059209a34c40158039006a01747618e3b087e3fd26a3c16908e641846a3846f20d241ae0b49056a0d33bec6d690591a81351e135846f20ae11fc6a38235147e290c82dc62b0df5351e82d8d468fcb418c23784490fca3bea833c05d016d419620e84a4a0c7084c10d8e848fcb170c3f288809003223c4005061843608646d8479d900e1e7282fc7d3116e1f8a42ac8b910a941760a7818aa0b73c1c82c8db2a0ab3db429247e591721f9482a5059805a413282bc05d01694156140823b0171414e0168094a0a3127c142904f8fce2112826c449207d412e17486630b0d41260168078a08f113405a50459c1640dc6b246e98dd21bbc333504380c610d420b504184be182281fd031012940f6090903b89aa039281bc6e3206d40e609084d50186012c0725037844a05242e18f33012d40d6443885a878f0f1c1eb82f8a0670adc15a8028a0633ccc2e1502f83a6069a816c6b30a191f9e43287e69ff700e47fd502b88da028a814c16d02de0be2813c1b51e2d409601a80991e661702443c865110d408e23580a29f531a7c1d38fa88e271a7c3895021808a110420045e78d721a5c38e85e70e09407e15880df06260b3280ec62b0951406e0908188a033064c797479f8f3e22dc3c550178242063a41dc83b0895405640c883ea02700e4808c095201f1264806c79d100e211a7e2c0950f2e01e43c7c8a70f1d22fe7e288bea0171e84804c8b911013eae7d582bea00f093475e50058a22142c3a790038d061ad2193c2ab064d400646088be9fff3fe404a4ffd8f42206645c88189ff7024c1fa8ff98f3a201c4104ff7904e229c3d14ff5824a021a7f9c0d71cb93fc606b82be8fff23043ff46ad8d2a1ab27f7c2df03c13fb675a8eaf083e3a9a7f5c1c10b113f861ce8fe085971a1c18b82b106da0b2a7f4c0d71c8d3f9e07b84b109c13f967da82be9fc71a7c38982ef09cd3f860de828d04bd3f7e30f861b0c2a3c3a7eec12b010d3e8634e8fa09fb7110c2524fd98d0e172437a4fd78242038a7eac3ab0bf606f41344fd38d3a0c7c7d04fd18756180a7e7c31707420a641ed46b58d3a0c7c35a4fcd8d3a1ad27a4c1d705b63d243e447f1829238f23c3c7870fe10afe15482be9f971a7c360870e9f933eec0884fc785620db4187868b05993eb63508fac9f8b230445448b186161a5445847cf91361f3a7e1c5cd0df53f0640688ad915e22b27dfc6870df13ef60898fbb8f0a22ca168c2b105a122c60ec86ab0f9e226c4584fb985620c3c1664fb786161a541548671033e1aac15e8fb58fd622aa7d9c68b0df1204e3c388128f6b1ed40894879913621e27d8c69d0d023eb417086b4913b1a7434283150d691e263c4889d0c8d3ebe37f87b08f671fac3d94fad8a9e16227d5c80b0fd722f43f54fa98d9a1c4a3f9c7890fe60b6a3e6c80d115e1f32439c8c110e53e9e0398d0a9f4b043c7d1c2db1e921ec23dac7b5115e20327d0c67f0d69226644d88989f3f1a3c1674f9d90120ed27cdc12b01151ee620f8bea8f0b1e143dc4f9985661a7c36686669f2f0ac416542cf85620b3a7cac209041636427c9ce6b042235da7c8c87311821f22427c2110b2a170a37fc8c1109d0996360871084c7098c176826485930ac416446fb8dfe192c37d4f8f8d0e1bf432d856e9f1b1a2437e4f8b87160ef416d8f49101115de35081c30aaa161a2b8c5710c9a15da5e3c2df05da07925cbcb97178e1c845e44f89818604e27c3c04901393e160ac80470139220e441881b914e206a7c1c2ed07b53c960248f248fbf093c16d87df115e1fda20bc3e9082d3e06024846b013d3dfe18b831d03191f8644d87e083d307042c541e383c60b840f44f7d838a153c2c34f7b806e085404a8f7984fe3dde3ca88b90fc93dd605a80b70112021c08183a9063a3ca27b9c8b70fa51dfe04a87970efe206c1fb4f718a4a3dbe3cc8f6d911e21627b5c3df0ac20fda3edc3df0ac200fc1fb47818f021f6a7b4c5a108c13d9e08e80e29ecb18d42544f63807e0f7c1fb81af1ec3207c3e2c8650f893d7e31385a10ba91f5645c87d49ebb090c0554f5b9e721efa7acc0ab1e6b3cd43ea4f578912129a797c0371e5e02527aac03f03a610847a9c05500f13d462cd823f03e93d3e18e81e0904722dc4114f4d8c2217027a5c5950b811fa616d87e91e9323043f94f478fa622dc3c94f4580b602aa7a1c4650c4e3d0624384a69e7f02ac79ec44903e93cee3c98f39916e1e7a79bc11905f13cd645c87a09e67221c432879a9e63119c04f4f2f83563cb63cb87c3914e1f0a795c489016d12b62298459094912ae255844d09593ca635081c105f13c9e24780ba9e4b11ac1ff4f23871a0ef2790c69f0bfa07142c64f1f8382161a78ec5490ac93c6e17e82a9034a0d1415e4f1985fa0cd41db4f178a9215ea353c6950d4d) (ReplayFast.packedGroup 6 0x455e3bc9152a2ab08ac7c051538f2602628a8cf3707f5453e2a2914d8eee1dd43608716a2970e9c3668716a293153c2c351478aca21b44195145847a3d128a1cf3d1fcd45063a386f8a27f120c1268fe6a27b113422c85d48feb21e43fa513b816a019417c513989aa100a89bc5a10c521752874c48321d144d62ac85d4a26704ac04251318b4a168c79bc4cf09a6199a094c1291e6d44be3ce8092a25b10747ee512b80721084851912983420fda893c41d07ed440602284d5220142a68548824a24b1a2437c51238ac2064c2e28d4703e943b601e90eca24310d488fc063010d44763c081f4a237156488cc4331119445e79c80a8a22b07241515113815e3cd40fa51118d1a1362887c6d90c36171a886c5b30a4d442e00e8086a213064c0fa5107883a15641ff51058afe0ffc1fe91038d1a15ba880c44107f943fe0318028a1fb1b6430d85c2a1f708f487d87a1015543ee3ea8595047a1fec00881f48f0716540c98783107543e686583f6a1ef113404e50f588420fd2879c12b011943ae87581f4a1e313041fe50efa16a0212876c5c11106434a875c7dd10753e1e2358f86a1d301447ae50e787b20612872c3d90319438e4328874a1c305347c450df849a07d286ec25520f1436e1ec862d054543660a280350131435e0258402a1ab053478c50d389920fe285fc6810a9e15ba08cc119118142ee02290b380c610d404450ad878642fa853c02d0125424608e9090a11f096405b508780a202a283ac21d20a5045e08b811f05f141762458414a04f096424780b89fcf01440554f75891a01a405d4f198186039278bc6cd074e41e2464c2431e89231e2c882430be523060ed81dd05f122f62468069016922e61e99086916f01443c98f39015522be055800903e9229e01690b2914b01747ba477f80721dfa451c4712159228623890a6913f0f7c85d489b890e4172447c48f211d21be34d8fe690d31a6481346a98d323c5a2bec6990af915ee34c857a87eb0f7c1fa43f987be0fe21f9c3df07e50fde1ef83f68d2b1a5435446ab8d2a1aaa270c69b09c11c1634b8704881f0f84207440d87c2103215ec2a905790b0615482c088170f84205481587123c62403c2b320e91eee40a87ba8f5b22bc3d64783900e1e0a402c80710091f7640387dc8f8f201c3e347a7900e1e9a3fdc8b90ff5004e45c80128f8322e43e047ab90d21eaa428c86910a12136434884c8f7b21a43de486d913621ba416c89b1059219645e889e8ef722f43bd485f917a21b205fc8c1017d212643288c8900721944014839911e231a3bec8a70ef9209e4538826896b22dc25a47f7916e1fda3bcc8b70ef120de45b885e8c8f229432348359146191a419c8a10c8d12d642484b4889720dc2254831906a112a3fdc83308951fe641c844a8fef20c422542db8ff60b6a3fac7f905b51eb63fb82da8f531fd416d40bf8f5202fa3d5c7ad017d1dee3d580be80271dec00947838f06004a3bec77d00251de63bc80129e8b11f47a250a1808a0ffa810c3e72041179e1cb85e69fd71a847f542658d3e09927e7c7571f9d3df63508f7c83d31a840f4441b87d2106a209c3e908251c3e34f870e8e2f1a7c38b47118d3e1c4225fc3eb097d0ff61f383fc8e2b1a7c38a42cd85620b322c4c6a10b111636350858c8b0b1a842c24f1b8cf63c6a78fc6a11e3d161e35085868b171a842c5441987d2106220ac3e90829155e1f6855687f70f9c1fd440387ce100a200c3e708010ffe1f383fe83370ad40cd44e78d46139a825c48f2141196632c904aa1a3122482b4f258eb63f4a446c3e71e49218e2f98535111a223c43150cf80c6047402190cd8876021a865c8190f1943262458460a18f07740ed816b02ce0be2862c25105f122464328890a1871c0c2f950c18256063a858c11d216142fe1e990b4a17b016c1f0878d0f42209403b8079015202ac20580f3072a06cc85950bb8072088c2b0877ea1731e343d080770152041c0b08186a16b017c85a50b78786095c15150b580c20be2858d0b101c942ce82480771e930c247a450b1803a02127c8cf9103ad42be44185c0a157107c01c90ab093542b601690ac8f23201c3c850ada14e42ae41f90a98f2a024a853c4230935023e29e849c811b023400a808ea14b1b8c29250a380aa4122850c06704b602da84fc6870df9427618880e2945f11e451747fd85b620543fe509b87ce118c1fe50998f1a1e5645c87949d971b647654447807a111c264852707ea216642c888f10390cc615985170661425e0b480b4a0fb1b2c3894f778dc6170a582cf7705092c0e5818af70e4a2c123e9d07d0fa542567bb8280a1270174848c0430109423e385825d0c094236095818ca1170564844c121030d421e096818c90ef22bc43b5085896e199a44fc89f0c8d01f623c807ca107011c0a980c301d54206291888190aa20fa3f2c881117220fa03ec7e51d9d01ee03e800100f51f9678086e30fc920ae457882aa0ff03743d7c8a70f5d41f645b8816a0f706f4130507985660cc2831c5a90b4e199a82dc3e7008a11041ff4a2f88e611fc77e47e59d9e418c3f28a2f20b612042338f8508de11247058dcf0b8622144478859028e149429385370992129421e8dfaa0b711cc77c5037804a11826d6c10701c928be3f284731b5a28bc81b50458c9a196c37e4a2f84d6)) (q (ReplayFast.packedGroup 6 0x434c2d6849c95872b0c20f8e83084a346c0928043083a447a561c47308a231ac63392190a7220fc41e88410f2a3ce43c792b3158647dc6c08039012a3e240c881691a36229c6f151f787be4aba561c8550f2a0fbc1ef926b0a4a36042368e910ae21b6474a854523ee2b0a959c14102b249ac6c052b188e61fea957c46d23de3a42953d2a7107d43061ec90c0a55b13b420a52ab80b61032954c8a720a54a9e3ca92a584220252951c3a904c14a86233809ca53f021c04481bd1e9d415682a844aa53b01042ed529b8912129294cc7030a694a5e11380a0a52b0c740f25031a0620262949c3cd0541102e02d840aa52304a48b3528f88fe166c861528d8dc6149a945c8590a4d2016402885ca51315141e8818ea50f047c1e9818ea50b0fd4941c8590a4515960a084510ac94a060b38123216a459a93fc11d00860f0c1e683d3233642d40609166a4fb05a4868527b816609440945279a01a1272453c02d00a23f9c054904900ee0e54078826d0366229a091c12324ef0b0c0714191828211447c480c3027a0e940218c6d18d204740718191216a0b0c0a48e72832305042288f8902d2378c2408043018604740b3813d074a0c940b0844f18da31a4014819122ce39a411e80ad0f421f5410181f2a4eb16540fc5273806a051404952718b2a3a42937c055081549b680a83f4a4d700e4049526987be00e4264814501261e4c3cb87990fee206c7b6910da21a0fe28ecc087011203e446050f7808243dc83341d9836a07622edc46d23b1174e2e984530bb5161e2fc81c50b0d1f360de81e083b307643e683bc8d871b0c3628460a373012c21991b8872f0e5c382526784ba49960b780b8a4c7107c24c526187be10943bf525f8ce21aaa92ec069091a02da92dc6b90e09496633a830506923fc292bc749075617ec1324fbb8cde043c7dd869487730e3c1dc5255871a0ee2929c4632141407e1bc901ea4a3035c087524f8e660c1c34a8fc10771493622488410935492e30e88a0a49311dc24d88470155491e2d085d6a48b1b043894f9188ca128a7b5c7970f2a206c7b58f9107ed490e01b92418446025291fc629091e180a91ec3ad0e2d48ee29f8613092d48e602d80a88acb05a47c441978fee21fc2e141958326065c0ca85649f2301543c6882500ee01e420683091f2147763c78dac90d3438c43447cf8f9e1fb23e5d1dd1f1115960eb87cb0ac948de22f85d48f97217c3e552358d2a3f041db523382a63e22096d21b0931046e096811b05f148c688b878aa45f112c916cf6d0a41455e104819322ad48ae3be8796a4530f640c752279e7644fa912c3d90549488e88b883c908f1e9c42352218fee20f290fc14f1f0d48763e38888a4371e44423477b80261dec3d450198412406290cc5390931485e403813ea42b08247395213832606aa799cf330129484680680948fc73ce43f1520f801247aa906c03f0fa63daa7b0cf6107ed482e40b8f3923e548262d08604a40f1a3c7cb520581820be2901c3f7103e20843e287910356002403c50f9884200cc87c51ff842e47fa900c5591119424e0929092a3ff16448fd91cc8fbf3d840d5439187221f7a8fec47b231d43e67aa856121f147ee44387f8a3f300fc2b083f8a3ef16cc3fd51f58b2a1fda8f9c05b08fa02a28f8c4e5082936b601983f500ee13046d651ef8b2a1fea8e7c4d5239d47b612180aca3d7165410281f4a3d308f48f3c59503e946c609e91b10271479621d91e3891a018c20b88a508293d762418f5ca3c30c0434a51df8fa60fda1d3c6cd074e1c428eec3a50279476e1268f5921bd456e01e915aa3b308ac04f51d78a2e475628a91d38ad215ac33351d19eda112a8e7c43307f947362b08f4d8b223d328e3c04507ce11a485083fd0ad244c48e38f36a39711fc3fb50c5816a431405b519da33a02628e4c25b04ba0be2862c3a92189471e28b8460a38b1e343ca90a6a387166c0fa51c1891e02d27c8c1b51f2221a28dfc469220146f678b813ea377012c8dcc46909aa0ff28dbc0bd01b51f263f987c903b146a61f491a89e33049478c51b580da0be28d9c0a91e76024a8d8c3a5100d46be0288076a35b467404951ab8a76148279fc23d03263cfa065c19303fe069c065877ca353168486451a788da08ac05051a5842a02522d2c5a51e89468e18b81e0a343038c34880e4a11f123c847519f812a46767fc83f68b4b1e843ca80948b4716942d18666a337038c07286911f2d4666206823b0af2180a8cbc20921bf166c0c990dea0db13041f8906d01cd4656101859b20a6464e3ce883aa323080c829518f8b361fea8c6c3e708d211828bbc4811fcd40ee025903a9fef08540e99177214503b62068ff71e89039e076801701cd07de2cf81f6a31708540e99189a0a642648245187825a063a8c2c1690175460e28a8666a303015401687930f2e208c3c7881b081a428c1fb83f522ff15240da857b0cf221d442f8564a2fb05a4870517b8746201a8bcc2151eaa45de84c9052a2eb05142648ffaa2e71e843d1879522e320643c7912ba256414a81ec04b207945be3c9916d9e7245128b5c48f20ad44860229120a2d311040435167918202128b2c6ed0ccd22be3cd87930f023ce44575163801202aa8b0c037032602648afcf471ea14576022812b2241456e26483f4a2b345143d08795012d) (ReplayFast.packedGroup 6 0xb32400c47d23310d6604c835910021e629cfc193034d4e7611d82a29f73489c85340e18d2203847dc539b8c661bc42eb53998f1e01d29cbc00b01554e561088098a2b3080c8ac539391d600a29c8c169029e418404e801d208d4e3e21b84aa9feb010c7fa538d8a861c643818a7d0e2a0e841d69326a7171e9c433474587661b743a2516b82d245aa99dc04126754e2613f830305014e1e10c8149012d4e160c98f50a70700dc8d2538182d2054409b80b9065209829bfc06900514df6272858305f14dde874824326ed4dee99c92e59e724b929bcd33926ef1f8c13f5375847a09fa9b9c4671f094dc622e8608a6a301542119350a6df123403488bd082a4db60b084db0a654dae2a184a4a6a34d4445050f786260b2205dc069017505d602e90f702ea02ca440c8810a494c067f381b300a202a4016807701e20e54980536984b249729b3d221092d4d96092808ca46348c403b536384aa046a763cda7041a3b1a9b0c4d90a254d7e00f8577082d4d7623d931891271f74449535b890a10e49acc063082d4d5e2a78584a6ab08248cb8f4721b14c6e242931aa6a711dc028849b26a3486c03c534f8846228490d90a2a69b113404f534b80ba3caa9a4c0411e614d1e02e81dd03b640a4059534582d606129a1c78103f14d060ae822701354cfe063816702714cf618882c8a677057404d5339847a02aa983c59b260d218e05a80b702c208ec4315337a4f249ca05dc48d108a20f444888370a6a14c40b084db0176106c11d85790be94cd629c847309394cce239849aa46f114491b5331808a1002997c6e30b2240c2996c1b50a9215f2995c48f00d215fc20b532988ea183c24e50378a2e0cb481b53278a864232992c20301294c8e2c88599228d466602d8f3910464664055532188da08b4050531f8fca170298ec033084a0fd2871c03907e9164e2a4859321c61aa298dc43709494c6602a840ca62f087404a485987ea216429053158a8212aa989c64d09b149463f49258a25f1494897885c87234abc04b42d5872207e208ac2ff24a1043608a82d502194c462339070825b00b409651b580d646d2987c0e7261b1a1418a8f96a61711ac1fe5309890a139a983c7030bdd4c167849303883e3c02978c42500a211dc3c987971e721e3c05580a900f24bc4078839503664c061848fa4a5ff0124201412d80a211dc0968076a5fb210c24c500fa01e024a864c3e921911e7e0288477210e1e7c97852fb80d2123420a52f9884a354a81bd03702794bde2128498a5eb11d430b849aa5cf11f42054b5d88ee126258ac21f01312c36337869495531a2437a4aa7875a1c521a8cde31bfe158470b434b9472125451b434386960d441a18b5c954b2a9c19f8aa5066a2aa219fcaa706720cfc5864b0b8422083476b4aa7954e2c2c1a38b149b0f361c6ced2e71b39361e6c18211041e361a6c1cea11b212c5e5888b17041a081c6c14b17841e2c4697a8b1f16220cd458b52f5a5ea2c541a08b0ca5eb0cec1a48b0a901f32ec20f8cae8fc31f8440752f387a2062a978c425006601da977c03901294bb623b80aaa5d72fcc2128ca0a5d317e420b52e7843a3a82972c83d09354b8e3129246a5c3074c68552df80a2016c67351ad807246b207fc0ff00514b262bf841a9cc308941118e609d4339d4750821f1cd539d610c82151ce936769648d9d25bb084c6c140fd81fa00a296dcd810ac236f296cc051014d4b5e13881b31f154b5623b80aca5a7016c23e80aea5a311dc24d52cfa02a126a966c49b007a49b2965cd0b1c8e109472952c9843a085c10d8d78a58f117c22886250ba14b1633891e0a58700e47ff83f4a58311c424d52bf8d421a7c2ff52bd80624ae602880788eff0f7c3bf527188b60bac0379032a0733ce47a245b18f260252208c4e70822144a2b2c4870c56128a0c8c5651cfa118c74485390aca39f42358d81207238a493985b108d23a443cc8f6d0322149437191b782a239ca2d8c5b10322247c2b28e7d08c63a242348e9108d6360481c8e2924e61e4c23991f4a23f164423a87f6a22f187424e5039832216c42b28e7d08d636042348e9108c63a24228814d04223e2404b92b90f261e643ca8f6d107e14e4292849d123e16bc3fb41918aca39f42348e9108d636042288141028a38a40c882111f12346c0b092b902d200b46f180951587014488b87928b63159473e846b1b0216c40a08145207238a22d8c5651cfa118c74484730a6e11a4748846b1b0216c429286d90a8a3a522d8c85310ba3db43ce88430126025c24e80050b621fda2b2d11f24e21e647b687970f5e2b0c74484671b0200e42328e9108a2159495c90e11c52132495985270a6e1b643718e951ce60f440a881890272041c8db52b982d24ada2b2c4671b0205147148565256f12046f1527195863a242338d81007211949528e90a23f2b0c74484671b0200e42328e91223e1e4c952511f95863a241ef87f708ca49c2561cac31c52132423983ef0a724acc6c0846d1d2215c495c81471ce6447c29092bd093a20fc40c92b6a57b18742db85bb1cd2089c51d511f807a0f7c88f52bb8b5a1fda95ccac31c52132429c92b31b02148c42b881b256f456c20e8425083e346c741806302564ad60208086a567051493992af9ede148a8fbc83f1032456a88fc85310ae3db43fb881b1086))) (q (q (ReplayFast.packedGroup 6 0xaac1568039193231642cd820926892f8e8d28be2949f184c99a4a4b85520f3414d81e506220c7c5258a53149e1c9c66941ad855a0aa47b081ac9e8f1c0c6694a5988fe430a07ec05d1182020407e4a578d0e15ca52aca5714b2178c52a4ca980724e3476a4c2d8e062a1a2a9c2ab055a00e464c820d012a3d1c0f94123824650942a9860b0c6a30b4835846f091a32d46548c95029242aa2a9d41d20fe506c1f7906b08aa11642ea85d70d0e312c02e8043018600a42a98572a84b048c61683cd02a205a40958184a8474f1441e5421a8320fdaa0fc2ad055232a4633841f04123d8aa0ec1231859506e226812320d630b2a0ac2ab05520a949dbc36106da29223efc03f0fbd4cbe112932ea5af0c0c96b5157806e455a452c0411149448e1059122a76307fc9db53079f964ec21a1c47f260d0cfe1a1833e9f770c347dd47f988e61fe291dc475247545861019160918f1844463502f806240ba205c47d08153ed61808fb4a09b119c8264e61843a398273ac21d1ce949c61749270a47f096491f517587be45d205fc2af017d1eae15787aa896b0f8c25a50d3807a434a9f8c46d27e14f3e23193cea55711f495552c989164b22933c4670141497e180925ea39f123c93350af8096473a1b5d0af07ed03861b580e0a617012498552ff88d64bfa80fc68b203d504e34086b4a82311642eb5403911617ca9fdc59b03f130d601c8c34a4ef49dc24d53f7879a0a928d2c59b23494e3615582ad041a166c9a2c09525333d1c0fc5277a02a0fda8d2c2ab055a08340fc4ffb873a099a61ad1a5042a1e6c3e2940282cf059c0c24bef90fe1712091cc351ff604945f784430086021c0918ccd090600e41ef82af055a013c3be859b1061313e12680aa986b2fbc7fd907f024633342418c35189e110c2a184ab0c62314c29d938c986b00e41ef859110761e7404a8223186948e62f080aaa45708248754c9382c249da620c53b25312f462a1938e858f1304a07412397de3fec91c8123087232a2091d07f07be2f44915926b009e1e6c3e2848718962f4c654804327ee10542c1857f058e32540aa84e502450b1e0448c670392087c9fd41238186010c15382ab0552048c17c8329027a2acc28b8515058e199a5e8c14102922f440318ff518952f461538bd11882324c7fa804301864fcc09190b4a47341fc5f7803907be0abc156805b08fa1df491587a3028248e40b08c4b24ef150c8444ffb80720f7c15782ad17e201442408ffa824f049c93b50ad829a05ac9da839b03112fbe83f8c4b215a32d45f79345009e3fd29a2c47700720f7c15782ad1ff71de43be87930f463fec04a50ad996a00e41ef82af055a504c3bc85b108ee0f7c15782ad0efa1e8c7fdc0ab03d620c278cc0431fea04740a68119215a4d125f7cffb17de05140a0841d00720f7c15782ad282a506c87184c10a362d7441f801300b650440218f18a8371074a0cc81b282f210490c54159ff62fbc0a2841d188a503c26092c3041231825f7c41d00720f7c15782ad28261de43c9878b102e20f404a90e307ee146c5ae8bef00f20684630541380a22fc27fdc41d07be3fec915926b00a21e545f7940d907e48627fdd40d083a0f7c7fd907f0982503ca08c43b1881503e021811d21a950361ef805b24570abc1568039245649aa7e8cfd10bfd502e0b583c3031550262a78f1ea80f0abc1548035028a0372a02c11724ed41fe01c82af055249cc264907ea8070ab41548037035d41fe0a2907f0f2d50061ef8ffaa7ff13248fc50238092408a9fec43521414ea63c093a8a4a710fc929502f855a0aa481753fb855a0aa401b81a6a7f311c42119318a7ef12149ac51cd842e47329fad015092d4fce0a8832902d604da08cd3f3010e046404453f380c2017c09488c101194fc6116809e90bb21743ce9272a7df119431a84a6a7db18bc9d253eb9ff243627cdc0631f354fa602e8fdca163010c85853e780c643329f2c48508294f8e1188f80a7c3017c9848510a7bf107c3ed520f907a3ce441f87d5047a483c99c53dd82724f6e22b80b4a7b31f0c3eb53d7890208ec7f34f6588ca3d929ead09900f54f4e02890b8a43311cc90c531f89824b0a839c3eb20e536b60a980c31b5921b698f88a0906700c40e993508acf20cc4368566a7a33d6c90953cf890a10c425353cd887a22329e5c8010f154f2623a860f09354f1e3178f40a78b0f8423c87f6a1bb145c05c90dd27694f0e2ac83faa273012c89c52fd8a4611cc7b692fca783011421a83fca77f205c410881b1e721e4442080ab00f209cc24d47df8fbe0fda9dec1d303fe014401893b700f14eee8ad810e8817108420553b9890202a29dbc78b1e721e343ea8f3e9e7b08f479e9338a74b150c255417d82fa021a8bdc05d211d181e1b3917a8c03181c22c86009f6b4e947da92c4a76b030c09b53b38ae611a42b753b18e2a3ea41d083828cf719ec15f53af8372179435453ad86161a52586c30d16191ed607883050f6a49529d5c54309514ea63cd8094a3c3140407143b7876e19c48f053a78366075a9d2c67105791ffe3458f96864f1ffc19353a387561c528f0cfc123c12b0e56190a6a743211424e5241807249047fc91f89e5b3cb40d7524f8cd6493a8e2c02d00a2471403c4f9f86223e7a8a1c7931e721e6c3c091429f473e8c0895199862a) (ReplayFast.packedGroup 6 0x4fd69fa915aa8cb056c1e482c3031e13e407354638a722f5aa30c39d07b5517e34e8510a8bb0fdc44185c4a8b70f7c3fb54598b2211ec3fb54578b2211ec3fd53b784361b8c9db545587421c52a13c60f0b221584a1352cfa59e1f6a9b3c53926cd106e2c1841aa2ff01542388033107e20f4420881910461e3c98e83f7263245fc03c545386ee039aa28c595040a170aa27c3df1895513636e8b98a49b16442e15221847e080414040cd819a1de283bc15320ed22ee30e924c864f0c9c45d4f1d8b2a4882435cf1d0d5221cc435542b8c3a50ac24d544b8c223c2aa24d411103d51060c99440a41b4834a1454478e021822a22c81f110e171aa21cf7323d551062b087dea2471654891543f807e15841b54fb586923ed2a1ec561284950ee2ca93c4a8731584734543786220dd41644f0788ea11c4783543582be026aa19c155027950c6380876ea85f03e417c542d88e2187461a942b907e0f7c8f754298b2a082c884542784160daa926c7db007e158410b881b249a0daaa12c59106d5507e3078ebca83b185c78843a38746098294cc59b2531097612e8f74a18712348615411842e221c2ca94112829506e2b09212a82b08147a554118f021f14909827322114fbe20f8daea7d748742e253b78b2218440cb538d801a03729c0c2170b2a4e028ffc3df23fd4e069a28d4722114d162b082170b814a8e45e92a324b94a6611f85f0a5074ca491fd11f107948de77c84211a9522960348417082a22946c052119ede02628f1c20d1a69470e1f4844511c546961e68386a307114422f85d6a277019c862512784aa02e2861c6a10d4601a420d507f82d204ea823c4c92506456a80ad17b1e063d1e21d80809e4f02647fc83f4810304ac0404cd384123a0a65fc209041a39da654c25502de02ca040c081011932662648e2898fb09648e785a1091e18a430291a50542197c1ec871298eb4fac8ad4577807203f6908849a8103497412a88bd091a45ec02e81dd01fa020420b84150cb2040c79440fd83ba497412a8251117a12341f4917b00ba40cc8f18f6108361a842bb80fc98c3064c8e14c59889a5042629c2091d11312e2cd91ca988b0adc159813c987b02d40b890c486b30d64a0e4c35883e126a1acc10103fa00e41ef82ad055e02543c98779009e1e6c3c082ab02d23144059410182025072165c8370a6104061658489212e040415782ad00720f7c027877d0f2e0d625e9c41d0d9b150c94d41018d9a1564165848902020abc156803907be05a461e80b50186013c03387792702205c8938f428d9b0b2c244810102d230f487080b5018648dc0338627270103060b480c3016a4fcc00a801f00ce030408b83c903090b2e165855902022f4c3664bf18a2e460a5e9cbd3084a05a461e917d08ae415c5f84bd38596156461a803917a60fda61ac10119012f4e410879d26491b3663e8c3518c10d6608080390d9a0252165cbd302020b2c63e8ed506b241fc3698c45179e45f2165cbd30596182c0808c5320fe182c625917d08a2117c2ec86d306b24cd441f879527063162629c03918ea0524525809298a308ec0f94bd7a02a127a5e9c2cb0c16040415782ab055a00e41ef8bd718fa05a4101932517a61e6c3c9859b0f021de46298cbe97af2f5c61ec101187a05a415782ab055a00e41ef8203264a2f4c3cd87930b361e043bc8c5118a707cc027823b1e4d30f683f8c3897af056c0b4917d276a114422f85d90da60d8c5eb4be380724c925ebc539266a20fc42a81210a4213040734bd385560ab401c820325324c925e7c45108be176252ad00d2649292e3ca8a49907e4cd2165c101246e174c36982cb20fe29241ac917d18790d6615582a900720d62524d17d18710d6610c814906b11b36101820d18e90b2e91b82cb20fe45f462242cb8ba648dc080907f0de20aa40a8816922fa04ec61c8c5306c6187c165412382461e62165c203161d048e7b6906e8203507408081230c6a182c31482cb0d9928ce93c80928d9b00e464c8ccd041a32a404a84750f361e543c0883f17c6109424d42cb8202048c16586330c520f3436680670d9f05a405946cd85362f1c0f28a4b06221c4413286cd06fd0b2e080825104aa0a44165455382d222f2165cbd3054e05440b4811b030906b622684590bb1040615391a5035a154c14f82a1062e04042268459227a175c16586cf0736201a367c2ab05522922080c2af054e0ab401c83df017202dc1cf8101009e019c17c877d179e2f5a2a9c1ad054e469411d825104aa28cc7be8cd3054a0f641e986cf0e2a154a060c2f914a60194060845500511b3e40386ce8aa70aac52a855299a7048c519825504a206b466946cf8d9e41e2669c3ef05560aa40f28c95062241e45244a33835a28cc2e946cf8ca61b3c81482f90bae01948234c958c96196c2b94a53a05244ea0d6d29314a6156464a848927de107401c81ad27ed325615391a514a615647be803919a60f34034848d082e0a9420e81ac94a70a9c8d281230ba6505437586f121860a8412882550e22294a5ebc2a717ae40a2529c2a9199a07941888f4714a528ce1558255100e28cc1068c94a34b096424785a1247e423c302829f054202e408083ad062e3ca20d6c1c9035a319a861c2ab05524eda628d07f18a13d86351810305f1334ea0f8cb4979f1f5c8d28bce9933)) (q (ReplayFast.packedGroup 6 0x16ac1f7857125a2109420e80a7296a15848fc94b70256433c51d808d14120a540e48a7f036218647f954b79aae186436c85c6a96b3a5430c808ea21b16ac1f792d1083e084420e80a706a252dc70494b500c63fd48868dd2a61f1834786401fa61e144a00cc01f0031532e38187151789006600c8086a993112c7b68526a98f018c20c43af82d60ebaa62c60d1e15530e63a8d0aa9632fdc5f982f8a02f150c80b45bf8b2218342df52d980a246bc82481070392061496c829aa463014491852d1814e4b44a5854bf8d3e1802968c2110efe084496880390ac24be40c88e95012a1e6c443941b1d2652e631784872755506e30685910db2170a968c03907be11dc44f8e9528361864968883f107a20641fb85b50fed52de30c8e1aa96316ac1f78351296d48fe91f93c8a88b1e343d088a6a84b115c22884a6a8371864615539d8ac21f6c40f87c50f0250a49ce9212a5971584a2287daa49b00e481f51b78c1a49328cfc60d28493d2e8299099235d14062ac919e814f029c2808223044a0f642a2812b236e063a280c501014e506c305841d07b200e42a2812b031e4394046814101321e6c44392cb0ac23d2a965cc6d2595506e09583d9083a00e404685452576063c872814101321e6c3e2941aa947158497c948b883e3a0aa0dc1c90072506c965cc69218d4aee34e869f0ee9140628080a708865302940cc751ca530ae23b80fc8a03140410892bb2915140610880390b560fbc1a883f710421e740538099028214046138c2b18ea05246e88ed5023a010c06193f32502439a280c0390b560fbc1a883f7103e1e043e2949b1bc652c470c40a7a97252fc053841d29820f646a5854525f20fbc0288e890446414c3c987971e72206c86992cb024212040548161029a0622053c3d9294618dc2a380a7042218dc2a385ab07de15c41ec80391a3615843ed88210f3a02640a0818f0a022eb62ca945c814f2eb40fe82a50542072411d80a6a947227c7444f3380723cca9bec48b0eee1dcc359870b236a10549be8416814f01448e2904902821e2c0c58f39014d2eb601c905300a21e4c3cb8f390f1e01dc03c81070392528a280c6d30a3e14743bb8501175952fea5c94c3042252faa61c41d1c22530631b9314a97f52e41ec8e110a8e31d46e98121029a063aa5cd4b9297b084401c80950f2611dca5dc3df23e94aee01c80950f2a20fc3c983df25761dfaa5cc5ab07de0d44a5a94b784221dfaa5ac42519f152ce09090d4a963165488492130476072486d54af8b22183c2e154ad8b22183c2e054ab89060934457c8af012952a65f8813ea2c702543cd87930f023ce48b191e6a94f49b424d532f82924cba95dc47725764b421abd2d706ad529611b829ca947063415192d982c208ec96c4f6b80723daaa50c5610b894e760e4939c814f0584053549f88aa113c254510d8072051426490ed21b21e647b68797103644322f7c6970d3217baa4ec4c91a1d526e3079424a933183c23a80fca7ab074c9ea9382a92f0f443b948a5847650a22d6c5ad114a3ad2a4ac5450ee5524e264928ca9230f440a881888f571eac41a548fa8b21e4aa46c421214503360668076a9174be43bf5181a64a11e48c04f07a5f228ea452c8a51e0e16b497c83ef0ae208740489489846628eaa41d43b1df14be62b08e88a2ff10748ba45998b321fda783cf090b5b16b42128f071a524be478385ad083e3aba783c5ad084a45fc30e8d531e0e4be6246906a9e0f45fc30e8f06a39b22fc382517f914a16b420f8425083a00e41f783df239a520c97c93170f261e5441f917f223e35528bfc48d083a01a420a84e5082e430c2c192eb08e6127429b853d1aae0f1c92e85fd0bf245fc3ba52f9883a107c8e692f8a90722942d68425083a107c6a191cd807204ac04681c9239a497411d8f7b1d2208747bccf79262d47360e4805d00723c0410e93170f36221c3f3827f047602dc2478e83239a3c0aa3cc47528f1498620f84251a853c1e98185ad914a3c1ca418ebb291234a42398211007202543c992610b5a516aa44c8a529063aec1088576a2ff138c272848d00d213d435986af082e418c2c1888f05f145c641f884122e245fa7b5c4711ed5521e9c89382a90b08547425483914a520610194398072503604a93918f2a50322bbc4730aed195e32486570d3a13642874f07914a3c1c9c88211007250e48cf53919d763c1e095805d114a00e4783861d043a227c98b879b0f2a1f9c41f92c1093611bc05b823b04fe0724046843b1d053c1e4528f07087602449c84f07a2d65074452916b1e0e126c41f879527063a42a3fc79527bb20fc99953918466080c51b52a380d2123420b925d038a4a8a452c8a527ba4e44452547d824251ee0ac80e2821304243fe48a5914a36d2a3cc5910be151de81a85c6a8eb01049f448a5a8e22292a1ec60f287951ce0ac809aa8e34e449eec015002e05a40a793dca8df16541b5546b88e651aaa36c0b5003a038c1878184a0d31514834546ba3de5032a34c57114fd50ae10d86e30b8d4e0611f859b032643aa452d42b1b7a363c212841f0c3a4e0420e8daf091a01a46758c191b7e3fd42c888a51ae6158410b90eca8cf1fec4455381883a123c6d78ceb18324974452823b270150aea158d8e893f14fc24f542b88e650ac6de53238b2e4c8a132c74d04c9) (q (ReplayFast.packedGroup 6 0x3c1c0808039012a1e4c1ef8c4b1c32150c2438f649e0f38440809438960f00e40a4921109651f4e0ad83cd031d12ce36e906e81df040405380ef008612cc0928f071e12110c3e98543095618bc14a828f1e2209345834f07814e3bfc9f38f009dff00e4591c0950f2a20fc3c988231e722c8c5ae4a098b362822259c0a71c2d03be08080c9014e00e41ef8e171d22354c7a5905300a21e4c3cb92c30f1e206c95c83f7061206743bc80ef021e12cc05fc0bf0f612f5e829803925e12e9607883951f490406106810124292db60618b37829a038a080c15b02020f3480b479184123a12080cb3702024854629815b023a0f340c2818f02c214dc5ae883d1e7247cc8678cd283d72f5c1fb4101a42a00e459b810107ee46b44108791102e3ce40a081fd00720f340f592d91a9507ae0ad83cd03d504066298b6d02022e261048d1a820311dc2ac820903fa04041ef8c6b0322511489b918f1d252db605382091d212cde1048de283d7205c1ef8477166e07ac3fb4b37903621045ae853708ee205c79c80ad02c2406a591d2e70a5647ca56dc3a10c0915de1298576941300e4a5547d388864d922bbc25705f1093e7a285e52555076621b84a282db16443c983df2395029e1f780a7049e10740ec925d0aee01747fa934b195202cc0b68a7f025643cc46086a30cad15de05381d924ba093c20e857724c248dca6094d48b17162c77f84211aa1162e20f84251a910766127841d0aee029c2d583ef04a2096412a87d300e202042b8858b14125304a6882110e2a4e94135828b051e0a4458d8b3b166a2b6c181838f03b12826053824f083a1f4c040825504a228241ec812b21e6151487281dd051e4aec0588a5314ff32dc20f8caa941316ac1f780a7049e10743e9857104b215dca6882110c723c549878b37050e43ca3e9c24f083a15dc2d583ef0ae21f4ca6094d10422150c255828b14751f4e053825504b2094411d824f083a15dc10887d307b24b4491b8545091a430c45e8069082e05b432c82f90d66453412780a7042216ac1f7857105164b4478347e18ac250a49ec92128fa700e43e993a928511f4e69084251d1d093e053824f00ba1b3c053823b049e0174654917b0aee1f841ec8a7f04221f4c5918a088fa71f4ca4d4a098422029c127917b007253145044b23814e0844127917b047600e424994c528dd29fe2bb80a7049e45ec11d87e10072182c31b8211298a29fa3f0c03929a20fdc40f87810fc20844a674a9382d204fa1e9c1510309093e05385ab01220fbc7b58259091e409c82591cf24ba05b4127862f236e114c3018605257e162433086630c9a196c2738a530e26528c2a394c121b60c7418f82370a1a519426c424f814e3dac847804f04b2093c1ec862d21b608440e48039273a00e47e28d1a849f029c2bb8f6b0422096492e83ef088a412c81385dd014a09ac2d580390ae253441fb8b2316a620843ce8099049e0f4c1518b8903ca0c74188831f07160bec5498b6d174a0ef433880d3068e3eaa127c26b052a0a5c575824f17113dae0538f6b091240540538f6b25f218dc2a394c107b209548a68509296f05a40c652f9a5f215dc78a549b8aee00e4a5b83f7103e20843c0879d013205043f083d90a8e530431b818f1d3714248a647e1a8523a6a127c38b03660c0c12787e107793dae10892f9014e09ac78580391aaa02547b58baca5f3532c97c80a726bb122480a43d387b20f4c66a8cd720514be605394cb24ba08441f78445007216442d5857125f22d4c1fb949b06d6205c6a58ef90bca208c9ae54cb842208eca6587d3814e122401c85910aee5334a67854709521f4c0c854cf8fa63a52a66c60b0c6e53441b554cb84225312987c60f261d53163bf92f98072526497c5153989605248a947d38fb61f4c63054a387b218dc1504bad8aa63c0a2bbc211014e15dc2448bad202a16ac1f78571083a150c255929b0516533c51d546fa96e0fdc40f878128523a4a5d6c0a70aee122438c8bad04b2412c8e7862f24ba46dc22986030c0a162432d8712a36f18bc9d5501582d202e25e2c437082d2eb601c8211178a1834a5b86d917592f161088039178a29fc01c919f0ac246dc7414bc58aa6029a53fd4b728dd15de38c80a70b560fbc2bb8a7f00ba45ec6548639298a15c497c8715178a1c0c7854a7fa02a10742bb8719014e16ac91b848d24ba01a420b82591efa18e4a6292f914fd405680a80a728bb05a481350158aee084480a51b788f646da80ac03925f2467c78545778e32029c2d583ef0c3215dc20f92d100ba45ec7a39015195218e42b894a329954b46212841f0aa6350a2bbc2110c3215da8dbc6d907be16448fd91b69e671584a2e4a09a73a3a32053d2d1083a28249f68f33014e3c5450492d1083a150c255860b0422029c79994cca9ab355ca69c4211e095336a6694d18ac23a527fcd0d91ff2434a926d1cb102d3cce50492d1083a150c255862f0c16084436c924d0b2252dc2e3cf330b8d533e2b08190a49b1b6492654cd8b223ccc2e054b78ac23a4aa5ac4810fed443604a879b110e1b644274ff38526063a504ca0925f208440538f0d1e661b642ca85c494130844968841d014e16ac1f7841f084a15c450494a31a863c1409586191476023414a8a7e9413084401c910d012a1e5441f879710361e6c3e2888708ee) (ReplayFast.packedGroup 6 0xd2419d8b62a8cb1104446545b87ce0124819544589aa4c2a968c19300764b42a1ec04121fd50e68f787a0a86b01141fe502b808e054c8155433884a03ba3dcc7b917ce108c64e47b9884a1ee2a18c209041a316aa13c3e123dd508e12c848f0b4218a430153fb85d20b9c16e82eb2961403e01a900ea1ff0ad415b83e921fd4fbe1f482b5056e010c87f53e780ba30f27d5c2fd066a3eac40a5153841a454a88fc00b223d4f9610592f8865b030c1969432a54f4a9c99453dd8d1e199a9ecd4310a610b6616c921888f700b4211847b07c2025407e879310464fe42efc5df0fed4ea60169498a73b1644a11486d8b22183c4365365840e4422421c41d237520e641c88428d9f011c36752858a724a129a6c8870ff14d2e95893dc946f081c51b53478c1e0f8445091fd107d4c8e0ab9320a36f46dc3cb5099805a01dc84c90d8a61f1794630527b88463b92933c3e118951eae07a87aaa2f71564796509387c2523a2dfc6d90b7d40a6113815724cd3e2634582d0816302c47a3c04508824fa2652c46b0ade416a0b9cc4b0f2502c60588081194502c6040805d22f602c40b98c3d19490bde20e936e82e705cc058808122f63bba058c0b100ba0bdc61ec3e7008a40ca58ac457027d0bde0408ca08337082404a4175806e2c52058c1752126076c0ee804300ba030c8148c3d0166115422b80b104aa00a47c4819b02aa196c83c417580ba32a47a3804105ee05d404242f780ba32a417b88c09e8f017465480811e8e47648b38da51cfa3b7c1f08081041249ec8a98ec4a457166c0c9922aa3b301142208118958b21fc2e04173958a01740b94ac580ba094412a804508822b120b9c0b3008a05cc22091d8958b04a40434ab99b4a088c73e4aa1958a2a840d18ab882eb04a41288174a4f70f3402e8ca902d249ec1e952f983264fea978c225044639ba96cc20d041239ba968c2bb035d459e8338d6f007635ea833c037006a3892796c14305763cb404c47e18fca52b2367c22728690a7e10592128203522c744408181020404095804100ba44cc17b8ca9053e11548198c6d22cd0bde0ed81dd0082017465482eb05ee4d1c5298287269904060408100853f419c02082870322027a040d471010104be20f8f0281f3089c14f40c789924a12040d17b010236fc063812f269608ec07c412f818e02047a390c4818f49f404080c7035a36d207cc0c701f2107404681c9007e082c3f040f9a1a203e42448081025e1b3a063c0c7010236f232ac03f287906b601f9426818f0fbc96881db03ba01746548169016a02cc143828f035a44f462c82b7018e1a1c17c86550ae54b4683583ef00ba44cc00b81ad88b2115c226805d195205a4059813f242a325436381ad0516174252bc3ed089e11742eb8a570ba949361038d98a423312c40b46cf80ba306436751df807e477c63051b790360fe2862d3ef1b69201e1ef859b249a456a367cc1d218904066c08081a4fa020408e921101020174849828d0d9d0206040812b02024b645854101814e04ac040917b0072201c04c92d90201201e1ef91b70f2504060a281008103020408e92d901020fbc08e8807242305a40a68184900f424c0ee805d023a0f641468293053202dc059913d18b24b440bb8c95224a039a040c12b25b20204104820d1ce5020604092111ca5020609592d9242245ec7a38a2f0256020401c816921ca201c0c681850a6e050404c8795107e125c72d86131cb9201e02e8169016602d4654829105120a3462c9133100e005c05852d9879a0f4e0b483d2a1cb04ac2a290e4a5a3481c3ff85d28163115c058813ea42f08246345215827e04e40a89078a423020463a4cd3a78a1e4a1a5c34b147d1e46108879086c30d8409e4657a4f20252040d27d19a6029c908841d07de020453f90f303b607749f48017025601747fa8ca90cae02d4059844d08ae11641478287242e175a669d27d1e8e4854629cc53083e334a90ac3cd24fa107402e8ff51952029c01c83ef242208a40408a7f025643cc0e481dd03b6195c05a80b3030a113422c828f0282175404c85590f361e5c3e2881b07f2484c64c4657a0523d8432b5211883a020498251b798963c4280bc37501d1102e0ad901681df03bc8db9211242a31d4a1c8e5308ca102ca61844314124f1c72d521581de45d41048e28a42303bc8ba8dd28873018c21c93e4a36f03bc05391751cb145c61068ed4a25711c493150278a863d927d2c29d1c7f0b847d242d988e200e441f883d10821e5440c878f225645c41fb83f528b619e426193228203052471f40ef82020b64077501b80c610e47fa50158a86110c2554f078d6a144a16cc2c7258503be78380ef0202032416c840b00720f7c09085431eca1f4c2438d3322a63552205c35900723d2c82987930f2e3ce4411878f081640520ecc48503b1405631a85431eca4e3c243901485b3040401c80950f2a20fc16c92191a950b6608080ef1e0e09ac05380c906b20b6401c80950f2e1e3c3c98f391e9632e495c84811749405689f8f02881700e495c847d08161a6c5d24fa585be09a25d2c30900a23f9c05481b317492f5e0288fe7015206cc1ca87f29133030c0a6813c85b300e404a87970f1e1e4c79c8477202630ac1ef8f4b25722f5c7f3830905b2043c3db88990a7e18842f087f69ed70b1c1fa4f0781de))))) (q (q (q (ReplayFast.packedGroup 6 0x39a430b8e930a2e46a22a8c4231d06107455e85ab265215bc749854f0aa24cac24586030bfe104c6f1823b0e02136c02880ab271614c296bc02d25494b0602290a107fa1a342a8856ea2c7087411e9162a56f064488052ad992a174290bc7e7050146264648e68a2f70054036914907fd451e03383a30171441e21e93c6a1e33ce499c4fb5845a3d0637892e2957b4adc23f8e9308e63a2455e806908de064492e84371d3b4ba47a04abd88f23a0a35dc627095116ce2a585b30d76451a2aac61708ea12720e1c1c30aaa162255acf71012d2ace0ff9380954b1ccc7da42c185fe035c16048698d321524434433f867e086410a8e6e867f3a7410f8e62867b2a9419f833d15660cdc55a433d868a0cf455e50b389fa4ab2851c6d9207d417e05b83a901693f160ac90709f3712242544f6780a24ee2766c451275528865148a2104ea286a615c037185532366179219107e01343ca8477254a31e600291ee98c301a424684169147010c4514c5588d63e125eac2b3056e05a40a6813691470ac415b88a295d715e494c427d9e6a318207ac1d304f9013607a804d19412b9697a8617107e03f43ea8ad980063d42518c4771fcd0df60218f66809b013407a8cc715b228c41be803928625032040c08101dd2b66518849325d629fc9f78bd486fb054415982b1079a08a41be4a31983222560a791a6809b331c07a8895009909f602893b1257101369fd804d024231e460c8121084a0ac462a92c30982077e0a680e6809b4fec019842505ba0ba40ef84930cc619446268c8318d215cc5188445190631a40e982dd05d2077c13e804d18320ad462a8fc500a230ba13ecc8305d20b9ca388c2f04be09f2518c1d305622bac57281a505762b645188c97045a306263cc2b1056e011ca3d4c6f85620adc023947c981711b47c24bff840628225f5c05126f52f5e019803d17b928c696180d727a90ad615a82b707d24dfa44accc7112a010c5188bd5989a2d76264908e966f30bc58ac79b0f0231a48cb8cce9463210c60c489585620adc44a88a3823a2cda44accc71086306417482dd03c222548ba8c4c912b124c20e8f9b14fd210e020846d1d991df605885ac83e30acc158822703e1188622890f1211d10362358a3c854f0acc15b949a81eb331c07a840d1462228c8aa826b27f631a4018805108d211dc1538c19242e2f5404a8193228609343c987970f2a08ec3be8f390f1e20fc64b80a9162a07544218f4b01fa2d740788bd7112a14fc310484388d2107442183ff22f6313258ad049220e3cba451cc6927f6014423b82e905ba077c58a88a318aa414c3c98f392672320a451c2e9014a0b9c12f8c0b047a228a58ac2e9014a0b7463481df05ce097c9fd8c8304fb014423b82b3056207fc11e81d326722b545718ae10f4a08b43f38c97066a09f2518ca3118d1291e86c8097186e05047b34a31881a11dc07a83e70cc60ba415a82b3056e291c60c80371462485c04a879b0f261e0479c9197199e1684314802921fe013c2c480ab015208ec0b08b150c05291e2348a3d829e41c2518cc8305d20b740f0840d01ea4e0c3c98f39228a42cc655440d881a30bc07a83e7056a0adc9f38029009e01a451893fb293231548c48a3d17d631e251ec423005a02543cb878f214528c663493e707ce0ad415b802900d2013ca388bd9182a302c211803103a601e42efc78f282d103607a8c2f198e0f9c15a82b7005201a433182e918d2103463e858d146200dc1048a3d012a1e6c3ca8781107e177c6554a31a2aa3062206d155183207f463483e7056a0adc0148069009e198c1748589284632aca4c8037012a1e5441f879310461e6c3c08471081a177e960930f199d03d62ef80f5185d228e0e98a1a83e30f341be40f58bbe03d482f8cc7008a07c411d823d049a320c3bec2e905ba079411483cd053a18a466741f18efa11dc022802b05d20b9c16e82eb0566228c62a825f148e025445781f1228652c2451c04505d20b740f2862904524fda3bec477008a00ac17482dd05660ac40f2877d04520f341be814101261e6c3c987811e723f9c5ff8bde8efb0b9c17482690056315450d88af0b3631bc64640f5a0be31a42ef8c2f0056082404a879b10061e043e294c50096012415382b1198e313464b84690576050c51891970326333c79681a70b4218a42ac85d10da60d6c07a8cab086621e41fd40f588ee1e4c79c8fe70f2a20fc411879700a20f8421188a327f21df45ae92e70d3203d43a092d6946308bc5184bff97b6465c5ff45df8bbe531602293faa9870acc15b81692937054409b45df8bbe012c62645df998e177c82fc049183109fe82f827e8bbf485c2ef4c558406082462a45df805602543cb878f0bbe530ca4d90a39956320c63481d32145526e219949aa9871074a4dc5df005602543cd87c508d221e41fd8c83293631a243cc4c1211d177e00a85df083a108c43c8caaa11f14e49594879a11e123443c45df802a423c2ef848d086621e632c84168bbf32ac015847301fa02543c9882307c24fe42ef8cce8fdb21e43f654ad846628faa55c23314314b062029499258146b620f91aca93715640e99212a933124c17482e705ba0bac53f8cab1942108c9f394b0a91f1f8c13e548b80a24ce245dc41f117551be79a942898df2ffc0e98c6e97d72fac0e98c5e96c7) (ReplayFast.packedGroup 6 0x10844004d81a48a4ab4389455180961542266c4630999346e24191ec993317e47be4c6d808a45a2635c21d2909319e00b910a97c713240a292af21b105f6868805d02f92f360a28f7121b12f2e7768ea70c363bc25cec14902e92e6601b809496e317ec1d5871096df39847504abd828a436436c812294eb0e741d4818c90eb20d45cb884d906a2132425c875172e20d442548758e461cac38e8b9c909b1cdc5e648358e7a1c9c41a484b8e461c6c5cc48358e662f2a36bc3a91ec116ce146831728c1103e09584430a86023425585b305c60c7c2898511096e4c242528463081e01747fa84e7082e13643268586881f150c221812b011a12ac14781bd081e097a362c039236e02622d9c12b088602342a181910955103e1ce83a9264d064614787cc818308f4a479338805f16cc73e802f1d1203046c093731c52103c2428e830912378c22b8191029e28f49508d1b002e108409c915b02c2482a2d9c0c1243e36022a8c43d0aa1057e0af9320881f03046c0840f28e2378a266c43d26d5103e0608d81081e487c73e440f881e3a0c02d802f1d1203046c093731c522af40c8803d029e28f468d842122b620642a190b8881f00bc74484370d8903060178e89032216cc9b584cd1cfa103c9398e2907be03046f1802f1d12115c243848521c23a4c741816123e647f43d0440f8b66133473e83df0182378c0178e89157a1e4c79c88230fee1b5c24384851d263a0ca2c805b1e8a47cc46485431d221784734840f0c6a29da36bc5b30d8b00bc744819126d516ce2668e7d007203046f1802f1d122af46338c6b083a45d42d987930f2e3ce43c784431a36014403c8ba5235d16ce2668e7d018203bc5f18e68899b00bc744843d099a38a40178e890096154626a909a899b00bc74481910a86133424284a4899b03046f184cd1a36014493987931e7200bc74481450f323db42a18abd1fce3d9c41181911d064f1420792b30a4a13041fd85511d264d5c2f58a748aa300bc7448191090e15942518e950c4e1b64748440f805e3a2455e81910a7614ac74a840f0aca17ac74944cd8182378c0178e89032210fc022909b09824adc714927325661e4c29b853b1e72129474a8487090a530474991891d0503060178e89018239f421e802f1d12064436640c18182133226ec3c9031d03060a0802f1d1212246368c69028a052471480c11ce513361ef84cd1a3600b455e8c6718d649ac3c987970f3220dc40d8f6d0fee137429b85230a4a19d426185b307ee1074210936f1d0513760178e89091206446338c6b09ba148c2928675098616cc83283f689bb00bc7448489032214ec74a889b09523a4c31885911d211336017927d1d110cb628b832c805f00bc68d8493157a064429c84cd220239f426e8d810072503c86784c11d060404936926289bb06440178d1b1f8a13360178d1b0322133451e8d80899b38a429c8abd0322423c0a2900f0982326420e94351cf900be0178e910aa220fc42a8795099a378c96b8d8109ba39cc0a781911f0a38a47c38e7d0bd3051ca4944dd829e2af40c8920f252e39a2266d47125ae36020dbc79525ad00be2a8883f0f2a00bc6c090a7028200b404a81fd10821e3c41e8f3910322af40c88c6718d649cc0a48e291ce60484061903b1cfa0f7c21290e307ee4ac445384c10ab2163c6f180e70bb205a41b193b4805f154441f8819005e39f4212803307ea302c64c402f8aa220fc42a8539005e13049c085231ce605041169022805f14e402483ef0aa220fc42a930b25fe1074219856b1d0606dc739938b005e148a0dbc22d02ba408a017c551107e215429c85250cea2af441e882324de137426d931900aa0f840db8c6718d60ccc25986d71d2a00bc266884b0f1201de2a692b0805f14e42a888410f1e20fc064802f05a201dc08380d70a8a2dbc28686250e9e4ac474985e916e106de2a888410f1e20f4411883f10aa2af40c88c6718d61b1473486170c3e3a4c74a8fb51ce64dec73e80490a724e04985841d08663a0c1f08055263249bc26e938b0a4a148c33a86d725621674432883510ea21342bd84cd036e033601780cca717051ca598e28a703130426a8523028e38a29bdc551107e2064212803307ea130464c92e9808e52ca362c551107a20fc40c81910456455473e83df084a00cc1fb8559226e312c7494551957a06446368c692432107421284231cfa3a0c8578e290aa23a5429e849d0c16187c30c86131cd23a4474986c525d23602362c5a1261608ac8d484cf0bae1b148e9888ca5d3064493981450f323db425985251ce61b4c11492468aa348642128e7d0322108c74190af1c52107455e92e91b024dec748937f1d26122c9398539266a423c0a287930f32182c30e84c1106e3db473483fb07fa14942a880150da61b8c35784151ce6136c1e793d8a6ff183c99a537ba5d2360490c84231d06109473e841d26fe3a4c90c84251cfa06442118e83215e38a420e8c6d18d249cc847879309823ce41fd83fd0ad600549bd938108b2168c2718414a7034634246913f1bc54dee6368c6908ae4dec20a537f891606448578e2918da31a484784c107f60ff400a841523524dee271851723a54c3e2a283c726f94ba690c84251cfa06442118e83083a31b4634930b111a134c2678539266a182c2a88e912262474c37385d70456)) (q (ReplayFast.packedGroup 6 0x31fc0f386630ca2320c65594c50ade00bc5138561194210c44464f3d8ac23282652cc7f15ae320c5f986630ca215bc01790f9279a328263fcca52956329456b860b18fe32f4a1e86630ca215bca32802f1942165453f943e994b2b5c79e8ca529a316ac8845033809e40ca652c6630ca2329465e943d195632dc01788bb19413cf679e8ad70c4e50f46558cc7299f51bc0174f3d9e7a2b5a9fdc8fb1ee71c9c47a4f3da8e230ba56bcad7185e3cf47b98c19196e08f402684770b2a458c001800103ea428e79a92ec9ee73cf463f8c8318323cf465e85950c5a3cf465e860b18d200dc8518cd49e7b18bc641802f0c162b5c3138f73198e1944331856f24a630646178ca10ac23cf27b9c62b0c4e52ac9fd8cc69e7b505443f88891e723dcc3ce8f3d262d4fee9fd8c1920ea1e6c443859521fa3352a55c62f19052b5e56b945d190531fe2d58629009a31fa56bcad7221b16ac3139109809a32da582c7d522112b5e247860b198e443483582dd05d209ac0f385ad05660ac45f98c19196e328401690530b2a1e5481f883f0da6492c65582b500965314119802f189a2c1456b82bb07620dfc64b510d84d60ba416e94ab221a09ac02e903304662362886d10d198d104626c8410a21b00ac315860b19aa443460c54ab83ce5314a5554cd83e23242a65c15d1f0d531693193faa96714f466a549b847a309aa4ad3c510fd524e3f29116a8df08f4a379144948f0ac415b9243148d523e1d681030e2619742735485872a03c43f94aef884a2bba53cca7914f61c6c53e547d8c6a31647b2547b99c2051468146ad8e621ab2a3cc3e707da15ca7ffc0391ffe0fe2a25c01d026d43461f583e709b1288e9008a229d2708240174d95a1a215ca598c3a10e252c9e74682091b712c966ca86d91b212b461028ad095ef3adc0ff8e8a95e31dac3204aef88ee3a4a555c5ad1d512a8e5558aa3164e2cc2551c51f0a3a2c9254fcaa3153e147428c8a9c95472bc457b851b15452a7e5778a9e964f146c5935435a18a3692a18c20315a13f6e2328fdaa2770bd489d541f842a36921c9c393064d5076227845d0bb1505e234840280cf019c05a4b05a64a080c5824c5398a643129b8c45526e12b2e398871f15954fbe23685d0a7cf14e49074aef95de147c57b51c184be47041304acd8e4a2b3220dc06d0916106a87bcef10102370206fc0df21ed4f860588d69010237fa9d0ce3d028a366a71cc1451c7149ee96d8da49d971b747658ed6a40348049d0927b1dbd4f6e2e4856ca7b3083c6cb4af98e362be29dcc51f0a3a271a9d9c0ef1bfd4e869008d389e9700b47a54ac1873641e2558c06704a202ca556c6e3028e13245604aab955a2ac428c8aaa837f13dc20b84e6837706fc0dd5301806612048e2917501261e5c3c787931e724c029ccc12b08820232866c06302564332063c539018d43469d983fca13b0234633909d21a14e2e095806308764ad28a4c5fb04c1432636c906e838f104c20a854f038e199c8a485170b524322063c145006a107c0634e9d80d2121474e925c81db016c23e80eca70b12247b2520f88ee483c88b51eb802247aa9c0c477102e206c79c8823108247cc9bdd2e70a5612620ddc1bb00514dbe3368694a6871b243874e838b2a4d0a2e1ce830b854dae26492b2a6af14ec9594f918c4e3e42133c1bd04cd3da62478f68836300c403a41a98362000c0d453218a824c6a95ec44326294ade2ca81930b8a351c0fc52af8bda3c42799c03f1e654ab6325865b0ae94a865e382a2a4d30fa4934442f905a10ba934c48508c122fe45f92c48fb33db43ec521d834600ba8eec48100a243ea07ac03101e942a614f921d2829403e8f9884722553f9601690a925553e5640c91dc9f2711a49e046bd887e1af49294d79828a403a5cbc60b10011f863f093289667082c86f4b2b88ca1aea372c48124d11af6022909b099e150c09584cd011a31b4a0993e0864f1af419386e48daf0c443ff43bf9e26534477843bb837a1b5a169c3bf05a60eea594c72b177d2b4e3388fe525892b467ca8f92959f2b3c5948ad10a5e2cca567cb2b159e14a45694b2b8a5614b4595483590962e5c41a8b9a96173b5c585820b1af14a5e0318435008a448404484ef2812531a7a9c03103a63d4a936c045086a018c045526383a600ba91bcec524471584017501d8a8a4072425c70110951aee24386baa3cb0ad48f24a5787ce295a90dc61d2895484e30e941ca4171874a0f5201a4c248da8fec3e123f9231e24188c6a3db07fc9c241f182ba07c285ec467278d1f2e06187ca858319f416050678072419a65ec04d1979218e23e90bc8b2711fc431455d8aba164a836c03f20d902ee23f80baa1f7081487d51b78d9211822b2c5410ac903d68a28f5b01e93cbe0e9802d27063cbc3cb80092731462623590aea30f01740b493db22f945a602590d58242135486a5129808e4352885c47700a2488c97b40ed8c0a17fc11d857901d94346633919aa173123c82591cf14a540761eb91869f6b183ca3c4f7d87c2516279ec00100063cf27b8c3d929293bfe20f8efe9d4300c40e9807881eb03d40e981ff083a48049094e9583a64af2749c49b243646ba748c0330f1e206c89492b89d07221c9d04e7d8b2247ec7a64e73890e4072734cfd104bd39862ff8fd120f938a622c85d09bc7) (q (ReplayFast.packedGroup 6 0x320c0f882a700de198c32884670ae612a466382eb845644f20f8c1e705d20b9c16e82eb296207c432c84670cbe07c4641865908ce079c17482dd03ca0a9c5ab86630ca216ac2ba937317ae00bc33294b9199d199603784670cca15042548457029e3112332c06f0ca20b741588fcd19aa18348cf8b7317822bec1108fb68cbf01bc20e8421284a129c655845924d11966a328c828c731644241883a8adf083c31c41f1996e320c0538c1919060a9c63781f10ade30dc62d85ab0cbe1944332814f0dfa2ab22b7cc8303e2325c64181f10ade0a9c0f392eb0c73064c2b085950fb63ccc7b1881f06823a0a2b7c20b041e316a21fc2091411100e1268037041222ba1a5c0ef18310ade400879283cf0adc64181e718320d2c053910886970a9c65041e7990602c4153929d287a31bc0f88cbd03ce327c6118c9d187e324423b83e10a72051c371859520a9079e641929d197a197c0f886510dfa0a9c637866509b2198c2ba943d14fe2d5c0f384030fb6207c3e28c9725a2313215bc06f20290a9e641863902f3228c0228659016210fc8668179184e311c653814524e61e4c3cc8f391eda47cc0b090e5054e330c2598ed482f3110432c80910cc6194402685ab18d215bc11190a108a201342d5806f05660adc09f813d02f2054411b834a887f01bc21f93a48c7318e403787b88c73320c32c809105d20b9c16e82eb148e32dc02685ab296200b40f2802f0c722e643cd8781114a01bc92e82a329320f6423994b32021291e6418cb70cb232345238a93009a024c3cd888705660ac45848ad7079a0e04369912f092a213a56bc04d0b5601bc32f86510dfa2b5c5638495225d2c26026815115ae2b7e29c912e95af1b8c64b4a93809a0f9c15982b7028204f409b816115262f6c5ef8477248605143c98bdd1e72012c81980a8952711442118a93028a42bc0268c1f186e490c562cf3b1ecd2a4e93881450096310a523c02d006e2f7a43ac2b3056e2a4a3dcc543087a12aa32cd21f18311956425887517410a460bf80b480df0a44641806f03fe00ba31ccc190446331a148c02f0522082c0374291962a5344037829103cf024432886630ade32f40fe865f0cca07c47c08b5703ce31bc26c86fd0416100e62d8c370dc613245d74291997a01bc1488211180d0a46037820b1979079e62e8c1104425332037cad700de2c54884806f85ba0ba417582e715ae01bc05885ab0522079c20194b1183200b4145925d195618dc66a8bf30c722d5c6508421233d18e62d5829103ce1944331856f00de2b5c1458f2b002a118c21e83fe8807124c3318651166e15bc9e641e7996e19542d581e70c7201bc56b82910516497414b80b117e6197c173871708060ba417382dd05d62b7a201c6630cbe1944113846b009215bc1ff84030dfa13f42a287708cab16ac0f3863900de2b5c148828b24ba19640588bf30cc6197c32882e70ada291c3dc84450e2e2d5c5d38ba30bda2d4a148c5ab15ae01bc0588bf303ce197c32882e905ba0acc15882910c72195452392eb158a07c41ec81e516ae1bf414d8b110476316c8ef8c90958b4baca328c1127522f9a32acad700de3e040588bf303ce0ba417382dd05d62b1432a8adfa93252c49d48c188cab196432a4ac5852232da32ac43318c10a4603781e70cb22fcc2c885ab0c16198c32882910ab215b48868cab07c25164562429195ae18dc66a8ad700de02c417482dd05620794173865f03ce18dc388829116762c4c90e8ade85231c0c5f9406f97e62b5c0f386630cbe194417382dd00de195431a86370cb21c447e68b4b0ade494c6638cd516ae2cd459d8b390bda1c9c584829116352d2e32a8ad70c6a331c5a58bf3049a30ba5a5cad7052e0a2c32a806f03ce0b9c32f86370e2218d433186510ade494c5a58b579e7a00ba5a5c2dd0ca23f345a58b5716b21c9c66a46558caa32da5ecd1971e6a44fa45bc8b720a52c5631a8cc680df0ba416e82e703ce01bc1758c2f2962306458a905280df2b5c331865105d20bac5ec945b00de3054218888d0c6a15ba60ac65518c619546138bd917e6120ca2d804f23b52f6632a8b3799422b5c59b8635196d2cde0178a4703ce2fcc305863926e6331c62685910ac243b2523cad70c6e32da32acbf3009a291c59b92eb194219540174b37805e079c5ec8b3717312f66523804d0b562fcc30586630ca22f6460c856f22312f6602682e905d601bca2d8bd9182a4e744504a4797e64d74a558a47183230bc01b80950f361e0486f4a47808a01346038a470f2643fc7be8c5ea9574d7456b8ca1009a51960538c18a6bb2fcc305804d0b2216ac33186510ade5194637802f1942313479e90ec97e7079c6674ad783ce2fcc56b82e705d209849ae543f886e3182886c43118c12fce6418bf303ce19625f9cc2f221a2fcc886805103ce182c66794c51949443656b935b03ce333c6178cab005e43e68f687810f4a2322652c24309064de263fc42526a50df615882b706f92ab626c8aac95af079c65b804d0b5618f20f3d10d198e0b7432881e70c5a31fc56b86630cbe0ba40f886f703ca15bc1588cd5192e00bc36d8a2d14a2068c54041e798fe2b5c30582e905ba079c6528c8321f232da9a8d41520164ce287ccbf30cc61944a62856f005e289c018856126a2328488c8caa994b329456b82dd05d2) (ReplayFast.packedGroup 6 0x16247e84b1f890243ea58ed30b111a13042ac94770a4d2c5e308821d194a090c0008f789623215429f86d90a4120b618e882c95a70c340698ad295231b1c37e4a5185be0b8416e82e505c64a423f9c9790e6625da3e7c39f073a02e2327c0f1071a1fca15ec677033e0af43e7864e8f931d7c549475b81e60452388c7611f851b5e2e7909e8d8b0ddc36b46bd80864272149c31705260f6a1dec307077a3f049b7464f84da4e9a2c0c6831525044e17f81128a1722ac92f44d18e22192c54944af8d42071417c44ad8bfe0714302443997162ea419d8b7e881f11a41fe41c3838616241f68028874b0e2c0d983030f910b3621e84632535000e10e823d22c61654001800103ea3cd499c41e9847a3a9a0ddc12b0a86110c626808d03763dfc255806f059a317485a8c6d03d10b362a18443095604ac04681bb031a0a647bf935b038207820f4c443025602340dd8c5d088604ac2a18c670956311c0dd818d030e02347bf8299189a01bc85a8ff502a248541ed865d0c961da49b041bb8a86110c255806f02560234626927d0b0210e42858b430a22316c26086830eb61da431894c1031e05040dd81e903c20bb403092b502a204c411c8ad10c9e366c64f92370d8906ee221812b0a86023462d94c11686319c1f38045037607820f4c443025602342a185810956316c21c862b03d218c42568019074a0b342b88556874b150c22184ab025602342c08c5b18d21442166c543088612ac095808d0b0210e462d862b03d2530431885110ed21d6c2858683200a2d0c03784ad188e3134207849300e23b5c32783a50da2199c26882cd0d7a2944588833505fa2e0c5c28b811522291c20380f3095d2c465a78ba1255e2e5235ec6bd16220cec5b48b6b255e2d22588cb5f16c214a45b246bd86820d245be8b7b0a522de2327c18f216a3e5c95a823902622c5a2c0c1030b02193c273812b088602340818543095601bc2c0864f0c9a318c58f93091fb612942338233163a192c9ad90cf16423c7c794933d1b0e1af476b862b062e1bec5884c638a86110c255812b011a18bc2738f1f26b52c76221812b011a16043278103163e2c742738b218206150c22184ab00de04ac046935b1e520c5c6314b1f85da3fba58ec5810c9604ac2a184430206193c9848fdb094a119c04684ab00de1af41198ad10c9a2c7c9ad90cf1e3e17dc794933d0c560c7c18b86fb162e2c7258fc1030b02193c27346bd874a41e22c0c543088612ac305812b24fa1af4315863129822c8435984ed0eb61da40c7814118de323404885810262327411a8b6f192e327c01c8b1f0b2a40c43718ece963f32445888b1f22b237da64fc141029a0b345888b1f1bea45647614c9d808a426a2c0c12b088602349ad8f1f0b02078264bced7012204ac0c784ed026208d45b78b111923503c5044c8d98de150c22184ab0d7a18c4a608b210d6613b43ad8769281e04ac2a1818f059a04c40a78235162e366a637c12b0a861af422184ab164231a63b48c6382a2063a62fd43115a236f2590c4430a86040c0958513096e4c242668b208d7b040c2a184430256023435e86b50a2612dc590cc5f09cd2c7676d8b1d1641317e86784d898bb150c17682e705e20bbc8348c5b09ce193c25b8f0698b7142c8018510874b0e6c1d29326989b1a8ca2f4c4788ae11442524c438a7e524c8874c3f8a864e12416c1bd10592ede01c93168caf11dc32b4bb5976a2edc3998b8c986f10ec2bf9358984749e49c14c1f8bee1dc260cc4730a7a305698b900d222d30464458a58980f3ce42c887f700163d7226eca53023613725f9c23d1ef52f9e35186a108252f7e10a8f2e968f18a492342bf81b20afa5a1c31d063e144258fc37f16223a7a58ecb43163e1c6c58e4b438e4e1c845a14b21968e2c843998b4497bb405c0724bdb832609ec3ef4bd78de6175a280c0390a012f0637386ed20e51bce37586f320e52ebe40e8f6d028e4a325d3c6d923552e8e2128033240514060fe8500837f06e42f686a881f703ec0df4b998716493a5b9c3b304260a025acc46307f5215e26483df0a46214c42b87f71036163c89a90d296af0a2c05b4b538a724bf25a5c59108ee084412688af0006000485191e6967713049e14889843a3d3443f88891e721e747ae8001262d2ce629a823b0e02181257dc21703a62bea58dc4231fed09f612692ed163609f259bc05108ee00cc21293be82a7030c0a980471f292cd68be8169029a115c86e47118ea61c4258dc42500a23a443d192ec8b6300e42d84b158902090c38185f4962711947af406d80da160c20b486ba5ea21ac9fc45b1900216c213fc27f23d92c2623a83df1565221688786d90a7648b44424afb8c224dda107c595041e3dda56cc22320a52b5e1018ad926492ab6371912e8f670aa41c687e90f650b5e06a8733249e0b5c7dd4a9386363f3253fc3a120f920b61d4942e8f6719dc1a482bc85830b043d981148dff0de47d944af8f621edc37f882d09c210a425783ef09b1291e079811286db1d341b683da94131a148cc41058d0a0c5416740ff820a03fa452c0f10229044607984b101ae13847d78110903f4d0c7e585d68fb71b8ca574665840e4be2331c6d3225d197e15381f1194119662b985d08697108407741f183e244240f88c830a861964663806f095610749c2834a8cb3)))) (q (q (ReplayFast.packedGroup 6 0x7a42e582fb063e26a4188860b02460f9c75385ab1d8a08b401781e31b4a2fcc6ff817d134e15244bf89ad0cee142e2b1885f0a1505f609182250036008422a87330e42280c0be80b70bf618fa17dc1e905f624e409183e71d4e16ac11289470cb224f44a68945113a0c841d987390a9219cc49d88ff1286158c27d887112821e1c7f845b383d20c5c46a41e99272048c1f38ea71942328c11281e90de63b141d987e30b9a25e449a895512c6255c2d98fcf1dde253c2f6896892f30f9c6508ca30de63b1409182011d4d1f8e112812307ce3a9c6508ca30de63b141d98fa10fc626ac30a8c471dde1b044bc87128fc7048c22d8025164107a611281e918d230ca141c45b004a060c0bfc17f027107a61f381230c16235459e86271dca2ea40c883b107ce0fa476f84711d4e30ac6ff805b03d24ce43f182829753235459e8627175217ec1f381231d4e0fa476f8ee508e2182c1128c2b1bfe016c0f493790fe607f4a09941c98570084601c455016d2ea646a8b3d127206449b84b3d824618fc0dd81e296430f6c1cf839b027d252e397894a92730fb41f48feb0b12071449c83e70246008422a81e9016e37fa52bc2e11f0527de1f683e913d63fac4a2497988ba0fb422a83e9164125de18f8c6892d71a7c360907292af16cc7e79370867f0cfc6cb8d89042635ea3f9c7f312d519664fb894c8ae71114282808485170fb41f381758d0215ca091c17502462ea41f38ec50c6a0f9c00d85db1b4a0f9c1f4820d051602c459e84452402255a145c3e70cb2236414588da87bb1424042417588ba113c5d4812302ea175411583e707ba3b14777802f1b4a00dc8a94175844a048c52b83ed07ce15cc2e78681186a31cc62e81750cb33bbc1268dfe82eb25d44bb872f12f1048e5d4822508ba0f9c22a83e90c524afc6378ca102462d3c6158659186a192c598412387ce2ea4762845d0c52089422785d50ba208ac01786d31b4a300c091817498e7117422785d7051230d232cc45d089e0fb41f3865920e531be22a845d0c524afc22783ed07ce0fa43288c6905c21ac42c490730bfe1966360865898d311742278fa11f9a1a042e8465185ba19447e64c2b8d823efa5d4c3e7194608a422783e700362ea43058635013e31a461591c2935326a44fc4c69889e006c04f83e707d250d4017820911b1318e104865698570f9c772802f1b4a4f841048c2a93ef24f4399894a935327dc39989a897530f9c6508ba8986b30d44fe89fb0e6626aa62ec02108aa0a2405b4c33986623ca623cc470e561cf45014c5b98b61cac39b8a0498b727fc39089fc988f26c439189ac986b30d44d7872f135930d639e8737140130ce47a872f11f1300e22d8025028246c25ebc5af27892e861018039047a16925c5c47d00052dfe013801b004200949c94b5789923972127cf391046093a2c6c1c10b19178e47785e311f52cf6010845516ad264e227801b013d1a4634882d08b1725fc1a0899285eb0cdc19a895081bf037c46e42f18d420bc417a869f2081146e227801b013e0dbc04e43bf8c2e30d2006c00d034d08965c5851b1d7e08941f3801b07d22e842c58b3d0122176c1df8b7f08890efe1f38571077e26e259ecba10b16146c75f822507ce43dc59e4ba988ba113c1148bd697430894786458b844a0f9c1f48ba10b163b8c2118d3e9743006c010912c8a37089400d80210a362e547ee801b004244cc03880830a0613c427c88cb11ea239c4728b0d061a03cc7de4b9587ce0fa45c0451b844a0f9c1f4851b16fe2e0690091c296ff113c51e8dc08a370f9c778822507ce0fa428d807129a6470a59ec3e707d2162c8e1451b803600940108027272600e411283e91e1a355c7828471083e2cf430590ab0a36529a59ec3ed07d2089400d802122663fac7868b3d08ba11544798fd10bfe1874789845d089e0f9c6c04b3d84d618fc78688f30c2e3c52112c1bb1aae2cf475f8b8b16fe150c11280270036008401283e911ca4e4c5c0878d1e0a498ca464b838a52239a59ecb8b167a2dfa5c0c7950a3649aa1b5d22306d508961128b7f80363b446e04b3d8a8611547b280a71e2508965c5822503762cf45bf8141028a130422e845b089e008422a802507d2311409c9097206e05845c08e511bae10848f98ffd21c52e061f484d720e632cc6398c3300aa11e48b980a896ff050422e844f08aa301460181451a22135c81b9072967b13045c19400844b3b6c5bf8edb0a8613040dd845d089e0f9c1f5802108aa0fa40a0814d09b21a343449097044a3b8c69f8e4b1c0a015493987931e722cf477a8f650ba23afc3138f5d1ded2cf637188f8844b3b6c0dd8039170233fc59e82251ab52cf60dd83e91a9200e422e844f08aa3d942e88ebf167a189c2d282431ab92e2e1f38ef0844b08943718099170b3dbc2934b8383760fa4a6a4b8187d2534ca00417d894205f25bfc149119d2df6079830d1f921a525bdc7070ee92de622992c096d7050c0ba4b69804a46c25afc4650c622d7a5b2c61f1b812d866c790e91b7d2d160198b4496bf151c7cd48598a7621625a7c4ad1f5a17fa5a4c145225d2d16212942090bb217429344bf802a005c27184bf08ae10525a1c53b225d2d06755823d1c052cf676d82191d7d2cbe9d98dee8e772cbc51c87290e762d12597cb3d16821c945974b2185da) (ReplayFast.packedGroup 6 0x275c0798998860725bc4a089cb121227144cb80f384e21a6403980f306050e9605194130a060bf40a5864b0d690bf64e189f307e2274a160c2250e72028c1f683e904f625c4a47838b13aa1a6c17d9413113a1ad47f589df130e1a0c4f082a905fa271c0dc83f1136e142448580f324a10af607582250e720af44b8892d05820bee17d828b13bd0c0e15583a485f7250c44e921d130d0b061c582250e72028c1f683e92826227435a8feb13be261c34189e105520bf44e3869903720fc44db85090582242a15ec0eb0762028c1f683e90ac6140c17d81fd069a0a2ca0e84fb057a22747f585070c9e16f476b837f060625b449589bb1302241c34c81b905fa069407887b28c9f27244b9892f13d62624486838b0d3206e415482fd0583496407887e8857b158c17d81fd01d60a2ca0e834d0a060ec40518507113a13ec16085bd1dae0dfc15e830387e23ea44e942bd869a24fc4b6898106060af2160c9c9125e24344a2898901e2067c160456381d6089439b83ed07d6316c4ba893109f613cc1c589cd13b21a6c2b189ed28261a044a485071f320c0c0d98271121e266c155833b0c9e3e722b1c2250e6e028c1f883b58a0626f217dc0eb0a06238c27d80a311b223941f888ed0b961aea130c3651e2d052e1d68712824727b41f889cc81d70bec11240a3844a0f9c09188710dea3bb405186d91409028e09180a3044a1bd43c386bb07ce3bb42b1814101d61fcc22d802507d21c841c7898f13e20bf41a382611226034c721867b0fde1fac3de880b076a04e40b4814b17163732130c0a3044a21c437a82610a0e217e13d89b1135e1c7c4d246f5814619fc2b181410246117422784550df640dc37a40eb8fe6028c2b18141003600948f080ea8ca319fc328896a8fe7227405146f78dee27f43a089e68def1cdc39c89e286c71a2c4b540a3804a158c0a0845b027a158c0a082610246089400d80251f52311c37b85490d8e0d8c55480eb01461fcc4fd46f7844a09847d48c470ac6050409183e7003600944d689ab13621c6c4d786c706c62aa44bf80eb133e036437d8fd906ce269c42f89548a9315243998727140916ce34f86c100de41ca051c22507ce0fac39385b30ac6028c37b88718ac6050422d80251f5204f2051c12307ce392437d85630282116c227801b004a04f41948367014635bc108924512d11bde4e980d913210d8e34586c706c61bda3f9c9cf02461bec2b1814107ce006c01286f51fb21a2c4f7898d01d603643f9836712ca217e0d28e248fe705043f1c45b004a04f23c3c26111c1158e2b18123044a0f9c36c8eec8ac7233c47c81230df60dec1f3856302461bec1bd89928aeb1a3c2ba46bb87da0f9c34085748ce31a0c86845fb88ba11541ce8ada84c309842fd865986de116c012835f027917ee130851b02460f9c2b1c8d9094f2ae47764319889e1154a4f8503094d09861f382610632113c00d8297013e048c0be88d88633048c13083e71dda18ec18c85fb28c20c6c2b18ec51d4e086c11a88d88ac70894227801b013a060c37d86588633048c13085630036008422e84550c760fb41f48a570b1218241d083db063202141f38ea71a72498c46a456387da0fa47f58957053218ea130c22502460f9c47982610ac63bb43068eef089e52e22b1c12307ce2f2c47942619dda1864772417d9d8e08449ec417b929a27c490e898e8247048c0be81c9089e05ec2a186ba82f70f9c00d802107d205d68998b808247048c2b183e71dde05d46ff824311b505d60108c0302470f9c6508ca302ea158c0be81c902460e74338826105c205ec9318d3882f7006c22a905702f643ba338c12304c5196632c867113d21c6c4f346718e4a1cc450246599402280c38f89e48523008422a82908b671a2426c417582ea23822b1c12307ce3a9a285c1b5116105d609183e702ea3a9a13dc27b140a1cb44f3427b8e721c844f44175844a05f41388563076209ec0ba87f3186a0c861d585fb0e2905d613d822502fa09dc1388563113a05d42d98739064105d622e844f07da0f9c0ba85d086432274190850b11b90c86283832112e23f343258b708a1722740be81c907ce006c010850b09fa13ec04589b7121601cc69c450b87ce006c01280e91c8e239406b88ca84f708941f3817d04f609dc2b1801b004a316c2858549113a16cc39c8721132227a427d850701d2274c7f489148b67259c4c785cb243a27c22b1c123044a0f9c6518ca11d4e1bcc1d98ec48a171c9c28589688a93280c3908a008a171ccc3938a050b9a27fa0f4cb41049a08fc6f4417d844a07a40be85490ac60ec418d83170a16252c4a64563844a30d44bb8949127a1cdc4a6454982fa07a449c812307ce3a9c6508ca3044a117400d8455004a1bcc76283b30a16185477785ff0d823ecc8928563127a25fc4cf831d0a9224122b1c3e70036009418b83191276250447f854981d23fa2285c949062e26aa0bec12307ce3a9c6508ca3044a16cc0be86f30b9a3b144bc83b312a905f62d9817d283a0a2c11283e703d223e432c831105f626b44bf89550e360d4c4d88ec51f520dfa17dc73311e905f62d981e9127216ac11285cb05f60c7c18889a902fa28044f8898f0ce21524285417d83d216cc2e582fb063e08940be8563135a1cc44d245638e661ce44f2417d844a1b7411285b31272)) (q (ReplayFast.packedGroup 6 0x1514045408391f2022c041854101bd03ee06b8b7c81bf113c0418455094a110c09781e2810f19dc335898c8107021c14b80df0e02022c013801b004200940418771272613f42de408381be0a5c470838f010e020c46583e707d21114038808b0e3204bc22e844f0ece13c427c88f511ce23943358b0d05ae2df445488cf0192035c80088dd24b650dc7cf85dd0bb218f2043c0df07da0fa47f5806f0e0211741f3801b004211541f488ef11c62e5404382c901f620b430488db0bda0aa477740fb87d6008422a88d101f614bc47342c987d21a8c4738407195d0a5e06f86b901161c641f683e91fd601bc013801b0042009418b87690ed623bc47a93930cd61a9c45490010a5a0a5c46888db07762e0a14bc5ed072d037e045829701bd020e1f383e90106111206fc31911f6022c1f383e90e9e1d547ea80df088a020c03880270036008401288f511c24e4c46d88cb060e2e643568333069222cc46e878506220b24064810c81bf3f54045874f003600845ca808711ea238446d8b9906660d3c1a480df119d0c660978455004202dc0de856311f50a5e3ab88fa82070fac1f4810309cd067e19d9234825f067c47c808b034204bc17d8b94825f067c47c808b03420bec058819f07d20fb47f588f901160684479845d089e0f9c00d812f050e236404f85d70b763bb46de930501dd04be47788f308ba0f9c00d845507d2236c30185e51dde3c2c09780ef1b7e176c2b88f110b6e23b20d0c44f07ce006c010845507d218cc31b828f052a02dc46c809f094e15c462988ed01de49ea0cfc8f90116067c47a81a1172a18dc18c41a1803600840d0419f91f2067c04588d504d61a9433582890eee1dbc2a085f7172a01c4458428991aa09ac1f683e90c5a18dc2c28b9511de01c4285419f81160a240cf88f48513006c010876906322e540d0c3dd0111067e04583d5079e1c6446a826b0cd64eb44549001033e0a5c14488f311b606cc2f388b111f601c43ac949f1729067e46a88d9005e067c0d088dd240e23b22fbc3ed07d206cc0da88db1e4223ba2dec51911c916661a4833b12f90bee2a0949e807700ec17d437d86fa49fa2b1c3ab22910afe33e82be86db0e841b6455d84524e6a16bc34f05ad156e0588d3285831cac160454980720fda284c48b186d13d61bd871089a312145e243b58912425a1d2c4871f210e7e33f87c887371d6453f406d891601b2132c3a104c90e160f88c7681171b4c045435d805a218a1aad2bb26f9032e3e180ca8643115c766411f823e51b2181c5910ab90bee10f8f2c85df11048e342c18c16213215ec47f0b310aa60978f0a84f70f84a2b41a391463c620c1c3ed07d23faa0bfc08b11f105ee1458503029723b447183f111c9022e075828301160fac1f4814b05de0e841cf89e91266139c29589dc829705ec0a5831b07b619640a5817b13260a2ca0e817f02b6317c4af86710a3225620bfc08b029605ec145941d02fe22741c2417f9326317c7d4896882f7089400d83cd02f6176c0c1417b844a022c0bd81a30786052c268817b02961174227845507d205fc14486031f6217440bf83cd046d068e4ff873513d1060e36e86d91dad05fe22e844f02f6175c1e6814b0116116c012930d02fe3c5c0c18177027d060e1e6808b08ba113c0bd85d702964c340bf8f170fc505ee1e6814b0116116c012828b052e50744c9930d02f605dc8de817f92d226441a98b0a82f71f8c78b8969124e0d5458540eb81d623820a5c0eb11c2089447a8731004e006c01080252726089439880f30282116c012817e824706e446d40f396fe060c46740e987360c3c1ae83da8117022c47c82250e3623d2045c701044a052c04580e909f603cc0d18123131e028c1f484f30a06141c4ed89c112260fc417f89f128263ec44a6817b13f1068e27d82b104f5048e112871d011603a427d80f301460fa44c584f30a06141c4ec89bd121e048c17f94131f6225244fa817b80e6101c08840f393a21c744e640e981d21c7438f89e281d327f439489e68117022c074850309ea279c29489da81d30a2c04580f31381022e145806f02961c04112871f02f6277c27d827b0a0e0a2c4c4850309f6006c01280e909f6272448680d713720fa427989d7011627dc2038e4c8117006c01081c901163e9a0bdc2250e3e052c0bd850309fa13d44ea852f277224b40bb892082f7089438f814b02f6068c2c089c6834701bc0a5870109f609ec28384fb1306006c010802f034a068c4ac8941052e021c0f1417b8d72089438f869701460fc40bd89b684f71a7422e845b00360094283868520e61b441ae818301ca28220bdc0a307e219cc283889d09e6241c4c089b5055212c40bd86470ab600ba0bdc7bb0eb5052e38080eb0146089442f84fb133e0a2c28189a707e22672075c0a3044a0ec407587010e42217c2a4850309f60a2c4e089d107e227c2075c0eb11f103ce44e89f101460fc44e886830d6a05ea075c2250e7203ac079814b04f61bdc5b8864b0d6a0bea0a5c0f301d6028c27d828b0296140c19082fc82970a2c11287370146048c1da40f381d6028c15e82c109f60e94079850305160bf2079c2250e6e028c2798fa9154e052c35b85070a060a2c2ee80f3137a24fc4d989b9136a26542fb867509620aac43489ba81e7048c2fb830307e225cc4a289eb121a) (q (ReplayFast.packedGroup 6 0x8940418749025d040e06f827911c2040c4754279810619fc0df427186f63f0a0dfc1bf11d5099e46c827911e5099674f88d9066e237a0f8c08303871a2c46e412f825e23aa0bfc0df11c103ce079845b188a009c012801b00424e4c0bf808312d604ba0dfc0df11c2020c3a0872d11e6067e2d988fa82ff037c47080830dde19fc11281038e7e23d2079c08308b62da2070c5ad1b45037e0798083004e006c01080250206037c187836d11f603841ed87650349038604180df1f8e038422d87ca81bf020c06f88e50d1203841f3801b07d600947eb84d882070384012845b06c2020a079c01b0106009c0108025020609ac04180a303e203cc344896b11f6067c14188ea81e7037c47240e182fe05dc0c0808306e6050406f88e501e6232c46888f301c21a2486880f111ba032417f810f0f7622d40df87190e52449436088fa837f020c11292c50ebe23d20bfc17701060dcc0a080df0ec6239407988d1224a1b0429688fa810f0fb41f480870b09037e04180df074205fc92240df82fe089404188fb01be23cc39181be81bf020c1f683e701be1a1c9ed40df898205fc0e188eb0146037c0e483e7003600841f4814b094215ca0bdc17b0145070e11280830e4a06fe1cf88f482ff020c013801b00420094081c74d0eca070a06fc4c101060fb41f380270036008401288d501be099416488fb02fe23cc2f182710e321d943af939311ea19bc35388a910e6040c4768687199e33445e0856c82070b24477808304ca23ec0108455037e236c146839d04ce040c05a4271810608943918fd311e905fe041826511f60a643b18f2502fe089405188f502961c9447584a10c7d037e46a808307da0fa4138806f1fd61d8c792822511ea0a2c06f896a851723ec9b887251fc20a444754271810e17ec041874d2489098665f82071b0905fe2e4863a81bf020c34586870c920a641f683e91fd601bc1328fcf24ae1774199851b06e60dc43798c5f12c625444a7891912c20c040dc82bf0fda1aa2045d2130113482c75d40838106006c010808b010a022427f88e511f21464041808b0036008404280890a0a23aa045c17f01be009c00d8021004a022c3b3874f038504be0cf88fa8117037c47c80270036008401288f50516238404588cf025e14749c9412f869e1d5447d838f249d022e04188d50116037c47c827111b60a2c470871911ea19ac185869511524004097802108aa0984475875511f61ae41c787050bba0a5c19d88df026202d4131429791d61d5447d87190cd60c2c34a88b510260ee2130c08311aa022c47c828b11c209dc46c85370ee20a5c13088e111ea237c1c4924e852f0ccc19d8f1711bd0a2e06f802700360084012828a84e3009c00d8021004a09c4470828b8eae1dac0e1c8fb034b4e4c0cfc52d02062342045c0df025e23e40458b950c620f9c2b888ed1d76488c75341038a52040c47341758072467206fc8f90116020c1f3801b00420fa417d8174810f117400d802108aa00941f484ad038617fa041c0df010e16ac47c8083025e069411c819e834b037c04385ab025e113c00d8231013d037e1dd81a501be0dfc04385ab0715069604188f9010e16ac0978365033f23cc2dd88d881f70fb41f3857481bf0c441ee40878106117422781a50ba20c740438311240d021e227808308ba069447c808b07761744145876f063a3c5c1ea8297063a04bc74f88f90106117422781a50ba20a2c04383bb064e037c045876f0756175c0fe855906321c640de83ed07ce006c1f58021238241ec18b81030e0e199c0f1929f0d1a01c420e819f01f600bc5ed8ec4864f0ac4159804d07aa3b5218ec0df010623e404583bb08ba113c0d285d105161dbc1d585d706321c640de812f00420ccc8e0907b02061c1c18e832707020acc18b88f511ba232c56988ce864f0fb41f582b127b90c7613081e106ea021c199808b0e320fb41f582dd063a199c0f1868d00e203ec46f8389064d03ee482897f135a268407d899e834b0eec227801b079e0f74188838b013e06941c3438b825e0d941198157070106960a0808311f20eec1ee831f06220a5c09788e107ce0fa447988d90716237413c81a51d623aa46c891ad1d6d0f7606f81bd025e07821b2c44f00360d9404e8232879f04bc11883ce87ab16642c543cf889e006c04f839711b10eee06f81bd025e468a1cbced716de4b746c1438b91c223d455288dc86331a7434f876e862f06f422e802108aa470483d92bf10590a5e47c808b01060bea0cfc9fb13b2243c4c580fb1399060e2d68ee681d7473496240df8106115422e80df0c0a0b2447c88fb11b623cc477871d0bce230c43b88ad275e23b414588f5258a2374347947881bf020c06f83a101d6060c3a888f9033e23820c1c69f01be0b9c1f683eb074203ac3848667030623e206fc08311f2022c06f8753052d0b5e11f824d1bd90a5e46d88f311ea0b5c22e83ed08aa0fa414b42d78cd6022c38c83e70e2e0b2447786a7115221cc9d78c9511d90b261f683e90b19067e46d88f304ea0e2c22e83ed08aa0fa447a819f052f3fac301419f860e19ac04587192296067c46f40df81be23e20c1c0830116009c00d8021004a1ddc9c986830b79037e46d88e1010623cc13a808b08aa0084097845d004e006c01282fb01be4e4c0c1860311de179429c8eb881bf) (ReplayFast.packedGroup 6 0x283a1eac53f14650a662c8860f08e20a621e7c441024a319c81d43bf8a724cda1dec471005e00dc07fc5391829006e00d80fe8777006c7b443b780361b0a1d0c01b08c100a600d8028873b424c9214397907a4cd21cad41b0fca293a1c7c41f29010e3610390de8717016c13843018b2a081c1804389a1be351ca574385a5160fca1b9c61706e50de69c0915a86eb089c99d424f849e529a18bc477062d0dce121924886db14f45b9904f09390d967c6851286c7221c422933486c3050442b434f8992148a1a3d219068b45b441e433789820494894432784020c7641f883d0faa3ce47a880091eb90c669729144862f232442383be8617051c5a943078a721492180d3eb25a10bf617d9218851b0a3490c42fb806201541f0883d037e01de41e807710461a649fc42f58d4252fa16ac07724310b26018883f107a210440c878f07ee0fd403c819d019906e6103827081ef11c41f0883d1e72208c7a293f90bd61fda03bc03100aa11c421183e1107e20f44208f3910461e3c7a291f327f249bc03c81b9072a03dc0ea87fd10fa01dc2bd42bf840e4b42157c5391af10a661f09366852f099490c4291a4960a3641f8471284d0a2e0c9820b0b2a0b54a1442898c3a16549b341cf839e21aa141c4230bbe04ba127c24f102d09fe00d8469226e2d1c2478f690d86475213cc149214909d630c86d90a7e416424e4271849a428c86f42678dce45920cfc513033e1442132c05108ee20f44208f390f1e02ac05492b9235e092412280f11e91089611f81d303fe09fa0f8c14d2769070e2cd823f0383519c52c41bf855a0abc3bc41a583823eb20d0c7af2719067e346908482ff1304998417ba76a438428b8ac08297295c7fd4131803641f48db8712825f108c7a941238d6642d2081c4c116b103ee67581451a1503ce60f877681d712142318431082a45ec20940df886e4bea06ad2631d4d028e29c900e813f00cc577409da432021ea27883c810b4c340ad8104810700e42d240279daa107c7674025a3f2220c9a2401b804a006c043808511ca009c03780830d1225ac0bf802527f60892043c4fb02f5021626080250146021400d80870a0e02740a54087810a006c04384f3013e0274260817f004a028c11288ed05fa0fc439389be813f009404183eb07d21b047f1409d82fe00941128f73004e020c343819e810f02142608025003605ec287408582fe006c28184f10a0a02141828307122102160418085010e1a1c476408782fe009c012822501060fb41f380870e4e4f6c4f74087804e01bc041896b28f227ca042c67902fe009c00d8083010a021c06c80d711fa244427a86ab120222ac3f58f1a810f02140648083010e2634488868b01aa248c1bc82d0810f05fc01282250e4e0274012822502fe1c9c043409d804e01bc041890306c62452043c0250106035447d88cf11ba1b0437f4085804e01bc041808511ea021c0e1896a810f0094112817f0e4e23ea042c8f50cf205fc013801b01061aac45588b30fd61e1478d867b06660d1c042891d09ea256a042c027004a020c3ad8fc31201009e012822501be020c47088f3004e1cf432888f4804f009411280df11c223cc39588fa804b006c041845d07da0fac22a87190ec21d2c0bf80250af217fc0138307010a0ac434588f311f6178c1c78cd11782199c35b8705118622b49b780fa810b006c041874b11f6009c012857902fe006c041874b0ec21c641c7808504ce09d435f88f311ba178c0754085804e1c6404288dd117e05fc1c78027060e00942bc801b01061d2c3b0871911e6178c46f8705258a0edc32188a9068a21cc46c857b0c0e048a042c17f071e009c38c88dd060e0cd41db40278036020c3ae88f4804b006c041874b0ec2021c47740218d8219fc8a0401b81e604bc0108083089e006c04e809f04e21d2447d8027004a0682010c027004a006c010939301be2384227809f013a020ca4f88f30e82089495d810311ba407c36280851729040e06f88e111e61d0411280830036113c04f809d06f60694081867f02610696041801b089e027c04e837b04ea0cd41418ed48263037c470808307da0f9c1f583851d3e199c19a86c711bd03ce09780f281f703ec476412f810604c433f81bf044a1d1c09741a180420692098c027004a006c010939301be2384135808307da0f9c47a873f044a040c46e82b10d1625ac3ba86330ada23b40d0866d0511040e06f88e111ea0c1c39f92c5116a204c791881511a2237c09888cf068e0b4a079c0df11c2037c081822504f24aeca4f80f3010609941bd81f11d3e3b5447982838c3a3b5c0268bc083e3020c079826501be040c1128279257607c41418bc104ea020c1bd88df0d8e04c454886d711a219fc476838d077a23d213ac08311be23cc303827511b50a0e15988de83e3037c081822504f24aec041833503e20a0c5e082b111b90a0e04180f304ca0dec37e86c1025d099606f8103044a09e495d808307da0f9c1f58267070a1ba45e082830d162a44132428384f2099c1f580df0206089495d808307da0f9c1c286e91d3e2f0407982f5050619fc35d8a91051a254a141c26707d6037c11292bb01060fb41f383850dd23a7c17a8bc10eea25ac3438283051a2584145838d07790a361a28397131616e44c4428b92a604c44944283931a0d144b242798206)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c6c03b8cf91aa606bc20e80d0835f521c01740d1a37603ec68585a1091e11a49c18795107e1e4c41b879b0f8a085401b847107c2101429c908f266a4864260860b07f615645a787010a62064c20481af01a2455a16ac47107d64e0a047c61f011d0a0e05180771ad200bc6c78da51e8e07461418cea8397108c90c412583a2072c7d140fd8c320bea051c0a301fa0b54753802f008a11040928ebb2376103c13cc8791c65049629c8347248638cc3cc81251eda09e474f4379829212ca1b9c03703350d1e29c8471006a05149399337225e2f5c3c943458c3e4cda18bc215006e187c17dc53f0cad0b560518291852200ba051c0771b1e03f405180771b4a01146de8469183a01341a3841d21420ff42b48f3705aa370430f834526690b5631285450dce1c1c3b9924704df0f44117417f8a7e445c41f8c43162215640bf41278db2136c5d3852f09821d0c352850e81fb03f4694826f01fa049c2498077080a0d1c20e82d5240246ec07d915885ab3474148d16f270509be18b80fd8522177421180fd243200b4211805b08e20f8441f883d10820bec3ca8f39037e1e3c62b92a881fb00b4211805b08e203f4136d2190a7220f48088f3904de02aa07ec02d084611c49a788a101fa20f413690388523108c2ee8077052235dc6048c0d05a90a4601784232779049e09382911a52049c1488373062f01dc67542918282016c2388423052200b485391b30f261e54411883f26f5049e0938077062e33ac6948471005e490c01b8793182a3ce429b91f302c2422218bc5ab00ee016c238831706e6344ca3d8223006e46cc1ea8a0b02c23afc11c854525e50dce2388002862f01dc66f946f19c10a4603b82911b1d049e2ee8423024d0a6641f900928a104be3d2823d242d028e02d847121f501de051841f084604bc90f80771a724a74776407780ee4d04020829880ef107c03b802f1c8e0c5c762431985760f7218bc2bb028e1b8c0a783dc851b107c20e8318825f0a3409780a3083e107418b831980824fa46ff4317a8e2158a146c12f01460a3414c841f10863bb214cc493080a4802146c12f0146107ca678ea6849f14e44409334825f10340518423025e51c467c412f81461074446842300ee04bc6858d29029e408c0fe8559005e354c8a2822d0f42156c699412f8146107444684231a52016c2ac84710a51028e127812f243e028ca38814f234e37fc70b941927bd093e90f80a300ee51c4a0c8ddd22b6371a097d21f014651c4017812f1086385ca388def28e222ec6ff412f805e51c490f80a300ee37bc6e98dff19f2456c865812e81470a340a780a3234e01dc12783791cb1093e0a78f87234e3bb2093c2fd005d028e1468127029e028c1a3902303fa3af41c5802e81470a6409380a308e23a9c18b80330992456c1278ebc8147028c14cc127029e029418c840d204607f414c856d1a590a6602d8298863301dc1b98d2910860c621b9c12700b601dc24c83731cbe0de4779449980b6210c14cc3731aa9049e14c83470bba321464082d5005d028e03884990146049a14cc299081a15ca14cc0770aea11b414c83199c6a0de475442998aea114c22684710632182c40082988aeb28f42b9c3471a510c2e264830a8ab71f049684525955637c2250c55b19e9126605280ed1a711176a6593e2835b06b40174389a3ea205a18bc0771c65073e8fb9218824f00cc59b9145263a0fdc3d18f390cf21e3c413883d039e4ae2076c02f277a37fa051c5df1ea9022e40b915a80ef011c03b841d02b2022c08e8ff50d7a02346338061024e1b3c0f0408b883a124c2029445240101de03b80a318aa51c46ff4077814601dc62a808b068e3a9a045cc551946056408e804726820df435e818f09f2503a03bc40502b2302c05280a3008e124c04593411f0a00bc235852501363b1469c844503fa1b8c53683890df601dc31680ec8117302c051802f02b2011c0458d291d763a9c2359139204615640fe886d062d022e238845d0116126c41e88411e721e3c4648e951aa911762ee8317a4320bec86a8d38853320f490c40a38532124c051845d0efa385ca168def0d9e37dc2b7802e8533028c22e802f1f8a114c226811d02b20a6418b85370a7e063c1be83d919ad0c5e08e84710932403c41f8161103206149ef8ccb06f90a6618b8ebb05324f7c2508ebd172e205a18bc31711763c4429c815908e2124c24c900f107a0584400908b15e2061222ec0a308da3f12051cc0b09261014023845d018651c48308e1702c2028a076cf8508a6114422686cf01da3c5c83b407782b21b3c2118471199a15cc0198575005e4f7c03b8819225614dc9e945759bf215bc6f24573999a108c7018e8100ee48622b6cd13071633ca2b1c41f084633da294c61d26a11496236846b1dd914760588d8e89eb13d48a24413882638ba28dc5ad1c2d142e3908a868a0b224c52c44ff87e63bba27ec5cf1f01055615d8aba824b04940618155207513d60ff823d160a1e820abc1571dad1286238841f259d118678e911688bb0fbc9118571088a29a222dc2210fb511562608ba685570aac0fc444f8b3e1fea209c61f1c950fce30b822487db084c15d86dd06b50c4e894908306261ffa1f4c62907d10fae3ce83e10b2a20ea1f4c2290dd6491a1f3cadf278a16bc99a43d58c320f521eeca151f12) (ReplayFast.packedGroup 6 0x3c32045c30f0c5201542d08077080a0eec9008ee51ca636d4264808b04560bac62c91a70ab21b4c0a0838489eb05748d343bb80ee4a746da430f81ea06c603b8eb480ab03d42d085ab00ee0f841dd81b108d20a9c75a8e110c5209fc0588291005e08a46a591390ba200dc02a83491ca61b4c04981930f261e5c3cc878f1eda149c26080cd083a0fea148c629091e168495f84690b1906c62d583bb01ea01dc2028eb51c223b9405894231a9648042bc81b11daa05249358793104616ba0d8c0771c223ad41148c7c81eb06c42cc8291005e01dc07a88431a950a462cc82910ac506c62cc80770362158c5d08ee481c7010c061814d2336038c187818883631664202802f0362210c90041b180ee3b9465c8cb5007e016c23e83e1267213d40c987a10f4616742cf80131032209c1fa915b25ce131c26187aa825f0ecc09793388197032c0d845b3a2f246022d7c479263116965838ed48b3316ac1dd826b00ee0f842028599083a3844017803727061e5c3c7916b1a9648042b9805500ea46ec0658e528b3316ac1dd80771c22166401793830f2e1e3c7a38f531a95166603b8ee522d6352c8bc802e89b3197432584d88aeb05840f84029818600a2045c8010115156e734860287770eec70b859908da16841dd855b090e15d41d04599877635a22c6d1d707410eee1dd94711b79162e2228a22818b03148e943bba8e20eea1a0c3411459161634483b70df10d0650e8341143d15ce2b98d4a87770eec2b1457b8ada33aa1ddc465077615d631383208ae7498c75a456da4c6363a2b1c0771b6909fea1186a104fd156e03b8e108a5f0bb47d68fd08a533c443098f1289bf052468244dd83fa4c7a24cc5ad1bdd11ee26783fc87cf052476243cfa72249aa1dec20315c90b562cd82d4871f02c49f0841f1bfd0d260a287f0868f45d46e442ad97423aea155c2ad05550cbe30c8dc085fb14e4290416788d2416a094c25705f204a40b342d98ab21522145c545245103de2a290c0817b1c3430040a3825631b203bc02f05b2108c03b921901ee0bf203bc2d9005e00c405e8077182e306c02a8423014609ac2388d69243220fc41e88410faa208c3c7931924de01e42bc81b509be07548fe8dbf28460a2c6de42fd88460bf216cc02f017a01dc16c8ceb07de028c03b841f27c200fc05e83bc85b30b6405e80a300ee36946758dbd08d2011460e826b0cbe11041f5812b2142103c633856b0ad23cdc0b5832f29510b6605e807705b236942208cea85b3028c05e8077183a369467583eb0256319c9f980a3017a01dc60e83eb07c214e49418dbf04ae0f0c2d582370b2a0a843058282835f186436c85c2817b00bc05e81af03a3082497741af883e4e4205ec02f0146074410480a3006e02543c98795107e06bc1c7834705b234cc5fb8f3923e605847a2805b04d60a9c01b83e1266a4f14305858f0bc205446aa81930b2a1de46a980bd08d208a409c83e923aa175216cc149006e02543ca883f0f361f143c99219266a4f141f38adf083a182c2c78d530da611a48dd85d105b2342a1a3c037012a1e4c79c91f302c211c4022844121ca0d1c1e7844121e604ac23d8348879f04ac0a08145079e06141e68e3c88f71e5441f93350a7211043cc8f6d0f2620dc56f85230e3a1304298902109b6504c2874349825611046338cd71db64fcc1f54347812a05243ca883f0f323db43c9853906f20f9c291847b1e2506be01b8095014606bc1a48795107e1e4c13582a7006e01dc90c9335278a1074211860b0b1e33e469983471aa611a411491bb0bae0e7607d86d315bd0d1e3ca883f2432108c5fb93350f2600dc2d5839d0c320f9c1a38d570282123c82591cf0a8a13721a4c037012a05241998795107e1e647b680a30a72486499a837915be108c3058d570da60f642a2877714ba4c341a48a4c835f1e4c9e28595035d11ee260840e87d709ac15391d883a308242028037092602543c987951e7220fc1f58dff1e8a47cc11d816108f648040e8447b812a1e647b690e51de214fc07e86571dda182c1bc8ec5081308a494943eb892602c4900921887bb1b8c55a438f884607421a3cd59068e45a4687438b9c36184c70c42d98ab24b42163cf391749074601b8b22814701dc0e88d8f005e0b1c051838b06b2107c44f81d1190a0b6469442c783a2028c20f9175243238cc41f8819058e438a1c5c0a3083e227c0e883ef00ee124c2928c5f1dfd0746017838b00ee07441c780a3007e107c1c580771b7e45ac6b483bda7020fd4260915b281e35ca1c7cb0901450e2e1c780a281a3085401740a380ee03440518d8e85074ac452440a381a2028c75e802f01a20a0c694820908f50a0e141802e85ab472c1cb4283850611040688f471bde0e7475d91bb26aa38ca141cea701a3034401793830f361e048f680a31dde034401793830f361e048f680d1005e028c58d8d5505aa3c4423480450882440420788791cb5072e3ca87d515ad034603b8da5005e028c03b80d11b7e185c7a3883319d5034601780a300ee35a487c8dbe81470a0c0688ea7005e028c6ff8b1b22d634e2068c283014603446418c871bde123c0e58ebb05de34a41c591691c650e2e2118471055d072e01792430f2a20fc0e58f471a5103461de80d1035f11040228f471c2e103c8dd84c1211e374a068c3bd005e)) (q (ReplayFast.packedGroup 6 0x305c60d805105924ae4055816302ca07540e6823b05b6163430288510ba21c04369853110de0bf21f4c0bd19d50b2623b8f39106e2ce496a427f88d2122c2d08629257e08a41f4913723a615a42b584cf097e36520d4c0c5282d035e02a80bd0b5e0b2413f85d901ae0fbc75781e303a6162a06bc5af017a0b2413f85d900aa14e423980371dbe3abc23481d3270608543cd90110f8a10748dd8e4d0b7613041fd855917be035c0d44291829238ea13fc5d9006e11cc29c827f084a40440fe8c7c84ff14e42d5804d0c5201542d08edf08d209fc14885d103fa44e43698bcd1c99176602a8d42859301541648daf00aa02f46a193830f2a20fc29c8473011e074c13581e31e0a151451245c98bbe3a52164c0bd00aa36bc164835900aa17246928deb18f606722e4d26101dd0b2602a8eaf00aa3b7c29c8473006e11a41049011012a10743cd87c5237639348478bcd09821b4c1fd8b470ab208a415f8ece833b10941ef803100a214e490c910b107e2104164816302ca20643c7931d07ee4ae426181d5039a06743bd45bd80aa3be22bbc41d2431104e21d8c6085ef20dc17b40bda2d602f21e1d04f266904a610a86568053010c01440e381c635f41068e7081c7082492640bd9086038c031843b20ba138c2728509025202f465b8267219e36d47868e530a764daa05ec129017a3b921b9c219160d0cfe5838f0c84af388410c8e22825316ac02680e300c602f40948257067e0f0c21d850920ba1394271826706e6433c5ae8dd286e737746f48e0506e611cc806808e87e305142ce43c387e2038a19fc257025216ac02680e3067e0fc42d5804d08761424031905d09ca138c13390cf07850cfe09482570b5601340718063017a0cfc1f8c48b00c61684314822927ee4afc1f8433f8876142482e84e509c6099c0178ea7062e3bc212bc1290b5601340718063067e095c21d8509219e417427284e304ce00e46fb83491c361b7456f42578b560134031847708761424867905d09ca138c1338257078700bc5ae8e5d062e38ca12bc0630876417427284db09162f9c09585ab009a168431490f303ba23042bb83c304ae05ac302818d03fa1c0429b92ef05961e4a19fc1290b560134071848b00c602f421d8509219e41745f384db09ca138c133833f1bba37d46e68e05043e14e436e8bcc867f419c2de833f012a1e647b685c90826051476284b31de1172652580948b7b11dc09585ab009a168431490f303ba230496c8577078605ac04a8605031a1e4c3808537059504a62d5804d01c6018c05e81290876142482e84db09ca138c13390cf1b4a00bc6b484771b1e37046b9853f0c3e1324047883f108a20f442a87e7106e148429881ff047a1c84140426789162f9c03686250a8a0f1c1338354825304a4071848b0b4218a495f85ab009a018c09590cf0876023482e81dd09b613942bb88c10c0a0f0c38083ad211a061429b814108e614c44308855069e35ca094c0e30916168431492bf0b56013403180bd1ac604a411493f707e3095c460843b09ca4172094c4771af6122c2d08629257e16ac02680631b2e04a486690cf087600ac6b790f320ba14e415d81c903ba136c27285770c0a1c040c98531034e1f1c4334129840e365a071c0551df2015409480bd1b5e3b7c01780551c123abc23b831727063c143c986250a8a04ac41b80e307a21bc43b985390e0214d41c8c1612921038e02a83171e0a4e0c3c98f390256151411e92d502c2038c0d5ce4d099216ea094c055195e015477c826b0cbe18a40d5822908124fdc0ee8128835700bc02a80bd1b5e00dc1048ecf1dbe052404a819301021e6c1dd87c5039206ac29c83f1072104a61e6812885bb085430f8656817b02f42de8469278210d4031905d27fa122c5f3806d0b4213bc93681e105ba16322e1c53921024cd22dec0551df2015402284690b5e1104880840f098216ee8478e4c8b73052476745af80aa36ba2d2c1ff26e9167e21a9121217601b47a740bd82f218a402a85a10b3e4afc8ae80bc8b3f122c65780bc8543011422084cf081d095e12b83c305410e1e0a883868b3b14ec823459982564a222b1c83f10aa0bf21f6c6d305f9094e0a891a4834b32542978713169d02f602284690c5211049cc816707d60ff40d28569017a3cda0d0c2bb16d600ec0d08796817b095c05e412982a2094c09443bb883a43ca1c2cf6f060d003626482bb001a03721abc14707661b74837880507d90c3e2648dd085d700dc01a8e26834745bc99240f582d207c2065c1d326724ec406587a2811714ec6dd405581ea015404582eb03460c3c2349139054e01dc65d802f1a96475c870816123e61e843ca820920a50c3e17591bf01150bae04580f500aa068c0d8846900b611f403b83e105d600d40a2927323661e6c3c987990f8a200c79c81bf1eda3d1465c802f02c64f141878ed5043e0aec25981ee861f1684114855d168e0c3c78641ef832607bc1ab81a6861f1b4c83742eb80ee394a0d1c0f5011601dc75a91551b69022e02a80a500ee101418782eb070a0bac045830f00ee32ec7728081083a068a175c08b00ee302c6da408b861e01540528077080a022c1758385a40203bc77242eb81160244187862900aa016c23e8077080a3b9472980810072051493991b30f26058479c8f45047643942048c530b4a) (ReplayFast.packedGroup 6 0x51c71940218916168495f803b08da46a428b80b70b56013405e80ed0baa460c2ac86870da63efc0f18bf10a9e3f4430185ff00421d34099807b011d04ce034932b04b64b2427584f709ca0c4c17c82d1064503b624585a1257e00ec23691a9016e16ac02680bd03fa066c0e8855903c6173c076857f17e219a4340868f0d1a420c0ea80d5145a077c0998135145628a450b8a1f06821cbc1c941df81aa11cc48b80311bfe3a9c7238051019503b6245855b00da10740ea80ed1d4d07565d19263039907460cd803b0916168495f846d235202dc2d5804d017a4fbc0cc8bf10dda1a24345831303c6053c55081d11de2187c75341d1839a074c30f8b57153907366428c81033a37ba0ccc48b0afe155c0cc855a833751c401d40b7912a00ea047c5a1257e16ac026858d17e2153c301823b1bfe11dc02880ab0f422154183407b806210941fb881d1eda1b4c183403b805e00ec02a8ef9007636d405e803b1a96023c01d807b016d04b68788792824b056ca02407b811e00ec75a8cb700f601a405e85730916461411d8f7b0c16035a03dc03b00f63b92047c03b1b6a01ec01d80bd011e34dc314826b0cbe035e21980d6811f00ec03d808e81af11a424585a1257e16348c685d107fe0fec00a8689082e15fc5f8408f9dca082401b848b012a1e647b6808f083a11a42d08629257e09ac32f858d226e17441fd83ff04521b4c260804b0692149a047c037012a4da470880510f2e1e3c2458f4b209207540e680950f323db43c98f390f36200c2348cb9196a168431492bf04d6197c2c691370ba208a436984811ece3b547f3816302920de47c594850a4e0d6c3d888a480f700ec6da803b017a352c01d807b011e02de75a8e11042a4e0c028879b0f261e0479c8f3e811f02f403d803b0ae6430c034848b196e3ad410a90530f361e643e28f6d011e107499592fb09c6139405b8ed504ce3c3429d936b1ca604840ad906d1ffe14842ac86d3065a461433391c909ae0b143588692816f4bec9958cb703de0cfa047ceb5042a414c3cb881b0f1e1e6c3e2803f21c64f547508c750982041c0048e53034e0ae40ef407ba6d200ec077841d1c22014403d87a10f2a074203dc48104d6197c314848b015202ac0b0823b241201ec7868fa90a7607c49b58e5280f71684314848b0c0615fc904806d257e151438583d903de046c1aa87470a21014e23b8051005a14e4212917525ee09b4096883d058e4d4a01dc02f007601ec02980d7091602f40478cf9016e14e423b80370b5601342d08d391a522fdc23482152022195c20e860b0b1a0ffc2e8804b073902de24585a106b214e49b58539006e2fd469481e31a164e0c10a831702421e4c32b8d570c1615141648a25140e058c0b28124811f00ec03d805301ae122c05e8cf9011e14e423b85a10c524afc01b85ab009a34e42348209012a40443cc841d1eda16341fd85d109820fb2047ccf9091614e49b580371a16066c09086290b421e6c3c98781059205840f8814d064a439c7d4860503260824628406b83124a5414e403b8a7211cc029807b006e035c24580bd0b4200ec0f1806b011e02dc20e827f04f2074c9c18215144a1e4c32b918d1e72182c518823b24120e6c510427988d22f9c2d5804d0b1a46e413c83fa84ff3a9c0e98317144a1514778408f9bde074c9c18a250f2a20fc04785451c3501ae01b842525ee404442082151d2237ba01dd433007602dc20e806b08d2122c2d08629257e00dc2d5804d04fe46e41a48adf0da60b2a035c0b7083a00dc0cd86290a7211cc24585ab009a16843c987991e7220dc1648f6d1462058411d92090c061c042bf853109b6417400e806b05ee3bc47d48379026e054476242f78e161c1c1338515242902de29c8473006e02da01dc5ab009a37fc2348433237209fc6e98df7211e13040c983fb0ab200ea165c58d0ba102de104901080f7014c06b807b017a00dc9b4853908e634a49c182150f260bdc808407b81ae014c9b48539218616ac026925d047602dc20e842526564bec16581d31ef6187c24585a109c61394133807b1de10b2e26d853908e616ac0268ea72376138c27282091c66099c8298bcd266e3afc3c9871d059507be27184e504cd02de01b81930412414c80884490f35014e06b848b0b5601342d081ef21860fa4029841d084a4cac6d2807ba31a11a42c6851722a1014e1f480d703de02f49b4921910821e3c41f853908e600c46c7856d03c63a8403d80090016014c958844f1b4a10cc57480b70a8a2d92227cc1b182e20643e083f507ee131c261854b03fe113c0d386470f76045205bc0690916318457685f9016d1126224911c83df02f40f783e91ad216146d2858b884a17246068c090339161602884770062363c0f1856d0b92234c20e91bb019635ca0f7c3e903de369415fc4730a724bdc41e8d6907be00c402881bf183606720f7c0d708d20fa40188629091616ac02685a10b1610746b48c1718360144857827f1ae6366c15d814703de366c0a384691b8212cc42d87c5057e15642e8858507f507be103853908e618a424585ab009a168438c83d90a8a0d5436986ed060e0b4442d88531eda26143e288031e720b2422580ab02c607ba2c5c53908e6035c23483e90062122c2d08629257e16ac0268055243220fc41e884110aa3ce441b878f1ad2))) (q (q (ReplayFast.packedGroup 6 0x6f60de8e3f03c913c668f8e2b084a1672275c0510371106e562905285930084785429d853a0b2476a87190835135e2cd824d232e0cfe44985f285471b7419f429d80420a7415184df1b7d0a7614e802105920a8c26b84df8c2630b226bc4bb0a7a01dc9b584bd043e3b4c8678e40897b3a1c8678e2a85471c64a2a870f1f964e8c32582b10d6a0a8a25dce811d92113e5ce8f6f06f10b2638c82c8882b4ac4a0143e989063ce491c94b487cf120c0c9859b049a081c87542bf9e721fdc2f08fe6843f087c583429d8e320b242278021082a14fc1f3802f007e0a7415f8ceb19f211dc51943e78a7e11cc1f3849d107e21541f48da5006e28ca227ced508370734017821f1b690a7614e82bf19d50a76077814905390f9e1f38da487d339bc1bc8d7a859300841598fcb079a0b240e842bf805e50cc15f42c9879a08a4159802108350ace991802105660b2405e83e88893078c2b98a2887d30084a2a82c5058e00841628469152616042b583fb0a060e1e29d8a768567008416480bd0562008416283a905650b161f482c51d6902f62348229079a207c05e889d04a50b261648021070e0ac4a2a8449058d0e1e164802107520e1c22482b3150a160422744b98992395a1c3c89d0ba61a045498386889f29c41b7851f14250b260108229079a174c64a870f017a1a04164444987d23b947858e111b6a2ffc75a44478072454a162c6151e1506c60d88eae83ab0b1428181d48277054409d441b9fa63e947d044158c2636fc77794331aa90fb603b8f0487d3187c3098ebc87531c5438782df0c963f321cec44d1c510e6e22b8e6084af082412b4393828a137a0bdc14d02f50c4e9318d5484c30ccc13042f3802e0c4a13cc73704f10ba617482f286b716ac56843038d320c0a1a9c7191d950d3610592b682230bfc08843498c2a2c52179c2f322750d0623984811c0d07560ea8a5a867f0524897433d895a17fc2c4864d0cb61be2196c32d1d3e080c6cc43359482290c38d8a44865b08041068d8a86571a7c3658667097612e42874313897a006a164ca930591006e00d84e683d714ec0f542f78dd60cac1bf42b185620bdc39b873d15110bde530872f14c50bc6019803d00723372173c48b00da0b2e5f382c08593504c15242c795062a1c38d8a84858b297453b872b14f90b068da91f105f10ace52f850b150907460e882b30e7a1cac54540d781ae3b52159ca830e4e2a1a158ca8515061ccc52f42afa7420d240a38d72853b00ec76a405582d6015213fcbb504fe2eec39e8b9084ff1cdc39a872f171d09e638e87351725099e5818af915e9097e1d6813084b700e479341ef95962b3456441eb8a723c320efc53d1de10756535872b14dd074652f8a610e4629920e6cdb5067e3b920cdcb6316ea0cd45c34135875a0ea4302412f89d213e420a40d78292051c6b840d58a8a0d5201dc03b1a65032e23982ae817b212c32a883505821cbc5cf40b786a60d345b340559ec246d482e403b884a3b12010c03b004216f201dc0bd0042352c01d9323005e008405e80b70ae6078c0cd80cb00763e040fe80211daa015415882b305ce0ba4153949b28b6309c12f804f09020304571833515c101562d0848b00760bc423680552351032e010819b007602dc76a814f017a15cc0f180d50062035c7528dfd1c8a01442408147122e032a06bc03107be384475a8e5300a2120406540d5981600ea02ad1d722310086017803b2646008406a8055017a350a06ac19b004200ec05e80551d9e035c06a40ed8ac6486206ac0ed08e600c42368f8103fa03542ac8e0900a23abc0e993d126710356018913925fe2234260841d24322d4c42080d5028e1e3c95c8dce81db480475793bd1c11035e02a80211d9e00ec11580bd22aa48042228a36804316ac026803b004203b406b4021817a02dc010819b1a6616ac026803b026a34a469c8cf908ee14e40978d570c3e066611e836c825f053c23691a90b4218942a2812f25c2051c15d84c9156e1a4455f4135817a02dc010819b1a6600ec09a8d290426355c1d9861f07860a1209ac48b0b42189495f8545029e078c23691a90a2a16ac026812f026a07342e786ed03322fc20e6d2c722222a7a09ac48b0b42189495f851725c61bb45f882d10afe3f442ff90790e9a0cf2097c48b257e053c02380c3024246848cd8bf105c2023e2bf855a8043008401d808f01db3e042e5911881ab498c03d408f80421894305803b08da46a405b80bd0336023c07680d5026503b609781fd205603b2097c425006207340e993531c3637dc29f83b320a1023e305808f01aa3bc47628ea706ae391a06ad02b03fa37fc7788ec51d4e11dc028812e811f182c09a902b084a00c406a8559179e0734369808f0992111c966413583c6182c2e68425006207340e98a2d26a637dc36e8e1a81ab14e40f54021807616ac02680b701ae16842368021026a15640cd80d50d0e1a3c34685d7210607f40ea813281ab066c01d846d2352122c2d092bf0b56013409a8559016e035c0108141017a2fc42a780d50b9e028206ac46d091616840f185d703fa07542ad80d5083601b427884eb153d04d601d85ab009a02dc06b80210916168495f846d23524fbc0cd819917e21a2418980ed02673b140a38e4681db01ec212808f028e456c59b8df6811f17246e9407b9d3e) (ReplayFast.packedGroup 6 0x394029807708e614f401082131e0607cc8dc933704ad0316010871900e63f2c10f80e500a61bac61680770b56013401080c502a207540f18a2914260c4c6c981451c6d07560cc84410d461a84a638cb08183087c06041998542474c0b3411195ce2bf43998afe80e701dc010853d043e044438180730115044629e821f14ee066402987190042075408882c683ab13ec281930a83330084029821f033207540fe8212833301dc10f853d00a611a438c8021056629dc781843325f612342798199058d087e07280210589039607287030a7a087a045c7190115087e30987190042087c7e58a86843f184c0108a7700ee01ce02984690e3201cc5438111a8aa0ac2039c3a9113a141c27d8503043e13cc5bb8a9917622eaca098bb3160201cc088421f89f6140c1fd421388e614f401082131b3e1b740f9421380ee127441f8795012a436401b8e2b23723a1a0f9c0771b3e36cc1278147237235d20eaca3f04c232fc6cf414b84f22ca45c840e580a60084072807722aa14f476c8dbf1e061b748ae8149225e00b46aa40e583e6014c01080e508d21c64114814a81cb014c8aa802103a90316234804b09aa46e40ad812101ca435c65880c483e7014c8aa80210c26075629e87191b7e01dc05e8f030da646e40ea81451cb507560178037225d0706019842524ed06669a1870f0d960e820a5c81f1859030629e8a7681172ee4a2a8fcb075209fa029c1c10296075476a83b30332030430a826b0e06014c38c802128e2022c3a286dd118a215425985210282035c26080f50242039c1d380e9173507560cc81c1029603049918da303870f7c30a847f0385066606081c10c2a06620e8c1cb111507060a58053038207540a581c11d4a0f7c060803903a2454c76a41d1829607cc0e0853b03a203040298ea51d5a11fc381859b289e47f440b8861111614c429a83430be6101c0b0823b07e2438c2a480b9016638c42608559003a00540908bdd227907060f981d10296030438180530e3200840588ee507be070476a844524022eac8a594551f9610e20e0c47f081208ec2cd81c083e70744060870300a601a4246853b0b36164a0ead4711b1907460a580530426052c0f9814b264636d40e883df03aa0302109d4711b6907ce76a81d107be111c06041d588fe00841628409047648ac01741d182963b9205dc6130a7a1c0c05d41998b3608fc0e58c1082f710ec951414b80a61c64010817b0e1e32540a5417b89be03020a5c7151f964e8c0b7839d0171030616480c100a600840a5802128e211cc30f853d02f5052e740853d08e6187c0a594711b0905ee6118dbe829700e452a849c81830b2402980c10295057e2129012829700840af819902963a7c10f94711b25052e239853d0162052c0bd8ced08da302c8d3822b06c2343a0bdc14b007e51c42128d9f0dba21642648d75024205a40a6817b0309052e05884730a7a052c10f8d34833312eca388da882bf00847778e6d02be36fc0588c0b234e0504278415f816211cc29e814b1a6a478c583414b884a01dc8098553041a3b4a060c0530a7a008401780c11d7a1c6401083cd08124e8c0588d55084a07540e840c1a6461c647558da904520f3420493a3041228d4522872b147d02b60108eee80a7014c14e80ad0182057c30a870305ae1c6401093231daa0ecc0cc93a302962e6a0cccb5b28aa2d320afc0c1015a014c14e8ea51cce0f7c6f6932307ce3a7a060c0ad00a60a740108eb91d1a008470a848108da4c8c76a83b304260d5c72b8fc51a9e01440e980c0815b014c14e80ad0e0611fc0af8615033207cc16b859b067e47b20f9cde117fe35fa0ccc0ad02be185423f870300a6368c6fe84d71cf5057e14e80531cce36346f680ad087e3a92056c053053a008475c8e151b723a340108ee927061e4c79c879b0f02085429d936b1cae12040c9823d03e602b4192857480a7057c0298199068a4c8c30984730a7a127441f88450faa1f9c1a483b324410d268f68dda868b1c0c30984730a7a11b4121807726460d1424e883f108a20f442a88190fce224479c8837069217cc68d8f5d0d3215340b2816300020164298857d10f621f442883f8868b090c381861308e60d141b69335107a28f479c90e91a5d0d1629e8e6f266a20e43a2419982be0a740cc83451bd107a62cd824d0a0a0e320ccc29d00a6057c0cc861308e614f424e883f0faa4c8c1c68e9e83330d14731415f80a60a740108e19097a187c666847300ee057c0f493230332326c769819d271634d20f4c61f08e64c8c76481e906d9057e74083df266a0a0c41f858f10aa20640af8e770dba12cc17e814709824ba4715415f88da08b40af85d51c56156486944bd999a3aac6f98e6d108612f2270c1cb107d04a601b812887f301dc43784e105fa0fe432286d30ab21ff42e981fd2711014e14e84f700a60d1630982dd87be0b52029c4730a7a008402982dd1be635ac30f8c2285bb0d14010850b1b7e00fc29e82dd00ee433c759450b807e333429e84bd0c3e04a42c58cec897b323c0ce8d2c868b008425e84730a7a37cc6b583451ba912f66df803f0a7a0b749b58e3680a73334239853d1cda36146f28c710c3e014c99b8d1f00ee12f227bc53f00420a7427b861308e612744228891053a00840f4928e89ef3aac6d48e03062e3a0214ec8950539)) (q (ReplayFast.packedGroup 6 0xba03dceb503620124219930b08d6223426981110a7210cc98584d3099e22342ac846b215e151432f8f81029e07f43f0807b07a24aec75e9103091601b4831808e80f73a7c16886e31d3e00bc7198f8f00f605521ccc0cb07323a9c75a83a9075b0f7ca3543a9884a34a21d3c0771cc90e66065839905a50e860ac811d0d790e6675a938b067d0e1e0ae859886c316b47534305a652403492140058b2a001495242ed9bde321464088a685a7032c6c780cb1d7e15141c3830505da0d84025843307de3afc1e885450666197c29c84051d7e29dc52e8a6705a62034415842b005a38cc90581450cc60d52025c43302b642bc025812109aa40f422684010a26007485f841686c3032c75f854505da0f4418283570a720d847534387860a032c19f438580ee362a1b6c53906c34dac71943578242056c0c742ed81960bb219fc0771d5d0cae350841885db0bb475a430581963ad2176ce9f1b1e0b0610882798a7209e2072c7e711223ce407242b5800637ea159c03318fd0a762d68cf8850301dc70441f78ac251248fc40258b220092004d35110fe0024a2140cb819607dc1408eec818b090c062400180023d72140c28103ee032c14e85ad056633ec1a88b44856700bc6a98cc51992067214ec29d050207dc158d38b03110a7614081f7031214e46de936b219e3962140c1f71e1109ce139808284c3483c6fd41f78656032c0fb8ee48037144c00d851083ef07dc2d682b483ef032c7728261271607da130c2611df109b62ca922e84c316b4a678e10803712dc00d41f7865607da12bcc1518f220fa0fbc0cb1dca16b412b8db4834305340c340cb81960cfc130818980ee3c02065c0cb0342032c219930b099e2234346804908d60cfc65e82610312484c6658f13091601b483181112206153c2ad41899e2615140f1828105d904363ba914d075a0622065c0cb04c20cfc65e8dbd086a018c086921319963c4c245905d208615fc036854509c613941e3835505621b4c76b938702920e12086c53908e612746119337107e20f43ca8837270e3b5c038812b1d3215141e88b8d152a1ed408683050a6a1e1440883b88197098419f80cb1dae07dc2398dbd1aa6385c9c3812d80a204b20fbc33f04c2032c1ab8cbd21863b5c23981f7242636f47898d5304320524016912f20221b4c20e92fb00da139498741f788e6127441f87951dae4e1c6de40cb86ae098419f8cbd01963c4c23983d103ee484c6de8ccb1aa6385c016805104da107403681510a8a015680e8055031507de789854514ed032e8618261067e32f40fb92131b7a3c4c06582c11cb1032e1e880cb083a151414e41f784c211cc1ab849d107a20dc42288910fce20fc3ea833f197a10cc0fb4281a4c6354a0fbcc610af24a6497d84db21860ccc18685330a6208ec38081f70406370c6e282b30a8a525a0fbc39905024e2492a880920021c1435f81f686af14e41304005800a0a0a1a4c59505050d1603b8dae8687483c6b4433f84c20cae30e88f108e614e4230430da5f64db47ba42f382b640f2176c53915e50a7695d829c85bf14e453b42c98346384a130c2611e110b0624584330a8a42bc26a812100da114c289888f0d660b0215ac2b51a950b1e2ca8b1f001652d215ad1dd1c21044686182b502210ac63748354853b0acc1aa426184c20a74786845d24360ac46a58db520ea1e4c79c802f042e15cc0f18433058e08e450c42c78a8a352c65d8cb707a20d541598e1127ae2882159d2fb2656138c37442b19a9636d483a94830f250a76130844884ff078c514427982920f72130c45d1b6a3d1c12bc21f1c21067e77c8b8b1c210446246806925f6318485984e909de153c088819e834311ac9e093fd0b3e4a5a0a1c1430341087e24080028047008c179421389961e220f9c217043a35fa0eac4c9175e456a0dac433111a4c2c630854f220506a61e583c105cd066e9119468829711dc0014111876e13a43b686c906560e82072c21d0c221644121848311122c5c7ae88c71192346c9c485f1036a4cb402b83990fe903161318b54817b14647ff408b811601cc029846907de1c64010814b0e0602f47e580e5058a03140388045088204ac1fe8bab153213ec2748bc917660c34523842f0f6d0396029808b017a039403981f300a6022c05e80e50da614dc03986eb04d60a9c65d802f1b6a07540d48e52817b01cc02984690e32008405e82c502223b54109871522964d0ca2a82df0ba2481c0cd944c8223008438c80bd058a014c03982130e2a51541d482ed05be0acc0f08f470ae60442109c021017a0b140a587030116014c0398469018a011422083fd09f60b1a05ec71900a601cc0109155017a07ce76a802f089e36d20d4c04b09aa056c09081a92075075601b8b48818b078c2b98b008117008406282c502961c0c04540c582961c0c0108719018a3f2c29d8a7c829701cc16440c580a6455406287030042052c045c53b0115052e062870300e6014c0108db50a76052c114802f03aa3b520a5c4690e32207c2e9814b177e15ac3978a93177903161c38073004236e429d80c504523b5474681d5806e0a8a062c05308d21c64010881f0ba6052c2b58a93164e1cea060c46927fa4a5c7c9407380e6014c06080c501cb13f4024941709f22232062c0210e3201cc7e5821f185a031403986d3043e) (q (ReplayFast.packedGroup 6 0xd142b8854501a208e46ce85391659026e10e80bd012900ae02180e100560084011860b0136039670c8dd308ea0efa04dc02f0a7204a2015c571004618f4062860b00ee151404d802b01a301bc068409b9b3a026a070c0e10046056c062402b831231ac01540e18086433c01180770c160d14196809b94964bba021c09b1086010a069c023018a0e1c020815904dd026e01180c5008601041c38231029e026a062c641004218fa05ec79b01ca1e4a021c0bd0042010c062808d00423ba476e83e1145e2acc73d40c59b4600840e54043808636d2046c12b004610ec92e92fb18c2433c04681910b0e138c272863f0d6619342a28410808702f401080230c7e1514021812b0046080c30592ef0f361f9c8c392810776072414283b1296d010e6da80bd018a010c01083df01a638546f0847f1565034e01080230c7e080c2a2812b25de1e4c79c8f0b0722346a062ce1100422e845ff8efc817b008c31e80bd0b5a3b9205ec0bd0046190403780d11b6a008c30580c51dc90346031843b20ba1a8c272806d078e1514271848b082e142409586e901e61acc0f0808c818b39d476a92ef0f36221c7849223285502f66da80c5033e0b4c709402ba44629cc91180bd0b8d008e015808b0045025e10c9095012d00ae01580d11d7500ae015915d0046034c30f80d100560384a65814a81c3008c06980d100563d1c03b8db11c160c5c74240d381a23bec015845d01a200ac7458db7006e3d1c16440d180561174015915d01a603441d380d301a20e140158f470046034c0688223006e01dc07e8dea81a73ad4068c0d1004600ac7a3844101a603846af847706b605fa070c02b08820344011821708e605fa069c02b08823d1c0688023043a086c8ae80771bbe11dc0bf40d18046186c0f994ac8057034475d80d11d4e034c01180d10056038499d81fd2716008c36c86191fda4b2c01740e18c321c6474f86fb0db603820a5c7190df63b5c36e8a8481a3034406982b10055034601180d3005603440a5861f033651d420e849f107e402436c945083374e2c30f8dfb0a7e1b64238819b0532125a0cdd38b051a37ea0a5d38b00ee029429f826081a34e2c30f8290805700ac75d802b1d4e00ac6c7877d01a6008c0158def00721864017822305f500ae01580d30046187c0688da7029639fa068c02b01a236f20a5c4730a7a308a068c0d30056008c28d861f01a200e417d402b8056066c6d2402b81a6066c011814b00ee3b7c15a91e50056306215acddd043700dc60c414b8296034a0e6c477014a01dc15a419b83361df406980230a7a0d0a0cdc0d3004600e460c4183828a1b645c290d881a73ad478480230c36034c9c581831dba1b642ca949528a1060e011861b0335038691185711785034e16f80d30306384a069c2df01c2073410e80230c36086c095802302a238442d68e4501a60f4a10dc21d0046461ca078dfd09820b446f040e181c2359a0e6ced50436008c76a871903990b7e7848023043e12046d183df0c361b6416f40d38db2034a16fd1f510fe5142069c2df06e23f1c5478aaf01a62c3a16fca97167e2b1c069836916e90b4e5d08efa85a3158444242a98c2e3862150c0771e050a460cd818883ef00fc0fb426f8462026a0e5cdfd00023ba209fc151031503167738edd171637f2059c539083e411a011c07b1086008a000c2430906166c10181cb115e1e84000402380f6008c02284690882440420784c1018a3afc6e080211e1a3c54059908f1c5903162208f47025600842a28c4d027e008424885ab018a0134177413f888204ac2a28c4d008a103c0b3856b0ad20a84234926d00c6502420c935909da116461e86670dce175c1378776818b32dc010849105dd02ce30b84750a72308a011c0b30046370421d807b1d7e008495180211de23c545ff8e1a8167008c03d80b31b1e04fc2a2802102f636fc30b8d690a720312059c07b004602cc753813f219e0db2059c07b0046151401080b300f6008c09f8545004601ec010829105523bba157c1491c710aa630b82de8523008486781750072185c23a82af036314e4519417596ba396a09fc545004204fc75280b300423b546c6803907be454c75c413f9b6a3b942a28021008602ce1e886f10eee1dcc35786b32296433c059404380423b5486780d702f600847858359080a01c410c803901321e647b687931e720f7c65c8e531c220af48e59175069e13247ae8d1b0b2e10b429380070a5620a437084b50f11008e02183ed0045010e03d802300861bc42a283d10eee1acc35780210ee6452c0ad80b382a202ca021c043021b01dc76f4043867e0d140108a2f007201dc021810d0c2e14e45199337052104361548e4f06163b4a011c07b1e1a010c2a2812b0042008c1e881510de204343b986af0d66452c059c2cf0701008e0218ed50042008c7748da31dba39141f0803522a5008e2a2812b004206c40b4805d20d6063405983d705a23ad406b8ed51b6a115c10c825b02ea13042ac839d227a1d7c303850d004604fa168c7cd077506c606b8ed51b6a3ad410c8ef924d61e4c79c81b104b60c3c46484b883630aa44648e1082b7056c2cc404381860534021812b251240748cd41559a563adc6448c8b0a4a3aa40ce8e6a80f7032c03d8eba822301048f2407b85a6032c75f807b0731023e6f78ebd21be) (ReplayFast.packedGroup 6 0x177406191b9010a0394087cbd9005d02161148469079a1774305802f17b208241c58c310a8a1574378913115461ddc04282528187030c89f8e1681871e843ca92731cb201d606182f280d7487c32f8075021e01ac9a38dae822b0f340b483d31562046c654801d27e5043e90f810f00d636f408a859b08460f846cd87f925624d2c3c0882527f217949b2802e822b108c1f0859b04520f342ee934b0c16184c20482a51b82094412a81e5063e453a087c10f22aa3c02087cdaf00d701ac071c539005a4a9a035c06b00ee0244087883f0f2a038c829410f80ee00b45278f051d9e14e48a9854511d101ae03b8189195e01aa06cd21f068901d603a80771c1201dc6d7802f2996014403b81b91d9d02de2d1858c80eb01dc8b4807500ee1e4c79c913f1c1102b602881b9005d01d69398e4c809701d4025408b8a7211cc3c98795106e20fc2bb830c80eb517402f406b82d22ac41e6822907a64a549b1829a80bf01dc5d6404b8086487c02f806b1b7e01d401682a1005e490c111879308ee03f478a85450b5614e413c8ed902a2012c72d91f5028a247a03acdbf0542197c7888e9300a211dc82987930f2a3ce441f80a902c246e423484330926334472d8539266a423c5e6860b09821b4c045840f07f63c5400b84bf0ad615a47b88f99295101ae03580ad005a124c01080770cbe01d431683d90a8a3c0421983550da62b7c0a281491cb2012c76b4075805a124c010805108ee3324662802f1e2614fc22782090326414c32b91430f26182c11d8249048a3ce40548163016e414c3cb878f0f361f140168075034e0bfc16d8785021e045484740b79dae0f3488a40ad80d6487c0568545005e490c3c98595016d02b6056802d00ee03560178f05044603f2056c4930cbe10cc016802100a202b431683d90a8a0d54369802f24861e4c3ca883f0f361e04443802d044603f42ca8193109e171493a855f0da6486424a94b5179a268c4ae8fab022e08da056c477005e490c3c98f39015205843ca883f0f361e0411180fd0926008413c933503263b6c305927502a20c9409d813708a2117c1cd8017220901ae2498021243e36f4028865f01aa01dc6d785950a8a0f643168493004211dc2198355005e1b4c105806b005e064c29c82371b36257458c844b10763db43ee80ad060d01ae017820b07b21514316843306aa01b495d8493004211dc02581511ae603643d092ed015208ec0b0949100d6046c1b3870b075d036629c86d310aa47bc17e830712ba036408bc3771309035623b85390b2a00bc6e0820b035d02b619c81f880bf010c90f805f1c3201dc6b48e09005a197c21980ad22d2374a056c53908e6051499b8adf07aa182c3698e1b07b20352030ce0d0042382a02fc4931c32008470b40439a72017c0219471029e469c08b80611c023b5c2758e7e80c3183c091805100c2033c80580ac8247183c6ee8df506c6116a08bc14f234e4d0411380170142114409c813d02c20c94776860f08ea4cd441f883d0faa3ce488f80a927ca377207fc0cf01c33ce41cb40cf80a2093497640ad841e39ba030c20b04e1017e69c8eef00c200bc24980210ae2010c02f8dff00a211dc018814f015a3b1437180cf008e3e14061906108a205848d88f6711ee50e2067cec51c8e04cc18c40ad8416165411386cf1476235c5058e4723ea1e0c14180cf10a616dc17e40618926008477640439b4a34e403080ad008603846ee8e6f02923ee2056c061092602b477692f104f23b12068c329022d018669c806101a200bc070cbd91bfd03460308493015a129c8298795107e1e4c77682750b2a37fc7788545016f14e447494b480c3017c03b80610452154c73c820920a6235c0b940a38a8a0d5a030c4a71dda414c3ca883f26fd017e03b805f26d23b7a02fc5531dc1010e2a9810c804747d43c99394803700d40a1401980020114866800100460314037844102561514626804501460064030805f20d205ac091801a80030384000804300021df407f4001816e01dc00080d11b1e4e2c75740d181a203fe0008ea681a711d46f940d18046182c00080b701a603446f7802f087e3af2069ce9f0072034a070c0b700020cfa068c001016e0cfc01180d10189034e6f78477029206c205bc0011d6901f611f8e18808700840bd4027843a3ffa000c0012716009c0868042804f000442180230c160004062838701a6010c03e802b007a1324a5384c902024c0c013808d975e47e2015c0771c99000600080230056497405b8021011902de31e85f9082500ae021810d000216b4010808d0056431401180010086182c8c38d7300b3518c8ad402b800216b4010808d0002010c8c38077035500060118043005600046b180e11b52031412180771b42303c609860b0256151421d8539266a211441e87e71e72433c7ae8d1b1ade002c02c805702c20594a5a82bd2922165c6cb81470b86093c26084cb098a144c432876914121ea405b938881c3010c01580011ac600849f38da68003010c01580230c1603840008e0308ea03fc1df8dcc8003038401580011ddd0386021802b0046182c07080ff1b9a292c93940ff80ee433c6fd40e18056008402180e108ee3bb48b380fe81c3010c01580211dda433c0e6402b808600ac07080210046182c1ef82d51b7d0386011863d0056010c01192db018a))))) (q (q (q (ReplayFast.packedGroup 6 0x8405484771c3102a60548013006610942498021018e126ca53883d09823ce4974948b1bf20c2c6ea40c7802610942498021055202b69de802e8153027c05440ab8146027ca3880a98926017a051c013084a0f7c23a810f25e9027e009820300661094a064087810e004c054409d81a207c2043c03b010e004c00283ef013a089c27a85711aa600bc911820b1475027601d80870026001424980a3013a33ac29c849307de154c1148151079a033c0568cf908e600bc04f80530c160412051cceb0042028a04fcd2101c6357201dc0131a66027c01d8013000a354c37180ab08e614e407682210ac2031a076c3df1a02132413640c78dc60f7c05dc59523ea2fba055cf8508a222641929223069a00ba051c0a71aa5027e0028013010e00ec04ecd53014e33aa01dc087112a004c67580050026021c04e83ef0076124c00280130042355401c809e813b028c077809c8147154c59a82f10146338c66e8ce7028e02ca051cb350726154c24980210146027c68280c71a61028ea4e9284813f0f7c8a9409d8926008404e8cec810f004c69440438c7a01ea009c0130086001401984250926027c2d68473017602ac24d94a7038220fc42084c90ac220643c78087014630ec61c8264810f10940438051024502ee00283ef0926055204fc013008600142129471013e028c0e78c3b1872067471040a3839e372204fc4930042010c0028425013e014490c883f02a6210204fc09d1be5021e24984988027010c00284250926021c75f853b0146004c2d68b251ac201dc076910b1b16132404f401380863afc00283ef092616ac01080531b26182c212923b00ee004c6c580bb1ac1028e02180871d7e14ec00280a308e600cc21283ef07be124c0af92f7107e20f442088191e721e3c1fb87fb0b6a14946458c891d22229a051c0050086124c0438ebf07de008431f8052810f010c6c78087000a10948ba80431c660f440514087800a010c043849300421094078809d1b2503c60218e9f000a10940a483ce813f05840448d6c810f010c00284930e3201ec305809f07a216b4212854506ae054404383471ac1027e24985ad084a0fbc74f809f1b2214946458c8902924c0204fc42501f611dc028809f24920acc24d81c103660c2441f883d0ac2075c40c8f390fa2421c3c280f1277503ee74f82c11ac1021e0c580fb031d017e0108dbe8087010ca388493010e0084093805f1c2d049e043800500be124c0108cc9198a067401741178712456a02fc05f0009021e0028117010e386208bc043022e0012091c0471b59045e0918117199a225466c819d1d2d048e0918ccd024e048c019842518e20a5a093c033084a1584a104117822e00ba091c4250359045e028827c808700142128043022e51740774117800a010c24980211b7a017e21283ac8087010c002808700bd043e8c7883e810f11d429c808725ed02fe53a82688087001421280ef1b7e001421280ef000a010c6b4842507be0144009921907d220f2009c05108ea00cc21283df093649dca5382b3013e20fc41e84c70992130c18488191e720654843801301e202fc9dd40fb82c2041c3cf4043800a010c053842507be01dc91f8db28087154c00280a71b7e00140538425279220f479c804281d3011ca3940e5842240fa069c6a3065501ce305849300e63702067d14b260e1bc41c140ad8de203ea021cdbf019e35a2002c0431a52010c19f800500863a9a044c14d024243840f88187030a115c2a280e916da039c00a812e800b154c002404b88664a8a002c043009637bc002849300423aec055805109160124235865f08660394446930b17ce1a348819063038e15fc26d84770a724cd4044883c8097010c6f78043009600147c084930c7a07f403d8ebd072a3aea025c00500924fc474f80ad1d79001602584930042363c75d80050157124c305861900f5022679c8837015614c411d94468097012c06985390926022431e849d11e220fc3fd85951d75034e23b80d2809714e4239826308d2363c016804b02a2043c0a281172432404441e88411e721e3c1768ebd17b237ba08bc41d237638ca087c02d214e28cc4668a0d0f261fdc2f08ebc8097363c2398e9f045e012c0a4820d11ae163c8c990a6809714e4239802d029228cc89782a30c161b4c75f85d703fa414c3c98ebd1bde151447482be8087012c02180a881f718cc7b840a980ee350a021c0430096154c90f80fb022e043c6758cf91aa600bc108859502a214e423b80372486064c808879b0f2610743c08f3923ea07e40058325015205840f881370276342c00b8620800b4cd441f87950009045e699810f19d60b046a9410f892600846aa40fba43e03ea07fcd33071a00ba07dcceb01f614e421991bb01fd03ee0178cf9006e11d407d8093010a1e4a082c03718c503fe07f8cfb060a33c207fc47516963474071c59b080502de2c8824d0416064c875800b2225021679c824d272e312a035cbe7016d012e021804b010a154c03540b788d215ac05b4085a43e02140718d69015a366a072c43308f5038e042810f005a37dc0a490a70f361e543c0883f149e386c01783d90a8a14e456f866522a60cec4d14085810a183c07180e48187049c298408580d6197c04280c301cb03fc6b440c3879a182c3098dc11b7a151437891b904521ddc0828252810b) (ReplayFast.packedGroup 6 0xac000929d019e4314017803f0926004c002802b00024a7423b853926664fd441f8d7310323daa015c0d1000a124c3be8059007603bc0159305219e2d7472c40598076001402c837501f9016601d802b000a3b5c07e938b00b2018472c860b000a0104015804d1f0a0e840ac80e901c2113407b828700fe14a417a80d480c303440159303061501660158005092603443be938b260600bc02c8105021220fc24b847508e211dc030410981a200fc002938b00564c0c40c83f5066e3962082c005025600ac29b8e59000a01041d0815901d23fcc070405981a200ac002938b2606016207ec02b1b7903560208a5126823e1408e81592122114c1be81852336076c09a920481a300ac0098eec805700ac0688013000a124c053800081a3035406840f3802637fa068c013000a124c06880b106c103460098dff005611dc00180d1007503660098ea681a300aca5e80d90056034401780370026001407e8ef102a203da068c02b000a079c06880d90026018c23b80f324861e5441f843b01a6041424e86191de203ec879410581a2001403181e70876034c009800521e6077c07dd0c721c903ce00982791cdd036601580910026129a068c02b00ee004c24980d11cca3a8c7f6889e81a300ac03b8013014e3b7a015c0d101b2124c002801908e600140209341244600bc01580f31c7a0e840ac80e9083a03840fe81c9288103ce1ef80f18712434a015c02f000a01049a0802b074210742b7402b805e001402090cd00560236264808c81c3001408e90b1212213e400e92872335036606c8539065e034496d80130ae2151453940d981a20f7c1a440d5800a124c135801881a3033c00280130926000406886191de2053c07b40d1800a004c2498001271601049a08ec51dbe0f842ca934d041d033e0098da48117004c086406b8da603ca009c493000a0064002915d0026124c0108189000a457400280b1050200148ae806b0926004c01080770f2211dc0028179005e32bc01b8595115e035411d90db039240642ac84410c5a011408c8b7921421c2c226860480d7001402290cd01b1004e0098005016200ee24980190009004e03580130076124c002808b0031031e11483cd0882059c0cc90f307d63e7c17b408b8502022c055c02f015311d4071408b802601dc002929d1b5d00ee00982a100260624002840d00ee004c01d8d650a7201dc994883f0f2a490c6ef403b8a72004c994883f0faa11d403b803b169635f2035c013054100ee12680e3285236c2009d15d000b0014009806b1a71001629c84730026001401d808b04ae445a045c08b00ee01ac6a14009886622342ac823d00125052045c43300d600ec00980050c3a33ac4468559011501ae0098005007602ac054806b00263692054c03b00260014054806b00ee02ac6d740a9819e02a40358013000a00ec8ee8d68815302a4009800500761874063947f20e9031e054806b0076004c002861d086631842398539266615e441f8845107a224441b830d04763ed46df85f90b2a031a054c0a9019f00ec0098005015741d43ca883f0c3a4cd2054c41d18c215e40358013000a00ec30e826b0b56124c2398539266a20fc422883d2012224441b830d04763ed46df85f900f60814042c59521f901ae009807700d63b7c0098005007609ac2d5845c80d700ec009800523ba01ac04280131bfd022e1b19414810b004c002803b0c3a498c0178031223642a2035c013000a00ec30e925d04764cd42ca883f05061f548f5404b8c8e0bfc084403b80ee00ec6a1807700763c04249802100ee00ec7818013000a0fcc017403b80d6022c025803b010a124c01080ab002600140548cfd1a3e0c4c1e185a48153124c01080ab0026001402493f119f2033c0549334819f004c00281ff063a4cd2042c04b0926008401d84730026001467b8d3d0c2e4cd4042883c811700ec0258539092600840558013000a022c67e8ced0252347a045c4930042004c00280ab011620fc3ea80cf063a47b4678408b8026001424e855508ee33f2025c04b00d700ec6a9404b80960134035803b002634e2025c03b1aa6124c0108013000a012c04540cf840607fc66f40ab8026001430b8d548117124c0108013000a339469e81d1015500ee045803b0026001470b847701a20384a45408b80260014135803b09260084131926303c6286c03ec23d00f900ee067808b036a022c07880cf0026001406880fb086631842fc803b1b7903c6067801301e2001207dc26b18be08cc93181e315b903c6249826b0c7a01ec23980d10a7e127441f8dbd01db1e548c8406b809201aa025c26b0095033e009800504d6022c2498021009501ae21992fb09c611a4246806b07fd02ae23a861701560ef2063c8f12561022e0098eed00260014249802109fe00ba043c26b24c609fa01dc02f01164e0a009c0c7010e4f9c01d80131aa5031e01d80130926031c04340138026033c01d8477084a03445f540cf884a004c06783df08e60a22068c26b0926182c30f80ca819f00ec009849304d6146a063c26b0539027e05a8015023d00ee01d84930042027a01dc03b0c2e0b72055c41d15d63182054cd15064e33c201dc0a9264600ea04fc09f1aa902a62498021013e355404f8ceb010e028e29c84e10aa9027e05480a3013e124c01093231b7d02a605580a30926)) (q (ReplayFast.packedGroup 6 0x22c317938f095612a420e845301da0abc0be91c50392120482988b70f261e6411d88011eda436c8648ee281db0f340a880ed031508be04580f104fa08ba056c0ad1d4d09f60ea8543090e03c431784a908ce36920eac12301e303c472c81d501e2022c13e8dbd014a09fc2408ebb025b04b4939427f8a8603bc317938f04e909f624080330a8609c413a915b1032053c9e9427588423c020eac0f102c9045e31784aa81e3045c078808b00a20754053827483ab07540288275963e38ca0eac62f090e150c25484671ae5060e10e8182822f1b9408b41998c56150c21b806d0331045e078808b022e13242338481090e00cc44d8543094a10748ad81d5103a20647b68ba71db605749e9411781e2022c08b826d80a22c7c6c7419982360b9c1eb86b306ca0d5208bc62f09020f7c2a184ab083a045a078c17509020f7c91180f08117066469c81991aa6022c10f808b0332029c6944261828a008a045c1990116350c13081991a150986136827d04ea533c01e8467090e13242a18e7304c2119c832427d833233aa13ac26d033233ac23394b884db03f40ccc1990376048a0ccc1bb0331099631593148333066404580d904ca2e840824265814a03bc0539304833306ec0cc41e58d66144a0ccc1990031072e13281048333017c1ba81e5030d022e0458199050209d469d8d071a2e088c0a290d90f361e643c08f6d039609b469141cb886e43240e542758502354c045828120ce09d4911827d1a02340c1418bb684fb488c13f827c850750443cd427d84fa344a140c1bb033109fe1118ff884fb132401341ad8ae206b40f18a268333048c0b28571011609d491180910332088ca444275814e022e04581bb1a72022c0dd8d53011609c404581bb19be337413a8ce104f313240fb4275886e4fb2045c0fd024605940ba922307be00f421d90f3271607240458595053e52d43df427188ce09be2a1931a84db064c8f44269969e14bc098412581c209ac00c812484cb182c30d807a84c33afc36c885884af488c0914125a8de02a200ac015003a04948da425388fa0f843fb858f1001094600c80ce81cb1654072424f978e42da11bc21f1d4d08be8ee8ea68373087c69140ed8372063a03cc03300a201e4076878c81f3072407c4229804211940e885a103be0dec2e841a58042121c0e885a10349086e1af8ac0843312b417c42098c162c72071c0e3005d07ce00c812e83d347b4017409b813600d468341e78c163f7c06540b782c202da0dac1b502f107960ba802f011a0592006c1470019021e0388086816f120c05b40e38906038a08ad4c30229032e13580ca836306c47a041e185c20ba20efcb13004107761d2802083b72cac01041d79e8600820e8c6270041003601e800c839f120c60341cd88a2128a0e5d4c11a7d071e7f287931e721fdc2f58fe6838302cc87480a88137348c5f28be9013634ea0dcc10702c200b491841b582be029c09741b38246029c0b241b188ca00820d7c48700410096308802481af3d641c640018002035a0d6c0010ae506ae00082ea833f000416b419d80022bda0cdc00122e106660008e88832b0004787419180023c2a0c4c0011971061e0008ed482ff00046db417b800230a20bcc00119d105d60008e5282e70004660416b8002188a0b2c0011e11057e0008d4c82b70004745415580023bea0a9c0011ca9052e0008eb682870004214413b8002109a09ac0011d4904be0008d3682530004773412780023baa091c0011dc9047e0008dfc823b0004722411980023422088c0011891043e0008e30821b000477441098002353a082c0011d6903f60008d4a81f7000478640f7800232ea079c0011df903860008d4081b3000477c40d580023ab2068c0011aa1033e0008d26817f000473d40b38002399a055c0011d1d02a60008d1881470004713408b800235fa03fc0011d1901de0008c6480e700046d140618002363202fc0011b6901760008dd080a7000470a404d8002384201fc001184900ae0008e06805300047094013800237b2002c6372099000600084930056008400280131c3202c400c4013807e028c01f802b0926008400280530026017405880771d5e10ec246935f00520db2009c053007e00040098def165e10740178001000a00fc0488013071e382429c80631fea374c1048be2807f11d401f83df009a0166559802e809b00fc0158005009a11b494e805920e204440a08eaf01663e14719404d800a1474026405980560004002804d253a37ba026c0011ad100fe002803f009a033a029c005007e02c406c404d8222022a01fc00101e500ee319922480030004249800500ee00ac010803b01563c0c8678174807700ac0098493004200bc0548eee800300ec249802b0042004c0028001253a36fc01580050026124c000929d00e603dc0a080cf07be513c01788530a720f9c1a78d9b02b635ca01dc4770056004c002849300024a7401d80630876034c879803f07be01340298dc10e06166c126841480a7124c02f802a809b00140098493000200ac2d5804d01f500fe00280130926000401d843b21e6076c0ee90cf00564a7423b80a5004235ec6d485390b36093401f8dab00a61c0c0f48295051e10546cb897b0e1e3f2c129864b059d00fe002812b0026124c000802b004218cc2a280bf16a900ee2498013000a) (q (ReplayFast.packedGroup 6 0x3552003c00700ae036c08980dc81071844694407982d22ac459a814d079a02740c24073840600b423f9195264a00448af4003802a000c036c4870999016e9ab8d5a804f009c06c4055841602ea001c05b00e6006400a9169004202240108073002a45a402d808b00f21c6403d806f0c16020c3cd8887000610cc02a820f030d01562458be700da15140a883d100a9000e016800280f300b4062807b039601e2045c05b00e6087c128408982a6052c0af84810259020e83a9273021d000e03080030b2a4a9466980d480e7016c00a9169004201cc20e844108660184041815302be055401a814500a20f840498ac30f261e5c79c8823278a1e3c8bb92e703da14ac06692b281070054039843300c2110420e805b012245a401080830a8a0f64316808900a2084482988b71e961e4c3cb823b020e3ce43c79087209205840e494912949020e03080d1005a0382039c02102ca016c1088015011615141ec862d257601cc38c916904d60a9c041840506aa1b4c07e8051035602543c98f390f361e0400a83ef0bba165415580e502ea06240b591771ece225c124824502c620ac3d6813b02164262041c05b002a022c2a283d90c5a4aec0399169011208442ca808280e709ac15380728117005402d916903564a940ba8799028a022a070c0d907c2008c0a2817481a304641088abd01a102b60a286d91685022e7b690c901f5020e04180d88113038408c8035028a009a041ccd320a501ce9cc90c72119016e00a921f00bd011e2ca8196804f12041f08022803f1e9c1174015803e016c24580470116009c21b854303ba020c04480730946120422890e1002a058476b814915850226041808b004e150c02d80470242005485692d70f263ce47b3816103e20cc487040838116009c2a1805b086e077408b80472036007c0dc8d3a804f048c00fc04700b6022c0418027086e150c08b81dd20360484048814d002a08e45b7801f09823ffc9118ed703c600bc75d814903a62a6a013c08b0106016c02384370a86077408b806d09162f9c80d8121029a42b4013808905ce34ac1718d1d27061e647b680151dae0de46ad862b078e06643598b7a802b150c09090ad091610dc0a6808917ce0b9c08b806d203600541e482c301ce078c8598322804f122c21b8543029a022401380ac811301bc0e68c44804f150c09090ad029a10dc17392230112009a056c543024242b40a68437022e406c64182e71a264904044c4c101ce144c161930c8107011c02d808b0042020c05680f1029602240b0841b042a056a078c047010602b4045805b01120584108841a815b011c01081b28107008402d80470122022c0418019035a057a041d0cf036901ce0e88eec80b7016c76f804700b601cc0e88eed01062e2c3178ea68107048c02dc07303a2182c023805b010618ac780803900f23c12041c0d900b701cc02d80470c160744317862b17423aec75f803900f31b64072405b80e6074402381b300324804082816500b611f401c83df043a4c5c961877f01061e4c1208823037e4b9c95584b106061fda039c0f11dbe01cc01084870b42011c03c80f10a863d940ee841d10021e4c0568021090e150c7b28d232706345a078c0730042150c0ee841d01160484078804700f205e40bf85b906b2350c656930082ff008423285a10de206c428085d082f3077420e808b02f2008424384650b4242b41348131067a17420bcc1a5026a13740ef4135804211942d081a503be1744114945281e301cc02380f1083a075a078c021090e1684078407980e606ec010407380f23b7c039804700f204d40bc8d3b005a068a0bcc047171601ce0398ea700f301cc023808b026a01e40bc82ad1e0105e60bc8eaf1a8641d40bec2c70f2505e62a1848702f22edc3c98f3923e6094c0b0841d094611448704179990a32046948421113e06dc1ae4079808e11149008a6b01b2059407e810500f20874139413580e6033e0dd801880e7011c05280cf1dbe04d40bc8543090e12a422984ab083a022c09087d3014a011c06780731a720adc82941798366011a09ac047037606ca067c0a701de10749d2930480e702440be4061814a11f41a04047808e150c0dd808b26e6121c03080730af6033c6d38ce51af616840e8846503ba00c40ec841d25724f2c6d040cf80c2011c0dd808b26e615ec2a18487019e16840e8846503ba076420e8ceb00664ae43c58de31b5d033e023808b26e636f4039c08b00c2011c0dd937304da33aa030c08b008e121c2a1862f095206ec19081210fa6093c22992bf04d6197c0a68899267e4a1c78b8218808f00840398061008e04a40f991dd0269011e045804702422db415c91290982006401080cf0296057c0ad819d0902074c019819329163d6c0d340cf819e014409391f9102e0f7c2ca94b4824f2c7c05940cf819e07dc054406180e60064010806102fe47740bc40738042022c0908237025201cc023815901d23e1405f9341051607f42288187024e1b8c2ca81930a7644a444c84c1064a14843ec81f8846f022c02f8021008e4d04090815905161bec0c38f8508a222643e59079255a05943719223150106b691181ac845f0f7c41d408b811600840eac54303b503c62d8880103fa205c16c81de811703c40458eec81db119c9d5408b81e2075411782370122150c243848101e2) (ReplayFast.packedGroup 6 0x1ee202dd21f1dbd01660018001000e09c401a803b005d00d62408001000e00bc8148ed91d9e16441f080351075015e000800704e2000c0528eaf1d7a0f8423e859110761f74017820b011d0146000800704e2000c7808f111d760f84003800120523b5c1f3802e809f0004003827100060294991802f003e3abc74f8ebd00770f841f3401fa646150c8aa822b0c6a3d9489e947d0d0e325437c803b037a528a00dc01504d600bc0e98003014a078c131801b143500560dd80068003001c0dd8001003e0054027805100c2120c2c88da5045e1e9c627401f803e005600a80011b79007e00080031b7e001c00f8045890a133200fc48300024b7c00f804521f6362a022c01f00024b7c001827b0f4201140008f5d19c1011613d87a10089009e429887f0b7e2cec5d3401f8b22001c21e84630002015c9e2801f10a61564a6083fb08aa370200fc591000e00049e2887f0b7e53046e0401788c64c8200ac003002a033c03b84830002029400b824303c615ec131893700b1005e00a80011b1d0056000805b002a01442cd824d0906001c000801f015e1e9c11780171b49007e0b080070c6a000400f8063064210746d2944f102e456c8708d72803f001c00bc6350f71005600381bb009d00262c88014800f009c004807f044e057405084512682005c00f807d000e120c09e8325049a166c0c9808b03f501fe00f807d07be0204003401f8012225400f921f025101f6004801f112a056a00fc009000e164403e807f07de007c0c386cf0106028c8e5881704ae434a041c07d000e18e401ac7dd1665007e03f80070b22120c01a80830dc6007c05140838dc601fc03e80070b22002424180e902b204840fe828b2396007c43f941b015502061f3818680ff00240038081030e089c0ae94cb2682028403f80be810301f4003921f07ce02fa03ec3df000e002490f80bf00fa089c0ae9341014201fe00b8451016e04e203ec007243e0f7c05f807d1f0a114405b923280fb487c1ef80bf030e1b8c08e82bb028e053c4928f89123500d61ef85910105007e1ef91fb00f9002600f81050032002403f401f82ca001c00c8081030e007c005805107ce02a200fc089000e3d743d087d5003202040c38093015200d400f40938faa0e3400340898102061c0038483014a094402880b3033e035a041d1d10bd1020604081050032020c044408b8fba08ba044c0070006057c0f3822502b5020e1168f810032001c24180830f4207047ae800b1565020e3ea801f800e120c2cd91ed0382007c05f4081820a020410b80070b56000c0e7887f283618f40654009800e2bec3088483003247fc09780090249020600c807f81520144093407d8442528203bc0011b7d0186000805b800636fa02bc0011b5d013e0008cea808b00045b04035a2aa041487487a10faa07a2013c05f0003000400181bb01c6064200dc0a500fa401a000c0e300060004001819100ae000c00d8027008a00b40908543006a49ac0a4804f014e490c98b8e6c809f3a5c76b93830fa63b0201ac14d006901167798e81029a2b6401ac7931e72324c7b34027804e1194137402780063c0c02b801b00063bbc2108ccd004e31c409085432602052473b87d3174239b2013c0a522f20d2c75e401b800600042a881908003000472d40158c1a2962000c0010006006c0c8400780060642000c00124e61e4c79c9177047a001c00a80632982006c00180351e2a02b47884015802a006e000922724e500560018ebc800f10f400a917f083a000421b8eef09063b7c1f08145038e49ca000c0010376000c003400d828a2172003c0e31aa9000607e800700420004064801904d6197c0068173021a11a40b38441008a031c1fe807f0ab2006a006c01904d6197c0038021014a009c0608491001a0bba013c001024500369aa8076800f001c006800101fa048c0a2915d006a009a006c007001a4d540ad400d800e00340018194801b001c000803500060424086915d01e601841f08260800f00040038003037634f421e805b001a000c00381bb0101003600381bb0019001e0418483000e00040dd85431a76118c21e805b1a56051412192730f361e4c3cc88911e723db44648f5d1a36351402781d909a2182c2bc85f50a5a2d442918c990205020e00080c90376022404d843d010502260dd800100b610f469c400783761074000803500b6051404580831a562fe45fd80930f261e5c79c87af11923d740a1800b105220bc3dd94b5057a001c2cb808881070324000809b0422020c2c88483028a00d404c90250f361e5c2ac88910f5e2d642f784c1280e02f4694408b883a016c0068003010302046964089898a084a040c03502fa4c5a02dd4c100ae354c0a280010b22150c6ab8d392192118c429931b278a350a02bc0031aa900360018d5880030294000800d014e015c077815f083a5304264805a80af029400680ef001a107402b80638c6a4e9202bc00101f9006e0c384c1003500360008d2917fe015a000c0cf025600041e68151030a06ec135865f01ee431c04490f2800306ec06480910002061c135865f006a020421d806321e6034c0e490c721ca066c04c879b0f2e1f143d7800d160e02aa040c1bb030e02040dd826b0cbe107440790f3218e0404872844f01f5022620e808080af015c1f780150376064202bc3ef002a)))) (q (q (ReplayFast.packedGroup 6 0x3f400e83df0096343486c8c7517c61e4c20e85370a76312c2558d5b0c563562025c0fd005600e45c48595009602643c993c51a8601a41da404b9a160514015403782d204fa013c48901ea0ed40b49146804718ac00984870096114c8259315239e4afc20e8a5304b6050480e4001803a354c0008ceb01fa008c01393cf006d009e04480fd00464da40138037814e34e2013d25d08c603ac218809d2219008e017800119d6009c6a1847907c2019c01b802280cf022407e826b0cbe05140338c0100f2343a013c0771a8603f421e80fd08c602247ab80270c6e355a03bcd39014e00aa033c48904b202e49b4862f014e34e4231889b04be023c302401d805e0004675808900ce01dc69480fd003a458203bcc3f01f9019e07e81d51aa900ae0008cea803b12240ea814102d20ed405c8067003a0e8c09b4001a8e200ac00f80e9009a035403b8467017618bc9e3841d0416064c0468d390ac215bc90687df000208ec07c408d8056013406a807708ce441a015c02f01fa00ac9b9809128e203a404680c1299609e469c409181fa119c1358333005608c40a780a080570244a38802a80a70874041809510421e7483a8052812b02940448421012902ce05f80e0808f1b6402340ab823640b204ed31b193213a45ac408f88b207848e7862f04b216a42d387130b121802040c43d0d9901de03b802501cd01de00f80e88097150c7cd403f8792102a015c01f0165009e7be8026805306c40d281de8027016c2a1806f1f36114443a4005887a020a001c00f04d6000c00280292981000e135800f0a6e000c31781170952119c0144003801e14dc7b28013006a13340778571003640a49b980250196000c0554013801e14dc7b2853b00ee133405380a2801f14dc0078489002600ac31a84ab04d6007c014402b8912121c04581bb0912022400a801f00e600d2009c5370a76003c2448487002600ac01a804b007d014e86c808c8097003c24284870912022c04a8015010206ec044403f811e035c0dd807301d100ae24384890036009404540138026013a014c0110069004e1ec86372982004c01a814f031e502c74d4013a98209ac008c41d087a03c2007c04d001e51c402f400f803203f401680bd089a11bc066809d007e038c014802b0b2a0844245805300e6004c05380d3086642bc02e814521b2008c3cd87970f3200441f2800f07c6221c3c087af1eda07d4125824701a2146436a86df01ba012c06d40d18a4e2cec2e2409d803203f4066848d01b1006604e8018819b101405e853b08de14dc0688491008600b41f081650422008c8fa81490f26061c1e6835701990346247804c819b43640888114817b02f408280bd003203f4018805f035e031e0398190817f10848ba40bd8a7603ec04e80fd0062013424681af08b211342ae818700be00b4106814901321e4c0c8926701b10206849907480fb02047be807c816f029c00d40af875604c2024d23d0e2e0eac05c4031a8e2007e01881d1035e007c076802100a500c6045801f809a00c494e85dd003d00c6057802f009200542ee8263006204240e981ff03c62b52057c23f00290276058804c809300c40848088806300c4024884301a90126018804d021601349b980d11da2012404e8421100d00c60269373045a06ec054802f23da1f5c3e18089015a00c40e982bb01e50296056915b010501560268025804a012476840258b5600948148055015e02fc05286e301de0c02057c59107be132405780bd0dc6051c23f94c8815f0f7c90893fe80ab00948149373016e02bc066856107be11fc3718054804b119c0a780a103fa4dcc01280d1016e02bc2b083df08fe39f2012c08307be11fc01280c707124ffa012c4c9004a00ba085c271013502de9b980b682134d2402641078cc24c4a081c54303b104060a28121015d03fe231808281e7081c9cf40e58c360392000c001094103c60008b2e81df00041a840e9800233ea073c00119f9038e000817a81c3000470540d7800237c206ac00119e5034e000811e81a300046e440cd8002372a065c0011bf103260008dce818f00046ec40c1800233d205fc0011bb902f60008dda8177000467840b78002371a059c00119b502be0008dcc815b00046e940ab8002375202ec00100b9014e0008052815300046fb40a5800237d2051c0011c0902760008de8813700046f5409580023822049c0011c1d023e0008e1c811b0004677408b80023862044c00119f1020e0008dfe810300046f2407f8002379a03ec0011bbd01de0008e1e807f000401f402b800200aa030c001184100a6000802880b7000461740138002004a02cc2c50042059430d810480af28ac13b8a40809b00040264051a06a5142027c0011c3500ee00085911efa1fdc1ef8dfa806b00046b4401b8002385a00ac0011bdd00262328f9a800f36942108dae8007051c0a78a108003005400d8001000e000c24080090666355407f87dd0b3608bc76880491a71002600480011aa64c8c6994009890200d4000800704e2150c0018d551a86090c1f0827b276e1e844458d3325a600240ae816125e6355a01acd290002000c00380a5003e00d46a9401b802a006c027805100ae00d60008007005e09c49b98003006a016472d803b1c9901660008007005e000c138803504421b8c046814700b60164777843d0412) (ReplayFast.packedGroup 6 0x1acc01f8049208a1dc2027c3b1079201f476b40478b0e016c08381e4808700042a18015000e00cc023803b0085011e000802304ea45d2021c023000200540198e58804700540038047008601b4000800f20ea1e6c443821d0a86008c02784c918ea060c20e94d3011a12aa027c0851cb9008e000800f20ea1e4c10e8265004610dc264943b1c99011e000800f02da41d2021c015000e150c021803b1cb5010e00080bf009e3c0a003c007000100ce003800f008e010c23285ab0066150c13781db0b663c0a021c4650085011e1ef847f2329001e007801d008e177400380710106070c6e040718b3600cc0208dbd0c220daa023c047009e02345e840478a86011c6df81db1b79011e6d78dbf183a017403085ab0a86108401983df002601dc0208595278a11e440b8831008e0fd44138dc1098249bc26d8086808f186c023406780fe0f5c0334007883a01c40034041808205941028044808302040fe8f310082003c102808103fa3cc4020800f08ce02841008156811b018c2fc808e80030234000404180820002005c0550015021e17280aa80fb052404b4079810e003a013c0272165014e01284a8803300640ba400f8052018c11d80450096022404784370122075c03e82650bf217f42338079271e003c04084f3066a1b4c017912300a502460148045009f10dc0384029812200a40274091808a01b62a1803b824200b40d04039954e4e8c01c4029802a012c01d80bf0051012e025801d0089006600c9169006d0066036805f0042011400c80c7000101b6018806d0246462406c916902460064000804500da302c017917900bd00de0368122800700dc00140498092000a047d43f0005010e5e980028047008c00140098012000a002c0050085023600280ce80f7001403d4059800a0162045c25d0005022606f800281072d7c0014081800a317a03fc7cf000501f674e800280f3001475f4077a172000a03acc61000501ce82f800280e30014951800280db000c00285ac80d3430c001406794a6000a032d07f0005018e92e800280c3473c001405da096000a02dc0050c750156247800280a7001475d4051800a0312027c0051c65013600283da809700147534045800a041201ec005046900ee0028eae807302e40014035816a000a016c169000500ae0b78002805300146c74027891a000a012c4890005007e0348002803b019c00140118006097c05780b8801f08cc002c005002a017c007800501f6000c002800f002207ac0588001005a0a8c0c3401b917a000a00bc55300050046001800501ee0452007c003000a0044319816907b215140c580370282061c00781648023000c135865f02d20f642a28ab125760634008811a801f000c00a862d0c1605a41ec8545031a000c0b4800500be000c558826b0cbe02c4000802d265e2ab40b9800f224e046a00ad4710005004600180b104aa0f149504005800651c42a18003059a00440028ca3014e3072002c003091200540f08013000a005a008c0030026122400a8011000a0784665801785f2000c0b4854311710056001806502e202d2008cc3f00050016001848904aa4992001c011009a000c9b9803480070134002801b002e022c2439027000a006c00b808b03a201342328003009e00442a88083002a0dcc05485430242040c0ee8029026a107426e4017809a177400b40058006013c36c8011009a15440418039000a039400a4005802201342a880a70105000e002804d0a82006c0ed8631257a000a002c04d000a00d401284670a8239cc0454005809a06ec026800304ca1074002889f005d00460088083009a00740dd8000803b004400e802b003e00d4026854303b602b405b8071002a014c059401f80560074056804d08ce007c264802701c200ec20e915b103a3db444d8ba7012500ee00f80e10992013423390bd0aca026c04986d90c3601445d34027809a119c00f83df08f200ec2219311004e05041a7885323ea006a01dc479099200f400090f5102e007ca5d801a805700ac01a804d086e0074008805b010602b4264854303ba4acc00d853b001a013c36986e30c560d540d480a8805709c4026401180220072013c537001e129200ec04d002f06ec001401180da0132005c4330b060b2c08d81e48007022c0088591003a00d4000802d08fe000c83a821d0c2240fc3cd87930f3a1b7c36a888711223df48e5822f0b8217bc1f2800b07c6005c0308566802f41d43cd87c5043a40bc00b918a80070004045801d006a004401380030056020c9398551015900ae06990a7028a052402e8075030d000e01a8027002a000c02640178f1200aa001c03500061e4c23f803b086e005c05185410c6e03fc0ec40178f323db43c988370f36212423f90c90c1a14ec3818c410202030a001c7931efa154400180450191000e21e80350b221e4c3cc8f6d0f36221c0a290c9000613045ac8559002e088c2e0860b0f7100ae414813a802f01f400b807e800700d40a280030a45009e05380148023006c02680010116007401a8073002a0044031401d8116007c02a801a8003022400080fd00960074244802717aa05a40a6809f21710076015804b171203f4000801d0d46194c34f8bfd21862f842ca8bed278a21fc87e8c050a8e05a407a814d0316086c567404b81fa012c69c806788c60202025c02b1712)) (q (ReplayFast.packedGroup 4 0xe001800500ba01ec01b805500a201bc07b806700060104002800100f60144037800d20a600640b287932876002c06c401388ca18c4029401180063bc2006c01500bd002e2a2801f00d210cc03a800b0982009c035800c8013031c02240038066000c00e8007008200c4025941f005d000e01985430076004c01987190a86006c00180090022008a001c01b0066150c001401b8026006c012835f0055009600d80130e3200cc012807f0a860134004831b002229e4003801d026607ba008c02500221194233803c803714ec0198543004a05dc0c0871900fe004c1b7804d0636006c17180090526001c0258001003a00b428684d9166229e2016c71909ce1974598926304cd00267e180090df5008e0118a6514c61c7c52e402380462a3439c8a7c80471c843968a7a802700cc009801d004a1c64003804b0046291434f8fa900720044030807708ca4914521835307920dfc51a8311062a1ccc02b40238e02008c2a18032805700b4a25802a8067000438c805900a201e2015c065005a115c01a402394722914392872d0e3e290451a839f1485002e005802b0115003e02f801d1b49001e000800f0a86008c009801d004a010c00f806904e2018c21b808f01124e3c2728073000e00cc11d81c5095e182c046811b009e161c02d80470cb6) (q (ReplayFast.packedGroup 1 0x1c004800d0016004c0014007800e000a002c0051dbd003600280108017150400140098006001c7768005803a000e00080030062017c00180210011) (ReplayFast.packedGroup 0 0x80150006001c0074003802e00a400190750f26001ca1d80048007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33114 : (runProg 6 (evenMask 217) (s33114,get4 s33114 0) p33114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h46 h47 h52 h72 h77 h80 h82 h85 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s33114 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1097 21),Z4724,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1762,Z6024,Z1762,Z1762⟩,⟨Z2854,Z7134,Z2854,Z2854⟩⟩,⟨⟨Z183,Z3811,Z183,Z183⟩,⟨(R Z1225 u8 8),(R (R Z4892 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u47 (R u37 Z1973 37) 47),(R (R Z6477 u52 52) u116 116),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R u121 Z2974 121),(R Z7529 u82 82),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4064,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1398 27),Z5414,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2265 108),(R Z6750 u82 82),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3211,(R (R Z7791 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z815 80),Z4432,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1549,Z5670,Z1549,Z1549⟩,⟨Z2636,(R (R (R Z6955 u52 52) u82 82) u116 116),Z2636,Z2636⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1113,(R (R Z4788 u8 8) u72 72),Z1113,Z1113⟩,⟨Z1822,(R Z6113 u82 82),Z1822,Z1822⟩,⟨(R Z2881 u52 52),(R Z7203 u82 82),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3839,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1251 u72 72),Z5084,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2054,(R (R Z6554 u52 52) u116 116),Z2054,Z2054⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7640,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4164,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1430 91),Z5463,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),(R Z6805 u82 82),(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3268⟩,⟨⟨Z896,Z4524,Z896,Z896⟩,⟨(R u91 Z1586 91),Z5752,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2729 101),Z6992,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1154,(R (R Z4810 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u108 Z1859 108),Z6197,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2911 u116 116),Z7246,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1331,Z5163,Z1331,Z1331⟩,⟨Z2117,Z6624,Z2117,Z2117⟩,⟨(R u121 Z3132 121),Z7685,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z671,Z4280,Z671,Z671⟩,⟨Z1507,Z5505,Z1507,Z1507⟩,⟨(R u108 Z2478 108),Z6848,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3284⟩,⟨⟨(R u91 Z971 91),Z4584,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1636,Z5857,Z1636,Z1636⟩,⟨(R Z2776 u38 38),(R (R Z7033 u52 52) u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3752,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1196 u85 85),(R (R Z4856 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6369 u82 82),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2942 121),(R Z7501 u82 82),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z504,(R (R Z4008 u8 8) u72 72),Z504,Z504⟩,⟨(R u91 Z1380 91),Z5327,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2194 u44 44),Z6719,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u46 Z3177 46),Z7739,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨Z724,Z4348,Z724,Z724⟩,⟨Z1530,Z5591,Z1530,Z1530⟩,⟨Z2560,Z6889,Z2560,Z2560⟩,Z3304⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z4656,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5984,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2810,(R Z7087 u82 82),Z2810,Z2810⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3614,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1101 21),(R (R Z4745 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1774,Z6053,Z1774,Z1774⟩,⟨Z2858,(R (R Z7141 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R Z190 u72 72),Z3817,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1229,(R (R Z4901 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u101 Z1988 101),Z6481,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2978 121),(R (R (R Z7542 u52 52) u82 82) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z567,Z4088,Z567,Z567⟩,⟨(R u27 Z1402 27),Z5425,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2269 108),Z6756,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3241,(R (R Z7812 u52 52) u116 116),Z3241,Z3241⟩⟩,⟨⟨(R u80 Z826 80),Z4448,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u27 Z1554 27),Z5711,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2644 u116 116),Z6972,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3341⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3652,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1136,(R (R Z4795 u8 8) u72 72),Z1136,Z1136⟩,⟨(R Z1840 u44 44),Z6139,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2889,(R (R (R Z7211 u52 52) u82 82) u116 116),Z2889,Z2889⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3858,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5091,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2061 u72 72),(R (R Z6585 u52 52) u116 116),(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R Z3074 u52 52),Z7649,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u80 Z608 80),Z4196,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u77 Z1476 77),Z5481,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u47 Z2388 47),(R (R Z6825 u52 52) u116 116),(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3272⟩,⟨⟨Z905,Z4536,Z905,Z905⟩,⟨(R u91 Z1596 91),Z5784,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2740 101),Z6999,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3697,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1162 21),(R (R Z4826 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1880 37),Z6204,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2930 121),Z7254,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z459,Z3891,Z459,Z459⟩,⟨(R Z1354 u82 82),Z5190,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u46 Z2135 46),(R (R Z6691 u52 52) u116 116),(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 Z3142 121),Z7695,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u46 Z691 46),Z4300,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1513,Z5510,Z1513,Z1513⟩,⟨(R u57 Z2490 57),Z6855,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3292⟩,⟨⟨Z989,Z4600,Z989,Z989⟩,⟨(R u80 Z1644 80),Z5870,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2790,Z7041,Z2790,Z2790⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1200 u85 85),(R (R Z4862 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1937 101),(R (R (R Z6386 u52 52) u82 82) u116 116),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2946,(R (R (R Z7508 u52 52) u82 82) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z509,(R (R Z4023 u8 8) u72 72),Z509,Z509⟩,⟨(R u91 Z1384 91),Z5375,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2250 108),Z6723,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3188,Z7746,Z3188,Z3188⟩⟩,⟨⟨(R u80 (R u77 Z752 77) 80),Z4368,(R u80 (R u77 Z752 77) 80),(R u80 (R u77 Z752 77) 80)⟩,⟨Z1537,Z5603,Z1537,Z1537⟩,⟨Z2573,(R (R Z6897 u52 52) u116 116),Z2573,Z2573⟩,Z3308⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4672,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5991,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2817,Z7108,Z2817,Z2817⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3618,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1105 21),(R (R Z4762 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1799,Z6062,Z1799,Z1799⟩,⟨Z2863,(R (R Z7148 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨Z247,Z3824,Z247,Z247⟩,⟨Z1236,Z5000,Z1236,Z1236⟩,⟨(R Z2009 u111 111),Z6494,(R Z2009 u111 111),(R Z2009 u111 111)⟩,⟨(R u121 Z2982 121),(R (R (R Z7561 u52 52) u82 82) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4112,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1422 91),Z5441,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2274 108),Z6763,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3259,(R (R Z7849 u52 52) u116 116),Z3259,Z3259⟩⟩,⟨⟨Z830,Z4468,Z830,Z830⟩,⟨(R u27 Z1564 27),Z5736,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2703 37),Z6979,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z4800 u8 8) u72 72),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1845,(R (R Z6156 u52 52) u116 116),Z1845,Z1845⟩,⟨Z2899,Z7230,Z2899,Z2899⟩⟩,⟨⟨Z346,Z3862,Z346,Z346⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5100,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2067 57),Z6596,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u108 Z3094 108),Z7657,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u77 Z647 77),Z4240,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R Z1495 u85 85),Z5492,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u47 (R Z2403 u45 45) 47),Z6830,(R u47 (R Z2403 u45 45) 47),(R u47 (R Z2403 u45 45) 47)⟩,Z3276⟩,⟨⟨Z909,Z4552,Z909,Z909⟩,⟨Z1606,Z5813,Z1606,Z1606⟩,⟨Z2757,Z7006,Z2757,Z2757⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1180,(R (R Z4836 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1891 101),Z6225,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2934 121),Z7264,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z469,(R (R Z3984 u8 8) u72 72),Z469,Z469⟩,⟨(R Z1358 u82 82),Z5215,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u108 Z2147 108),(R (R Z6696 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z3155,Z7702,Z3155,Z3155⟩⟩,⟨⟨(R u80 (R u77 Z700 77) 80),Z4320,(R u80 (R u77 Z700 77) 80),(R u80 (R u77 Z700 77) 80)⟩,⟨Z1517,Z5544,Z1517,Z1517⟩,⟨(R u121 Z2519 121),Z6862,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3296⟩,⟨⟨Z1000,Z4616,Z1000,Z1000⟩,⟨(R u80 Z1648 80),Z5918,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2800,Z7045,Z2800,Z2800⟩,Z3514⟩⟩,⟨⟨⟨Z141,Z3783,Z141,Z141⟩,⟨Z1206,(R (R Z4872 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u37 Z1959 37),(R Z6395 u82 82),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2950 57),(R Z7513 u82 82),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4035 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1389 91),Z5388,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2254 108),(R Z6734 u82 82),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3199,(R (R Z7765 u52 52) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u77 Z761 77),Z4396,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1541,Z5637,Z1541,Z1541⟩,⟨(R (R Z2590 u82 82) u116 116),Z6909,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3313⟩,⟨⟨(R u21 Z1060 21),Z4688,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨Z1726,(R (R Z6013 u52 52) u116 116),Z1726,Z1726⟩,⟨Z2829,Z7115,Z2829,Z2829⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1109,(R (R Z4784 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1815,(R (R Z6086 u52 52) u116 116),Z1815,Z1815⟩,⟨Z2873,(R (R Z7168 u52 52) u116 116),Z2873,Z2873⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3829,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1245,Z5053,Z1245,Z1245⟩,⟨(R (R Z2033 u8 8) u38 38),Z6525,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7565 u82 82),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 Z596 80),Z4132,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1426 91),Z5457,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 Z2341 46),(R Z6798 u82 82),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3264⟩,⟨⟨(R u65 Z872 65),Z4492,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1572 27),Z5748,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2714 37),Z6983,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1147 u82 82),(R (R Z4806 u8 8) u72 72),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1851,Z6185,Z1851,Z1851⟩,⟨(R Z2906 u116 116),Z7238,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3868,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1307,Z5123,Z1307,Z1307⟩,⟨(R u121 Z2096 121),(R (R Z6615 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z3106 57),Z7665,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4260,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1503,Z5496,Z1503,Z1503⟩,⟨(R u47 (R u46 Z2437 46) 47),(R (R Z6844 u52 52) u116 116),(R u47 (R u46 Z2437 46) 47),(R u47 (R u46 Z2437 46) 47)⟩,Z3280⟩,⟨⟨(R u27 Z954 27),Z4568,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1629 u16 16),Z5849,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2766,Z7014,Z2766,Z2766⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3746,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1184,(R (R Z4848 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u101 Z1896 101),(R Z6357 u82 82),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2938 121),(R (R Z7287 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z478,(R (R Z3992 u8 8) u72 72),Z478,Z478⟩,⟨(R u27 Z1376 27),Z5317,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R Z2168 u110 110),Z6703,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u46 Z3172 46),(R (R Z7728 u52 52) u116 116),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R u80 Z708 80),Z4336,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1525,Z5576,Z1525,Z1525⟩,⟨Z2541,Z6881,Z2541,Z2541⟩,Z3300⟩,⟨⟨(R Z1014 u52 52),Z4636,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u80 Z1652 80),Z5954,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2804,(R Z7083 u82 82),Z2804,Z2804⟩,Z3522⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3789,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1216,(R (R Z4886 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u47 (R u37 Z1969 37) 47),Z6458,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨(R u57 Z2954 57),(R Z7522 u82 82),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4044 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1393 91),Z5402,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2260 108),(R (R Z6744 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R Z3207 u110 110),(R (R Z7772 u52 52) u116 116),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u80 Z807 80),Z4416,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1545,Z5655,Z1545,Z1545⟩,⟨Z2594,(R Z6948 u82 82),Z2594,Z2594⟩,Z3317⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z4704,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z1737 u38 38),Z6017,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2839,Z7126,Z2839,Z2839⟩,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3603,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1098 21),Z4728,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1763,Z6026,Z1763,Z1763⟩,⟨Z2855,Z7135,Z2855,Z2855⟩⟩,⟨⟨Z187,Z3813,Z187,Z187⟩,⟨(R Z1226 u8 8),(R (R Z4898 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u37 Z1974 37),(R (R Z6478 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2975 121),(R (R (R Z7535 u52 52) u82 82) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4072,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),Z5415,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2266 108),Z6752,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u47 Z3219 47),(R (R Z7792 u52 52) u116 116),(R u47 Z3219 47),(R u47 Z3219 47)⟩⟩,⟨⟨(R u80 Z819 80),Z4436,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1550,Z5685,Z1550,Z1550⟩,⟨Z2639,(R Z6956 u82 82),Z2639,Z2639⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R (R Z4789 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1825,Z6130,Z1825,Z1825⟩,⟨(R Z2884 u52 52),(R Z7204 u82 82),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R Z298 u69 69),Z3840,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1252 u72 72),Z5086,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2058,(R (R Z6556 u52 52) u116 116),Z2058,Z2058⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7643,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z605,Z4180,Z605,Z605⟩,⟨Z1446,Z5467,Z1446,Z1446⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),Z6819,(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,Z3269⟩,⟨⟨Z898,Z4527,Z898,Z898⟩,⟨(R u91 Z1590 91),Z5774,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2732 101),Z6993,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3692,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1158,(R (R Z4811 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u108 Z1862 108),Z6198,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2923 57),Z7248,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3883,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1345,Z5172,Z1345,Z1345⟩,⟨(R u46 Z2122 46),Z6626,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z3136 121),Z7688,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z688,Z4288,Z688,Z688⟩,⟨Z1508,Z5506,Z1508,Z1508⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z6852 u52 52) u116 116),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3285⟩,⟨⟨(R u91 Z977 91),Z4588,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u80 Z1640 80),Z5858,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2777 u38 38),Z7034,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3754,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1197 u85 85),(R (R Z4857 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1932 101),(R Z6370 u82 82),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2943 121),(R Z7502 u82 82),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z506,(R (R Z4012 u8 8) u72 72),Z506,Z506⟩,⟨(R u91 Z1381 91),Z5328,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2198 108),Z6720,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u46 Z3178 46),Z7740,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u47 Z742 47),Z4352,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1533,Z5594,Z1533,Z1533⟩,⟨(R Z2562 u52 52),Z6891,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3305⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z4660,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5985,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2811,(R (R (R Z7091 u52 52) u82 82) u116 116),Z2811,Z2811⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3615,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1102 21),(R (R Z4753 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1787,Z6054,Z1787,Z1787⟩,⟨Z2859,Z7142,Z2859,Z2859⟩⟩,⟨⟨Z191,Z3820,Z191,Z191⟩,⟨Z1231,(R (R Z4902 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u101 Z1996 101),Z6483,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2979 121),(R Z7543 u82 82),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z579,Z4096,Z579,Z579⟩,⟨(R u27 Z1403 27),Z5431,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2271 108),(R (R Z6760 u52 52) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3246,(R (R Z7813 u52 52) u116 116),Z3246,Z3246⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4456,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u27 Z1558 27),Z5713,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2645 u116 116),Z6973,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3351⟩⟩,⟨⟨⟨Z35,Z3654,Z35,Z35⟩,⟨Z1137,(R (R Z4796 u8 8) u72 72),Z1137,Z1137⟩,⟨(R (R Z1842 u44 44) u52 52),Z6140,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2893,(R Z7213 u82 82),Z2893,Z2893⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3859,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5093,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2062 u72 72),(R (R Z6586 u52 52) u116 116),(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7650,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4216,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1477,Z5487,Z1477,Z1477⟩,⟨(R u47 Z2389 47),Z6826,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3273⟩,⟨⟨Z906,Z4540,Z906,Z906⟩,⟨(R u91 Z1597 91),Z5785,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2753,Z7000,Z2753,Z2753⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1163 21),(R (R Z4827 u8 8) u72 72),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R Z6217 u52 52) u116 116),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45)⟩,⟨(R u121 Z2931 121),Z7256,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z462,(R (R Z3976 u8 8) u72 72),Z462,Z462⟩,⟨(R Z1355 u82 82),Z5191,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u46 Z2136 46),(R (R Z6692 u52 52) u116 116),(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R u121 Z3143 121),Z7696,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4304,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1514,Z5536,Z1514,Z1514⟩,⟨(R u57 Z2493 57),(R (R Z6859 u52 52) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3293⟩,⟨⟨Z990,Z4604,Z990,Z990⟩,⟨Z1645,Z5871,Z1645,Z1645⟩,⟨Z2792,Z7042,Z2792,Z2792⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3775,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1201,(R (R Z4864 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u101 Z1938 101),(R (R (R Z6387 u52 52) u82 82) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2947 57),(R Z7509 u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z510,(R (R Z4024 u8 8) u72 72),Z510,Z510⟩,⟨(R u91 Z1385 91),Z5376,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2251 108),(R (R Z6727 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3193,Z7747,Z3193,Z3193⟩⟩,⟨⟨(R u80 (R u77 Z753 77) 80),Z4380,(R u80 (R u77 Z753 77) 80),(R u80 (R u77 Z753 77) 80)⟩,⟨Z1538,Z5607,Z1538,Z1538⟩,⟨Z2584,Z6899,Z2584,Z2584⟩,Z3310⟩,⟨⟨(R u21 Z1046 21),Z4676,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5994,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2819,Z7109,Z2819,Z2819⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3619,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1106,(R (R Z4764 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1812,Z6063,Z1812,Z1812⟩,⟨Z2867,Z7149,Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3825,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1238,Z5015,Z1238,Z1238⟩,⟨Z2011,Z6497,Z2011,Z2011⟩,⟨Z2998,(R (R (R Z7562 u52 52) u82 82) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4116,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1423 91),Z5442,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2275 108),(R Z6794 u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3260 u111 111),(R (R Z7850 u52 52) u116 116),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4472,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1565 27),Z5737,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2708 37),Z6980,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z4801 u8 8) u72 72),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u108 Z1846 108),Z6168,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2900,(R (R Z7234 u52 52) u116 116),Z2900,Z2900⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3863,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5115,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2074 57),Z6600,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u108 Z3097 108),Z7658,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u77 Z648 77),Z4252,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1500,Z5493,Z1500,Z1500⟩,⟨(R u47 (R Z2404 u45 45) 47),(R (R Z6835 u52 52) u116 116),(R u47 (R Z2404 u45 45) 47),(R u47 (R Z2404 u45 45) 47)⟩,Z3277⟩,⟨⟨(R u27 Z941 27),Z4556,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1621,Z5834,Z1621,Z1621⟩,⟨Z2758,Z7007,Z2758,Z2758⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3742,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1181,(R (R Z4837 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u101 Z1892 101),Z6229,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2935 121),(R (R Z7268 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z471,(R (R Z3987 u8 8) u72 72),Z471,Z471⟩,⟨(R u27 Z1363 27),Z5221,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2157 108),(R (R Z6697 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3158,Z7703,Z3158,Z3158⟩⟩,⟨⟨(R u77 Z702 77),Z4324,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1518,Z5545,Z1518,Z1518⟩,⟨(R u121 Z2523 121),(R (R Z6878 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3297⟩,⟨⟨Z1001,Z4620,Z1001,Z1001⟩,⟨(R u80 Z1649 80),(R (R Z5938 u52 52) u116 116),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2801,(R (R Z7049 u52 52) u116 116),Z2801,Z2801⟩,Z3517⟩⟩,⟨⟨⟨Z161,Z3784,Z161,Z161⟩,⟨Z1208,(R (R Z4883 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u47 (R u37 Z1960 37) 47),(R Z6400 u82 82),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R u57 Z2951 57),(R (R (R Z7518 u52 52) u82 82) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4036 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1390 91),Z5399,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2255 108),Z6736,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3202,Z7766,Z3202,Z3202⟩⟩,⟨⟨(R u77 Z764 77),Z4400,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1542,Z5639,Z1542,Z1542⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R Z6913 u52 52) u116 116),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3314⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4692,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1733 u38 38),(R (R Z6014 u52 52) u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2830,Z7116,Z2830,Z2830⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1110,(R (R Z4785 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1817,(R (R Z6087 u52 52) u116 116),Z1817,Z1817⟩,⟨Z2874,(R (R Z7169 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3830,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1248 u72 72),Z5073,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6527,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7566 u82 82),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4139,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1427 91),Z5458,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u46 Z2342 46),(R (R (R Z6802 u52 52) u82 82) u116 116),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3265⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4500,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u91 Z1580 91),Z5749,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6988 u52 52) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,(R (R Z4807 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u108 Z1853 108),Z6187,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2907 u116 116),Z7239,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R Z352 u69 69),Z3873,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1324,Z5125,Z1324,Z1324⟩,⟨(R u121 Z2102 121),(R (R Z6616 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z3110 57),(R (R Z7682 u52 52) u116 116),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4264,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1504,Z5498,Z1504,Z1504⟩,⟨(R u47 (R u46 Z2438 46) 47),Z6845,(R u47 (R u46 Z2438 46) 47),(R u47 (R u46 Z2438 46) 47)⟩,Z3281⟩,⟨⟨(R u91 Z964 91),Z4572,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1630 u16 16),Z5850,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2768,Z7015,Z2768,Z2768⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3747,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,(R (R Z4849 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u101 Z1898 101),(R Z6358 u82 82),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2939 121),(R (R Z7288 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z481,(R (R Z3996 u8 8) u72 72),Z481,Z481⟩,⟨(R u27 Z1377 27),Z5321,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2170,Z6713,Z2170,Z2170⟩,⟨Z3173,(R (R Z7729 u52 52) u116 116),Z3173,Z3173⟩⟩,⟨⟨(R u80 Z709 80),Z4340,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1526,Z5583,Z1526,Z1526⟩,⟨Z2551,Z6882,Z2551,Z2551⟩,Z3301⟩,⟨⟨Z1021,Z4644,Z1021,Z1021⟩,⟨Z1654,Z5958,Z1654,Z1654⟩,⟨Z2805,(R Z7084 u82 82),Z2805,Z2805⟩,Z3524⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3791,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1219,(R (R Z4887 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u37 Z1970 37),Z6459,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2955 57),(R Z7523 u82 82),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4048 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1394,Z5404,Z1394,Z1394⟩,⟨(R u108 Z2261 108),Z6745,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3208 u110 110),Z7773,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u80 Z809 80),Z4419,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1546,Z5656,Z1546,Z1546⟩,⟨(R Z2616 u52 52),(R Z6949 u82 82),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3319⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4712,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1759,Z6019,Z1759,Z1759⟩,⟨Z2841,Z7128,Z2841,Z2841⟩,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3604,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1099 21),Z4732,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1765,Z6028,Z1765,Z1765⟩,⟨Z2856,Z7136,Z2856,Z2856⟩⟩,⟨⟨(R Z188 u72 72),Z3814,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1227 u8 8),(R (R Z4899 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1985 101),(R (R Z6479 u52 52) u116 116),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2976 121),(R Z7536 u82 82),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4080,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1400 27),Z5417,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2267 108),Z6753,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3233,(R (R Z7793 u52 52) u116 116),Z3233,Z3233⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4443,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1551,Z5700,Z1551,Z1551⟩,⟨(R Z2641 u116 116),(R Z6957 u82 82),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,(R (R Z4792 u8 8) u72 72),Z1115,Z1115⟩,⟨Z1831,Z6137,Z1831,Z1831⟩,⟨Z2887,(R Z7205 u82 82),Z2887,Z2887⟩⟩,⟨⟨Z300,Z3841,Z300,Z300⟩,⟨(R Z1253 u72 72),Z5089,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2059 u72 72),Z6562,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z3052,Z7644,Z3052,Z3052⟩⟩,⟨⟨(R u108 Z606 108),Z4183,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1447,Z5474,Z1447,Z1447⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),Z6820,(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,Z3270⟩,⟨⟨Z901,Z4528,Z901,Z901⟩,⟨(R u91 Z1591 91),Z5776,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2734 101),(R (R Z6997 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1160 21),(R (R Z4812 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z1867 u116 116),Z6201,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2928 57),Z7249,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z441 65),Z3888,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,Z5179,Z1349,Z1349⟩,⟨(R u46 Z2124 46),(R (R Z6689 u52 52) u116 116),(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R u121 Z3137 121),(R (R Z7693 u52 52) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u46 Z689 46),Z4292,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1511,Z5507,Z1511,Z1511⟩,⟨(R u108 (R u80 Z2480 80) 108),Z6853,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3288⟩,⟨⟨(R u91 Z980 91),Z4592,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1641,Z5859,Z1641,Z1641⟩,⟨(R Z2778 u38 38),Z7035,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1198 u85 85),(R (R Z4858 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1934 101),(R Z6372 u82 82),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2944 121),(R Z7503 u82 82),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z507,(R (R Z4016 u8 8) u72 72),Z507,Z507⟩,⟨(R u91 Z1382 91),Z5342,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2205 108),Z6721,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3180,(R (R Z7744 u52 52) u116 116),Z3180,Z3180⟩⟩,⟨⟨(R u47 Z744 47),Z4360,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1534,Z5597,Z1534,Z1534⟩,⟨(R Z2563 u52 52),Z6892,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3306⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z4664,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5989,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2813,(R Z7093 u82 82),Z2813,Z2813⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1103 21),(R (R Z4754 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1788,Z6055,Z1788,Z1788⟩,⟨Z2861,Z7143,Z2861,Z2861⟩⟩,⟨⟨(R Z192 u72 72),Z3822,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1232,(R (R Z4903 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u101 Z1997 101),Z6486,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2980 121),(R Z7544 u82 82),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4100,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1404 27),Z5432,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2272 108),Z6761,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3252,(R (R Z7814 u52 52) u116 116),Z3252,Z3252⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4460,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u27 Z1559 27),Z5734,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2646,Z6974,Z2646,Z2646⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3656,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1141,(R (R Z4797 u8 8) u72 72),Z1141,Z1141⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z6153 u52 52) u116 116),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2894,(R Z7214 u82 82),Z2894,Z2894⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3860,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5095,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2063 u72 72),(R (R Z6587 u52 52) u116 116),(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7652,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4228,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u77 Z1483 77),Z5488,(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨(R u47 Z2392 47),Z6827,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3274⟩,⟨⟨Z907,Z4544,Z907,Z907⟩,⟨(R u91 Z1598 91),Z5796,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2754,Z7001,Z2754,Z2754⟩,Z3408⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3713,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u21 Z1164 21),(R (R Z4831 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1889 101),(R (R Z6218 u52 52) u116 116),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2932 121),(R (R Z7261 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z463,(R (R Z3979 u8 8) u72 72),Z463,Z463⟩,⟨Z1356,Z5192,Z1356,Z1356⟩,⟨(R Z2141 u44 44),(R (R Z6693 u52 52) u116 116),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z3144 121),Z7697,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 (R u77 Z698 77) 80),Z4308,(R u80 (R u77 Z698 77) 80),(R u80 (R u77 Z698 77) 80)⟩,⟨Z1515,Z5538,Z1515,Z1515⟩,⟨(R u57 Z2499 57),Z6860,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3294⟩,⟨⟨Z992,Z4608,Z992,Z992⟩,⟨(R u80 Z1646 80),Z5872,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2794,Z7043,Z2794,Z2794⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3776,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1202,(R (R Z4866 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u101 Z1941 101),(R (R (R Z6388 u52 52) u82 82) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2948 57),(R Z7510 u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z511,(R (R Z4028 u8 8) u72 72),Z511,Z511⟩,⟨(R u91 Z1387 91),Z5378,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2252 108),Z6729,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3195,(R (R Z7763 u52 52) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u80 Z755 80),Z4384,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1539,Z5611,Z1539,Z1539⟩,⟨(R Z2588 u116 116),Z6905,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3311⟩,⟨⟨(R u21 Z1055 21),Z4680,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5996,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2824,Z7110,Z2824,Z2824⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1107,(R (R Z4766 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1813,Z6066,Z1813,Z1813⟩,⟨Z2868,Z7150,Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3826,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1240,Z5038,Z1240,Z1240⟩,⟨Z2028,(R (R Z6517 u52 52) u116 116),Z2028,Z2028⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7563 u52 52) u82 82) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4120,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1424 91),Z5443,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 (R u77 Z2320 77) 101),(R Z6795 u82 82),(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,⟨(R Z3262 u111 111),(R (R Z7851 u52 52) u116 116),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4476,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1570 27),Z5745,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6981,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1145 u85 85),(R (R Z4802 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1848,(R Z6177 u82 82),Z1848,Z1848⟩,⟨Z2901,Z7235,Z2901,Z2901⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3864,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5116,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2086 u45 45),(R (R Z6613 u52 52) u116 116),(R Z2086 u45 45),(R Z2086 u45 45)⟩,⟨(R Z3100 u116 116),(R (R Z7663 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u77 Z654 77),Z4256,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1501,Z5494,Z1501,Z1501⟩,⟨(R u47 (R Z2406 u45 45) 47),Z6837,(R u47 (R Z2406 u45 45) 47),(R u47 (R Z2406 u45 45) 47)⟩,Z3278⟩,⟨⟨(R u27 Z945 27),Z4560,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1627 u16 16),Z5847,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2760,(R (R Z7012 u52 52) u116 116),Z2760,Z2760⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3743,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1182,(R (R Z4844 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u101 Z1894 101),(R Z6354 u82 82),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2936 121),Z7269,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z472,(R (R Z3988 u8 8) u72 72),Z472,Z472⟩,⟨(R u27 Z1365 27),Z5313,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2158 108),(R (R Z6698 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u46 Z3166 46),(R (R Z7708 u52 52) u116 116),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R u77 Z703 77),Z4328,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1520,Z5568,Z1520,Z1520⟩,⟨(R u121 Z2529 121),(R (R Z6879 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3298⟩,⟨⟨Z1003,Z4624,Z1003,Z1003⟩,⟨Z1650,(R (R Z5939 u52 52) u116 116),Z1650,Z1650⟩,⟨Z2802,Z7051,Z2802,Z2802⟩,Z3519⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3786,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1210,(R (R Z4884 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u37 Z1961 37),Z6449,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2952 57),(R Z7519 u82 82),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z528 27),(R (R Z4040 u8 8) u72 72),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1391 91),Z5400,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2257 108),Z6737,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z3205 u110 110),Z7767,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u80 Z804 80),Z4408,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1543,Z5648,Z1543,Z1543⟩,⟨(R Z2592 u82 82),Z6915,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3315⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4696,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1734 u38 38),(R (R Z6015 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2831,Z7118,Z2831,Z2831⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1111,(R (R Z4786 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1818,(R (R Z6088 u52 52) u116 116),Z1818,Z1818⟩,⟨Z2875,Z7170,Z2875,Z2875⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3833,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1249,Z5079,Z1249,Z1249⟩,⟨(R (R Z2035 u8 8) u38 38),Z6534,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7633,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4160,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1428 91),Z5461,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u46 Z2345 46),(R Z6803 u82 82),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3266⟩,⟨⟨Z887,Z4516,Z887,Z887⟩,⟨(R u91 Z1584 91),Z5750,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6989,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1151 21),(R (R Z4808 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z1855 108),Z6189,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2908 u116 116),(R (R Z7244 u52 52) u116 116),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z406,Z3875,Z406,Z406⟩,⟨Z1329,Z5127,Z1329,Z1329⟩,⟨(R u121 Z2106 121),Z6618,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z3112 57),(R (R Z7683 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4272,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1505,Z5503,Z1505,Z1505⟩,⟨(R u47 Z2443 47),Z6846,(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3282⟩,⟨⟨(R u91 Z967 91),Z4576,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1631 u16 16),Z5851,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2771,(R (R Z7031 u52 52) u116 116),Z2771,Z2771⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3749,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1194,(R (R Z4852 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u101 Z1899 101),(R Z6362 u82 82),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2940 121),(R (R Z7289 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z484,(R (R Z4000 u8 8) u72 72),Z484,Z484⟩,⟨(R u91 Z1378 91),Z5323,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u47 Z2181 47),Z6714,(R u47 Z2181 47),(R u47 Z2181 47)⟩,⟨(R u46 Z3174 46),Z7733,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R u80 Z711 80),Z4343,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1527,Z5587,Z1527,Z1527⟩,⟨Z2558,Z6883,Z2558,Z2558⟩,Z3302⟩,⟨⟨Z1032,Z4648,Z1032,Z1032⟩,⟨Z1659,Z5962,Z1659,Z1659⟩,⟨Z2806,(R Z7085 u82 82),Z2806,Z2806⟩,Z3525⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3792,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1222 u8 8),(R (R Z4888 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1971 37),Z6461,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2956 57),(R (R (R Z7527 u52 52) u82 82) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4052,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1395 27),Z5412,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2263 108),Z6746,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3209 u110 110),Z7774,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u80 Z810 80),Z4424,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1547,Z5662,Z1547,Z1547⟩,⟨(R Z2618 u52 52),(R Z6950 u82 82),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3321⟩,⟨⟨Z1095,Z4716,Z1095,Z1095⟩,⟨Z1760,Z6020,Z1760,Z1760⟩,⟨Z2850,Z7129,Z2850,Z2850⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1100 21),(R (R Z4744 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1773,(R Z6046 u82 82),Z1773,Z1773⟩,⟨Z2857,Z7137,Z2857,Z2857⟩⟩,⟨⟨(R Z189 u72 72),Z3816,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1228,(R (R Z4900 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u101 Z1987 101),(R (R Z6480 u52 52) u116 116),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2977 121),(R Z7537 u82 82),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z565,Z4084,Z565,Z565⟩,⟨(R u27 Z1401 27),Z5421,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2268 108),Z6754,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3239,Z7794,Z3239,Z3239⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4444,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1552,Z5703,Z1552,Z1552⟩,⟨(R Z2642 u116 116),Z6971,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1135,(R (R Z4793 u8 8) u72 72),Z1135,Z1135⟩,⟨(R (R Z1839 u44 44) u52 52),Z6138,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2888,(R Z7207 u82 82),Z2888,Z2888⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3854,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1254,Z5090,Z1254,Z1254⟩,⟨(R Z2060 u72 72),Z6570,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7648 u52 52) u116 116),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z607 108),Z4188,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1470 u13 13),Z5479,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),Z6821,(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,Z3271⟩,⟨⟨Z904,Z4532,Z904,Z904⟩,⟨(R u91 Z1592 91),Z5778,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2738 101),Z6998,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1161 21),(R (R Z4814 u8 8) u72 72),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1878 37),Z6202,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u57 Z2929 57),(R (R Z7253 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3890,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1352,Z5188,Z1352,Z1352⟩,⟨(R u46 Z2134 46),(R (R Z6690 u52 52) u116 116),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z3138 121),Z7694,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u46 Z690 46),Z4296,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1512,Z5508,Z1512,Z1512⟩,⟨(R u80 Z2481 80),Z6854,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3291⟩,⟨⟨(R u91 Z982 91),Z4596,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u80 Z1642 80),Z5869,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2779 u38 38),(R Z7039 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3757,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1199,(R (R Z4861 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u101 Z1935 101),(R (R (R Z6385 u52 52) u82 82) u116 116),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2945 121),(R Z7504 u82 82),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z508,(R (R Z4020 u8 8) u72 72),Z508,Z508⟩,⟨(R u91 Z1383 91),Z5369,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2222 u111 111),Z6722,(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨Z3186,Z7745,Z3186,Z3186⟩⟩,⟨⟨(R u80 (R u77 Z751 77) 80),Z4364,(R u80 (R u77 Z751 77) 80),(R u80 (R u77 Z751 77) 80)⟩,⟨Z1535,Z5601,Z1535,Z1535⟩,⟨(R Z2565 u52 52),Z6893,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3307⟩,⟨⟨(R Z1040 u116 116),Z4668,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5990,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2815,(R Z7094 u82 82),Z2815,Z2815⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3617,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1104 21),(R (R Z4755 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1791,Z6061,Z1791,Z1791⟩,⟨Z2862,Z7144,Z2862,Z2862⟩⟩,⟨⟨(R Z193 u72 72),Z3823,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1234,Z4962,Z1234,Z1234⟩,⟨(R u101 Z2000 101),Z6487,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2981 121),(R Z7545 u82 82),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4108,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1421 91),Z5439,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2273 108),Z6762,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3258 u111 111),Z7815,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4464,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u27 Z1560 27),Z5735,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2700,(R (R Z6978 u52 52) u116 116),Z2700,Z2700⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3660,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z4799 u8 8) u72 72),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z6154 u52 52) u116 116),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2895,Z7228,Z2895,Z2895⟩⟩,⟨⟨(R Z326 u5 5),Z3861,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5098,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2064,(R (R Z6588 u52 52) u116 116),Z2064,Z2064⟩,⟨(R u108 Z3090 108),(R (R Z7656 u52 52) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u108 Z611 108),Z4232,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u77 Z1489 77),Z5490,(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨(R u47 Z2401 47),Z6829,(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3275⟩,⟨⟨Z908,Z4548,Z908,Z908⟩,⟨Z1603,Z5805,Z1603,Z1603⟩,⟨Z2755,(R (R Z7005 u52 52) u116 116),Z2755,Z2755⟩,Z3415⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨Z1173,(R (R Z4835 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u101 Z1890 101),Z6221,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2933 121),Z7263,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z466,(R (R Z3980 u8 8) u72 72),Z466,Z466⟩,⟨(R Z1357 u82 82),Z5214,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u108 Z2145 108),(R (R Z6694 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3149 121),(R (R Z7701 u52 52) u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 (R u77 Z699 77) 80),Z4316,(R u80 (R u77 Z699 77) 80),(R u80 (R u77 Z699 77) 80)⟩,⟨Z1516,Z5540,Z1516,Z1516⟩,⟨(R u121 Z2516 121),Z6861,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3295⟩,⟨⟨Z995,Z4612,Z995,Z995⟩,⟨Z1647,Z5910,Z1647,Z1647⟩,⟨Z2797,Z7044,Z2797,Z2797⟩,Z3512⟩⟩,⟨⟨⟨Z139,Z3780,Z139,Z139⟩,⟨Z1205,(R (R Z4867 u8 8) u72 72),Z1205,Z1205⟩,⟨Z1958,(R Z6394 u82 82),Z1958,Z1958⟩,⟨(R u57 Z2949 57),(R Z7512 u82 82),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z4032 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1388 91),Z5383,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2253 108),Z6731,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3197,(R (R Z7764 u52 52) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u80 Z758 80),Z4388,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1540,Z5634,Z1540,Z1540⟩,⟨(R (R Z2589 u82 82) u116 116),Z6907,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3312⟩,⟨⟨(R u21 Z1057 21),Z4684,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1712,Z5997,Z1712,Z1712⟩,⟨Z2827,(R (R Z7114 u52 52) u116 116),Z2827,Z2827⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,(R (R Z4768 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1814,(R (R Z6085 u52 52) u116 116),Z1814,Z1814⟩,⟨Z2869,(R (R Z7167 u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3828,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1242,Z5052,Z1242,Z1242⟩,⟨(R Z2032 u38 38),(R (R Z6518 u52 52) u116 116),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7564 u82 82),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 Z592 80),Z4127,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1425 91),Z5452,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 (R u77 Z2322 77) 101),(R Z6796 u82 82),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4480,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1571 27),Z5747,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 Z2712 37),Z6982,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z4803 u8 8) u72 72),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u108 Z1849 108),(R Z6178 u82 82),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2905,Z7236,Z2905,Z2905⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3866,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5120,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2093 121),(R (R Z6614 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3105,Z7664,Z3105,Z3105⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4259,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1502,Z5495,Z1502,Z1502⟩,⟨Z2435,Z6840,Z2435,Z2435⟩,Z3279⟩,⟨⟨(R u27 Z951 27),Z4564,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1628,Z5848,Z1628,Z1628⟩,⟨Z2764,Z7013,Z2764,Z2764⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3745,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1183,(R (R Z4845 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u101 Z1895 101),(R Z6355 u82 82),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2937 121),Z7270,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z475,(R (R Z3991 u8 8) u72 72),Z475,Z475⟩,⟨(R u27 Z1372 27),Z5314,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2159 108),(R (R Z6700 u52 52) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u46 Z3168 46),(R (R Z7727 u52 52) u116 116),(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩,⟨⟨(R u77 Z705 77),Z4332,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1521,Z5574,Z1521,Z1521⟩,⟨Z2537,(R (R Z6880 u52 52) u116 116),Z2537,Z2537⟩,Z3299⟩,⟨⟨(R Z1011 u52 52),Z4628,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u80 Z1651 80),Z5946,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2803,Z7052,Z2803,Z2803⟩,Z3521⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3787,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1212,(R (R Z4885 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u37 Z1962 37),Z6454,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2953 57),(R Z7520 u82 82),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4043 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1392 91),Z5401,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2258 108),Z6738,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3206,Z7768,Z3206,Z3206⟩⟩,⟨⟨(R u80 Z806 80),Z4412,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1544,Z5649,Z1544,Z1544⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6947 u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3316⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4700,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z1735 u38 38),(R (R Z6016 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2837,(R (R Z7124 u52 52) u116 116),Z2837,Z2837⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1112,(R (R Z4787 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1819,Z6102,Z1819,Z1819⟩,⟨Z2879,Z7171,Z2879,Z2879⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3835,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1250 u72 72),Z5081,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6538,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7639 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4163,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1429 91),Z5462,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 Z2348 46),(R Z6804 u82 82),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3267⟩,⟨⟨Z894,Z4520,Z894,Z894⟩,⟨(R u91 Z1585 91),Z5751,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6990,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1152 21),(R (R Z4809 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1857,Z6194,Z1857,Z1857⟩,⟨(R Z2910 u116 116),Z7245,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R Z429 u13 13),Z3880,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1330,Z5158,Z1330,Z1330⟩,⟨Z2112,Z6621,Z2112,Z2112⟩,⟨(R u57 Z3118 57),(R (R Z7684 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4276,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1506,Z5504,Z1506,Z1506⟩,⟨(R u46 Z2449 46),Z6847,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3283⟩,⟨⟨(R u91 Z970 91),Z4580,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1632 u16 16),Z5852,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R Z2774 u38 38),(R (R Z7032 u52 52) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3750,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1195 u85 85),(R (R Z4855 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1901 101),(R Z6366 u82 82),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2941 121),Z7290,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z497,(R (R Z4004 u8 8) u72 72),Z497,Z497⟩,⟨(R u91 Z1379 91),Z5326,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 Z2188 47),(R Z6717 u82 82),(R u47 Z2188 47),(R u47 Z2188 47)⟩,⟨(R u46 Z3175 46),(R (R Z7737 u52 52) u116 116),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z714,Z4344,Z714,Z714⟩,⟨Z1528,Z5590,Z1528,Z1528⟩,⟨Z2559,(R Z6887 u82 82),Z2559,Z2559⟩,Z3303⟩,⟨⟨(R Z1036 u82 82),Z4652,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5974 u82 82),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2807,(R Z7086 u82 82),Z2807,Z2807⟩,Z3539⟩⟩,⟨⟨⟨Z177,Z3810,Z177,Z177⟩,⟨(R Z1224 u8 8),(R (R Z4890 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6462,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R u121 Z2973 121),(R Z7528 u82 82),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4060,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1397 27),Z5413,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2264 108),Z6747,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z3210 u110 110),Z7775,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u80 Z813 80),Z4428,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1548,Z5668,Z1548,Z1548⟩,⟨Z2632,(R Z6951 u82 82),Z2632,Z2632⟩,Z3322⟩,⟨⟨(R u21 Z1096 21),Z4720,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1761,Z6022,Z1761,Z1761⟩,⟨Z2853,(R (R Z7133 u52 52) u116 116),Z2853,Z2853⟩,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33114 ok33114)
