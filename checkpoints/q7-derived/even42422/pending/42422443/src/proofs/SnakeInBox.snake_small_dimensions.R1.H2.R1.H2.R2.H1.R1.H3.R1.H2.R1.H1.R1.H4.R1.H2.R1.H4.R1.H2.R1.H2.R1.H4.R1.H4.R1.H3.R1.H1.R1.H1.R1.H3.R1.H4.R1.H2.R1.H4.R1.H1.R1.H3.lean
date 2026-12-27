import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s15505 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15570370652) (lf 57349) (lf 57349)) (node (lf 101716973625493) (lf 8781650068370359042084) (lf 101716973625493) (lf 101716973625493)) (lf 1728691) (lf 136349911810144)) (node (node (lf 10182981059645284720658) (lf 103361341259788) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 139101174472861) (lf 140753058660460) (lf 139101174472861) (lf 139101174472861)) (lf 70927023841401) (lf 98417029218336)) (node (node (lf 122606352326811) (lf 846754802519474190) (lf 122606352326811) (lf 122606352326811)) (lf 16376307860) (lf 3227973) (lf 738678303241830432)) (node (node (lf 101716168319113) (lf 999907979262935066) (lf 101716168319113) (lf 101716168319113)) (lf 128108474425509) (lf 85772108300312) (lf 666610819303374862))) (node (node (node (lf 172037) (lf 108861180723212) (lf 172037) (lf 172037)) (node (lf 1368215) (lf 15570010160) (lf 1368215) (lf 1368215)) (lf 16443547829) (lf 954849988864278558)) (node (node (lf 10268893319) (lf 1071978764487606284) (lf 10268893319) (lf 10268893319)) (lf 12819325103) (lf 3383707) (lf 122054918258739)) (node (node (lf 1297071879269629976) (lf 6936696429023057936404) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 6510256153) (lf 3342685) (lf 127554355093540)) (node (node (lf 33538393350181) (lf 738678305993293856) (lf 33538393350181) (lf 33538393350181)) (lf 136904835916005) (lf 756691609286148126) (lf 81372988145684))) (node (node (node (lf 10268778631) (lf 846761396367736844) (lf 10268778631) (lf 10268778631)) (node (lf 16711622825) (lf 127555966042172) (lf 16711622825) (lf 16711622825)) (lf 1121531563521933496) (lf 954862083492184116)) (node (node (lf 6789122479188201341064) (lf 8781316789903305113614) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 141300197695649) (lf 3162395) (lf 16577511436)) (node (node (lf 1351717) (lf 9445579723841686962196) (lf 1351717) (lf 1351717)) (lf 12839492374438441861204) (lf 3244399) (lf 1153024870713393212)) (node (node (lf 61026184060943) (lf 9445579730438756728864) (lf 61026184060943) (lf 61026184060943)) (lf 13429788193594314408036) (lf 94568469757996) (lf 127554087354400))) (node (node (node (lf 9961593105864873598986) (lf 108862657298444) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 35738221977645) (lf 130855172161628) (lf 35738221977645) (lf 35738221977645)) (lf 1153060609606975676) (lf 1117009263874277460)) (node (node (lf 103914654638235) (lf 738668407435853838) (lf 103914654638235) (lf 103914654638235)) (lf 7449862223) (lf 3391797) (lf 98416223191060)) (node (node (lf 11342766243) (lf 720660610022637594) (lf 11342766243) (lf 11342766243)) (lf 8657838173) (lf 3449251) (lf 130853897093228)) (node (node (lf 11216124835161333661736) (lf 90166127886372) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 17047609518) (lf 102265051152442) (lf 9127690288)))) (node (node (node (node (lf 286739) (lf 127558248104030) (lf 286739) (lf 286739)) (node (lf 9002857885867424759972) (lf 1071946878650515492) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8121131093) (lf 1135032460892930148)) (node (node (lf 99516071190675) (lf 122059079008268) (lf 99516071190675) (lf 99516071190675)) (lf 1564735) (lf 70926889590849) (lf 90169081258020)) (node (node (lf 105014032031887) (lf 108861181493262) (lf 105014032031887) (lf 105014032031887)) (lf 122609976533143) (lf 3162443) (lf 87967104655392)) (node (node (lf 828755251310133384) (lf 127553684340762) (lf 828755251310133384) (lf 828755251310133384)) (lf 1892455) (lf 774702705234247704) (lf 78074452770830))) (node (node (node (lf 11074183301) (lf 1071934784021839884) (lf 11074183301) (lf 11074183301)) (node (lf 3825639449) (lf 122053039210544) (lf 3825639449) (lf 3825639449)) (lf 974951) (lf 783720899605282860)) (node (node (lf 10671546503) (lf 130849266565132) (lf 10671546503) (lf 10671546503)) (lf 17114325167) (lf 3260685) (lf 16577790088)) (node (node (lf 1297089473536073752) (lf 738671709997269012) (lf 1297089473536073752) (lf 1297089473536073752)) (lf 991329) (lf 3514795) (lf 135802302988336)) (node (node (lf 59927477755949) (lf 8781388857392947822624) (lf 59927477755949) (lf 59927477755949)) (lf 1117020816129425576) (lf 774711505353801768) (lf 108861987029018))) (node (node (node (lf 11342651529) (lf 84669643309068) (lf 11342651529) (lf 11342651529)) (node (lf 94905178124558541550665754) (lf 1044957171957874748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8523833403) (lf 954865383100809274)) (node (node (lf 828750302635278472) (lf 891797398144368654) (lf 828750302635278472) (lf 828750302635278472)) (lf 1153027620096901280) (lf 3490079) (lf 16577789964)) (node (node (lf 88255274414894044026257412) (lf 81371108966420) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1567320846489067604) (lf 3457393) (lf 13288530012)) (node (node (lf 16040583343) (lf 108862389452832) (lf 16040583343) (lf 16040583343)) (lf 13429788193594314358828) (lf 1116987276057837612) (lf 108862658117668))) (node (node (node (lf 1319049) (lf 1153011673150554124) (lf 1319049) (lf 1319049)) (node (lf 11658630518499585720364) (lf 140750776959084) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 2089087) (lf 1117010363385905238)) (node (node (lf 87971467575444) (lf 1044925283033186318) (lf 87971467575444) (lf 87971467575444)) (lf 12470404365078758055954) (lf 3522871) (lf 1071938082557026324)) (node (node (lf 11745419427) (lf 846761396367917082) (lf 11745419427) (lf 11745419427)) (lf 6913040483) (lf 3391869) (lf 84671522357260)) (node (node (lf 417827) (lf 846766897147379748) (lf 417827) (lf 417827)) (lf 70926084202545) (lf 954868684588482624) (lf 999902480496836668)))) (node (node (node (node (lf 1335429) (lf 130857454076014) (lf 1335429) (lf 1335429)) (node (lf 1564857) (lf 127555965780016) (lf 1564857) (lf 1564857)) (lf 8389566517) (lf 1144050655263965304)) (node (node (lf 117110136316053) (lf 140750776958988) (lf 117110136316053) (lf 117110136316053)) (lf 4228341791) (lf 141304359002361) (lf 103363220791356)) (node (node (lf 122608365592719) (lf 1071934784022478862) (lf 122608365592719) (lf 122608365592719)) (lf 6510272597) (lf 3227987) (lf 127554087215136)) (node (node (lf 12550791341) (lf 8781650062872800903194) (lf 12550791341) (lf 12550791341)) (lf 128108608643271) (lf 7822257240352062128152) (lf 999877191729397774))) (node (node (node (lf 10134560903) (lf 108861583425548) (lf 10134560903) (lf 10134560903)) (node (lf 8120639529) (lf 140753058660400) (lf 8120639529) (lf 8120639529)) (lf 2023639) (lf 954857685445673004)) (node (node (lf 1253401) (lf 6051198666989325418510) (lf 1253401) (lf 1253401)) (lf 35738222010417) (lf 3211535) (lf 16577003628)) (node (node (lf 12953329821) (lf 81370034864148) (lf 12953329821) (lf 12953329821)) (lf 12691900407449786155032) (lf 3457383) (lf 12013371440)) (node (node (lf 59926403915789) (lf 127554086633504) (lf 59926403915789) (lf 59926403915789)) (lf 136355080077480) (lf 92369446502440) (lf 84671523029018))) (node (node (node (lf 221195) (lf 846764694902669324) (lf 221195) (lf 221195)) (node (lf 12819325083) (lf 127555966173244) (lf 12819325083) (lf 12819325083)) (lf 70926889607277) (lf 963875879816708160)) (node (node (lf 10404368998033136959498) (lf 720654008926339086) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 15436792007) (lf 3326241) (lf 135805658841100)) (node (node (lf 6641602578041397330052) (lf 127553281818644) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17047478486) (lf 3424627) (lf 130855172161587)) (node (node (lf 35737416622121) (lf 1071944679627128864) (lf 35737416622121) (lf 35737416622121)) (lf 110621361578709332567834702) (lf 864786796436258862) (lf 90169081167908))) (node (node (node (lf 1812111379) (lf 15569649676) (lf 1812111379) (lf 1812111379)) (node (lf 106115557187765) (lf 15570141276) (lf 106115557187765) (lf 106115557187765)) (lf 141304358985951) (lf 1135043453861691488)) (node (node (lf 18144022454287) (lf 78071499980814) (lf 18144022454287) (lf 18144022454287)) (lf 1744981) (lf 3277117) (lf 738675009270349850)) (node (node (lf 15503515783) (lf 127553683980314) (lf 15503515783) (lf 15503515783)) (lf 15504007331) (lf 3359103) (lf 103363220307980)) (node (node (lf 1466531) (lf 127556637720612) (lf 1466531) (lf 1466531)) (lf 2023669) (lf 1116998271174115392) (lf 1153024867827712060)))) (node (node (node (node (lf 89070240841860) (lf 720654007852449804) (lf 89070240841860) (lf 89070240841860)) (node (lf 1466519) (lf 122059079008304) (lf 1466519) (lf 1466519)) (lf 16712114357) (lf 8412490003615593103390)) (node (node (lf 7822230218758660702340) (lf 130849266434060) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953575611) (lf 141304291885248) (lf 9127559219)) (node (node (lf 8191210140627843072142) (lf 127552879165454) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 991319) (lf 3195229) (lf 1071944679626792992)) (node (node (lf 12483674284) (lf 1071941381092376602) (lf 12483674284) (lf 12483674284)) (lf 131407143297191) (lf 9298113859841822457880) (lf 1152999579060273166))) (node (node (node (lf 11208351879) (lf 1071938082556772364) (lf 11208351879) (lf 11208351879)) (node (lf 16711622837) (lf 108864268501052) (lf 16711622837) (lf 16711622837)) (lf 136905641238713) (lf 1116987273641721900)) (node (node (lf 88520954929289) (lf 666610816350584846) (lf 88520954929289) (lf 88520954929289)) (lf 106115691421857) (lf 3195157) (lf 140749501956224)) (node (node (lf 1351843) (lf 1153002877057630228) (lf 1351843) (lf 1351843)) (lf 6241869851) (lf 3260781) (lf 140754065293360)) (node (node (lf 1433647) (lf 891816091050278944) (lf 1433647) (lf 1433647)) (lf 68726792478821) (lf 783720903631814700) (lf 846764700003172384))) (node (node (node (lf 1171471) (lf 87968178241548) (lf 1171471) (lf 1171471)) (node (lf 35738222026805) (lf 1153024867290677308) (lf 35738222026805) (lf 35738222026805)) (lf 114852675792889672658419772) (lf 1135012667535917120)) (node (node (lf 102265185861787) (lf 8191075022739054264334) (lf 102265185861787) (lf 102265185861787)) (lf 745551) (lf 3178801) (lf 98415821029390)) (node (node (lf 8412526040113556504708) (lf 6051252716781923729434) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139652943757470) (lf 3252619) (lf 130853897093212)) (node (node (lf 62126769446953) (lf 1071944679627259936) (lf 62126769446953) (lf 62126769446953)) (lf 110621361578709332299202606) (lf 95667981516846) (lf 13288669232))) (node (node (node (lf 14161240211) (lf 108864268107788) (lf 14161240211) (lf 14161240211)) (node (lf 106115557138605) (lf 140746079174748) (lf 106115557138605) (lf 106115557138605)) (lf 140203773386943) (lf 98415821258766)) (node (node (lf 34636696870927) (lf 891816089842319374) (lf 34636696870927) (lf 34636696870927)) (lf 6241820693) (lf 3408193) (lf 84670382178330)) (node (node (lf 1333096278779019300) (lf 846761399589240858) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 6778806309) (lf 3473791) (lf 15570370572)) (node (node (lf 93091568025198314593337380) (lf 90167201988644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 2023651) (lf 116558702444628) (lf 13288669292))))) (node (node (node (node (node (lf 155653) (lf 9127690332) (lf 155653) (lf 155653)) (node (lf 134702591025317) (lf 127554355560484) (lf 134702591025317) (lf 134702591025317)) (lf 9224480056518695862450) (lf 138548935098464)) (node (node (lf 10182981059645083369476) (lf 1071960072789655564) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 103915996946589) (lf 70927023841393) (lf 87970058002464)) (node (node (lf 122608365609119) (lf 9445579720543152078862) (lf 122608365609119) (lf 122608365609119)) (lf 1761367) (lf 3260741) (lf 738678307805233184)) (node (node (lf 128105521160357) (lf 108861986799642) (lf 128105521160357) (lf 128105521160357)) (lf 134705812644005) (lf 711652310450946072) (lf 693632417067646990))) (node (node (node (lf 303109) (lf 78071499702284) (lf 303109) (lf 303109)) (node (lf 9076653869361316282518) (lf 7248511024) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 16443416757) (lf 1116979577060327454)) (node (node (lf 14429659287) (lf 15570141196) (lf 14429659287) (lf 14429659287)) (lf 12819325087) (lf 3178765) (lf 122054918463582)) (node (node (lf 1297089471455674392) (lf 1044923084412551188) (lf 1297089471455674392) (lf 1297089471455674392)) (lf 991317) (lf 3162463) (lf 127554355650596)) (node (node (lf 26941055082509) (lf 8191093047033168429088) (lf 26941055082509) (lf 26941055082509)) (lf 128108608659625) (lf 774706007795662878) (lf 1071938084302340116))) (node (node (node (lf 11342520455) (lf 108861986127884) (lf 11342520455) (lf 11342520455)) (node (lf 16711622809) (lf 103361341521980) (lf 16711622809) (lf 16711622809)) (lf 8523849851) (lf 98963563479092)) (node (node (lf 720660063086346376) (lf 9445399576558056931342) (lf 720660063086346376) (lf 720660063086346376)) (lf 869299194305118368) (lf 3195163) (lf 12013240332)) (node (node (lf 55528357437477) (lf 108861584015380) (lf 55528357437477) (lf 55528357437477)) (lf 1567305453124927572) (lf 3285391) (lf 1153057306910392380)) (node (node (lf 11745419407) (lf 108862389321760) (lf 11745419407) (lf 11745419407)) (lf 13429734148749317144620) (lf 1026915283510263852) (lf 87970057912352))) (node (node (node (lf 95668115988614) (lf 90166127788044) (lf 95668115988614) (lf 95668115988614)) (node (lf 68723839311925) (lf 127558248611934) (lf 68723839311925) (lf 68723839311925)) (lf 140754468946108) (lf 1135023662652194900)) (node (node (lf 103914386186389) (lf 6936714440123032567822) (lf 103914386186389) (lf 103914386186389)) (lf 6375989263) (lf 3424565) (lf 108861583679508)) (node (node (lf 11745435815) (lf 8781370839695903424538) (lf 11745435815) (lf 11745435815)) (lf 6510321697) (lf 3187075) (lf 135805658841196)) (node (node (lf 1466419) (lf 999889283538354212) (lf 1466419) (lf 1466419)) (lf 139654017630382) (lf 1026922980091658298) (lf 130851011412016)))) (node (node (node (node (lf 9518673074317735018500) (lf 122054918373470) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 9002857885867424759956) (lf 108864268107824) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8121131061) (lf 136349911810160)) (node (node (lf 99516339658901) (lf 15570878476) (lf 99516339658901) (lf 99516339658901)) (lf 4362592315) (lf 70926889525345) (lf 12013600816)) (node (node (lf 122606218076303) (lf 1153030365788504078) (lf 122606218076303) (lf 122606218076303)) (lf 1108007568553951382) (lf 3260747) (lf 87968916930592)) (node (node (lf 1044936279962468516) (lf 84669643849754) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 13208400242012121219110) (lf 9150359763266782461976) (lf 846754804398522382))) (node (node (node (lf 1105927) (lf 720657306387382284) (lf 1105927) (lf 1105927)) (node (lf 8120639541) (lf 1153043558988234800) (lf 8120639541) (lf 8120639541)) (lf 2040055) (lf 810742497369554988)) (node (node (lf 14429708439) (lf 1153052355081388044) (lf 14429708439) (lf 14429708439)) (lf 17114325151) (lf 3293453) (lf 9127690291)) (node (node (lf 106113677910169) (lf 8781388850795878055956) (lf 106113677910169) (lf 106113677910169)) (lf 794649) (lf 3391845) (lf 13289021488)) (node (node (lf 59926672416781) (lf 846764694902800416) (lf 59926672416781) (lf 59926672416781)) (lf 128108541542568) (lf 783718704608559144) (lf 84671522897946))) (node (node (node (lf 756688309476966532) (lf 1071941381091704844) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12819341499) (lf 999902478617788476) (lf 12819341499) (lf 12819341499)) (lf 17114833147) (lf 954868680561950784)) (node (node (lf 828750302635262088) (lf 1044919785474965518) (lf 828750302635262088) (lf 828750302635262088)) (lf 827477) (lf 3178785) (lf 16576774156)) (node (node (lf 99517145063587) (lf 1071938082557362196) (lf 99517145063587) (lf 99517145063587)) (lf 1826911) (lf 3482023) (lf 16577511516)) (node (node (lf 16040452239) (lf 1071965573703647264) (lf 16040452239) (lf 16040452239)) (lf 1957999) (lf 1135001674567352364) (lf 90169081036836))) (node (node (node (lf 10738581640) (lf 103358119936012) (lf 10738581640) (lf 10738581640)) (node (lf 11658900736126696767532) (lf 127558247759964) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 115457138711704186634747998) (lf 136347495825504)) (node (node (lf 103364831715482) (lf 8781388847497343172622) (lf 103364831715482) (lf 103364831715482)) (lf 14430150867) (lf 3359035) (lf 1071955127537877012)) (node (node (lf 15503515811) (lf 108861986308122) (lf 15503515811) (lf 15503515811)) (lf 7181475939) (lf 3416479) (lf 87970057289740)) (node (node (lf 417811) (lf 8781496945983028166692) (lf 417811) (lf 417811)) (lf 70926084186161) (lf 963875883843240000) (lf 127555966402620)))) (node (node (node (node (lf 1204359) (lf 140753058726016) (lf 1204359) (lf 1204359)) (node (lf 1515687) (lf 103361341259824) (lf 1515687) (lf 1515687)) (lf 16980582645) (lf 6420223629252828135454)) (node (node (lf 117110136348821) (lf 122052099670028) (lf 117110136348821) (lf 117110136348821)) (lf 8523341883) (lf 141304358969537) (lf 13288669235)) (node (node (lf 7010483411371519295630) (lf 1044957168870866958) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 712789) (lf 3342675) (lf 135805256597536)) (node (node (lf 12550774947) (lf 127553684471834) (lf 12550774947) (lf 12550774947)) (lf 131407277777095) (lf 7822284261949826400280) (lf 127552879394830))) (node (node (node (lf 11208302727) (lf 81370034634764) (lf 11208302727) (lf 11208302727)) (node (lf 12953526453) (lf 130849266565168) (lf 12953526453) (lf 12953526453)) (lf 2039929) (lf 954857686519414828)) (node (node (lf 2214797333) (lf 666610813397794830) (lf 2214797333) (lf 2214797333)) (lf 35738221944865) (lf 3260687) (lf 130851011412019)) (node (node (lf 12953329817) (lf 127553281327124) (lf 12953329817) (lf 12953329817)) (lf 6376104027) (lf 3178861) (lf 16576774192)) (node (node (lf 59927477723149) (lf 87968178372640) (lf 59927477723149) (lf 59927477723149)) (lf 7449976939) (lf 92369446633512) (lf 1071941382837223450))) (node (node (node (lf 147335430619140) (lf 108862388830220) (lf 147335430619140) (lf 147335430619140)) (node (lf 16845856923) (lf 1071984267280367676) (lf 16845856923) (lf 16845856923)) (lf 70926889492573) (lf 9150548936441364922432)) (node (node (lf 10404369013426299748362) (lf 6936696425724523053070) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 14362927238) (lf 3309861) (lf 738668407637180430)) (node (node (lf 8412526040113757855906) (lf 1071938082557493268) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14967029918) (lf 3473779) (lf 12013371484)) (node (node (lf 62125695688745) (lf 999887085454999584) (lf 62125695688745) (lf 62125695688745)) (lf 110621361578709332567834670) (lf 954858788983832622) (lf 1071946880395362340))) (node (node (node (lf 10134659219) (lf 7248150540) (lf 10134659219) (lf 10134659219)) (node (lf 106115557187741) (lf 130857453863004) (lf 106115557187741) (lf 106115557187741)) (lf 141304358887647) (lf 135805658841139)) (node (node (lf 52229017165851) (lf 999877188910448654) (lf 52229017165851) (lf 52229017165851)) (lf 761941) (lf 3309885) (lf 846761396367941658)) (node (node (lf 8486285992611741450374) (lf 84669643489306) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 126459139874978) (lf 3383707) (lf 13288669196)) (node (node (lf 1466515) (lf 108862657888292) (lf 1466515) (lf 1466515)) (lf 2056437) (lf 1135012669683630144) (lf 13288669276)))) (node (node (node (node (lf 1409392645) (lf 738668406630367244) (lf 1409392645) (lf 1409392645)) (node (lf 1564839) (lf 13288439856) (lf 1564839) (lf 1564839)) (lf 16980549845) (lf 7084333437505344225310)) (node (node (lf 7822230220957683957892) (lf 140746079043596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953575599) (lf 141304291852480) (lf 12013600860)) (node (node (lf 1318945) (lf 1152999578523238414) (lf 1318945) (lf 1318945)) (lf 712729) (lf 3244381) (lf 98417296932900)) (node (node (lf 12483657890) (lf 9445804907121590779930) (lf 12483657890) (lf 12483657890)) (lf 9076870068535266394278) (lf 9371900836136794882072) (lf 720657313366802452))) (node (node (node (lf 13355835527) (lf 720660604922314764) (lf 13355835527) (lf 13355835527)) (node (lf 12953526441) (lf 1071965575582695484) (lf 12953526441) (lf 12953526441)) (lf 141303956185273) (lf 1135001672419639340)) (node (node (lf 101715631349909) (lf 8191020979543525720078) (lf 101715631349909) (lf 101715631349909)) (lf 141300197744829) (lf 3227925) (lf 135800692178956)) (node (node (lf 15235063971) (lf 891816090244972564) (lf 15235063971) (lf 15235063971)) (lf 6376087579) (lf 3309933) (lf 103366106382396)) (node (node (lf 61026184060967) (lf 8191201133424225517600) (lf 61026184060967) (lf 61026184060967)) (lf 59930565189677) (lf 837764099160358956) (lf 108862389682208))) (node (node (node (lf 9961448981879698046982) (lf 1071944679626637324) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 68723839311931) (lf 9445804925813288452156) (lf 68723839311931) (lf 68723839311931)) (lf 114852675792889672658288700) (lf 963886874932985940)) (node (node (lf 102265051635858) (lf 1044923084009897998) (lf 102265051635858) (lf 102265051635858)) (lf 876623) (lf 3211569) (lf 135799216373774)) (node (node (lf 8412526040113757855876) (lf 720660605996105754) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6510338141) (lf 3375481) (lf 135805658841180)) (node (node (lf 11215908654132681343016) (lf 1153009474127888416) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 110621361574202983892762670) (lf 1116988375569465390) (lf 9127559216))) (node (node (node (lf 7748434236364146507923) (lf 103360267517964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557138589) (lf 1153052355081388124) (lf 106115557138589) (lf 106115557138589)) (lf 9445881521099734106302) (lf 84671522562074)) (node (node (lf 52228882915343) (lf 846754801445732366) (lf 52228882915343) (lf 52228882915343)) (lf 16376307922) (lf 3440961) (lf 1071941381091909658)) (node (node (lf 92919941079177) (lf 8781496940485470027802) (lf 92919941079177) (lf 92919941079177)) (lf 7852630117) (lf 3539327) (lf 9127690252)) (node (node (lf 93091568025198314593337364) (lf 1071946878650384420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 2023635) (lf 1135023664799907924) (lf 130855172374638))))) (node (node (node (node (node (lf 155655) (lf 130851011412060) (lf 155655) (lf 155655)) (node (lf 103915996881045) (lf 1071984265669754916) (lf 103915996881045) (lf 103915996881045)) (lf 2007157) (lf 139648446742624)) (node (node (lf 10182981059645284720644) (lf 1153024867290284044) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 9298023808194401697948) (lf 70927023841345) (lf 135800424562720)) (node (node (lf 87421577519247) (lf 108861181362190) (lf 87421577519247) (lf 87421577519247)) (lf 122609976631495) (lf 3293509) (lf 846764694902824992)) (node (node (lf 128104447385737) (lf 1071965573300994074) (lf 128104447385737) (lf 128104447385737)) (lf 1099005867797004452) (lf 7822176175558769311768) (lf 720654014831919118))) (node (node (node (lf 10000343173) (lf 127552878395404) (lf 10000343173) (lf 10000343173)) (node (lf 1515577) (lf 130849266434096) (lf 1515577) (lf 1515577)) (lf 991351) (lf 774711501327269928)) (node (node (lf 10671546515) (lf 130857453862924) (lf 10671546515) (lf 10671546515)) (lf 17114325179) (lf 3195149) (lf 15570370611)) (node (node (lf 1297089473536073758) (lf 8781370836397368541204) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 696345) (lf 3318163) (lf 1071946878650048548)) (node (node (lf 59926672416805) (lf 1044925284241145888) (lf 59926672416805) (lf 59926672416805)) (lf 136904835915945) (lf 864778000343236638) (lf 720660611901685786))) (node (node (node (lf 92919001325703) (lf 84668569567244) (lf 92919001325703) (lf 92919001325703)) (node (lf 1531963) (lf 1071960072789917756) (lf 1531963) (lf 1531963)) (lf 8389615723) (lf 1135006070466150452)) (node (node (lf 828750302635278484) (lf 6051225688587089690638) (lf 828750302635278484) (lf 828750302635278484)) (lf 1153027620231151776) (lf 3277083) (lf 16576643084)) (node (node (lf 55528894308389) (lf 108861584146452) (lf 55528894308389) (lf 55528894308389)) (lf 1567320846489067610) (lf 3309935) (lf 13288308787)) (node (node (lf 16040452263) (lf 999907979665588256) (lf 16040452263) (lf 16040452263)) (lf 13429788193594314407980) (lf 1035922482765021228) (lf 1071944681372106784))) (node (node (node (lf 1171593) (lf 127554354970636) (lf 1171593) (lf 1171593)) (node (lf 68723839311917) (lf 122059079123038) (lf 68723839311917) (lf 68723839311917)) (lf 139105000128700) (lf 1135023662652325972)) (node (node (lf 103914654638229) (lf 738668410388643854) (lf 103914654638229) (lf 103914654638229)) (lf 7449731087) (lf 3424567) (lf 98416223682580)) (node (node (lf 11342766215) (lf 738675004505620506) (lf 11342766215) (lf 11342766215)) (lf 70925010313249) (lf 3219847) (lf 78074452492300)) (node (node (lf 434227) (lf 90167201628196) (lf 434227) (lf 434227)) (lf 70926084202605) (lf 102265051283514) (lf 140746616209456)))) (node (node (node (node (lf 1106053) (lf 1071978766232567902) (lf 1106053) (lf 1106053)) (node (lf 9002839869819446395028) (lf 103360267518000) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8389566565) (lf 138548935098480)) (node (node (lf 117108525703317) (lf 13288439820) (lf 117108525703317) (lf 117108525703317)) (lf 4362592287) (lf 70926889525313) (lf 16577003568)) (node (node (lf 122608365592731) (lf 127552879034382) (lf 122608365592731) (lf 122608365592731)) (lf 1108003719927611542) (lf 3293515) (lf 127554086658080)) (node (node (lf 1044936279962468488) (lf 1071941381092245530) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1612353544697692198) (lf 7822203197156533583896) (lf 108861181722638))) (node (node (node (lf 1543626759) (lf 738671705165299724) (lf 1543626759) (lf 1543626759)) (node (lf 4362543145) (lf 15570141232) (lf 4362543145) (lf 4362543145)) (lf 2089207) (lf 864785692898099244)) (node (node (lf 14429642887) (lf 5682263785514463297550) (lf 14429642887) (lf 14429642887)) (lf 1581121) (lf 3326221) (lf 12013600876)) (node (node (lf 10805813401) (lf 846758097833033748) (lf 10805813401) (lf 10805813401)) (lf 8120967193) (lf 3457381) (lf 12013240368)) (node (node (lf 33538124849165) (lf 108862388961312) (lf 33538124849165) (lf 33538124849165)) (lf 1117020816129425576) (lf 864783497901375528) (lf 999883788799164442))) (node (node (node (lf 106507) (lf 738678302235164684) (lf 106507) (lf 106507)) (node (lf 12685107355) (lf 8781650081564498575420) (lf 12685107355) (lf 12685107355)) (lf 17114816699) (lf 954868681635692608)) (node (node (lf 1269787) (lf 693632415188598798) (lf 1269787) (lf 1269787)) (lf 178127595274244) (lf 3211553) (lf 130849266098188)) (node (node (lf 99517413499043) (lf 999880488385232916) (lf 99517413499043) (lf 99517413499043)) (lf 105784551419033653416149022) (lf 3359091) (lf 15570878515)) (node (node (lf 1071961176664227982) (lf 127554086993952) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 69826572574823) (lf 1144008873822109740) (lf 999889286357303332))) (node (node (node (lf 1204243) (lf 13287948300) (lf 1204243) (lf 1204243)) (node (lf 11658900734477227950124) (lf 122053039210588) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 115457138711704186634747966) (lf 138546787516512)) (node (node (lf 103364831715476) (lf 9445471634152094990350) (lf 103364831715476) (lf 103364831715476)) (lf 14430134419) (lf 3440955) (lf 1112519959777230868)) (node (node (lf 11745419399) (lf 84668569747482) (lf 11745419399) (lf 11745419399)) (lf 15504023779) (lf 3441021) (lf 90169080578060)) (node (node (lf 1482931) (lf 108862657757220) (lf 1482931) (lf 1482931)) (lf 1657395039200722992) (lf 105563586035776) (lf 103363220701244)))) (node (node (node (node (lf 1335431) (lf 130851011412076) (lf 1335431) (lf 1335431)) (node (lf 1515671) (lf 1153024867290284080) (lf 1515671) (lf 1515671)) (lf 16712114405) (lf 7084306415907579953182)) (node (node (lf 6641530511650192507012) (lf 15570010124) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8523341871) (lf 141304224751809) (lf 13288669303)) (node (node (lf 8191075032088930599054) (lf 999877189850349582) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 5839167513) (lf 3227993) (lf 98417028988960)) (node (node (lf 102266259734690) (lf 1071984264998666266) (lf 102266259734690) (lf 102266259734690)) (lf 131407277777063) (lf 954846690329395224) (lf 78074453262350))) (node (node (node (lf 13355786375) (lf 127553281097740) (lf 13355786375) (lf 13355786375)) (node (lf 12416622761) (lf 108864268369980) (lf 12416622761) (lf 12416622761)) (lf 13872528070710259515448) (lf 9150539918246993887276)) (node (node (lf 88520954929301) (lf 6936642382528994508814) (lf 88520954929301) (lf 88520954929301)) (lf 70922862469153) (lf 3293455) (lf 130853897306222)) (node (node (lf 864779649745649816) (lf 81371108605972) (lf 864779649745649816) (lf 864779649745649816)) (lf 6241869907) (lf 3195245) (lf 130849266098224)) (node (node (lf 12684992677) (lf 1071944679626768416) (lf 12684992677) (lf 12684992677)) (lf 7449960547) (lf 1116985077034582056) (lf 738678308946083872))) (node (node (node (lf 1206988890263601156) (lf 87967104499724) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9224227824150620029082) (lf 1153049060573184060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 70926889492541) (lf 105560633245760)) (node (node (lf 837756402579759250) (lf 891800696679301134) (lf 837756402579759250) (lf 837756402579759250)) (lf 15436669062) (lf 3326245) (lf 806234502782550030)) (node (node (lf 8412490009117514285188) (lf 1153002877058121748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17047478430) (lf 3506547) (lf 16576774236)) (node (node (lf 62126769446959) (lf 127554087125024) (lf 62126769446959) (lf 62126769446959)) (lf 110620845065368920025317422) (lf 95667981385774) (lf 1153011673688178724))) (node (node (node (lf 10403094675) (lf 130849266073612) (lf 10403094675) (lf 10403094675)) (node (lf 103916399599773) (lf 140753058660444) (lf 103916399599773) (lf 103916399599773)) (lf 141304358756543) (lf 12013600780)) (node (node (lf 34636831121423) (lf 78072573722638) (lf 34636831121423) (lf 34636831121423)) (lf 6241820693) (lf 3350935) (lf 846761400327438362)) (node (node (lf 1384489) (lf 1071941381091885082) (lf 1384489) (lf 1384489)) (lf 1876069) (lf 3408255) (lf 9127559180)) (node (node (lf 1482805) (lf 1153030367264899108) (lf 1482805) (lf 1482805)) (lf 2007251) (lf 116558702313556) (lf 122059079352414)))) (node (node (node (node (lf 2483134469) (lf 78068546912268) (lf 2483134469) (lf 2483134469)) (node (lf 1564823) (lf 140750776959024) (lf 1564823) (lf 1564823)) (lf 16980549813) (lf 783713204097630238)) (node (node (lf 10268893331) (lf 127558247759884) (lf 10268893331) (lf 10268893331)) (lf 12953575583) (lf 141304157634752) (lf 9127780444)) (node (node (lf 53328528793625) (lf 8781343814799604269076) (lf 53328528793625) (lf 53328528793625)) (lf 794709) (lf 3277149) (lf 846766893926080548)) (node (node (lf 12483674274) (lf 738678303040503840) (lf 12483674274) (lf 12483674274)) (lf 9076843046387410583718) (lf 83570400690200) (lf 81372987654164))) (node (node (node (lf 13355901063) (lf 738675003700232204) (lf 13355901063) (lf 13355901063)) (node (lf 12953526425) (lf 1153030368875511868) (lf 12953526425) (lf 12953526425)) (lf 9445854497302812360888) (lf 954858784957300782)) (node (node (lf 101715094446217) (lf 1044916486940033038) (lf 101715094446217) (lf 101715094446217)) (lf 141300197744801) (lf 3277077) (lf 12012879884)) (node (node (lf 1368227) (lf 846758101054357524) (lf 1368227) (lf 1368227)) (lf 68725987057755) (lf 3342701) (lf 135802303381564)) (node (node (lf 34637904994319) (lf 1044938478380875808) (lf 34637904994319) (lf 34637904994319)) (lf 68727060930661) (lf 864785696924631084) (lf 87970057781280))) (node (node (node (lf 9961593097067773902854) (lf 90163174998028) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 68723570860085) (lf 122059079008348) (lf 68723570860085) (lf 68723570860085)) (lf 141304224768189) (lf 9150548947436481200212)) (node (node (lf 102265185853586) (lf 720654012952870926) (lf 102265185853586) (lf 102265185853586)) (lf 876635) (lf 3309873) (lf 738671706172063764)) (node (node (lf 6912548903) (lf 891800697484607514) (lf 6912548903) (lf 6912548903)) (lf 53332690051105) (lf 3408249) (lf 1071978764487606323)) (node (node (lf 11216124826914795126824) (lf 846766893926055972) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 17047609574) (lf 1135002774078980142) (lf 122054918258736))) (node (node (node (lf 1220629) (lf 999902477677985804) (lf 1220629) (lf 1220629)) (node (lf 139101174472885) (lf 127558247874654) (lf 139101174472885) (lf 139101174472885)) (lf 9445881521099733975230) (lf 84671523119130)) (node (node (lf 86441664369572614550798358) (lf 8191201123528620867598) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 14295908500) (lf 3547567) (lf 1071955127940530202)) (node (node (lf 128104447402149) (lf 9445579727140221845530) (lf 128104447402149) (lf 128104447402149)) (lf 7315693605) (lf 116555749425163) (lf 130851011411980)) (node (node (lf 103916265447589) (lf 1153011673151012900) (lf 103916265447589) (lf 103916265447589)) (lf 2056403) (lf 125354795368544) (lf 140750777024640))))) (node (node (node (node (node (lf 286727) (lf 140746616209500) (lf 286727) (lf 286727)) (node (lf 6936804533563976614036) (lf 1153049058962571300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8389599349) (lf 125354795466852)) (node (node (lf 86321931657363) (lf 13288308748) (lf 86321931657363) (lf 86321931657363)) (lf 9298023808193998979228) (lf 70926889590897) (lf 90169080700964)) (node (node (lf 122606218076311) (lf 999907978457628686) (lf 122606218076311) (lf 122606218076311)) (lf 118211661586583) (lf 3342661) (lf 846764698862321696)) (node (node (lf 128105521160329) (lf 1153030366593810458) (lf 128105521160329) (lf 128105521160329)) (lf 134155788370084) (lf 7822194189957278826520) (lf 738668413341433870))) (node (node (node (lf 11074084997) (lf 78072573444108) (lf 11074084997) (lf 11074084997)) (node (lf 4362543157) (lf 140746079043632) (lf 4362543157) (lf 4362543157)) (lf 1040503) (lf 954855486422417448)) (node (node (lf 14429642899) (lf 140753058660364) (lf 14429642899) (lf 14429642899)) (lf 12819226783) (lf 3244301) (lf 15570370679)) (node (node (lf 10625756967207516225560) (lf 738671705970737172) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 8120868889) (lf 3342687) (lf 103366105989168)) (node (node (lf 33538393350157) (lf 738678307067035680) (lf 33538393350157) (lf 33538393350157)) (lf 136355080093924) (lf 86871888363550) (lf 84671522537498))) (node (node (node (lf 10268778629) (lf 127553683800076) (lf 10268778629) (lf 10268778629)) (node (lf 11585104751533025091634) (lf 1153024867290546236) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 8389615675) (lf 954865382027067450)) (node (node (lf 828746454143238280) (lf 693632411162066958) (lf 828746454143238280) (lf 828746454143238280)) (lf 1153027620231119008) (lf 3440927) (lf 15570722828)) (node (node (lf 88255274378863047984037892) (lf 127553281687572) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1567320846287716436) (lf 3342703) (lf 13289021532)) (node (node (lf 12819226767) (lf 127556637687840) (lf 12819226767) (lf 12819226767)) (lf 13429788191944845590572) (lf 94568469889068) (lf 90169080676388))) (node (node (node (lf 1319055) (lf 90167201529868) (lf 1319055) (lf 1319055)) (node (lf 68723570810925) (lf 140753059233920) (lf 68723570810925) (lf 68723570810925)) (lf 140754468896956) (lf 117655261151318)) (node (node (lf 846764701413228692) (lf 8191093037137563779086) (lf 846764701413228692) (lf 846764701413228692)) (lf 1728595) (lf 3473719) (lf 135799619026964)) (node (node (lf 15503532199) (lf 738675008532152346) (lf 15503532199) (lf 15503532199)) (lf 8657838113) (lf 3375485) (lf 81372987424780)) (node (node (lf 483379) (lf 1071946878650023972) (lf 483379) (lf 483379)) (lf 62129856946225) (lf 1116994972639232058) (lf 103363220570172)))) (node (node (node (node (lf 1204357) (lf 15570370668) (lf 1204357) (lf 1204357)) (node (lf 93696104730989123072213014) (lf 999902477677985840) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 8389566549) (lf 1135043456009207928)) (node (node (lf 99516071190661) (lf 130855172161548) (lf 99516071190661) (lf 99516071190661)) (lf 4228341807) (lf 70926621089857) (lf 103363220308019)) (node (node (lf 122606218043535) (lf 78072574083086) (lf 122606218043535) (lf 122606218043535)) (lf 1108007568553853078) (lf 3342667) (lf 127555362619424)) (node (node (lf 11745468579) (lf 1044957169676173338) (lf 11745468579) (lf 11745468579)) (lf 131407277777123) (lf 7822230218754297856024) (lf 78074453131278))) (node (node (node (lf 2617368583) (lf 81367081844748) (lf 2617368583) (lf 2617368583)) (node (lf 8120705081) (lf 130857453862960) (lf 8120705081) (lf 8120705081)) (lf 2023655) (lf 9298023798844391161900)) (node (node (lf 7895918115861830975622) (lf 5903624714399380570126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738356260913) (lf 3162383) (lf 9127780460)) (node (node (lf 106113677893785) (lf 108861583654932) (lf 106113677893785) (lf 106113677893785)) (lf 991257) (lf 3408231) (lf 16576643120)) (node (node (lf 59927477723173) (lf 87967104630816) (lf 59927477723173) (lf 59927477723173)) (lf 136355080093864) (lf 954855490448949288) (lf 127553684701210))) (node (node (node (lf 122891) (lf 87964151709708) (lf 122891) (lf 122891)) (node (lf 16845873339) (lf 9445732868219250393148) (lf 16845873339) (lf 16845873339)) (lf 2072701) (lf 9150539929242110165056)) (node (node (lf 10404224882845061103626) (lf 6051252710184853962766) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 127008023044231) (lf 3277089) (lf 130853897093132)) (node (node (lf 99517413531813) (lf 8781650059574266019860) (lf 99517413531813) (lf 99517413531813)) (lf 140202699579551) (lf 3391859) (lf 15570878583)) (node (node (lf 62125695688749) (lf 87968178733088) (lf 62125695688749) (lf 62125695688749)) (lf 69826572574767) (lf 837765198671986734) (lf 127554355789860))) (node (node (node (lf 1543675923) (lf 6174408716) (lf 1543675923) (lf 1543675923)) (node (lf 11658900736126696718380) (lf 1071978764487606364) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 115457138711704186634616894) (lf 139646433362016)) (node (node (lf 1302559) (lf 846754799298150414) (lf 1302559) (lf 1302559)) (lf 117661972979858) (lf 3522875) (lf 738675004706947098)) (node (node (lf 15503581351) (lf 999883785980215322) (lf 15503581351) (lf 15503581351)) (lf 15369789603) (lf 3539325) (lf 9127198732)) (node (node (lf 1532083) (lf 999907979934023716) (lf 1532083) (lf 1532083)) (lf 111830139851395718072385586) (lf 105563586166848) (lf 1071960074534895676)))) (node (node (node (node (lf 1335443) (lf 1153052355618406510) (lf 1335443) (lf 1335443)) (node (lf 1564851) (lf 13288308784) (lf 1564851) (lf 1564851)) (lf 16712114389) (lf 756691606333358110)) (node (node (lf 7822122132367603810436) (lf 7248510988) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8523341855) (lf 141304291885304) (lf 16577511560)) (node (node (lf 8191210140627843104910) (lf 8781650056275731136526) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 794711) (lf 3178845) (lf 135800424333344)) (node (node (lf 11678351522) (lf 1153049058291482650) (lf 11678351522) (lf 11678351522)) (lf 128108608413863) (lf 954846691403137048) (lf 1071934785767456782))) (node (node (node (lf 10134610055) (lf 81371108376588) (lf 10134610055) (lf 10134610055)) (node (lf 12416622745) (lf 999907981544636476) (lf 12416622745) (lf 12416622745)) (lf 141303956283625) (lf 1026915279752134700)) (node (node (lf 84122774184073) (lf 891794099609436174) (lf 84122774184073) (lf 84122774184073)) (lf 96718788228421268288241712) (lf 3326223) (lf 130851011485806)) (node (node (lf 11208532131) (lf 1071938082557001748) (lf 11208532131) (lf 11208532131)) (lf 8255152219) (lf 3244397) (lf 140749501890608)) (node (node (lf 12617883812) (lf 1153009474127396896) (lf 12617883812) (lf 12617883812)) (lf 8255299691) (lf 1134999475544096808) (lf 87970057420832))) (node (node (node (lf 147337511018506) (lf 127554086502412) (lf 147337511018506) (lf 147337511018506)) (node (lf 1548349) (lf 1071960072790048828) (lf 1548349) (lf 1548349)) (lf 68726792364093) (lf 1116998268757999680)) (node (node (lf 86871888846994) (lf 720654011879129102) (lf 86871888846994) (lf 86871888846994)) (lf 126458200121478) (lf 3375401) (lf 738668412200583182)) (node (node (lf 8412526037914533249156) (lf 9445804903823055896596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139652943757470) (lf 3539315) (lf 130849266434099)) (node (node (lf 35737416605737) (lf 1071984265401319456) (lf 35737416605737) (lf 35737416605737)) (lf 110621361578709332567638062) (lf 1026916383021891630) (lf 103363220308016))) (node (node (node (lf 10403111059) (lf 140746078683148) (lf 10403111059) (lf 10403111059)) (node (lf 139100906021021) (lf 130849266565212) (lf 139100906021021) (lf 139100906021021)) (lf 140204578824415) (lf 16577003532)) (node (node (lf 52229017165839) (lf 1152999578522746894) (lf 52229017165839) (lf 52229017165839)) (lf 696341) (lf 3375425) (lf 84669643513882)) (node (node (lf 31339370061861) (lf 1153006175592513562) (lf 31339370061861) (lf 31339370061861)) (lf 7315693667) (lf 3441023) (lf 122054918258700)) (node (node (lf 33538661720085) (lf 127554355429412) (lf 33538661720085) (lf 33538661720085)) (lf 2007219) (lf 1026937273742819412) (lf 15570878600)))) (node (node (node (node (lf 106501) (lf 846754799297871884) (lf 106501) (lf 106501)) (node (lf 2023615) (lf 122052099670064) (lf 2023615) (lf 2023615)) (lf 16443547861) (lf 864777997390446622)) (node (node (lf 10671562903) (lf 122053039210508) (lf 10671562903) (lf 10671562903)) (lf 17114341567) (lf 3162371) (lf 16577003612)) (node (node (lf 53330676293657) (lf 720657307461222420) (lf 53330676293657) (lf 53330676293657)) (lf 8120967253) (lf 3293533) (lf 846766897885577252)) (node (node (lf 1417261) (lf 891802896910549024) (lf 1417261) (lf 1417261)) (lf 9076870067985174806694) (lf 1134990677303361560) (lf 999880490264281108))) (node (node (node (lf 13356032135) (lf 84665616777228) (lf 13356032135) (lf 13356032135)) (node (lf 12416524441) (lf 999902477678247996) (lf 12416524441) (lf 12416524441)) (lf 1153058410315284664) (lf 864790090944610356)) (node (node (lf 101715631349897) (lf 666610817424326670) (lf 101715631349897) (lf 101715631349897)) (lf 141300197728417) (lf 3326229) (lf 13289021452)) (node (node (lf 1859747) (lf 8781496937186935144468) (lf 1859747) (lf 1859747)) (lf 68725987057749) (lf 3211631) (lf 1071960072789655603)) (node (node (lf 61027123601455) (lf 846764698124124192) (lf 61027123601455) (lf 61027123601455)) (lf 68726792429613) (lf 954857689472204844) (lf 999887087334047776))) (node (node (node (lf 9961593105863866925062) (lf 846766893925957644) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 68723570860077) (lf 13288439900) (lf 68723570860077) (lf 68723570860077)) (lf 141304224719037) (lf 116555749523540)) (node (node (lf 88521223397525) (lf 8781370833098833657870) (lf 88521223397525) (lf 88521223397525)) (lf 1486246157188972554) (lf 3326257) (lf 738671710735466516)) (node (node (lf 6912598055) (lf 1044923084815204378) (lf 6912598055) (lf 6912598055)) (lf 6510338081) (lf 3424633) (lf 130849266565171)) (node (node (lf 11216124835161333678124) (lf 108862657396772) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 16040902830) (lf 954865386053599290) (lf 15570370608))) (node (node (node (lf 10182981044251920580612) (lf 127555965779980) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115557073053) (lf 1071978764487721054) (lf 106115557073053) (lf 106115557073053)) (lf 2105473) (lf 87970057445408)) (node (node (lf 88521357615255) (lf 1044938477172916238) (lf 88521357615255) (lf 88521357615255)) (lf 134154714497172) (lf 3178821) (lf 1112519960179884058)) (node (node (lf 128104447402121) (lf 108861986668570) (lf 128104447402121) (lf 128104447402121)) (lf 13134604257418382426148) (lf 954848893110747160) (lf 140746616209420)) (node (node (lf 103916265447573) (lf 1044957170347261988) (lf 103916265447573) (lf 103916265447573)) (lf 1859795) (lf 10469900384) (lf 122054918258780))))))
set_option maxRecDepth 524288 in
private def p15505 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d020e3c1c3038d044618a8122821f043c0888222817f0bb4186403986ba02fa01bc0370072088a084c25101b904160848104969b094411144c5867203c426280d09697035c0368af585ea2bd25a4c31d064a048a5a3c0f706be2d1659d81231687133c2594b4185ee2bd259fc03f04452cee1718b3a967b01c403f4b3b81ee017259cc05d151a014a59bcaa90ad52cd623184a88a5f068c02a4373827e0dca285c4190a1508ee11d818a8a5b025421180968a47072c0ce450b847210fa1bfc52f0a460dfa248c4a500a911861bf852d0a1510562488460841f10541074b3385d60c2a069c33901a502fe1998342817302fc05c4b31861202ba592c3331649141e2838b2f895a014a150c4a300a509561508254965b0d841a44ac588e62b12595c47306a102a603880d0814b088c05280a90031131626284b300b92ca622983eb07910ffe1ff8386964f0e4c1684b2586b60d0a591c03500312c8622983eb07892c7e25f853c871f0e4c1d5413b82760e3a58ec3fd06192c6e17982cc96330ccc2874b13826e00622bdc4ef0af52aee00d805495670bcc1a04aa7878a0b741a2456b85f20b322b4c0291631158e2a283d48ac30bd41a14559867213922abc39307bd15560d58056817702d405d8222871f0e041c783728aa700ec0314551896210d6252805681f703ec21a854f800a01721ebc3b303820f5a2a5c03b151d143601a8b1289fb009455d443580a22aca1c5c42907151096212843488df109c237446b884e11aa236c42708d9033e02880ce81a7014406940d180a20342030c04f00c107e60f281f880b7013c02d405d809e017212cc28b04b1014e026805280af013402b44ef89fa13ba27ac5610a19127e2b0849e89ab13d426a44bf89ea12fa25bc4f5096d14b62a5852c8a5715ac2a745258ad615a2291c56b0a5513ce29284f28a13156428445158ab21452272c56309c9002e2b1800a8a27158c29143ef8aae0fba288c55507dd14362a883ee8a17154c1f742e98a260ba2284c51105d10b7e28582de89cf143416f44e58a120b7a107c4e7041d127e272820e8017127c00543a185da2a9a1cec3a1073911ee216847a888310ac220407b83e601ea21fc42b087d082e0f6820a950710bc541439b885e0e6a185c43106150c3e218830e9633088c05d820101292c5e1c88402962b2aa41664b13804e2b3a2a2c5250a892c46018803304452c3e1d983d682b7115c1a241538306088a008c15b0022054a082c10504452b8e0c382228acb090c24d44e9841e13f4274451989322b8c24d44c38aca130a21ec43d0a310e7e1d883af06da0e7a543c37507611d0e013818515e112962b284a48e831d043a182228a8707bc543451d8a3a150c2814b0d88ae0f12585c2f500fd136e26d81de96130dd40ab41c7838e088a583c1cb00c52c161b2834484ab07bc12a430d88620c32581c1f501312c0615981de95ff04e40cd44df89ea137a575c2eb0805153e2a783ee8a53072c57544c98a52132257ec36306852bee0858a9e95bb126456e83e08973159425c4af9843a0b0a57bc4a9099e04a257ac0b300fd2bce04184bb8ab212ea578c13902ad2bbe0e583e089a313d42684aab88622aaa576c2b302492bae0ce801500c52ba615e822308761272573c13f03392b9623983e095c7104c2324ae18272065256fc23d05852b760dc82ad03bd2b6e1af812489e3150c2784ad98352069c44644ad89ea12b2267c543099d2b2e0ce8acb03312b5e2b2851895ab072c2c54ad3886210b41ac4ad1886210b41a84acf82720062566c181009510e621c8402898b150c2624acb827206da564c1390339117e239835488bb117422f8402958f00d416a4ac587260f72561c1b50272055255ecabd00a92b061e282c18a76147a15ec2bd0582088a55fc1f303e2006255eca8b0789047e058811f009605d40f044dd8a4a137255dc187017a012a55cc04d0036014a29dc5250a752a9e053830a8ae310b41528aa688fb10b423e450f8a1e0b7a2adc55b0ae12ade25885358aca14d2124c1e704912ad610a8211022513e627c82b695670cec07d80d0956308741634aaf95520152556c4c109452aae175830c955312b427a85068ae7088408944e38ac2138a275c57309d5157e15483de83f707940fd455b8ae6156a270c4fb0ac2157a08bc4e10ab9045608a821d022d15360918531894a10f62b284cc882b152c298439d885610541ce821308791286250854d07dd0e761b6839c89f313e4270c56b09c12a9e226847c8a93152c2a44aa5884208321c6c42906d20e32104c1ed041108360f6820c851f0a3c551c447048f079c123458b8272065a25ec58b063e161a233c0a3018d118e2a184bc840f07b410343f388ce0fcc23148b98862028c175830a86e310ac55142c9885e05ac1b8839a81970bcc17b88b88187032c10a80c2858b0b2410882c49547090420b84409543040454fc07501ad14de11f818c8a0314dc180c5590a010bf617e83f506012a760ee84db894a159426d4a9b89522a662a1851c89a714942694a978382017a02ac04d00a9017e027805e952b09040c44a9387ce0f0a548c015151f0e4c16a4a8d894612be2b184ae817302e411144c18ac61302545c53b0a4a12aa544c33f081e116a543c2a5089a0952542c23d02660322541c167073509661138259056d) (ReplayFast.packedGroup 6 0x12a454c8bcc84ab066c12a81968e7f00a41028b928e6b0bcc1a4472580ea0372104c42104111c6621880ab04451bee2178b768dd3027c06241e5814e0792366c1b317651566028855887af0f9c1eb41178456045a359c1ab13b919ce0128b848ad700f4598455f804215aa296c02717690e8e0da8baa8743040422f40a1846e02821a6c43107410c1e14d81cc84db0f9c1ea41eb895a2d5a0f4c3330699079e5b78b5683cb028c183852c83c7157c1ee400b8d9a07ac0f38b5709461304359800b0df6033c078894080171b3400f804f03d607a45ab84a3001600ac3a886b305a62b1c33981e30eae0794374802500ea0064164816b09fa09b40778a9f01be1c6407b875d06122d3406e426d8d9a2d5c3a886b30eae079437480750952133c25584f3110a1cd43af81e70e4a16ec13683a28e6b038c06f873f0e320d8c57687348747093439f436d86da0e8c54149c181762e0a392c1b10a1a1c920f2c01f03d6079455c82f9138128f60148bb6942b007c59b8ab893832bcc253490385f22dc2442c7350d662214366426d83ce079422b826c910b067c4818725036a1cfc3af801f175212ac2798885128301a438c488583ce07944424903803a07a40f280550956134c0a4837d0ebd221615982688fe306945714741800a133425c807e821329543f889c1110a28543a089030212250400d8a590fe2015425184a7095e12ec5a08a3d000a2dfc54b8a5a92fb0bdc5b8474180ca1fc2084c7f1021201944814109948e1fc44e08885142a1fc45ab84a3095e28f401a8b7f09fa296c17281c100c203bc078897d00ea04245b68a4e82131fc401a82d305aa0c241cb81090e81270603489c094b3285444281ab14b12f361798b249797022400c4bc986660d125aac2e316d912de07b82e306ba0ccc25b4b4586662d52557c0f7168915ee1498449048e15ec2364117955e045c22640d580ea0352589c03f16252f1e05180c488b7111c22d4b51884602445a8423184621092292c52508b12abe20581f8955b107410440e78116039a221c44308dd127e00f8aae81a30ce40688aad00ad08e620c823880bb01740684441805a00bc24f4239847211025e2c239083208225ddc4f10951017616c805c8a4f05bc0e6410388ea040c1aa44b797760d32116c4b70a4d07f601381fd030205420eec1dd045a077a297c01d0a5d2f0e11181c7049606525c0c0e317012f060fe818302a1136626c81dc840f08dc1034bbf8166048a566c02715992ef605881288a5b14b417d80968593005416482d49777149c25b805c977303c409284cd0996130c257806100b60b6400280d081ff01dc07f80d6976f08140a8458b836a162a57dc0e315f52ed60bd813702a12ece22b83b31579031e11b8091018d0e360ae838c976300a41028157002e07c409b8568876f0ecc1db8460975f0ce40684bad86ba0ccc0ad4b6d8666144c257835d167603dc0158b6c975704e4126819a975306ac02a4a05856a28125d3c2db03620f0a5d2c5050a760f0258dc37d00aa129c1808b1a973f252c4a988390f460bcc00f8069126e24940d58363173d2e8e1a28ba1965e1482557c1b1155e2dc2177c30500f20bba5cfc2d9173b2e4402a4b9b88360bfa4ffcb9100ad04664ff8118967f00f459f423f809208fc0604b9986460c7432b4b9580d21fb2327c0690fc118e632583290c9d0c9e31c83270c612e4e09c8158940f2bc40db4a0586ce04a2501c03b05a523a617b857e8a8723a41be89188343280c0d0420d8a860f82050c09104190276050809d003107160e281c90445280e0d581ac81f7130425782e301f527a6053801893cb04e40138156841b108c106486590ca21aa4eec1b3036227720d6c9e9142606b44f249e9834e068c4f441a193e222040d0886693ff0a9c151819c8a4b14942ba49f78b8e170c1de85ca93e306ac0d281a910bd1136205844c90cb06bc42e47cf807a0b52391c02901291c8603980948aef0c2c05682d488d72c44025429593ee0bcc43289f7172626945ca84a91532129c18084ab0a8a007c50187230e420b3401c837706f62e6416c82dd066e0cd427a857706c60d244f887cf08a60ef401a82d5071211ac50283d107aa0a54237466f83560f9c1e2446b87960cdc4ff8453077a0cf4503846b08e619ba5ccc9f7172626945ca8b6f96de12a25cbc32b00fd2e565ab8864972701a43e74b9195360d0a5c7c03505a512d60e084b4971b12b42a34b8b82020d4a054c33901512e2617a8b24970f14741a34b85817a2e0e0ff8094970301d412680da82d3006455f816904452dfe01a8a8e96fb00040294b7b89ca14cc1e24b6996d22a7a5bcc2df15320d02550c0df15412dde21583a896c72c941998b628993132407e4b7581e2017226ac4d50a79136625784d8959b02f45664b73872e088a2b1c56309cd2dc6011837d05992dbe54c8afc96db0d3418182d296d707040304a9785ca2a5a23dc45306ca0d22226c22b08490a9622682a508f52da615180da96cf149422c4b6581ee0d745a24b6395320b7a5b0c03916762d7e25b8520896b03c4172806107aa151425a4b5d85a20c142014b5b86722bf61798afc95c70df4549c3b3152505fe0bf8ae296b312b455c4b57803e014a5aac2e109c92d4e036850c862b006c18a8ab896a308dc1054b4f897e148218ac4a70976)) (q (ReplayFast.packedGroup 6 0x25a450888ef09462d5423782f30e521c9c2bc892d05fa03b4059857e8af300d416983090fd221f22aec36108a62502226c0f7168e1d045df423581ee2bfa0a7c14f046905860b0801882c7058c0e6440b881611342a4cb670ab911b61c0853887db26944ea42cf869a006416780ad061d0a361e7846d07da15242bc422b944e28741468a2b045624e439b87390e7612a454c87e500d200d41698a31136e0c2443e8afd06721fa44bb473b96ae21da25bc2e3096d0a36513828d136e0bcc3f2806511ee2cbc43b44eb81f61cea0c1c4eb03051fb60778bf0856f03dc5df422b84560a3603487e48457289c17c8877136e008405983630fca287401a82d306062ae425384a9097614542678a99010a0cc40918129069208ac1468263056d1cf60a283f0846b08d455644e183da08d4111429185222a8a15bc2b709c211320d6c4fd13e206b44354417806a012a1ebc37d0529092612e824885270b941eb424780ea2da20c1c293048d00460c18010817f105c3af40a7814e02fa39dc4a316ad153e1b189fe89fb1fb427e8065120113f63f68a3914a2220400f8ac70726295c01a82d3172a26fc50982e50382290c1798b57165e128c253846f095e130425d830900c2153c077897909fa1cea100c07516d2080239dca43137e24f40768b4a89fb00d439e873b0fd213f225bcb6d096e128c5be48fd85c6013c272487d806a13f22acc3b305c209b2262c2e50ab2128c0298001000613123f4c10d04a21c92237c87d08de1fa2337c2b5021111be4dd846f166628fa292c3b30cdd11be52489bb17c6007c51f8b570956128c25384a9146e1514257830115320b3457e840d05b20b7419b846f0212114c525446f958e0e245bf8a4d141e11fc03288fd03822dac1ea83db01ea0f9c292846e97c70bcc51f49bb80d226ea599c2f316ae0d8c54d4b1b8362007458d4aff85ca2daa3e7c2d10f9e2cca359c45308ae04221dbc1ab076d19a60da8afe8cbb0be45c88aba8627100418e8313064619a2200c401062e0ca432e41ad8d6606b24fcc2f717c5196e0d181ab13f1100632d83190cc10fe60d1829486170bdc1fc4219843210041854b15803e2c5402a4507803e141c16644d989b2017a5dfc35f177d20ce4198ab8965f00e45b0852100022cba4eec9dd01b12ed62578a968543007c026833909ca0a825b9c3b307ce2c32567c10b06a911860d58057095612a429d8a9916420b7421443b986d60ee4222846087e312245b9420185fa01d410083f105f6009c58882fd07ef01d456743f187e22fa217dc40107ee0bea591c029040a0562123c449048d0bb61b28bb480f70bb4053807a8a4700ec16a44fb87ee10040f681f305f6026a0f8c1f103de148a27bc1f103de066a271c2dd068d116e0f881f3004a2c8a124c41108b507ee208844709f613dc27184eb03f6092403e80cd01d1301622e8c03893a126421d84750445080e0d984548023080c1c1801095372a6c1a44c01848a27725ffc10b00c52d66229836506922d642904bfd82160d4a5fdc10b0e492fe619c84289713115c1a444ed89da0922419ca9b171118de2ac85168c4b18ac31281450c6d0fe61798832875b10ac21783f107f20eb25fbc23d01892ebe17b82f31291153e078854f175d2fd613980dc97e70ce41a349178442084c062416d922e2dfc483416982d205b41114bf1849a03725f7c2450e492fb609e819c97d703c45d74be987f60bea5f3c29f07c12ece0f98bb2954f10bc21583ae846707b4119456981be15a222ac455154d2aa655d8aa90abd11f61c98b270f9e0f740f1830b07fa11f21d6c38707590b7e16f838195320d1a1b9c38107220dca5f2c2dd068115a603a856897c70bcc4a143e587ca0ecc22a8abc97c30dd45614aa787ca2a9a5efc42b085a126a5eec10101c2093406c4bdb88d212625ecc37505992c160dc80ef00b510a62298b04884f109c21483d097af1e8c17c880497ab0dd45d8c1851585279e5bf89e6862303945d84111862204425e9c185004e1434044804a96a72d4c03f4bc986ba2f225e8c3750e7d2b762398adc826b0afc0708134979f003404c4bbb88a62af25dbc53d095a2ea25dac2b502512ece0f680988ab7156c2364a9d953a2ea24f9cad50f8d0ede0d189f2876b0ed41db42338466088a028c2e100a10ea620183830751158e1d9856288730ce42b043a98446054c21c83a8975709145644b4587662d125c9c45715c52e160598128958306a422b8ac096f70e6416b41c7838e065a5bbc24504d52a9e1d983c4871706a422b8aa686ff0ee41a0436986d20dfc1c543e3885a10bc0e583e2840302f410049a586fa26925b9c263022d2dbe03b8018969b07b40f881568e47000c5d74181830205ec111409f813e088a100c2010e452c060d48b00968304e40da8a3c966f06d456a44fd89fa2dcc16a473f836a1cfa598c47315dd2c360d48b0c95e70ce41a14ae3825210f41a44ac187660f9c5bd417d82722b020a9c17d02a5135603b80dc8047008c1be87f109aa051a560c24d036a0652541c53b078d0cee5d6845715810146028833a94b70e0c2014a5986fa06941e14a55869a1432527c29d0585291e1ae8bad087a2bb24eec0ed0e4a03aa4a0c33906892216217843100760b5a3afc2eb05f50cee19d84e48ebb07cc0f780da8eaf01545dd82688ea3) (ReplayFast.packedGroup 6 0xaee10a8af885732ad4374429f82fe0ec2117c407045e1524212429b96e2140452c42998896104c20a428f8352060213cc80f0fd6115c400418d842a08840c6424f80e6093a12fc01b04f108f61218466825708f4095425d84be0a3a0fdc25d03f50a365ef8c028513006c5dd427d954e0e7a13cc1b307c909c601a8bd280470694011411d85362f9a06dc22701b502a621c8b3d023a02a202ec009000e1304257805c849f02dc2b54031806a00c4186423f842a2ac211cc0e1020203620e4cb4315d90176078805c806f072c01b408b87ce06ac04581c100022a720cbc1c9033a065c12581b6846f2f9459041fd827206d40fe4233897a0c841968634846300c45b7421f89e609aa031c23d0536027c11180a306b100de01b806284172ad4527416f87ba05bc1f0420986be02cc18a8005155d081e335866d091219520fcc431085e0b420f6cba9039f2a3454b41ad881a11141b583ee83370ccc47e419583562a4c299853d095e12b454b8001175106260d2843283072dfc4e4418190b205ee0d181ab034e13f44d3818102f6009c561818513a906060d5801f06ea2d5c2538301059a0bcc4e7417b83561f0a0b2cb4100e606020afc24f0cd1053e07d8516829710341dc40898112256c41d81ab12c10226044895e826700fc1cc82d481132574099895912b61e945bf8027030a00d44b1804b171e20ec00f8055095604e4286853b12c201ec0448b09152504ce099896082870e4c3e74133826620ea09bc53f161d04ce3d2813312c62dfc4ae4133803a256c5db87f0825f115c5d1412b82561ba2052c2a70149027e153809e81b7104413181f8815b02b44f44097812e026410280ea81ab0b741ad8ab2818f0ecc172850e81831a2c060871b03e6143439540c18e621a2c39586bd09ee067c1be845b0dc22aa439640b98aaa2a2c52c408f86ba07a2045c1c105ca1362022ca850266011411b80c7008a030405c827d011600cc14f84968117022c11b8aa50112023c00c836f0182108409b83850172011413e84970fae0eba060c237008a0304063c20501890306045842101820dbc1c340c1846e01141388279032a0a6c16340b9808a10ac13c8271029e142a050c5f90bfe0cfc306408b8116031c0228279011602840488423046e07b406080c5057202e41fd82fe8183009c097408b81aa011413d827d011603040228739040a04cc0a580db01aa050c1be827904f609f439383bf02be21a41b282cb0cc5057e13c8271029f0aec0c14143808a1ce410280c1046e04dc06a827904f609f443387270286053a0a5c85906fa213206dc6cb06fa1aea06ac1330296011439c82050112030413c827b04e2057c03280db01aa2154411884510de03c40a6861882bf03043ba414b8e72011410280c1112e0df443141378266057a060c045018204dc13c827b0b920c8c2df40c1826604dc022827904e208dc0608739040a05940bd81ab03620a541d6899d02962d5c5c082330952259415d8a99067210a41154165809205920bdc3b107f228b2073c01b01cd03060998045046e062411f80c1008e05ec561814c83130114102814d144606c40a689e0826f2a140998419008a08dc11c843f018a0aec02481370755060e0a5823282f7288c0d88ac313c105960a58188829f16dc2d8833f0b5d053632d8897034a218a0a5c13d033504de2178737046504be0bd813681cf2ae459a8084811718242fb833f0bf9011611b804504360b0a022c237008a10740458495087d022e04580e70e520a2410f8877053e0a640f6812f0c0611fc15e823701922d4402483290bc208c4302412f825e11fc301412f8e52022c073829f053221dc02282890bce08dc5568ae10c2211240a7828c808b0a6443b8045036e05340ce40458116039c43b829f053208240a5804516a2177c103812f067e059418f855b0b9105961df8a22825f0c7c2ad860e808b0a6443b808b01ce0a7c0a5812f008a073c306825f0bc901161048b510532022c073829f10ee052c2ef8045079e0c7c2e0415f809203220a5cb510ab6052c2e585bf0b9a16ec2e484470902060c2b38a890b81052e57081ac808b2f140a082370832082c5a885cb0b7e17342dc840f081216a40a58165008a06341d285c50b8e0f340af83bd06d110260e985c68413022c073887705321024104455b95c22f12104c433046e08242eb85c3039e181a204c08b01ce21dc14c82370412178a1e7c5e70c1e097c2e4412f8b9e177412f85b881cf04bc0734231889218142ea85f50c0217fc2d88409079e156c118428d8c22176c30585b503a60a32301c1330589081e2f0886b0c05022e43b82991102022c103488190ee0a64394829d01aa081e56482068e7304cc39c4877846e0a6c16140db8256036a435c25f0b811f9601f8b7a8faf1cdc14f420995c2082209bc13702a9177e2df85df04be17ea3a0c42b085a125a06dc29d01b50a7e216829f04651cee14d842f02de08ca06dc0db02251ce611b80c48bc718242f1825f0b851cde0b58736858704cc161473782e2059214cc2990e5304cc11b82c28e4f17042e5833f0b7d05960478bca82c305940b0443390d628343eb801f141600d403489ab05a62d5c18184a706021454179836314220b341ba872701620124198843307611c9e50687d700d226ac5ab84a91532282c0328afd0672))) (q (q (ReplayFast.packedGroup 6 0x268c199835b05e62674148c17b13fd00764d0801d05d103e601680f9035a0b94148801d05d20bcc58d87170e2a26cc0e0817b06322c543e184ab094612a44e4837509ba15142578a99171e2b1c1848aff07120e5c077830b13b60d841f483d507b2077c16e848506810c2e1aa847508110ba6384870b139e10744d742918e061c044d3801f083a26720d6c02d109a032417988590536213a0a2c6830cfe1f0c20e87b681f300b407c8295139a2c6c4ea40f990ae00b601684bd01f205141798069061614bc14d84a915322c944054145828a00740bbc0690921051603487ca81f3032407c806905e6130a07cc0690ed9034e034876e805f0ccc1ad82f313fd00b617284b9097a070403484c7003e1364179830b034614bc14d8b150956128c25384a9095a137425784c109762a6454b8aff0d5e1aac233802b000a00bc01682d505a60c0c0a28aa10f620ce415080f901a60d1c17481ad09de13a40bb8290828b0bf43d0807f01060cbc19581450cc20e94313430b803e0c2a26cc01f0921131e06482f30eda130e14d877a897b01a43b787db0f8e0bcc24f87e0897312d40348779052a007435386a5083a203a25ac0690fbd125e5ee87a6892b203c35386a507dd12463ed88030d3a1a6420e44678fb21fe434a8693083910ae388870d13aa10744d8438d924e24a436f86dd08390c2e3e387d10d121a1c20e40c98192208c247889710de22543ba83e703820ecc172811b004e221c1c68b8f158e028c1c483d5096a151c42284df160221ec10084668193208c247886f10c6225c064889301ee10aa064c863112e22543ba86c30d8a0a6c215830b01e2221c2bc8844813b0274064448f90aa01a43ba429b87ce0a6a246c0690ef10b261648386891703bc5f7422f845e0cc2244c9e713bd121e17a8b888403038c100448193e221921c8c30506120e5c1c8801088cf07f4062444b95ae12e428a847b0102045c19842b781e2048a001c0f1000509f649d82b708dd00ce019827d16211126591836d1479111e1c98577164d106e5ab80f1083510b623983dc847b08f424e42c3885a0b0a049c09305f9004609c815f036a00445e141b383662aea222cb1f0101110637d8b17075510fe25284c30e46014a12cc259101910e61de834884b320cc3d141fb83f60962218caf3169e2cf2008c011080509f621d827c88571fc455b8afe8403081410042af87ce2dcc0e0853d09be2c020e4c45706fa2dc40e4850505ba2a0a0e4cb8716e106361ae81c881fb00b400282af0882131c07e8339031a034a0e4c0f7039208d2045c08b12090cfe22b84ab095214ec54c833e885313f4212c3ef07c9108e19c8b9116ad10860d381ab09f9107e0d58b148117297c5d484a3095e12ac2a284dd0e8a022c52f441d83560fbc02a441b951a2bfa20ccad909fa06ac43c44158fca0d3458943ef89560fbc2514413972e10e20e2c1c50b1510465d2855e8703114c55d828909520b741c0440f836a24aa045c74901150e7e1cb82b18722076e5ef8c04826b040409a400381a2000c1cf408b8116298203dc2d3059201ea0bbc2b102ee076a204c22308760a7a203c2f305bd0fee013838c841b083456543f996fe21c21fbca2116fe28921f7c4dd0a8a12bc04543e583562aea1f0c01f01ee069c15980550952133c56d438d830a105a14dc3b305350a9e12382a6864f2dfc44a42978b3a0cbc335409b8426006c24884cc812b0d3404a809a845b03dc523420f86660d6c22b834083d30ccc2a74095917202520eec22d03d105760788aec811706ac1f383b303820b940ca808b152e0a4c57f81dd07aa05741c6802d052e083a119c1a709b6015a070c233064d036607080d8845f122411742ff88620bfa01bc1f1006d0f3e3a08ae88153008405440978052025a01bc3e3006d031e02780c6864f0c9c2c443cd8042007c3b342ab85762fda03dc07b0031074e0e985ef0b6607442ec41d3855607540e985ac855716ac0ec85d0840f081c1558671091e1962155c48d0916121c32b42a7805201d4589856884cf0aac15383e084cb106c3af4261879a099432282610cb1099613382650c7d0f36315863b04c618b2100c0750052080404d43b981ca2702047c4a91532133c251851301ee0b8c0478038875b03dc5768b5509950e7e0028b38870f009412d4385865a076a0a4c01d162a05241788b02811f044404741ff8abe14742b0418b83fe062a05ac029040a039405a872086df0ce45ce436b856a0d940924369856a0d9432a425b80ea0062125c1b3035610ca0b2c3750e7e13f2057c02b004e0fda052c205005204e40da866903fa162c296824b038a02945888165013a02b4057418d84b60d1a0adc33902b505660ac818d09c10d660cf805686a314d456b8457067f138c586432d82ea07645de804a8647001457a421385662e120b4c21302d10c861aa871906a1071e159866e80e72fd406b4017802e01cc0e3431f854e15cc0e64045816e011218cc17b00ad0c3618686150c36074c30f430d861a184c0ea8616861b07440ec861c85ff107c57542cb971210ca0b8c2f305ee24c2042c0850cae0c5c329408586520c643284081810a000c040416b82d605c400c42c3855205a20b9c03302e504c609882c2831306bc0c442c785662bda12ac1b704a90b0e13f80ec857b29c451083e714e5) (ReplayFast.packedGroup 6 0x5a60198165000e0164064841b1316007c3aa875305aa0f2c0a680570116128c53884af0af20a4a0b2c2d5004a00cc003836305e608a40b481711092141c0d3816482e305a416a803302e2080427e417186c600940198007034e01d4286888c82d3001c1b182f304520b5401981c105ca05a40b888490dee1be44b38b3316ae141c0d18983095627fc2068379158e151416e8337066a13d41c4856d07b60f54241845882e30b540198169170213f20b4c363004a00cc00381c10796016412b82b3031a06dc0d08bb90c5213dc0d386cb113e2124067c0750fd207341108168815f0d8c05985948067001c0e082e50796016401980c9003e06ac16980cf092100ce01982fd000e070401683cb00b20d8c17982d5015e05c431e81cf0b2a02cc41a83fb106105c600381c1015e0bcc14d82af06c60b9441680b310c22b1c5c78389060609b429f844b0a8102be00383e707660704172801f03560b4c119826d084e0e2420e8ac70dc500ce00381c105ca0f2c02c8033015e032400f81ab05a6033e045826d07122b1a057c033000e0ecc172836305e60abc0a5829b015e033c0b8817716820614423417797a206520b8c83d0dde1bc412f40cf90821bcc37a825e815f00cc5c0800705e60a6c15780cf015e01d42868878815f007c05781ec819f1c7442f871f04bd00ce02c803309b20322019c3b3000e0b941b182f3029600cc3b4867b0cfa097a019c00717020a42003c02d00b2001c17e817100660324417887306c6008405980c7107e033c42e813102fa0f2c0a4c1cf0b2904c607685f4819f008402c80c9018e20fc1d980b306c60df44be81890a06118c2678af502ee048a019c00702e20b540198a2312620c5424f8a1700da14344f04033800e05c417e82d5005a0d8c5ab84a7095212ec28a84cf15320d0c1a48337006624d450d80b301022e3c094830304c608ba019cb5709522a641a4850708f62e241df84330bea18c409882750506192c3238641044e0772003c2d505ca016400380c910e60d8c17983b3029620fc067803310b9033e172805901920ecc0a5883f00ea14344364033835a2e04219400785aa07dc5118025000e287c39780c105ca0f2c5ab8a210956128c29d84af098205240c28b410866080c115803312da03c45ba8061000a06e45d580ce806704e40c280750fd20e1c286803282932d5c25484cf14421cbc06089e1093e0c741928a17056e15e44b6400785ca0d7c275896d00ea03dc00f8b57167212ac25480070056134c267825b024604e45c080b113c2092c1be814883ef0b54060836305e62d5c283842309522a640fb82ef0e6628b44b9857914350bbe1b182f306922c6c5c483bd08660bbc1eb820112e10bbe32f85ff01c602344b583fb12c907de1798b2f05aa28a40fb8a19163601d428689e285ab00b411ac05900d508ce00d8ab90946129c25784bb06462a5a10ec2f501662d94108c001016611320fdc0b30a620bb20eec28b03f5073e48b81cd043a084406241a78382069c11980570056073a088c36301ee08d459781dd0966133c08841dd85ca03dc0ee823484670acc0d3823300ae12ac25484dd099e0e12169c4350a7d0a4e11a8a6c85230abc3b8868f0d22097e0d583ef00ad08a60788af316be2bfa0fbca2912de0ecc26241898866062422b81f7088a0f1a0f9c2f30a0d05de03687ec82bf0bcc0d68294829718dc57940fd85e6020e5d08b24805b020c02c802d01fa01a40a582f302be202c199835b02ee108c3d883a3084227fa0bbc0fd0c9d057e03480fd0ef5052e07e8069100503f604182e5009e0ecc034814b05e6057c5b1801f01fa1f720afc06902960bcc1d9808305ca013c3bb833306b6139c5bc8545089e114c22b877f0ee21dbc15f8bdb0525052e08d84d9091d03f635186a1083903e6172804f0766115c20340d396e6115c236408383e6046c02c80d3003e03e4034817705e6119c12f808303f207040a082e506e606d45ee815f09ee2d5c28384ab0946129c2a284af152e00ac00282d505a60e24181830504da100c35786ab0f62101415083390a120ed2041c11b00b2034c0f9817700d2007c233825f05e6070407c814106960b941e5842100ae2c5425584a3094e12a42a284af098212ec54c8a9700c200ac00282d505a60e241cb830304da1abc35584fd01062a843d882a106720d1c284814a81071aac357800500b20bf43d0808300fe08a419580fd0c7a0c1c325426d876609b212fc1f302360164069806904be06ac407425f892a015a0f9c11b00b2034c03482e502ee1f841d981f315420a843d341f380b2046c06984b500d21f6434687e102ee0bcc00f80f90f3a0bf406387a702022e2c17783550612125c06084330496097c58a822b06ea040c2388153076210dc220417782360164069801f02ed072601080c6835f02d418841ad835e072200bc1f3002d02a617c80a8826f007c3a6874f0839034e00e80c901a601a424687730ef60f9c33a81f903820b940278373026e2a840d6876907060ce456085630ee20e240af8b5c826f0f9c17981c105ca0f343b380c70ed204045ee83550ee211a41a88136818f0ecc17982e5009e0ce403880c709ca12fc28b8412835b1da419c873f0ee22b043bd401d835a00b407c8341003a0e94199835b05e62c6c14889b2874b2c6c4e94341803a)) (q (ReplayFast.packedGroup 6 0x46423782b31112015c25584a909e6133c52e836308ae1704576826b01de300208cc35f01ee057c04f81191469057e443822d10f104c6016801d03422e3c5bf813108de057c535413186062dfc1af80f7026208b425b887e8263290408c8130811f007404784fd005a05a440583e10ef505a600e802d02d205c453281818832027c446417189fa053c2108886829f29b444b835f01ee0466576853100ad023e0478234814b092c0d48770811f018c014801d005a01640b88169083202940a78139070e08c401581190302015c255808f09e611bc1598457180209aa0c0c2f316c222220a7c17102d20294031805903010296016814f0149060609c80290462046454f417780ae023c2374171803a018c0168169083205dc44380570272128c1c384af00562cec52e416994aa2e3a00ec059003a01aa071c363012d00760b8802d003a038c0b4814f86c62ccc17981f316ae025c2278b2f13060ef425589810356118426e8add130d038e00e8171005a05a4052888d108603c45ad815b0a2e224425784c117d600140b240a590862d6c0a78888803b05c41b18063005a00d45bf813301c602940c0801d1326025e1798422803b00941b181ab00ae12a454c818901e200740688af3016201b4178804b012e062c04c41898356015c25584dd08c22ccc0f9844f077a2b744cb4181971e0c0c0b880a5096e018c0718b7f06c6263c00e832508450296031817101c62dfc42386c7014a228a0adcbf9087a0daa052c1f916fe0bcc5ad851b06022dc4052829481c701d4071875d0ce6056a0b8c05900d605c45388b7f14bd05c6016806302d205c4098897f01e21d1c2aa84a9099e1d2c05289ed1692127a0bbc88714ba13ac4bf417182d2018c016813116fe262407885550952133c5a4841f06ea1cfc1eb41699702018a0adc025158e2e3c217839903ca091c111414388ae2cca088c5bd0416168a07ac15b087a057204fc08f00ad02061598b9280c70164031806b0222027c5bf894505fa250c4fc836301022cca04fc2fd12a2251c1b18b3305e602060f983bd0cbd018e02c806b05ee02cc01680f516fe018c55c83150a0e082425184a7095200140388375095e12ec2678a99010228140fa809f02860594534414396fe127c0b2874313e9027e5328a5d1302127c1b18b8913de0e8c13e406381ea2dfc17b80b305fa00b40a181310d7e22343608363013e11cc0b7806282872dfc098821d111103d617b80b3005a03d455c83150a0e082425184a900da001425784cf028628140b48165150105a61eb81650a1a299a0b2c47315ca2c141aa414394fa050c53140f585ee02cc17e802d02ca04c444586c911461b1c1b1813300c6027e07a82b508a62b8a031c47315ca16541aa809f00c615920b2c131043a22720a1c50d07ad04de0a18772805b00b43b7802d000e04dc43a414986ce081a0a2c0b30ecd04de1fc886c82630c9c443411190622dfc41a40f591222dfc45340db800e2012063c6e908d500b601680c7145a001c5198b7f1435031e3f0802d846a001c0168b5709522a645ad83f7142d00b60638a21000e036c0a0836316ae0bcc01684a912e203d449940db87ae036c0f983f6818f031c5bf80db028225ac50b836316ae0bcc01684a9125e03d654c82010595036e50b8b1b13bd031e0038a2506c62d5c1798a2f084612a424f8975153212240168b89126e0804219407b8fe62c6c3e440338a9a015a016c36301662ae417a80e70952133c54c81290246121c23d8349044e036c07a84f8803b03c421f84cd056d001e003801d091e00b400f82e8803b001c02c801d006600b417283cb009e031c0e0811102620224074833905fa0bcc2e981cf00f604dc0a281b50b7e05ec0c081c9105504de56089c880f7009c01a83fb00f504c601680070066031c0888059003a0bf41798131139200b4019800700b20074063811105fa0bcc0988149028a214c013813717aa06520a4c2f3000e00b44e483e7067e0c644294131804e070409c83cb00b22b1c5c782cf02620e8c0a2c92110a21c1c38284288263095c14780ed0b7e174c0c88527021a2772088c76b0cfe1a0c3e184250f35031e01680070066247c42789b3003604440638088822300b4003803300b200743db82fd02220e8c2194111923e0bd4427801b1366095c0d98131094e26b419584bb16a5022e01a82c88067001c02c801d006600b4172804f0116022419c811110b21dac56088511682061442b411185e600a40198007005a0b940bd801f05422c540a283b306ea10ac4e480f9830a09c4578408b827200a403a825b0056022c3b5850d10a5022e0bd8551152d00ce0168007109e016400e87b705ca013c4d983b30066022419c82f3003e03e4272843309fe2f6439f403380ea14344d640078066001c02c808b022203244a48b57062a128c0028bb4822300cc0458baf05fa001c0e0802d079601641b182d50222052401383630066001c1198507034e25441ba8bb109f90446016800701160bf40198baf05aa0d8c0e083cb00b204440a4c8370166052431e41118066001c0e082e5003e04445ab82330a0e0e344a2894d12a212ac25186e50dce0dd40d18ac7171e1514257854f07120e5c1848aff05ba0f5407783e906162552045c033000e0f2c02c82d502ca032400f841b131601d40b4850d0115) (ReplayFast.packedGroup 6 0x13f41b1809a808b03b402b84ab095213cc2678045008e0d8c4a580b30291011e159821315da252c077845716ee2772022ca45127e0d8c0598580808722a444c8883008620e2020c001003a00b40038041084201140238a77013e29fa023c00701c2015c25484cf15322bb407b8a6f05e62e22022c00702ee2912020c8a9008e2262019c001003a00b40038059016201041b18045009600cc45484fd08420b1c02b403380ea00941b180b100a6108402b8033095203bc267872515a6035c09481ef019e0234179804900ed014e1b1888305e60202025c001003a00b4003804b008e22a2025c363000200b42108057013e12a423784cf056604a2023c883045a2282022c001003a00b402c81cf055603b404740418162000400e802d000e0164020802500ea02dc05e875911321d6c0578a450566015c25484cf0252048407080ef019e1c941288223027a05840b581728083000400e802d000e01640e782ab01da04744a5400180f201cc00e802d000e0164000806b008201140718363004a001c4cc81ab08c2015c04f899b09522644267804701de261437f86fd004a2b1c01a824f0096059c1b6830b1329011e00386fd130a04945c78ac7006a0ab418483050096059c1588994808b001c016801d00e601e4000805900d601041b186d10d9e22a442580f102b622ac0228047111e160c0128ac7006a093c025816706da0c94197830b0c420dc43114047800e00744478007003a00b40398079000201640358041109622a4078815b115601143678025171e2b1c01a8309060a012c0898167053a0ac44524045800e212c45080fb0a2e014a020c02514ee2264057898d14c2155456380350956128c02584d300ba05d41b6873f003e27ec1be81468033001c3be4001803a01e40038073005a0164058800100d602dc00c804106ce0d8c53d8a770eb222644c6855501e212a453084cf171e2b1c0908305055a0e7c5394041817a02dc02480470162001c0228041011a021c02d84cd05da048c09480f1055a1bf4425899b05e62ccc03b844f0586126202dc007094a2b5c5ab805396b6212a020c0490082011c00385a701e2266442581ab00ae12a426785b1065a17fa022c899015e26340788032803301cc016805900d602dc000801d00f2001c18f8113042e086c14e82a300320d9c1b18a7b14c22e3c563830515ce076c1cd401981de012405880070246074c266808d094a04ac1798a770aaa2262000c05900d6001c00e80e100f2018c02c8115016200b400c8123000206e4024804504e609fc0cc404583720c32000c4cb095e1334252806100b60b8c000805311410066003801d00f2018c02c811500e600b40208049168201140e980190b4616940eb85a08033009400380e10162067c0c78019069a2e3c0198084808b009400380e101620ab409384cd094a011404a8b8f111e0edc02b40a794ee127c44c4079970201ce0398003803a00b4003807912962e7c4a98839123a06ac0014079803a03a40168059016601e4053814985fa23a2053c0e900d60ae40e782fd023a0bdc5fb823f01460d5c249840080f3016400e800701d2045403180e10b4d01ce00e802d000e01cc4a5895310720d8c0d5894b05fa0bcc24f840f0c6101ce039801d005a016403c80a700d502be53b81ab1131029e05982fd05ee15fc140827b04e609fc2cc858f0b22161c053858d060e14b4057814c814f09742ca84ef06ce0d8c2b7824880f30074039802d0166095c003805905fa0bdc2c982b500f2163412685910af6166c15481630b0a07642cb407983aa165a039c01d005a001c02c80b1039e01cc05386eb12961bb44a9883906c611840d5803312ae03bc1268ae701ba135403c80c508ba090c24e40a7800e00b400e80a7018601640e7807305fa0bdc023804100922afc0a48ad3029e0d9c1b1835506a629dc44c8a7b08ea028c20f80c514e60dd4121829e829f0bdc09541498186012417e8059003a00b40e780070dd2090c095836706c6100453d834f093504ae32580778c7a0744313407382562fdc03b8072823b0bf417b85d30bd2074402485ae814f0074016811d000e029c05980e105fa0bdc2ca411d803a00b40538059039e02cc17b811d04222d1a08ec00705ee29fc450849f02fa2802070c35f06c629ba053c0071296254c41c894f0356027a047c04903a50216003888e80c703c407b899080870d8c05982f501010076047801d00c600b402c80e100d6023c00e8063004a010c16282bb08e62cac572811d07ba029c555873b15be0262021c08f003a00b408c81c7008603ac2f6831706520c742f585f1017e17a2021c02d003a023c08c81c700c6010c0d081b70c5a0d9c1b1831d13fa226c24f8a78808701d40128139070e08c40158043008202142858151140e02641ce80bf07be0d4c0dc80ef00b612c425984a5099e04941b3836306b2226a042c08517322aac31c411988e62cac1aa851901562c72070c14f00d606dc0d08025158e2e3c01a8b7f08b610bc1cc83090262088c05e804b047609040708265093a05240e381191501053e0358ac7171e00d422d842f07320c245668223026311e41338354823304241f9862f08ae29d2047c08f046a04640988a65003a00b40c081708263007408c84fd005a06845bf814f06c60eb453e4119805a00740db81a10262)))) (q (q (q (ReplayFast.packedGroup 6 0x106000844f0f1e01040dc80670f7a0acc3f381b50e7e05f407489f680830004156878f0a460e5c1c48a03089e0ecc34d855907a61ffc2428309051a201a01fc001007e019441181ab121d00fe40181ab0ee900f619b833505f201f432f85f9067a03b4208866504ae09dc1bd83770502192427a864d051613b2019c05715161492018c0b50206054c5a0402d8aaa2e34136402b80362c2a00ec001123100665c482c116e500560d581b10f8d0036547800d03f2005417d801c802b2a3c1c98015007a00fc168802b060a2a8400c813107ba11dc0168254803304cc0fc8a8f152200ca005c8130fbe118440040038356000a003c2c507e617ca002c2b308ae09aa001c3eb0701000602280190062113c00280070002000c40a88050fc60bcc2aa84a309522a64020880d15422fcc3d94005800e0004001801f0016046c5eb80490f46011c40286b7083e0f9441981ab06f60ddc25184a70952010c25784bb15320cac1a3807f05b20cd419c8337000a01bc59c805f0a2206f42644049800e000c40a40478006001c3f140458096006400080690006001c40a800100d2001c00181f9008a0bcc24f86b50fc61f4c4088555083e128c2548375153201240278047067215741a3881708ae040c3f780b502a606ba027c2fd009e0ef433185fb065604b42cc404f8cbe0284195812d0b2d012600380010006012440680fb008d0066000806900060062025c003000e00c43fd40498006001c12c40478d6a1ecc3e980df01fe0a9a022c00301b500ce0198197001a004c1dc8b3e80870bd454d8aba805b04ec1d4402b888e0ff41fa8b2704322a3c01e800d002607e409983930aae11f40f183dd05860f3c05d802d08c9007627d812d1765000e018802b0ff200ac00e8003006201ea015c01d000600c401587d10fc2200c0d182f3162a203c1ba80448057007400f80030062010c547802b008a0dd402384470aae2b140dc80491752107c25584a305e614ec25787cb100e017c1f58ba680931f1c58d87da808f0fd41ff404582660e4c1c78a95074d010e00e80310086011c3ef4043803a00c402287de803b00c43b9800300621dec3b6837d0cea00043ba82f316e2141427f85030a762a6400e8a8f07261dbc0998a91007a0694594877f032e10b41e78777089e010606a819a803b00c43bc4003808200c400187f90d5a1ac400e880b0266203c09d8a8f07262c9c01e81e307ba0c1423b83a8803b007c07e8802800700c4020801f0002000c00e81ab1752128c25484af153201243f982f300861ff42298b2c80870e8422f816500861ea2024c01f003a2ea425184af095614ec0d5813303f2011c09d8a8f0726155c2168b27005600f40f183dd03720c1423b805f05b60ea434d8b210d71011e00f8ba909522a6425184af095614ec0d5800110020bcc023881308a60d8411b40478742117c0b287af008703bc00280d0803b1f6434680c10fbe2c9c09d839306120c1409883dd02a611dc52d838e8007007c00e8ba9094612a454c80030fea010c3f94003803a000409981f9008a2a3c1c98b27088e11f4006803d03c608641fa83fd079e000c2324045803e2ea42548a9909462004404804385e60d6c199819b06fe107a00ec7d900021f74171868d018204e402787db003a1e7401484150fbe2c9c223839308fa00cc05683f507fa078c23283ce8083000402080690ef5010601886750cee1dbc3b98779164e2a3c1c98013001a00f40f183dd07be0b0c00181530eea1dc41d782f308ae10ec14c80bf0efe0fac3324033805202d4001403180d20002016c0e51705000e09c81b517820712000c0070002000c42d8001000e000c3e28001000e000c4e882f313ae27644da849f083e26a41ba89cb030a0fec05889e503ea09c40738924800708d4000802d05e600c4019804116fe000c24f899e8083215c4d883ed083d00c600080308067009c000802d05e600cc0208b7f030a214c0bd8319083e12ac254837509e62a645788ac3076207d44dc850b08ae083c13789c5055a0462020c02702720bcc00088570e261c3c4e3801f063214345c784a7095201b405684bb153201044de8457068e0d2419c832b011201fc03a8922808307f40e24033800226c45bf89ac805b0004016403183062752016c9c316fe273200ec33306b60bcc0ff865d07762d8a001c853000301640358001003a00b40038031006601040018a7713320d8c078843f099a0572001c02d000e007400080310066108402082b300060094075805900ae12ac25484dd099e010c1b1898d14c203c401a81110242047c0db80b107f60af2021c00702ba050c4c64041948a038c4bd4033800e22a444c884b11060d8c07a403180020074016800700660104021802500ea0114210804714ee1d8c3b084fd06c6015c15984ab095213cc2678aed01de1c941a982450fd2094c1358269089e07d404c82eb00620e1c09e8139032604fc504826105fe189415d817f0475011e00380450842015c25584a909e6133c02382b3009203bc0868107024a0d8c5308ad10eb221f4045404980ea00940038725048a09ac134845703ea0264178835305d600c41c38139014e27ea023c007148a07cc1be8a3b14a60fec4f5404591522264441836308ae06a439a82b30a3e148427984d104d6122c5764043808610840228a7712a6) (ReplayFast.packedGroup 6 0xf0202bc00700161dbc00c804f07ce2cc43be4005800e000c051836300161dbc00c804f01da03ac056800500a70f9c3be40078006028c1b1800b0ede013c3bf82b507d6114c029800701da00140754053809e002c3bf876f000602ec051403386ea069439f876c801f03a406181450b010016005876f0032013c00180a315f62fec3b882450009002e027800b035606c43e380c10d1a049412587df01361f62005c003001601ac598805700c212a454c80030146013c179836303e610e400180a305e60d8c5ad865f0bfe00e417e808d00be2ff2005c00300d6013c00180a3003e002c11587db00aa12a454c800e8017000c051800b009e00cc2a5805308c21fca029c54b0ff900ce00180a3009e15542548a99095614ec0308461102e00cc3f886b300a62d6c1d18038801f0bcc23d400b80de003c598804f0006002c0514053809e000c05187d508c21f2a007c7df1022013c007853d095a1552007c04f07ce0ecc1e183750d5201bc029800301460184230881300e21ebc0858acf08ea0f5c126817d027206d406e81c3001e02ba038c0030146015c2548a9916b5014e0308057095614ec3f5804f16e62042027c0030146200c02788150ef604ec1b18b5703ce025c25587f905b20b743d885450076148c5ff838903720f6c2348ace809f203c09d854b0ff100c61ad812e80571d4402a400380ce000c03481248007019c00c80b500562a840338031009e01a4039808f00ce0be40018052809f019c1d08069026500c600f81ab011e019c1e583b307ce1b340188069157a113c06b8b8b154204d415f823c806304041aa8aa1011e019c15280bf04720a24087402b80ce00ac03481028057019c0158019017206ac0478339003e0bcc02a836f093e12a41b08a99068e115c038806903f2013c03780cf00a600c406b407180d20392015c067016a019c015806900e500ae04780670032008601082f500e206ac1b780550656129c25d802a817f042415280d88173019c05ac0690275023e033806901b50046008808e815f05640aa40398ed21e9c5ab84a9153212ac2a2867b0cfa040c3d787ab05e6141c01c8b3303ce10343d482d905ba0cd419b854b0a461ecc1c487b108c20ddc1de802d0a560f440df8575088502ae40481e91001028e05587c50ed6028c3de40ad8216117a055c0b90f7600ec54787c081471f0c05187bf05c20ecc02681eb1631028e3de868501721a0400f87b707ce2d5c36684ab0f7214ec3f887c10f6a1eec04dc5230722280a030c0111009006607a80ad171e02b405f80b50136048403080ab05e602bc1fd8185014601a409e8363003203dc0fe8b41018902fe05780ad16fe03d2030c0f5015a02bc03080bf158e0e4c05580b505e60a6c04d40bf819202d45bf80ae8177114c1b283eb06d217fc140866c80bf02fc14b404b80d6009c5688185008a2d34025835506a611d45e3846a80970434063403d80d62e040668b5709522a6412683a30262047c06f80d5017a012c02e80bb08c2285402d837502860114083847300be0ecc17e803d15f9041e5688355021a041c190817f17da05bc29383aa823f129c18084ab09ba14ec1be890307860f2408883b3089e114c04f8add023d04c609880cb093d04c603580df01aa02f402e846107ce285402d829500be0dd42398131085a0e541908045830e01120a3c31b017e199a000c00102d9050e000854281970004065414180021b6209fc0010db504f60008818827700043ca413380021e5a096c001121104ae00088f4824f000446e412580021e22090c0011045047e00088c2823b000445f4119800222ea08ac0011159044e00088ae82230004459410f800222d2082c001118d040e000878281ff000446440fd8002231207dc001119503de000881e81eb000441040f1800222da072c0010f190386000890481bf000447040db80021e3a06bc0010f15035600086d481a3000447140cf80021e1a05ec001116102ee00086d6817300043c240b78002234205ac001105102be0008824815b00043b240ab80022072053c0011199028600088bc813f0004460409b8002209a04ac00111bd023e00089108117000447c4089800223fa043c00111a50216000890681030004479407f8002236203ec001122501ee000879080f3000448a407780022352039c0010f0101be000879280c7000446d40618002206a02fc00111d5017600088ce80b7000447640598002246a029c0010f31014600088e6809f000433c404b80021b4a024c0ef1691010e17a8430800b06a400284f309e2147c29c838a806f0f8c0f88105006d00ce0d580328083000448540118002004401f806511e100fe3ed80118022010401f80650002012401383e70272208c0238185003e015c255853b09ba2a4c1ba8ac302ae23ec0fa804303be06e43ab824503390126032800107ce0ecc47280b91045010e00082b30085011e000890c80830004020890e808701a446b404180ca00463ba801107ce200a008c8030766004405c87ca80231fcc0008803007e1554255853b152620041bb8525081a0dd42a284dd094605041d9869b0d3e1a6434e878f06e6148c50183970082077c0f081b9037605d42a980ab008608940bc84d7008a201c22a84510fce12841738010808b10ec1d8404380021a6c34f878f020a043c3d580510ffd)) (q (ReplayFast.packedGroup 5 0x2c6c007400d80162cdc030800f001a0e8c00987e30f6600843d1401385e60014019804f0f3e00843d6400d80ce002c0038013036a04e40148bc1040a027404c800d002d004e0058029040a06d409c8b3708922d042c58007000a070c29b809900260d3416b87f6801f200c002880b0666019c0f380a28017002c01f800500561dec3bb876f0ee20ecc05283e70676003a015c00b007e0134029801f0056015400284ab094614ec5a287dd16e611ba015c01f00a6002c01f80050056202a005c007000a00c43bd87e11016200c40a84fd00160ccc0e580671596028c00f8b57048a0d7415984a90cba1d5c26787a103ea2bb4094820d01de02c403a8bcf160d00c60188037033e002c56a8480806f019c05181cb1596091400280370eee1dbc3ba877108ae2eb4159821f0a3d00de02b81cb15962bbc106825107be0e5401b8215000a155c1878acb0ae210ec003831280af007c03380a300aa12a454c8005100209e45e4880880630014030880d0fde1df4199801f0061014e210824b0fc1001e003806100a60bc40028057102a20343be81ab03d2028c033813280af001402b880b000e01843bd801f05e2020a02bc2fd07660bc4029829b000e0184002805f0eee1db419980d30ee2015c05180670031015e002877705c20d740a5805680bf014c1f382f10536001c0308005003e06ac01986cd162a1f345e8846e80af0e8c3b44053800e0bc400287dd0ede1f843f1803300c1013e00287dd05c21f841d9876f009a00145b187dc80670ccc17083b3009a007c58c8b4505be12b427f8055077e0b32007c067014500364428696800f003c00680a3000e002c17880050156152c3fa81e90fe5003e035800d80ce01bc072800d05f9002e0cf800b02761f8456a81a30fa1002e0cf81ab036227cc09240078ef204dc002c00b0eea015c02f800b0032013c00284570ee2003c57d87690006028c1b1805315e6146c1808033000e11fc2ff809316e2190c08b81470cd5017e00180a306c6014c02b865e80a70c94019c2f300160064027800508ae1dc40078afb0ed2113c00180a306c62bcc29084d10252048c15680ef00ae167432f800b003202340488285050e06442a98772801f000c051836300161d9c061814505ea0bf42ca40058006028c1b1800b003200143b380c3028a003c17a859f17fa16541758b9a800b002c3b78003014600141598771000e0d8c01940058006028c003836300161dbc00c804f00e2017c0028b3100a617fa038c00301460d8c0058767028a0bd4571405f800e000c0518363001600ce027876f00322bec3b48339068a147c29d805716621df41d983c50066) (ReplayFast.packedGroup 4 0x8c07483630be9008e0008019000600f402581b7026218ca007c0010006037c025810480170064003800905f22d62003c019000a001c5bf800e800f0014000834b0012006400182f9093e002c0c28027012a02dc5ab817b07ce0cfc58a8be1000d00260888005003203c45bf809f158e0e2400080030226032c1b18b570956108c0f3853b022a0b6408e849f005a2dcc05e81b902fa043a000c019000a00ac0008119066601a40f38112800300ac065800110660202000ca1516ae20cc25384a90002021428a84cf171e01a4181807f01660d8c18a8a050252079c599821301ce0cc4004833708161cf401183f080570044023800500532dfc0704021802e02da00fc127002f01a40024001800201f200ac3630085004e0fd8ab8801f038403b800301e220cc042400d80c603ec071804680170144001805c800f11bc0018086800b001c06d800500f6006409d8125035600ba003c00b0ef61dbc0028777001a1df41d983e705c200143bb8775000e0bcc2be8b62801b002c006803b151e1de2006c7730017019c007801f001a005402a84a9099e004c3e5849f000a1ffc051800b007203cc5a4400b8026028c007801f001a005402a84a9099e1f2c24f80610016093402485288027003c0068015003e001402a84a91532004c5e687cc8027))) (q (q (ReplayFast.packedGroup 3 0xbcc0f98b89001a00140a1820101110006003800101b5001e00080470002000e0148010800300240008003000e018a004c019000e028400d80b3002a03ec1b182f51572039c25384a90976133c54c8af50252048c1a4806d01de098c06e824d0111001e003800b025a001400c8001001228541ba804505f2001c0018127171e0bf41848363016603142ca400b800e0164003812b000e000400181270032004c00440078012001400c800100160be424f8003000e016c013818500822e3c20b8309018a28541218a86800f0064004800105f2127c50a8375157212a454c84a30982001c25384bb0152003c0d5800305fa) (ReplayFast.packedGroup 2 0x252000c2f300022f4458a400b83560082004c01f000f2d5c2548a99000e00040048141027e2f345ad812d00f200142bc80a680132d5c2548a99000e00041b182f303e62d6c24f8b8906ea00140128009001603e4068400b80022e0439f80fc801300040458b8101fd001e5ab84a91532007408d800106c6)) (q (ReplayFast.packedGroup 1 0x12000c0050002000c02340018032001c0048001000a01a458d805c8003001c004800b002e02dc179800500ee00d4000808716ae0cfc03183e7151e) (ReplayFast.packedGroup 0 0x100ca)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15505 : (runProg 6 (evenMask 217) (s15505,get4 s15505 0) p15505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h14 h34 h36 h38 h44 h72 h85 h88 h98 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u112 := (R u104 (R u102 (R u72 Z2052 72) 102) 104)
  have u120 := (R u104 (R u102 (R u72 Z2053 72) 102) 104)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s15505 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z6870 u4 4) u52 52) u110 110),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1347,Z7559,Z1347,Z1347⟩,(R u121 Z2944 121),(R (R Z5175 u14 14) u112 112)⟩,⟨⟨(R Z482 u14 14),(R (R Z6989 u70 70) u118 118),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1542,(R (R Z7850 u52 52) u118 118),Z1542,Z1542⟩,Z3265,(R Z5970 u4 4)⟩,⟨⟨Z754,(R Z7125 u118 118),Z754,Z754⟩,(R (R (R Z2169 u98 98) u108 108) u110 110),Z3635,Z6293⟩,⟨⟨Z1029,(R Z7365 u35 35),Z1029,Z1029⟩,Z2571,(R (R Z4914 u14 14) u112 112),(R Z6731 u4 4)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z6892 u35 35) u70 70),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u91 Z1390 91),(R (R (R Z7674 u52 52) u88 88) u110 110),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2981 121),(R Z5278 u112 112)⟩,⟨⟨(R u91 Z546 91),(R Z7029 u70 70),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1590 91),Z3341,(R Z6009 u4 4)⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z7191,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,(R u44 Z2236 44),Z3749,(R Z6385 u52 52)⟩,⟨⟨Z1106,(R Z7405 u110 110),Z1106,Z1106⟩,Z2675,(R Z5057 u14 14),(R (R Z6761 u4 4) u118 118)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z6921 u70 70),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u91 Z1429 91),(R (R Z7719 u52 52) u110 110),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z3102 u108 108),(R Z5618 u112 112)⟩,⟨⟨Z612,Z7051,Z612,Z612⟩,Z1651,Z3441,(R (R Z6068 u35 35) u70 70)⟩,⟨⟨Z883,Z7247,Z883,Z883⟩,(R Z2350 u38 38),Z3821,Z6530⟩,⟨⟨Z1158,Z7443,Z1158,Z1158⟩,(R Z2774 u38 38),(R (R Z5095 u14 14) u112 112),(R (R Z6789 u4 4) u52 52)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R Z6950 u35 35) u70 70),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1511,(R (R Z7785 u35 35) u110 110),Z1511,Z1511⟩,(R Z3207 u110 110),(R Z5799 u112 112)⟩,⟨⟨Z700,(R Z7083 u88 88),Z700,Z700⟩,(R u37 Z1972 37),Z3564,(R Z6186 u88 88)⟩,⟨⟨(R u91 Z964 91),(R Z7304 u118 118),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u44 Z2447 44),Z3861,(R Z6702 u118 118)⟩,⟨⟨(R Z1227 u8 8),(R (R Z7506 u88 88) u110 110),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R Z5131 u14 14) u112 112),(R (R (R Z6826 u4 4) u88 88) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6874 u4 4) u52 52),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1355,(R Z7564 u118 118),Z1355,Z1355⟩,(R u57 Z2949 57),(R Z5181 u14 14)⟩,⟨⟨Z488,(R (R Z7004 u35 35) u70 70),Z488,Z488⟩,Z1553,Z3277,(R Z5975 u4 4)⟩,⟨⟨Z764,(R (R Z7142 u35 35) u118 118),Z764,Z764⟩,Z2214,Z3661,(R Z6325 u110 110)⟩,⟨⟨(R Z1036 u88 88),(R (R Z7384 u52 52) u110 110),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2594,(R Z4959 u112 112),(R (R Z6736 u4 4) u88 88)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6899 u70 70),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z1397 27),(R (R Z7679 u88 88) u118 118),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u57 (R u27 Z3014 27) 57),(R Z5424 u112 112)⟩,⟨⟨(R u91 Z555 91),(R (R Z7034 u70 70) u118 118),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1597 91),Z3376,(R (R Z6016 u4 4) u52 52)⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z7212 u118 118),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,(R u44 (R u36 Z2240 36) 44),Z3763,(R Z6452 u88 88)⟩,⟨⟨Z1110,Z7409,Z1110,Z1110⟩,(R Z2695 u120 120),(R Z5073 u14 14),(R (R Z6770 u4 4) u35 35)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z6929 u70 70) u118 118),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1470,(R Z7723 u52 52),Z1470,Z1470⟩,(R u57 Z3118 57),(R Z5676 u120 120)⟩,⟨⟨(R Z616 u108 108),(R Z7059 u35 35),(R Z616 u108 108),(R Z616 u108 108)⟩,(R Z1658 u88 88),Z3465,(R (R Z6088 u52 52) u70 70)⟩,⟨⟨Z908,(R (R Z7280 u110 110) u118 118),Z908,Z908⟩,(R (R Z2355 u14 14) u38 38),Z3829,(R (R Z6579 u35 35) u110 110)⟩,⟨⟨(R u85 Z1189 85),(R (R Z7458 u35 35) u118 118),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R Z2779 u38 38),(R Z5099 u14 14),(R (R Z6797 u4 4) u35 35)⟩⟩,⟨⟨⟨(R u104 (R u72 Z397 72) 104),(R Z6958 u70 70),(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨(R Z1521 u14 14),(R (R Z7795 u35 35) u118 118),(R Z1521 u14 14),(R Z1521 u14 14)⟩,Z3211,(R Z5820 u112 112)⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z7091 u52 52),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,(R Z2086 u33 33),Z3579,Z6225⟩,⟨⟨(R u91 Z973 91),(R Z7332 u88 88),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u57 Z2490 57),Z3874,(R (R Z6715 u4 4) u70 70)⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R Z7519 u118 118),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2868,(R Z5139 u14 14),(R Z6834 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6879 u4 4) u52 52),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1379 91),(R (R Z7639 u52 52) u88 88),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u57 Z2953 57),(R Z5191 u14 14)⟩,⟨⟨Z501,(R (R Z7008 u35 35) u70 70),Z501,Z501⟩,(R u27 Z1565 27),Z3291,(R Z5987 u4 4)⟩,⟨⟨Z770,(R Z7161 u110 110),Z770,Z770⟩,(R u44 Z2224 44),Z3701,(R Z6335 u52 52)⟩,⟨⟨(R u85 Z1070 85),Z7390,(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2623,Z4993,(R Z6743 u4 4)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6908 u35 35) u70 70),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1403 27),(R (R Z7684 u52 52) u88 88),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u121 (R u91 Z3041 91) 121),(R Z5474 u112 112)⟩,⟨⟨Z565,Z7039,Z565,Z565⟩,Z1617,Z3384,(R (R Z6020 u4 4) u118 118)⟩,⟨⟨(R u72 Z817 72),(R (R Z7232 u88 88) u110 110),(R u72 Z817 72),(R u72 Z817 72)⟩,(R u44 Z2246 44),Z3789,(R (R Z6482 u88 88) u118 118)⟩,⟨⟨Z1114,(R (R Z7430 u52 52) u88 88),Z1114,Z1114⟩,(R (R Z2699 u100 100) u120 120),(R (R Z5081 u14 14) u112 112),(R (R Z6776 u4 4) u118 118)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z6935 u70 70),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1487 85),(R (R Z7727 u52 52) u118 118),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z3160,(R Z5725 u112 112)⟩,⟨⟨(R Z640 u14 14),(R Z7070 u88 88),(R Z640 u14 14),(R Z640 u14 14)⟩,(R (R (R Z1812 u97 97) u100 100) u103 103),Z3475,(R Z6096 u70 70)⟩,⟨⟨Z930,(R (R Z7287 u52 52) u118 118),Z930,Z930⟩,(R (R (R Z2429 u103 103) u109 109) u112 112),Z3837,(R Z6593 u35 35)⟩,⟨⟨Z1206,(R Z7477 u110 110),Z1206,Z1206⟩,Z2827,(R Z5104 u14 14),(R (R Z6803 u4 4) u118 118)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R (R Z6978 u52 52) u70 70) u88 88),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1527,(R (R (R Z7837 u52 52) u110 110) u118 118),Z1527,Z1527⟩,Z3240,(R Z5850 u112 112)⟩,⟨⟨Z726,(R (R Z7112 u88 88) u110 110),Z726,Z726⟩,Z2117,Z3602,Z6239⟩,⟨⟨(R u91 Z982 91),(R (R Z7339 u52 52) u88 88),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u121 Z2529 121),Z3880,(R (R Z6720 u4 4) u70 70)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7535 u35 35) u52 52),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u121 Z2930 121),(R Z5145 u14 14),(R Z6838 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z6886 u70 70),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z1385 91),(R (R Z7655 u35 35) u88 88),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 Z2976 121),Z5216⟩,⟨⟨Z509,(R (R Z7025 u70 70) u110 110),Z509,Z509⟩,(R u91 Z1580 91),(R (R Z3314 u112 112) u120 120),(R (R Z6005 u4 4) u110 110)⟩,⟨⟨Z775,(R (R Z7167 u52 52) u118 118),Z775,Z775⟩,(R u44 (R u36 Z2231 36) 44),Z3743,Z6341⟩,⟨⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z7395 u118 118),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,Z2639,Z5027,(R Z6747 u4 4)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6915 u70 70),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1424 91),(R (R Z7702 u35 35) u118 118),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z3093,(R Z5491 u112 112)⟩,⟨⟨Z596,(R Z7047 u110 110),Z596,Z596⟩,Z1635,Z3413,(R Z6026 u4 4)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z7237 u88 88),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 Z2285 37),Z3814,(R Z6492 u88 88)⟩,⟨⟨Z1148,(R Z7435 u35 35),Z1148,Z1148⟩,Z2758,(R Z5088 u14 14),(R Z6782 u4 4)⟩⟩,⟨⟨⟨Z300,(R (R Z6943 u70 70) u118 118),Z300,Z300⟩,⟨Z1501,(R Z7731 u118 118),Z1501,Z1501⟩,Z3180,(R Z5736 u112 112)⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z7077,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u37 Z1879 37),Z3545,(R Z6158 u118 118)⟩,⟨⟨Z934,Z7293,Z934,Z934⟩,(R (R Z2434 u103 103) u109 109),Z3854,(R Z6666 u110 110)⟩,⟨⟨Z1219,(R Z7486 u118 118),Z1219,Z1219⟩,Z2831,(R (R Z5111 u14 14) u120 120),(R (R (R Z6820 u4 4) u35 35) u88 88)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z6983 u35 35) u70 70),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1537,(R (R Z7841 u110 110) u118 118),Z1537,Z1537⟩,Z3257,(R Z5958 u4 4)⟩,⟨⟨Z738,(R Z7119 u35 35),Z738,Z738⟩,(R u34 Z2135 34),Z3615,(R Z6283 u118 118)⟩,⟨⟨(R (R Z1013 u4 4) u52 52),(R Z7350 u118 118),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,(R u34 Z2551 34),Z3884,(R (R (R Z6727 u4 4) u52 52) u70 70)⟩,⟨⟨Z1329,(R (R Z7554 u110 110) u118 118),Z1329,Z1329⟩,(R u121 Z2936 121),(R (R Z5161 u14 14) u120 120),(R (R (R Z6853 u4 4) u35 35) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z6871 u4 4) u110 110) u118 118),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1348,(R (R Z7561 u52 52) u118 118),Z1348,Z1348⟩,(R u121 Z2945 121),(R (R Z5176 u14 14) u112 112)⟩,⟨⟨(R Z484 u14 14),(R Z6990 u70 70),(R Z484 u14 14),(R Z484 u14 14)⟩,Z1543,Z3266,(R Z5971 u4 4)⟩,⟨⟨Z760,Z7127,Z760,Z760⟩,Z2170,Z3637,Z6295⟩,⟨⟨Z1030,(R (R Z7367 u35 35) u118 118),Z1030,Z1030⟩,Z2582,(R Z4930 u112 112),(R Z6732 u4 4)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z6895 u70 70) u110 110),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u91 Z1393 91),(R (R (R Z7675 u88 88) u110 110) u118 118),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2982 121),(R Z5295 u112 112)⟩,⟨⟨(R u91 Z548 91),(R (R (R Z7031 u52 52) u70 70) u118 118),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1591 91),Z3372,(R Z6011 u4 4)⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z7198 u52 52),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,(R u44 (R u36 Z2237 36) 44),Z3750,(R Z6387 u52 52)⟩,⟨⟨Z1107,Z7406,Z1107,Z1107⟩,Z2677,(R Z5058 u14 14),(R Z6762 u4 4)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z6923 u35 35) u70 70),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u91 Z1430 91),(R (R Z7720 u110 110) u118 118),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u57 Z3106 57),(R (R Z5634 u112 112) u120 120)⟩,⟨⟨(R Z613 u108 108),Z7052,(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1653 u88 88),Z3443,(R (R Z6078 u70 70) u110 110)⟩,⟨⟨Z896,(R (R Z7259 u35 35) u110 110),Z896,Z896⟩,(R (R Z2351 u14 14) u38 38),Z3823,Z6532⟩,⟨⟨(R u85 Z1186 85),(R (R Z7455 u35 35) u110 110),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R Z2776 u38 38),(R Z5096 u14 14),(R (R Z6790 u4 4) u118 118)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z6953 u70 70) u110 110),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1513,(R (R Z7787 u35 35) u52 52),Z1513,Z1513⟩,(R (R Z3208 u110 110) u118 118),(R Z5800 u112 112)⟩,⟨⟨Z703,Z7084,Z703,Z703⟩,(R u37 Z1973 37),Z3566,(R Z6197 u35 35)⟩,⟨⟨(R u91 Z967 91),Z7305,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u44 Z2448 44),Z3866,(R Z6704 u118 118)⟩,⟨⟨Z1254,(R Z7507 u88 88),Z1254,Z1254⟩,(R (R Z2858 u103 103) u117 117),(R Z5132 u14 14),(R (R Z6827 u4 4) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z6875 u4 4) u118 118),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1356,(R (R Z7634 u35 35) u88 88),Z1356,Z1356⟩,(R u57 Z2950 57),(R (R Z5187 u14 14) u120 120)⟩,⟨⟨Z497,(R (R (R Z7005 u35 35) u52 52) u70 70),Z497,Z497⟩,(R u27 Z1554 27),Z3278,(R (R Z5982 u4 4) u88 88)⟩,⟨⟨Z765,(R Z7144 u35 35),Z765,Z765⟩,(R Z2219 u108 108),Z3666,(R Z6327 u110 110)⟩,⟨⟨(R Z1037 u88 88),(R (R Z7385 u110 110) u118 118),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R Z2616 u52 52),Z4963,(R Z6737 u4 4)⟩⟩,⟨⟨⟨Z88,(R Z6902 u70 70),Z88,Z88⟩,⟨(R u27 Z1398 27),(R Z7681 u88 88),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u121 (R u91 Z3029 91) 121),(R Z5436 u112 112)⟩,⟨⟨(R u91 Z557 91),(R Z7036 u70 70),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1598 91),Z3378,(R (R Z6017 u4 4) u118 118)⟩,⟨⟨Z809,Z7213,Z809,Z809⟩,(R u44 (R u36 Z2241 36) 44),Z3776,(R (R Z6458 u35 35) u88 88)⟩,⟨⟨Z1111,(R Z7423 u88 88),Z1111,Z1111⟩,(R (R Z2696 u100 100) u120 120),(R Z5074 u14 14),(R (R Z6773 u4 4) u110 110)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z6930 u70 70),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u85 Z1475 85),(R Z7724 u118 118),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u121 Z3132 121),(R Z5718 u112 112)⟩,⟨⟨(R Z617 u108 108),(R Z7064 u52 52),(R Z617 u108 108),(R Z617 u108 108)⟩,(R u36 (R u34 Z1726 34) 36),Z3469,(R (R Z6092 u70 70) u118 118)⟩,⟨⟨Z911,(R Z7281 u110 110),Z911,Z911⟩,Z2382,Z3830,(R (R Z6580 u35 35) u110 110)⟩,⟨⟨(R u85 Z1190 85),(R Z7459 u35 35),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2806,(R Z5100 u14 14),(R (R Z6800 u4 4) u110 110)⟩⟩,⟨⟨⟨(R (R u72 (R Z400 u70 70) 72) u88 88),(R (R Z6971 u70 70) u88 88),(R (R u72 (R Z400 u70 70) 72) u88 88),(R (R u72 (R Z400 u70 70) 72) u88 88)⟩,⟨(R Z1524 u14 14),(R (R Z7833 u52 52) u110 110),(R Z1524 u14 14),(R Z1524 u14 14)⟩,Z3232,(R (R Z5847 u112 112) u120 120)⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z7093,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,(R u121 Z2093 121),Z3589,Z6226⟩,⟨⟨(R u91 Z977 91),(R (R Z7334 u35 35) u88 88),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u57 Z2493 57),Z3875,(R (R Z6716 u4 4) u70 70)⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),Z7520,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2874,(R Z5140 u14 14),(R (R Z6835 u4 4) u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6880 u4 4) u52 52),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1380 91),(R (R Z7640 u88 88) u118 118),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u121 Z2973 121),Z5194⟩,⟨⟨Z504,(R (R Z7022 u70 70) u110 110),Z504,Z504⟩,(R u27 Z1566 27),Z3297,(R (R Z5993 u4 4) u35 35)⟩,⟨⟨Z771,(R Z7163 u52 52),Z771,Z771⟩,(R u44 (R u36 Z2225 36) 44),Z3706,(R Z6336 u52 52)⟩,⟨⟨(R u85 Z1073 85),(R (R Z7392 u52 52) u118 118),(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z2626,Z5003,(R (R Z6744 u4 4) u52 52)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6911 u70 70) u110 110),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1421 91),(R (R Z7685 u88 88) u118 118),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z3052,(R Z5477 u120 120)⟩,⟨⟨(R u44 Z578 44),(R Z7041 u88 88),(R u44 Z578 44),(R u44 Z578 44)⟩,Z1620,Z3386,(R Z6021 u4 4)⟩,⟨⟨(R u72 Z820 72),(R (R Z7234 u52 52) u88 88),(R u72 Z820 72),(R u72 Z820 72)⟩,(R u37 Z2278 37),Z3810,(R (R Z6484 u88 88) u118 118)⟩,⟨⟨Z1115,(R (R Z7431 u88 88) u118 118),Z1115,Z1115⟩,(R u37 Z2703 37),(R (R Z5084 u14 14) u120 120),(R Z6777 u4 4)⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R (R Z6937 u35 35) u70 70),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u85 Z1493 85),(R Z7728 u52 52),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z3172,Z5729⟩,⟨⟨(R Z643 u14 14),Z7071,(R Z643 u14 14),(R Z643 u14 14)⟩,(R (R (R Z1813 u97 97) u100 100) u103 103),Z3495,Z6113⟩,⟨⟨Z931,(R Z7290 u118 118),Z931,Z931⟩,(R (R (R Z2430 u103 103) u109 109) u112 112),Z3839,(R (R Z6662 u110 110) u118 118)⟩,⟨⟨Z1208,(R Z7480 u118 118),Z1208,Z1208⟩,Z2828,(R Z5106 u14 14),(R Z6804 u4 4)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R (R Z6979 u70 70) u88 88) u118 118),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1529,(R (R Z7838 u52 52) u110 110),Z1529,Z1529⟩,Z3245,Z5946⟩,⟨⟨Z728,(R Z7113 u88 88),Z728,Z728⟩,(R u44 (R u34 Z2128 34) 44),Z3603,Z6249⟩,⟨⟨Z985,(R (R Z7340 u88 88) u118 118),Z985,Z985⟩,(R (R Z2537 u97 97) u117 117),Z3881,(R (R (R Z6722 u4 4) u35 35) u70 70)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7536 u35 35) u118 118),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u121 Z2931 121),(R Z5146 u14 14),(R (R (R Z6850 u4 4) u35 35) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6887 u70 70),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1387 91),(R (R (R Z7657 u35 35) u88 88) u118 118),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2978 121),Z5224⟩,⟨⟨Z510,(R (R Z7026 u70 70) u110 110),Z510,Z510⟩,(R u91 Z1584 91),(R (R Z3315 u112 112) u120 120),(R (R Z6006 u4 4) u110 110)⟩,⟨⟨Z777,(R Z7171 u118 118),Z777,Z777⟩,(R u44 (R u36 Z2232 36) 44),Z3745,(R Z6354 u88 88)⟩,⟨⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z7397,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,Z2642,Z5028,(R Z6749 u4 4)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6917 u70 70),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1425 91),(R Z7703 u35 35),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z3096,(R Z5492 u112 112)⟩,⟨⟨Z603,Z7048,Z603,Z603⟩,Z1636,Z3415,(R Z6048 u70 70)⟩,⟨⟨(R u65 Z866 65),(R Z7239 u35 35),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u37 Z2291 37),Z3816,(R Z6522 u118 118)⟩,⟨⟨Z1155,Z7439,Z1155,Z1155⟩,Z2760,(R Z5090 u14 14),(R (R Z6784 u4 4) u35 35)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z6944 u70 70),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1504,Z7732,Z1504,Z1504⟩,Z3181,(R Z5789 u112 112)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z7078 u52 52),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R u37 Z1880 37),Z3546,(R Z6160 u118 118)⟩,⟨⟨Z935,(R Z7295 u88 88),Z935,Z935⟩,(R u44 Z2436 44),Z3858,(R Z6668 u110 110)⟩,⟨⟨(R Z1222 u8 8),(R Z7487 u118 118),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2832,(R Z5112 u14 14),(R (R (R Z6823 u4 4) u88 88) u110 110)⟩⟩,⟨⟨⟨Z455,(R (R Z6986 u70 70) u110 110),Z455,Z455⟩,⟨Z1538,(R Z7842 u110 110),Z1538,Z1538⟩,Z3259,(R Z5965 u4 4)⟩,⟨⟨Z739,(R Z7122 u110 110),Z739,Z739⟩,(R (R (R Z2164 u98 98) u108 108) u110 110),Z3616,Z6285⟩,⟨⟨Z1018,Z7351,Z1018,Z1018⟩,(R u34 Z2558 34),Z3886,(R (R (R Z6728 u4 4) u70 70) u118 118)⟩,⟨⟨Z1330,(R Z7555 u110 110),Z1330,Z1330⟩,(R u121 Z2937 121),(R Z5163 u14 14),(R (R Z6854 u4 4) u35 35)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6872 u4 4) u110 110),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1350,(R Z7562 u52 52),Z1350,Z1350⟩,Z2946,(R (R Z5177 u14 14) u112 112)⟩,⟨⟨(R Z485 u14 14),(R Z6991 u70 70),(R Z485 u14 14),(R Z485 u14 14)⟩,Z1549,Z3268,(R Z5972 u4 4)⟩,⟨⟨Z761,(R (R Z7139 u35 35) u110 110),Z761,Z761⟩,Z2207,Z3639,Z6305⟩,⟨⟨Z1031,(R Z7368 u35 35),Z1031,Z1031⟩,(R Z2591 u98 98),Z4943,(R Z6733 u4 4)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6897 u52 52) u70 70),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1394,(R (R Z7676 u88 88) u110 110),Z1394,Z1394⟩,(R u57 (R u27 Z3003 27) 57),(R Z5320 u112 112)⟩,⟨⟨(R u91 Z550 91),(R (R Z7032 u52 52) u70 70),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1592 91),Z3373,(R (R Z6013 u4 4) u52 52)⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z7200,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,(R u44 (R u36 Z2238 36) 44),Z3756,Z6393⟩,⟨⟨Z1108,(R Z7407 u52 52),Z1108,Z1108⟩,Z2682,(R Z5062 u14 14),(R Z6764 u4 4)⟩⟩,⟨⟨⟨Z175,(R (R Z6926 u70 70) u110 110),Z175,Z175⟩,⟨Z1447,(R Z7721 u110 110),Z1447,Z1447⟩,(R u57 Z3110 57),(R Z5636 u112 112)⟩,⟨⟨(R Z614 u108 108),Z7054,(R Z614 u108 108),(R Z614 u108 108)⟩,(R Z1656 u88 88),Z3446,(R (R Z6080 u70 70) u110 110)⟩,⟨⟨Z898,(R (R Z7262 u35 35) u118 118),Z898,Z898⟩,(R (R Z2353 u14 14) u38 38),Z3824,(R (R Z6577 u35 35) u110 110)⟩,⟨⟨(R u85 Z1187 85),(R Z7456 u35 35),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R Z2777 u38 38),(R Z5097 u14 14),(R Z6791 u4 4)⟩⟩,⟨⟨⟨(R u104 (R u72 Z386 72) 104),(R (R Z6955 u52 52) u70 70),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1515,(R (R Z7788 u35 35) u118 118),Z1515,Z1515⟩,(R (R Z3209 u110 110) u118 118),(R Z5812 u120 120)⟩,⟨⟨Z709,(R Z7089 u110 110),Z709,Z709⟩,(R u37 Z1974 37),Z3575,(R Z6222 u118 118)⟩,⟨⟨(R u91 Z970 91),(R Z7308 u88 88),(R u91 Z970 91),(R u91 Z970 91)⟩,Z2451,Z3868,(R (R Z6713 u4 4) u70 70)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7509 u88 88) u118 118),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2861,(R (R Z5134 u14 14) u120 120),(R (R Z6828 u4 4) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6876 u4 4),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1357,(R (R Z7637 u88 88) u110 110),Z1357,Z1357⟩,(R u57 Z2951 57),(R (R Z5188 u14 14) u120 120)⟩,⟨⟨Z498,(R (R (R Z7006 u35 35) u70 70) u118 118),Z498,Z498⟩,(R u27 Z1559 27),Z3279,(R (R Z5984 u4 4) u88 88)⟩,⟨⟨Z766,(R (R Z7159 u52 52) u110 110),Z766,Z766⟩,(R Z2220 u108 108),Z3668,(R Z6333 u52 52)⟩,⟨⟨(R Z1040 u88 88),(R Z7386 u110 110),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R (R Z2618 u35 35) u52 52),Z4970,(R (R Z6739 u4 4) u35 35)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6903 u70 70),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1399 27),(R (R (R Z7682 u52 52) u88 88) u118 118),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u121 (R u91 Z3038 91) 121),(R Z5457 u112 112)⟩,⟨⟨(R u91 Z558 91),Z7037,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1606,Z3380,(R (R Z6018 u4 4) u118 118)⟩,⟨⟨(R u72 Z814 72),(R Z7227 u88 88),(R u72 Z814 72),(R u72 Z814 72)⟩,(R u44 Z2242 44),Z3780,(R (R Z6470 u88 88) u110 110)⟩,⟨⟨Z1112,(R (R Z7425 u35 35) u88 88),Z1112,Z1112⟩,(R Z2697 u100 100),(R Z5077 u14 14),(R Z6774 u4 4)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6932 u70 70),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1481 85),Z7725,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u121 Z3144 121),(R Z5721 u120 120)⟩,⟨⟨Z618,(R Z7065 u118 118),Z618,Z618⟩,(R (R u34 (R Z1737 u33 33) 34) u38 38),Z3470,(R Z6093 u70 70)⟩,⟨⟨Z914,(R Z7284 u118 118),Z914,Z914⟩,Z2404,Z3833,(R (R Z6585 u35 35) u52 52)⟩,⟨⟨(R Z1199 u88 88),(R (R Z7475 u52 52) u110 110),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2811,(R Z5101 u14 14),(R Z6801 u4 4)⟩⟩,⟨⟨⟨Z406,(R (R (R Z6973 u35 35) u70 70) u88 88),Z406,Z406⟩,⟨(R Z1525 u14 14),(R (R Z7834 u110 110) u118 118),(R Z1525 u14 14),(R Z1525 u14 14)⟩,Z3233,(R (R Z5848 u112 112) u120 120)⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z7094,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,(R u121 Z2106 121),Z3593,Z6228⟩,⟨⟨(R u91 Z979 91),(R (R Z7337 u88 88) u110 110),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u121 Z2516 121),Z3876,(R (R Z6717 u4 4) u70 70)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7533 u35 35) u110 110),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R (R Z2884 u40 40) u52 52),(R (R Z5141 u14 14) u112 112),(R (R Z6836 u4 4) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6881 u4 4) u118 118),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1381 91),(R Z7642 u88 88),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u121 Z2974 121),Z5197⟩,⟨⟨Z506,(R (R (R Z7023 u52 52) u70 70) u110 110),Z506,Z506⟩,(R u27 Z1571 27),Z3303,(R (R Z5995 u4 4) u35 35)⟩,⟨⟨Z772,(R Z7164 u118 118),Z772,Z772⟩,(R u44 Z2227 44),Z3727,(R Z6338 u118 118)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R Z7393 u52 52),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2627,(R Z5022 u112 112),(R (R Z6745 u4 4) u118 118)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6913 u52 52) u70 70),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1422 91),(R (R Z7699 u35 35) u110 110),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z3074 u52 52),Z5478⟩,⟨⟨Z592,Z7042,Z592,Z592⟩,Z1626,Z3388,(R Z6022 u4 4)⟩,⟨⟨(R Z826 u112 112),(R (R Z7235 u88 88) u118 118),(R Z826 u112 112),(R Z826 u112 112)⟩,(R u37 Z2281 37),Z3811,(R Z6485 u88 88)⟩,⟨⟨(R u85 Z1126 85),(R Z7432 u88 88),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u37 Z2712 37),(R Z5085 u14 14),(R Z6779 u4 4)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z6940 u70 70) u110 110),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1496,(R Z7729 u52 52),Z1496,Z1496⟩,Z3173,(R (R Z5734 u112 112) u120 120)⟩,⟨⟨(R Z665 u69 69),(R Z7073 u35 35),(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R (R Z1814 u97 97) u100 100) u103 103),Z3496,Z6114⟩,⟨⟨Z932,(R Z7291 u118 118),Z932,Z932⟩,(R (R (R Z2432 u103 103) u109 109) u112 112),Z3840,(R (R Z6664 u110 110) u118 118)⟩,⟨⟨Z1210,(R (R Z7483 u52 52) u118 118),Z1210,Z1210⟩,Z2829,(R (R Z5108 u14 14) u112 112),(R Z6805 u4 4)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z6980 u70 70) u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1534,(R (R Z7839 u52 52) u110 110),Z1534,Z1534⟩,Z3247,(R (R Z5954 u4 4) u70 70)⟩,⟨⟨Z732,(R (R Z7115 u88 88) u118 118),Z732,Z732⟩,(R u44 Z2130 44),Z3613,Z6251⟩,⟨⟨Z989,(R Z7341 u88 88),Z989,Z989⟩,Z2541,Z3882,(R (R (R Z6725 u4 4) u70 70) u110 110)⟩,⟨⟨Z1307,(R Z7538 u35 35),Z1307,Z1307⟩,(R u121 Z2933 121),(R (R Z5158 u14 14) u112 112),(R (R Z6851 u4 4) u35 35)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6889 u70 70) u88 88),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1388 91),(R (R Z7659 u35 35) u88 88),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 Z2979 121),(R Z5231 u120 120)⟩,⟨⟨(R u91 Z541 91),(R (R Z7027 u52 52) u70 70),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1585 91),(R (R Z3316 u112 112) u120 120),(R (R Z6007 u4 4) u110 110)⟩,⟨⟨Z784,Z7186,Z784,Z784⟩,(R u44 (R u36 Z2234 36) 44),Z3746,Z6357⟩,⟨⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z7399 u88 88),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,Z2644,(R (R Z5038 u112 112) u120 120),(R (R Z6752 u4 4) u88 88)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6918 u70 70),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1426 91),(R Z7704 u35 35),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z3100,(R Z5552 u112 112)⟩,⟨⟨Z605,(R Z7049 u52 52),Z605,Z605⟩,Z1642,Z3417,(R (R Z6054 u70 70) u88 88)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z7245 u118 118),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z2332,Z3817,(R Z6524 u118 118)⟩,⟨⟨Z1156,(R Z7440 u52 52),Z1156,Z1156⟩,Z2764,(R Z5091 u14 14),(R (R Z6787 u4 4) u110 110)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z6947 u70 70) u88 88),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1507,(R (R Z7782 u35 35) u110 110),Z1507,Z1507⟩,Z3188,Z5793⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z7079 u118 118),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R u37 Z1885 37),Z3550,Z6177⟩,⟨⟨(R u27 Z945 27),(R Z7298 u35 35),(R u27 Z945 27),(R u27 Z945 27)⟩,Z2439,Z3859,Z6681⟩,⟨⟨(R Z1224 u8 8),(R Z7501 u88 88),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R (R (R Z2853 u103 103) u117 117) u120 120),(R Z5113 u14 14),(R (R Z6824 u4 4) u88 88)⟩⟩,⟨⟨⟨Z459,(R Z6987 u70 70),Z459,Z459⟩,⟨Z1539,(R (R Z7843 u52 52) u118 118),Z1539,Z1539⟩,Z3260,(R Z5967 u4 4)⟩,⟨⟨Z747,Z7123,Z747,Z747⟩,(R (R (R Z2165 u98 98) u108 108) u110 110),Z3620,Z6286⟩,⟨⟨Z1019,Z7352,Z1019,Z1019⟩,(R u34 Z2560 34),(R Z4605 u120 120),(R (R Z6729 u4 4) u70 70)⟩,⟨⟨Z1344,(R Z7556 u110 110),Z1344,Z1344⟩,(R u121 Z2940 121),(R (R Z5172 u14 14) u112 112),(R (R Z6855 u4 4) u35 35)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6873 u4 4) u110 110),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1354,(R Z7563 u52 52),Z1354,Z1354⟩,(R u57 Z2947 57),(R (R Z5179 u14 14) u120 120)⟩,⟨⟨Z486,(R (R (R Z7003 u35 35) u70 70) u110 110),Z486,Z486⟩,Z1552,Z3275,(R Z5973 u4 4)⟩,⟨⟨Z763,(R Z7140 u35 35),Z763,Z763⟩,Z2211,Z3641,Z6307⟩,⟨⟨Z1035,(R Z7369 u35 35),Z1035,Z1035⟩,(R (R Z2592 u98 98) u118 118),Z4957,(R Z6734 u4 4)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6898 u70 70) u118 118),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z1395 27),(R (R Z7677 u88 88) u110 110),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u57 (R u27 Z3012 27) 57),(R Z5383 u112 112)⟩,⟨⟨(R u91 Z554 91),(R (R Z7033 u52 52) u70 70),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1596 91),Z3375,(R (R Z6015 u4 4) u52 52)⟩,⟨⟨(R Z802 u8 8),(R Z7203 u88 88),(R Z802 u8 8),(R Z802 u8 8)⟩,(R u44 Z2239 44),Z3757,(R Z6450 u88 88)⟩,⟨⟨Z1109,(R Z7408 u118 118),Z1109,Z1109⟩,(R (R Z2694 u100 100) u120 120),(R (R Z5066 u14 14) u112 112),(R (R Z6767 u4 4) u88 88)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z6928 u52 52) u70 70),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1469 u21 21),(R Z7722 u110 110),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u57 Z3112 57),(R Z5673 u112 112)⟩,⟨⟨(R Z615 u108 108),(R Z7056 u88 88),(R Z615 u108 108),(R Z615 u108 108)⟩,(R Z1657 u88 88),Z3463,(R (R Z6086 u52 52) u70 70)⟩,⟨⟨Z906,(R (R Z7279 u52 52) u110 110),Z906,Z906⟩,(R (R Z2354 u14 14) u38 38),Z3825,(R (R Z6578 u35 35) u110 110)⟩,⟨⟨(R u85 Z1188 85),(R (R Z7457 u35 35) u52 52),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R Z2778 u38 38),(R (R Z5098 u14 14) u120 120),(R (R Z6794 u4 4) u88 88)⟩⟩,⟨⟨⟨(R u104 (R u72 Z388 72) 104),(R (R Z6956 u70 70) u118 118),(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨Z1518,(R (R Z7793 u35 35) u52 52),Z1518,Z1518⟩,(R (R Z3210 u110 110) u118 118),(R (R Z5819 u112 112) u120 120)⟩,⟨⟨(R Z718 u70 70),Z7090,(R Z718 u70 70),(R Z718 u70 70)⟩,Z2064,Z3577,(R Z6224 u118 118)⟩,⟨⟨(R u91 Z971 91),(R Z7317 u118 118),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 Z2454 44),Z3873,(R (R Z6714 u4 4) u70 70)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z7510 u88 88),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2863,(R Z5135 u14 14),(R (R Z6833 u4 4) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z6878 u4 4) u52 52) u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1377 27),(R Z7638 u88 88),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u57 Z2952 57),(R Z5190 u14 14)⟩,⟨⟨Z499,(R (R Z7007 u35 35) u70 70),Z499,Z499⟩,(R u27 Z1564 27),Z3282,(R Z5985 u4 4)⟩,⟨⟨Z768,(R (R Z7160 u110 110) u118 118),Z768,Z768⟩,(R Z2221 u108 108),Z3670,(R Z6334 u52 52)⟩,⟨⟨(R u85 Z1069 85),(R Z7388 u52 52),(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z2621,Z4982,(R (R Z6742 u4 4) u110 110)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6905 u70 70) u88 88),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1401 27),(R (R Z7683 u52 52) u88 88),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u121 (R u91 Z3040 91) 121),Z5462⟩,⟨⟨Z560,Z7038,Z560,Z560⟩,Z1608,Z3382,(R (R Z6019 u4 4) u118 118)⟩,⟨⟨Z815,(R (R Z7229 u35 35) u88 88),Z815,Z815⟩,(R u44 (R u36 Z2243 36) 44),Z3786,(R (R Z6472 u88 88) u110 110)⟩,⟨⟨Z1113,(R (R Z7428 u88 88) u110 110),Z1113,Z1113⟩,(R (R Z2698 u100 100) u120 120),(R Z5079 u14 14),(R (R Z6775 u4 4) u52 52)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z6934 u70 70) u88 88),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1482 85),Z7726,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z3158,Z5722⟩,⟨⟨(R Z639 u14 14),Z7068,(R Z639 u14 14),(R Z639 u14 14)⟩,Z1811,Z3472,(R Z6094 u70 70)⟩,⟨⟨Z920,Z7285,Z920,Z920⟩,Z2427,Z3835,(R (R Z6587 u35 35) u52 52)⟩,⟨⟨Z1205,(R (R Z7476 u110 110) u118 118),Z1205,Z1205⟩,Z2815,(R Z5103 u14 14),(R (R Z6802 u4 4) u52 52)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R (R Z6976 u70 70) u88 88) u110 110),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1526 u14 14),(R Z7835 u110 110),(R Z1526 u14 14),(R Z1526 u14 14)⟩,Z3234,(R (R Z5849 u112 112) u120 120)⟩,⟨⟨Z724,(R Z7107 u88 88),Z724,Z724⟩,(R (R Z2112 u97 97) u109 109),Z3596,Z6237⟩,⟨⟨(R u91 Z980 91),(R Z7338 u88 88),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u121 Z2523 121),Z3879,(R (R (R Z6719 u4 4) u70 70) u88 88)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z7534 u35 35),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u57 Z2929 57),(R (R Z5144 u14 14) u120 120),(R Z6837 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6883 u4 4),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1383 91),(R (R (R Z7654 u35 35) u88 88) u110 110),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u121 Z2975 121),(R Z5204 u120 120)⟩,⟨⟨Z507,(R (R (R Z7024 u70 70) u110 110) u118 118),Z507,Z507⟩,(R u27 Z1572 27),(R (R Z3311 u112 112) u120 120),(R (R Z5996 u4 4) u35 35)⟩,⟨⟨Z774,Z7165,Z774,Z774⟩,(R u44 (R u36 Z2228 36) 44),Z3742,(R Z6340 u118 118)⟩,⟨⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z7394 u52 52),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,Z2630,(R Z5025 u120 120),(R Z6746 u4 4)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6914 u70 70) u118 118),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1423 91),(R Z7700 u35 35),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z3089,(R Z5488 u112 112)⟩,⟨⟨Z593,(R Z7044 u35 35),Z593,Z593⟩,Z1628,Z3390,(R Z6023 u4 4)⟩,⟨⟨(R u65 Z859 65),(R Z7236 u88 88),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u37 Z2284 37),Z3813,(R Z6490 u88 88)⟩,⟨⟨(R (R (R Z1147 u70 70) u88 88) u118 118),(R Z7433 u88 88),(R (R (R Z1147 u70 70) u88 88) u118 118),(R (R (R Z1147 u70 70) u88 88) u118 118)⟩,(R u37 Z2714 37),(R Z5086 u14 14),(R (R Z6781 u4 4) u88 88)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),(R (R Z6942 u52 52) u70 70),(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1500,(R Z7730 u118 118),Z1500,Z1500⟩,Z3178,(R Z5735 u112 112)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z7076 u110 110),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R (R Z1817 u97 97) u103 103),Z3508,Z6115⟩,⟨⟨Z933,Z7292,Z933,Z933⟩,(R (R Z2433 u103 103) u112 112),Z3841,(R Z6665 u110 110)⟩,⟨⟨Z1212,(R Z7484 u52 52),Z1212,Z1212⟩,Z2830,(R Z5109 u14 14),(R (R Z6818 u4 4) u88 88)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z6981 u70 70) u88 88),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1536,(R (R Z7840 u110 110) u118 118),Z1536,Z1536⟩,Z3251,(R (R Z5956 u4 4) u70 70)⟩,⟨⟨Z733,(R Z7117 u88 88),Z733,Z733⟩,(R u44 (R u34 Z2132 34) 44),Z3614,(R Z6281 u118 118)⟩,⟨⟨Z1000,(R Z7342 u88 88),Z1000,Z1000⟩,(R u34 Z2547 34),Z3883,(R (R Z6726 u4 4) u70 70)⟩,⟨⟨Z1324,(R (R Z7553 u52 52) u110 110),Z1324,Z1324⟩,(R u121 Z2934 121),(R Z5159 u14 14),(R (R (R Z6852 u4 4) u35 35) u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z6890 u70 70),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u91 Z1389 91),(R (R Z7673 u88 88) u110 110),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u121 Z2980 121),(R Z5264 u120 120)⟩,⟨⟨(R u91 Z544 91),(R (R Z7028 u70 70) u118 118),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1586 91),Z3317,(R (R Z6008 u4 4) u110 110)⟩,⟨⟨Z796,(R Z7190 u88 88),Z796,Z796⟩,(R u44 Z2235 44),Z3747,Z6359⟩,⟨⟨Z1095,(R Z7402 u35 35),Z1095,Z1095⟩,Z2646,(R Z5040 u112 112),(R Z6759 u4 4)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6920 u70 70) u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1428 91),(R Z7718 u110 110),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z3101 u108 108),(R Z5601 u112 112)⟩,⟨⟨Z608,(R Z7050 u118 118),Z608,Z608⟩,Z1648,Z3420,(R (R Z6066 u35 35) u70 70)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z7246,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z2341,Z3820,Z6525⟩,⟨⟨Z1157,(R Z7441 u118 118),Z1157,Z1157⟩,Z2771,(R Z5093 u14 14),(R Z6788 u4 4)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z6948 u70 70),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1509,(R (R (R Z7784 u35 35) u110 110) u118 118),Z1509,Z1509⟩,Z3197,(R (R Z5798 u112 112) u120 120)⟩,⟨⟨Z698,Z7080,Z698,Z698⟩,(R (R u37 (R Z1888 u33 33) 37) u38 38),Z3551,Z6179⟩,⟨⟨(R u27 Z954 27),(R Z7303 u52 52),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u44 Z2442 44),Z3860,(R Z6701 u118 118)⟩,⟨⟨(R Z1225 u8 8),(R (R Z7503 u35 35) u88 88),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z5129 u14 14),(R (R (R Z6825 u4 4) u52 52) u88 88)⟩⟩,⟨⟨⟨(R Z481 u14 14),(R (R Z6988 u52 52) u70 70),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1540,(R Z7846 u118 118),Z1540,Z1540⟩,Z3264,(R Z5969 u4 4)⟩,⟨⟨Z751,(R Z7124 u52 52),Z751,Z751⟩,(R (R Z2166 u108 108) u110 110),Z3632,Z6288⟩,⟨⟨Z1025,(R (R Z7364 u35 35) u110 110),Z1025,Z1025⟩,(R Z2563 u52 52),(R Z4912 u14 14),(R (R Z6730 u4 4) u70 70)⟩,⟨⟨Z1345,(R Z7557 u52 52),Z1345,Z1345⟩,(R u121 Z2942 121),(R (R (R Z5174 u14 14) u112 112) u120 120),(R (R Z6869 u4 4) u110 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15505 ok15505)
