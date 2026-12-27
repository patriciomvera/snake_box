import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s40483 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889394241) (lf 103363488743436) (lf 57349)) (node (lf 2886000675) (lf 954870335063883822) (lf 130856782774366) (lf 2886000675)) (node (lf 8523341883) (lf 9298185919634883772444) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118569510) (lf 9372026969911710318676) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11342520453) (lf 3211569) (lf 108861181181966) (lf 11342520453)) (node (lf 1044928033423917192) (lf 1080981571400237142) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1794187) (lf 7084333443002902364200) (lf 1794187) (lf 1794187)) (node (lf 62129722662957) (lf 98415821193230) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 117110136283269) (lf 3539321) (lf 103364428267546) (lf 117110136283269)) (node (lf 1369155863667130412) (lf 6420241640352802766872) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 794711) (lf 7822257251347178405932) (lf 794711) (lf 794711)) (node (lf 16175194349) (lf 999907980940656710) (lf 16175194349) (lf 16175194349))) (node (node (lf 33537319477261) (lf 1116978478823964700) (lf 8707709969688055742500) (lf 33537319477261)) (node (lf 33539064422427) (lf 7822131141761518780444) (lf 33539064422427) (lf 33539064422427)) (node (lf 105785658228184424395685918) (lf 9298276001523035996206) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8389615675) (lf 8560136001704948105224) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1204359) (lf 3227913) (lf 8707754992490189996044) (lf 1204359)) (node (lf 99517413499043) (lf 1008913530995081268) (lf 8707908146763358076998) (lf 99517413499043)) (node (lf 4362575905) (lf 6420241643651337650206) (lf 4362575905) (lf 4362575905)) (node (lf 66527500755045) (lf 9150621013826612281444) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11610988677) (lf 3391803) (lf 738671705165398036) (lf 11610988677)) (node (lf 59926403964965) (lf 1117018061242564708) (lf 59926403964965) (lf 59926403964965)) (node (lf 1827023) (lf 7896071247040891846696) (lf 1827023) (lf 1827023)) (node (lf 139104127590605) (lf 98417296834592) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671546503) (lf 3309953) (lf 8707854079378573721626) (lf 10671546503)) (node (lf 103916265447589) (lf 8855220865286147522584) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691900407449786155032) (lf 9298113870836938735660) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2023635) (lf 127555362357352) (lf 2023635) (lf 2023635))) (node (node (lf 103914386137229) (lf 1026907585788018718) (lf 1071946879858491428) (lf 103914386137229)) (node (lf 33539064504365) (lf 9150341751067296202780) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918371161129118) (lf 7896071256936496496698) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889361469) (lf 5682236762817187397644) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 2483200005) (lf 3195157) (lf 1062926486464200716) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 1144021520219095098) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1859779) (lf 8264979101420431556638) (lf 1859779) (lf 1859779)) (node (lf 66528037642281) (lf 990890333439754248) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171597) (lf 3293533) (lf 103364025614356) (lf 1171597)) (node (lf 130304812884109) (lf 1135043458626453624) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430150867) (lf 9371954888128416448552) (lf 14430150867) (lf 14430150867)) (node (lf 110620845065368920025317422) (lf 1466410) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 101165338624136) (lf 1008889888743620632) (lf 129749620178976) (lf 101165338624136)) (node (lf 1564851) (lf 7896071238244798824472) (lf 1564851) (lf 1564851)) (node (lf 68725987057749) (lf 9372026947921477763116) (lf 68725987057749) (lf 68725987057749)) (node (lf 7852564565) (lf 666607514460258312) (lf 7852564565) (lf 7852564565))) (node (node (lf 86441664369572614550798358) (lf 963877533915988008) (lf 1071977664975962154) (lf 86441664369572614550798358)) (node (lf 95509714830349899516968988) (lf 8264925057125391384604) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6913040483) (lf 9150539929242110165056) (lf 6913040483) (lf 6913040483)) (node (lf 1139548161054703804) (lf 6936669403027247153164) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 11208302727) (lf 3244321) (lf 846754799298019342) (lf 11208302727)) (node (lf 1384489) (lf 1144021520621748288) (lf 1384489) (lf 1384489)) (node (lf 876623) (lf 9298239963929923944478) (lf 876623) (lf 876623)) (node (lf 1117020816129425576) (lf 1044933529236733964) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 46732801155093) (lf 3260781) (lf 8781713109969049321492) (lf 46732801155093)) (node (lf 130853629116558) (lf 6346391613663047041048) (lf 130853629116558) (lf 130853629116558)) (node (lf 134155184283796) (lf 6641611587432091074604) (lf 134155184283796) (lf 134155184283796)) (node (lf 9372026984762366017710) (lf 14765416540) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8043618171440365453450) (lf 783712106397941788) (lf 1044956066809085984) (lf 8043618171440365453450)) (node (lf 4362543129) (lf 9150593950447406153752) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218653) (lf 8412580084404233699374) (lf 139103322218653) (lf 139103322218653)) (node (lf 974951) (lf 999873890375434248) (lf 974951) (lf 974951))) (node (node (lf 53328528793629) (lf 878307491996762156) (lf 8560280145480326545468) (lf 53328528793629)) (node (lf 139101174472861) (lf 8265006121918684200988) (lf 139101174472861) (lf 139101174472861)) (node (lf 128108474425509) (lf 9150666030031676768320) (lf 128108474425509) (lf 128108474425509)) (node (lf 1148553160883421374) (lf 6936714439023520940044) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 286727) (lf 70926084087873) (lf 8707709956493916209164) (lf 286727)) (node (lf 1017911383462019235) (lf 1026916381881040942) (lf 15570305128) (lf 1017911383462019235)) (node (lf 12953575611) (lf 9372026939125384740892) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777095) (lf 9150666042126304673878) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 122891) (lf 3326257) (lf 129751902421006) (lf 122891)) (node (lf 90067113590792198824411146) (lf 1026943869671735392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1941709) (lf 8855220874082240544808) (lf 1941709) (lf 1941709)) (node (lf 13429788193594314407980) (lf 16577101844) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7822230218758660702340) (lf 3391869) (lf 108861986488346) (lf 7822230218758660702340)) (node (lf 483379) (lf 7822194189957278826520) (lf 483379) (lf 483379)) (node (lf 712729) (lf 9371783753541599313964) (lf 712729) (lf 712729)) (node (lf 1007733) (lf 1112519963132674118) (lf 1007733) (lf 1007733))) (node (node (lf 51129237020685) (lf 1144021518205829148) (lf 127554355527716) (lf 51129237020685)) (node (lf 138001528627387) (lf 9150296715071022415900) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202833862871) (lf 9150422829054728552500) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980599003) (lf 122054918258696) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335435) (lf 3195149) (lf 8560280119092047478796) (lf 1335435)) (node (lf 95119098552453) (lf 1080971125033140276) (lf 8707908158857985982556) (lf 95119098552453)) (node (lf 8657575969) (lf 7895981169550786134046) (lf 8657575969) (lf 8657575969)) (node (lf 7584161895) (lf 9298240003512342544486) (lf 7584161895) (lf 7584161895))) (node (node (lf 1171471) (lf 3309885) (lf 990873288056242196) (lf 1171471)) (node (lf 4094009381) (lf 1144039659006836836) (lf 4094009381) (lf 4094009381)) (node (lf 16040714439) (lf 8855301938875533361192) (lf 16040714439) (lf 16040714439)) (node (lf 9298240007368016167084) (lf 108863664209952) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1253401) (lf 711652313336627224) (lf 8781650062872800903194) (lf 1253401)) (node (lf 134702859460773) (lf 6862999526919656341528) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376087579) (lf 9298122878036193493036) (lf 6376087579) (lf 6376087579)) (node (lf 2056371) (lf 130853897240686) (lf 2056371) (lf 2056371))) (node (node (lf 846763051944411276) (lf 1080971123556745246) (lf 1062952873400696874) (lf 846763051944411276)) (node (lf 68723570860077) (lf 6641602571436743295004) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338141) (lf 9298023806540972556346) (lf 6510338141) (lf 6510338141)) (node (lf 114852675792889672658288700) (lf 666609712812425228) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10000375941) (lf 3162395) (lf 81373390077966) (lf 10000375941)) (node (lf 6912548903) (lf 1008911878976176192) (lf 6912548903) (lf 6912548903)) (node (lf 6912794631) (lf 8265006123018195828766) (lf 6912794631) (lf 6912794631)) (node (lf 136904835916005) (lf 1071955126732570632) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1204243) (lf 3318163) (lf 120956211920916) (lf 1204243)) (node (lf 129754989961356) (lf 1144052856904466556) (lf 129754989961356) (lf 129754989961356)) (node (lf 14430134419) (lf 9298185926231953539112) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735787) (lf 127555362160682) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 32437673615379) (lf 1035935126880305176) (lf 1071960072789655584) (lf 32437673615379)) (node (lf 1564823) (lf 9298023787849274884120) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861204) (lf 6862999539014284247086) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16712114405) (lf 8781316786604770230280) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014032031887) (lf 1035920282600914984) (lf 1071978764487606314) (lf 105014032031887)) (node (lf 139101174472891) (lf 6862999529118679597084) (lf 139101174472891) (lf 139101174472891)) (node (lf 15772475619) (lf 9150548936441364922432) (lf 15772475619) (lf 15772475619)) (node (lf 2089087) (lf 8559982881516640485388) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355835527) (lf 3227941) (lf 1062927584633028622) (lf 13355835527)) (node (lf 3825541129) (lf 1026937276360065108) (lf 3825541129) (lf 3825541129)) (node (lf 1695949) (lf 6641602578033813061672) (lf 1695949) (lf 1695949)) (node (lf 7449976939) (lf 806229005224329230) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840616371656237060) (lf 3211631) (lf 990876586591125530) (lf 83418980840616371656237060)) (node (lf 4362461229) (lf 7822131139562495524888) (lf 4362461229) (lf 4362461229)) (node (lf 122609976631495) (lf 8486285994806401679404) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372022478413690945710) (lf 15570722920) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143888236557) (lf 864776899690758172) (lf 1071978764487606304) (lf 18143888236557)) (node (lf 12953526453) (lf 9150666008041444212760) (lf 12953526453) (lf 12953526453)) (node (lf 8265136760400524181660) (lf 9298023799943902789678) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2023639) (lf 738665108498317320) (lf 2023639) (lf 2023639))) (node (node (lf 35736342732825) (lf 1026927928967725100) (lf 122059079008326) (lf 35736342732825)) (node (lf 139100905906333) (lf 9298023790048298139676) (lf 139100905906333) (lf 139100905906333)) (node (lf 134705812644005) (lf 9372062987713613070400) (lf 134705812644005) (lf 134705812644005)) (node (lf 70927023841345) (lf 8707601870102859120652) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 548899) (lf 3227907) (lf 122055186694156) (lf 548899)) (node (lf 55528357437477) (lf 1080971124630487086) (lf 8191345269503022563398) (lf 55528357437477)) (node (lf 12819325103) (lf 6346436652957855711262) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 8855473106447699329120) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1171595) (lf 3473717) (lf 891790800135438350) (lf 1171595)) (node (lf 90068884532267569981440010) (lf 1117015865977405536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906480269) (lf 6862999535715749363752) (lf 15906480269) (lf 15906480269)) (node (lf 132507057873069) (lf 846775146571595802) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080579607) (lf 3539325) (lf 129752707727386) (lf 2080579607)) (node (lf 1466531) (lf 8855211858086892765208) (lf 1466531) (lf 1466531)) (node (lf 6510256153) (lf 8855301941074556616748) (lf 6510256153) (lf 6510256153)) (node (lf 111830139851395718072385586) (lf 1112516666074136668) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85837127663781805736280076) (lf 878297595452440606) (lf 8117459195324550135844) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 6420223628153316507676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862815) (lf 8855301945472603127860) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816699) (lf 9127854088) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1597603) (lf 3326221) (lf 8560289126291302236172) (lf 1597603)) (node (lf 99517413499013) (lf 878307492936286266) (lf 8781713150650979549278) (lf 99517413499013)) (node (lf 106115624304824) (lf 7895990176750040891422) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274537) (lf 9372081028500401651824) (lf 7047274537) (lf 7047274537))) (node (node (lf 9961593105864873598986) (lf 3547567) (lf 1071938082556870676) (lf 9961593105864873598986)) (node (lf 7315365933) (lf 1135033563021803622) (lf 7315365933) (lf 7315365933)) (node (lf 16040714383) (lf 8265096200508301541416) (lf 16040714383) (lf 16040714383)) (node (lf 9298240007367613317292) (lf 129754385448992) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1677893641) (lf 783709902542848024) (lf 90162772344864) (lf 1677893641)) (node (lf 9002839869819446395028) (lf 7084387477402337886232) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853147) (lf 9150593961442522431532) (lf 14832853147) (lf 14832853147)) (node (lf 9224480056518695862450) (lf 6051171642093026263048) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 990895282651824268) (lf 878296496611885096) (lf 14898937898) (lf 990895282651824268)) (node (lf 68723839311925) (lf 8264916049926136627228) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338081) (lf 9150593969139103825978) (lf 6510338081) (lf 6510338081)) (node (lf 139105067180253) (lf 8117234002149041668108) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1105927) (lf 3293467) (lf 693632410759413774) (lf 1105927)) (node (lf 11342766215) (lf 1035935129564659776) (lf 11342766215) (lf 11342766215)) (node (lf 1035941177349128326) (lf 8855392005370522796062) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835915945) (lf 98415686189068) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161191059) (lf 3391845) (lf 130851816718356) (lf 14161191059)) (node (lf 7449468971) (lf 6420169582758764707864) (lf 7449468971) (lf 7449468971)) (node (lf 6241820693) (lf 9298194933431208296488) (lf 6241820693) (lf 6241820693)) (node (lf 140203907735759) (lf 990895284127760444) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85232590957989897477251082) (lf 1116999920173121560) (lf 15570108448) (lf 85232590957989897477251082)) (node (lf 2023575) (lf 8855392002071987912728) (lf 2023575) (lf 2023575)) (node (lf 123709890978005) (lf 7084387489496965791790) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980549845) (lf 8117261021547782684680) (lf 16980549845) (lf 16980549845))) (node (node (lf 122608365592719) (lf 1116999921246863400) (lf 108864268189756) (lf 122608365592719)) (node (lf 103916399599773) (lf 7084387479601361141788) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 9150593972437638709312) (lf 1876069) (lf 1876069)) (node (lf 115457138711704186634616894) (lf 76968632778764) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1122313) (lf 3522857) (lf 90169483231246) (lf 1122313)) (node (lf 128104447402149) (lf 1135023663659057236) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679499) (lf 8264916056523206393896) (lf 1679499) (lf 1679499)) (node (lf 15906726115) (lf 12013649934) (lf 15906726115) (lf 15906726115))) (node (node (lf 86321931657349) (lf 3482023) (lf 90170288537626) (lf 86321931657349)) (node (lf 7583834159) (lf 6346436649659320827928) (lf 7583834159) (lf 7583834159)) (node (lf 1108007568553951382) (lf 9371729710346070769708) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7584211053) (lf 15973376110) (lf 7584211053) (lf 7584211053))) (node (node (lf 33537051025429) (lf 963856091493089308) (lf 1071986461069115424) (lf 33537051025429)) (node (lf 12953526441) (lf 9372062965723380514840) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976408625308) (lf 8855446057362144362542) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 136905641238713) (lf 8117306057544056471560) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10625612834976808796184) (lf 1116999921515298860) (lf 13288603718) (lf 10625612834976808796184)) (node (lf 9298023808194401632412) (lf 9371909845535072895004) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1062977070778040484) (lf 8412724220483030745172) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70927023743073) (lf 9395585036) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 9396289548) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1144009972192886830) (lf 990900778263347270) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 7084306415907579953182) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266164902) (lf 9298276029010826690656) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1206988890263601156) (lf 3424567) (lf 8117261028144852451348) (lf 1206988890263601156)) (node (lf 3020251149) (lf 1144037463741677664) (lf 3020251149) (lf 3020251149)) (node (lf 7449862223) (lf 7084387486198430908456) (lf 7449862223) (lf 7449862223)) (node (lf 139104396091621) (lf 999897533902471194) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268893319) (lf 3441023) (lf 8707755000186771390490) (lf 10268893319)) (node (lf 93089501971846011145191444) (lf 6862972505321892069400) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 991329) (lf 7896161321232462676012) (lf 991329) (lf 991329)) (node (lf 2007251) (lf 1062971569863491678) (lf 2007251) (lf 2007251))) (node (node (lf 121506572230805) (lf 954849991749959710) (lf 990882086565675044) (lf 121506572230805)) (node (lf 35738222026805) (lf 8264898035527627112476) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699579551) (lf 8855446060660679245876) (lf 140202699579551) (lf 140202699579551)) (node (lf 2072701) (lf 990866693402886152) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3260687) (lf 8707908114877520871436) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 1026922978950807610) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1597507) (lf 9297942726354516951070) (lf 1597507) (lf 1597507)) (node (lf 8121032805) (lf 806234502379896840) (lf 8121032805) (lf 8121032805))) (node (node (lf 11745353871) (lf 3227993) (lf 9932455956) (lf 11745353871)) (node (lf 59927477723149) (lf 1135039056821846128) (lf 59927477723149) (lf 59927477723149)) (node (lf 1843405) (lf 8486511172588747358248) (lf 1843405) (lf 1843405)) (node (lf 69826572574767) (lf 1062947929356861476) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 828746454143238280) (lf 878304192119652376) (lf 344096) (lf 828746454143238280)) (node (lf 1564857) (lf 8486340027006813945880) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 9150620983040286703660) (lf 14698569883) (lf 14698569883)) (node (lf 8121131061) (lf 8117206978352254140424) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022421519) (lf 878304193193394216) (lf 1048618) (lf 18144022421519)) (node (lf 68723570810925) (lf 9371720694350722990108) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010313249) (lf 9372026955618059157562) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104664527037) (lf 8781316788803793485836) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543626759) (lf 3440927) (lf 8191048001141289992206) (lf 1543626759)) (node (lf 11745419399) (lf 1116999922857476160) (lf 11745419399) (lf 11745419399)) (node (lf 581641) (lf 9298167906335885885470) (lf 581641) (lf 581641)) (node (lf 136905372803241) (lf 846775145632071692) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1220629) (lf 3408231) (lf 8560280123490093989908) (lf 1220629)) (node (lf 131403384938639) (lf 7822122132363240767512) (lf 131403384938639) (lf 131403384938639)) (node (lf 120960574963860) (lf 9372026945722454507560) (lf 120960574963860) (lf 120960574963860)) (node (lf 140203773485231) (lf 13289021510) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 102814874558611) (lf 878288799225069596) (lf 990900775847247904) (lf 102814874558611)) (node (lf 3825639465) (lf 8265105198911463276568) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766813) (lf 9297996778346138517550) (lf 139103053766813) (lf 139103053766813)) (node (lf 16443416757) (lf 693629117995892744) (lf 16443416757) (lf 16443416757))) (node (node (lf 999903581552459918) (lf 878297596391964716) (lf 129754989428796) (lf 999903581552459918)) (node (lf 106115557138589) (lf 9150422815860589019164) (lf 106115557138589) (lf 106115557138589)) (node (lf 13134568226422340206628) (lf 9298185939426093072448) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 140203773386943) (lf 999876089398689804) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10268778631) (lf 3260715) (lf 990869989521440782) (lf 10268778631)) (node (lf 128104447385737) (lf 1026938372113596502) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695883) (lf 9297933724652820332584) (lf 1695883) (lf 1695883)) (node (lf 1126030764565946594) (lf 999897533097164814) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 117108257235077) (lf 3408249) (lf 990876586591207450) (lf 117108257235077)) (node (lf 7583834153) (lf 8264898033328603856920) (lf 7583834153) (lf 7583834153)) (node (lf 6510272597) (lf 9150395803058917769260) (lf 6510272597) (lf 6510272597)) (node (lf 7584194665) (lf 1466496) (lf 7584194665) (lf 7584194665))) (node (node (lf 51131384569883) (lf 1026906486276390940) (lf 1062939679261016100) (lf 51131384569883)) (node (lf 16711622825) (lf 6420178592157042720796) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701855) (lf 9150620984139798331438) (lf 69825498701855) (lf 69825498701855)) (node (lf 1121531563521933496) (lf 1044909887320309768) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10625756967207516225560) (lf 878304193596047406) (lf 130856648556636) (lf 10625756967207516225560)) (node (lf 4362592287) (lf 9298167905236374257692) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 9371954912317672259668) (lf 1892455) (lf 1892455)) (node (lf 70926889590881) (lf 1044912086343565324) (lf 70926889590881) (lf 70926889590881)))))) (node (node (node (node (node (lf 155653) (lf 70926621089889) (lf 7305757406889440149516) (lf 155653)) (node (lf 11208532131) (lf 963877534318641198) (lf 14899216478) (lf 11208532131)) (node (lf 4228243487) (lf 9371972895929856196636) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777123) (lf 9372081013107238862932) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11342651529) (lf 3244337) (lf 120955809267726) (lf 11342651529)) (node (lf 1044936279962468488) (lf 1117010368419266646) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1925259) (lf 8264925063722461151272) (lf 1925259) (lf 1925259)) (node (lf 68727060930605) (lf 98416223141908) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 8117414153830718210074) (lf 6641530511650192507012)) (node (lf 1369155863667130408) (lf 6641602569237720039448) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 8120967255) (lf 8264979109117012951084) (lf 8120967255) (lf 8120967255)) (node (lf 16175194345) (lf 1044943977214443590) (lf 16175194345) (lf 16175194345))) (node (node (lf 51129505521677) (lf 1116999920441557020) (lf 108862657576996) (lf 51129505521677)) (node (lf 94905178124558541550665770) (lf 7895918118056491204636) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025195735) (lf 7084387492795500675124) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523833403) (lf 8781496930589865377800) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1335431) (lf 3260681) (lf 8781541968785162420236) (lf 1335431)) (node (lf 125905692565667) (lf 1026919680415924276) (lf 8781695123058330501190) (lf 125905692565667)) (node (lf 8657575997) (lf 6641602572536254922782) (lf 8657575997) (lf 8657575997)) (node (lf 7047274597) (lf 9150666049822886068324) (lf 7047274597) (lf 7047274597))) (node (node (lf 11611119757) (lf 3506491) (lf 81366679289876) (lf 11611119757)) (node (lf 33538124898317) (lf 1117018065000661092) (lf 33538124898317) (lf 33538124898317)) (node (lf 1958095) (lf 8265006128515753967656) (lf 1958095) (lf 1958095)) (node (lf 139104127590573) (lf 12012830752) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429708439) (lf 107215269134347) (lf 8781641055673546145818) (lf 14429708439)) (node (lf 103916265447573) (lf 9150368770466037219352) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 9371900847131911159852) (lf 1794139) (lf 1794139)) (node (lf 2023603) (lf 1071986465699643500) (lf 2023603) (lf 2023603))) (node (node (lf 121506572181645) (lf 1026927928028200990) (lf 12616957994) (lf 121506572181645)) (node (lf 33539064504349) (lf 9297915703657241051164) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918370892693662) (lf 8265006138411358617658) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 68726792364093) (lf 639588115048153100) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9463472261) (lf 3227925) (lf 1071933685718958092) (lf 9463472261)) (node (lf 8412526040113757855876) (lf 954868683447631936) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 8486340030305348829214) (lf 1630279) (lf 1630279)) (node (lf 7584161833) (lf 1044933528968298504) (lf 7584161833) (lf 7584161833))) (node (node (lf 1171593) (lf 3342685) (lf 8117414150532183326740) (lf 1171593)) (node (lf 103365704188044) (lf 1144050654123114616) (lf 103365704188044) (lf 103365704188044)) (node (lf 14698586323) (lf 8486529186987256873000) (lf 14698586323) (lf 14698586323)) (node (lf 110621361578709332567638062) (lf 2023466) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1269787) (lf 1008913529116033048) (lf 12616957984) (lf 1269787)) (node (lf 1466535) (lf 8265006119719660945432) (lf 1466535) (lf 1466535)) (node (lf 53332555767837) (lf 9298276000423524368428) (lf 53332555767837) (lf 53332555767837)) (node (lf 7852564533) (lf 81372987424776) (lf 7852564533) (lf 7852564533))) (node (node (lf 86441664369572614550765582) (lf 1008913530189774888) (lf 120954869743658) (lf 86441664369572614550765582)) (node (lf 106115557187765) (lf 8412499009715336232988) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504023779) (lf 9298113881832055013440) (lf 15504023779) (lf 15504023779)) (node (lf 1139548161054572732) (lf 84671790792716) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13355786375) (lf 3277089) (lf 9529720846) (lf 13355786375)) (node (lf 2751782921) (lf 1008922874092453972) (lf 2751782921) (lf 2751782921)) (node (lf 647179) (lf 9372026940224896368670) (lf 647179) (lf 647179)) (node (lf 1117024664621465768) (lf 1062947927746248716) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 46732801187861) (lf 3309933) (lf 1071938083765469204) (lf 46732801187861)) (node (lf 130854635823246) (lf 6420178589958019465240) (lf 130854635823246) (lf 130854635823246)) (node (lf 1761367) (lf 6862972516317008347180) (lf 1761367) (lf 1761367)) (node (lf 8855513644349823500462) (lf 14764925020) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8043618172539877081226) (lf 878297595318222876) (lf 1062970465587003424) (lf 8043618172539877081226)) (node (lf 8120705081) (lf 9298167903037351002136) (lf 8120705081) (lf 8120705081)) (node (lf 121510330736797) (lf 8486367060699206123566) (lf 121510330736797) (lf 121510330736797)) (node (lf 2040055) (lf 1044909887320227848) (lf 2040055) (lf 2040055))) (node (node (lf 35736342749209) (lf 1008900883859898412) (lf 8781641074365243818044) (lf 35736342749209)) (node (lf 103915996946589) (lf 8486367050803601473564) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307497681061) (lf 9298239982621621616704) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023841401) (lf 90169349013516) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 548871) (lf 116061638510497148659695712) (lf 8781496932788888633356) (lf 548871)) (node (lf 1351717) (lf 1026927929101942830) (lf 130857722298476) (lf 1351717)) (node (lf 12953575599) (lf 9298275991627431346204) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777063) (lf 9372026971011221946454) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 221195) (lf 3375413) (lf 130851414065166) (lf 221195)) (node (lf 90068884478223274941366282) (lf 1026943873429831776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679501) (lf 9150368779262130241576) (lf 1679501) (lf 1679501)) (node (lf 13429788191944845590572) (lf 1044933529773604884) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 120956614574106) (lf 7822230220957683957892)) (node (lf 417827) (lf 7895981166252251250712) (lf 417827) (lf 417827)) (node (lf 8120885273) (lf 7822284272944942678060) (lf 8120885273) (lf 8120885273)) (node (lf 958563) (lf 108863664685126) (lf 958563) (lf 958563))) (node (node (lf 51131384569877) (lf 756691608145297438) (lf 129753378816036) (lf 51131384569877)) (node (lf 138001394393243) (lf 9297870667660967264284) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025162911) (lf 9297996781644673400884) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980598971) (lf 127552476479496) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597579) (lf 3244301) (lf 8707854071681992327180) (lf 1597579)) (node (lf 125905692598437) (lf 1116999922052169780) (lf 8781695135152958406748) (lf 125905692598437)) (node (lf 96718788228421268288241696) (lf 8264916051025648255006) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129454243881) (lf 9372026979807314968678) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9961448981879698046982) (lf 3350935) (lf 999880487445200916) (lf 9961448981879698046982)) (node (lf 3020201997) (lf 1144039662764933220) (lf 3020201997) (lf 3020201997)) (node (lf 13893165199) (lf 9150449844055423057960) (lf 13893165199) (lf 13893165199)) (node (lf 8855504637150434525356) (lf 120958292295712) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 18143619768329) (lf 878294296514854936) (lf 1044919784536080410) (lf 18143619768329)) (node (lf 134702859460757) (lf 7084360455804573614104) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967087323) (lf 9371909854331165917228) (lf 14967087323) (lf 14967087323)) (node (lf 1859795) (lf 76974940848136) (lf 1859795) (lf 1859795))) (node (node (lf 990878240020267148) (lf 1116979578335592478) (lf 1071960072789655594) (lf 990878240020267148)) (node (lf 68723570860061) (lf 6862963500321660567580) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329693) (lf 9371810782835944980538) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672121417788) (lf 666609713483513868) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074117765) (lf 3195163) (lf 8117234003248553295886) (lf 11074117765)) (node (lf 6912598055) (lf 1008913531800387648) (lf 6912598055) (lf 6912598055)) (node (lf 127008023044231) (lf 8855301933377975222302) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608659625) (lf 98415418540040) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1812111379) (lf 3342687) (lf 122055723565076) (lf 1812111379)) (node (lf 1062952877763625100) (lf 5829873772398985314328) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698569875) (lf 9371972902526925963304) (lf 14698569875) (lf 14698569875)) (node (lf 132507192090799) (lf 129754385449002) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 50031738740763) (lf 1080947480969371672) (lf 13288128544) (lf 50031738740763)) (node (lf 2023615) (lf 9371810764144247308312) (lf 2023615) (lf 2023615)) (node (lf 12839366271999406669852) (lf 7084360467899201519662) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16712114389) (lf 693629112224530440) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606218076303) (lf 1035935127954047016) (lf 1062977062656868394) (lf 122606218076303)) (node (lf 103916399665325) (lf 7084360458003596869660) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504007331) (lf 9298122889031309770816) (lf 15504007331) (lf 15504007331)) (node (lf 70927023726687) (lf 8707556834106585333772) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13355901063) (lf 3260709) (lf 78073915768846) (lf 13355901063)) (node (lf 7046766601) (lf 1035944475614822484) (lf 7046766601) (lf 7046766601)) (node (lf 1679555) (lf 6862963506918730334248) (lf 1679555) (lf 1679555)) (node (lf 7315742763) (lf 806234502782550030) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321931657363) (lf 3285391) (lf 1044919782924877850) (lf 86321931657363)) (node (lf 7583686701) (lf 8264852997332330070040) (lf 7583686701) (lf 7583686701)) (node (lf 118211661586583) (lf 8855220876281263800364) (lf 118211661586583) (lf 118211661586583)) (node (lf 1974385) (lf 15570231400) (lf 1974385) (lf 1974385))) (node (node (lf 33537319477275) (lf 878307490923020316) (lf 1062977062656868384) (lf 33537319477275)) (node (lf 12416622761) (lf 9298239960631389061144) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811344028) (lf 9371810776238875213870) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2039929) (lf 6936714436824497684488) (lf 2039929) (lf 2039929))) (node (node (lf 53328528777241) (lf 1035935128222482476) (lf 127556637229126) (lf 53328528777241)) (node (lf 7084401006900703232156) (lf 9371810766343270563868) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134706081079461) (lf 9372081002112122585152) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023808625) (lf 8781388846397831544844) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 127552744914956) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 1116988374428614702) (lf 8560280150977884684358) (lf 55528894308389)) (node (lf 12819325087) (lf 6420223629252828135454) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394310) (lf 9150666047623862812768) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1269899) (lf 3522869) (lf 8560289127390813863950) (lf 1269899)) (node (lf 1417261) (lf 1135030260728823904) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 7084360464600666636328) (lf 6375989319) (lf 6375989319)) (node (lf 139104127639781) (lf 12013748250) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5838725143) (lf 3359103) (lf 130852219371546) (lf 5838725143)) (node (lf 1466515) (lf 9150359763266782461976) (lf 1466515) (lf 1466515)) (node (lf 991317) (lf 9150449846254446313516) (lf 991317) (lf 991317)) (node (lf 2023669) (lf 1071977669606621276) (lf 2023669) (lf 2023669))) (node (node (lf 85837127663780156267462668) (lf 878300893987373086) (lf 8191345250811324891172) (lf 85837127663780156267462668)) (node (lf 1126003273486450842) (lf 6862945485923151052828) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202699612375) (lf 9150449850652492824628) (lf 140202699612375) (lf 140202699612375)) (node (lf 16846250171) (lf 8191345235418162102280) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 8707863078881247084556) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 954870335869190202) (lf 1071978765695696990) (lf 125906229502117)) (node (lf 12953567420) (lf 8264925058224903012382) (lf 12953567420) (lf 12953567420)) (node (lf 66528037642341) (lf 9372081032898448162936) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81605370723245044522893318) (lf 3162443) (lf 81372450652180) (lf 81605370723245044522893318)) (node (lf 7315234829) (lf 1144040762276560998) (lf 7315234829) (lf 7315234829)) (node (lf 16175079631) (lf 9298113868637915480104) (lf 16175079631) (lf 16175079631)) (node (lf 1957999) (lf 98417296883748) (lf 1957999) (lf 1957999))) (node (node (lf 2214797321) (lf 878297595049787416) (lf 11006148640) (lf 2214797321)) (node (lf 9002857884217955877012) (lf 7822257240352062128152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967070931) (lf 9298167914032467279916) (lf 14967070931) (lf 14967070931)) (node (lf 2007157) (lf 639585916695986184) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 783718703467708456) (lf 15570108458) (lf 1302559)) (node (lf 35738221912093) (lf 8855211860285916020764) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010329633) (lf 9298167921729048674362) (lf 70925010329633) (lf 70925010329633)) (node (lf 139105067180221) (lf 8191020978444014092300) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1006706695) (lf 3326235) (lf 6936669404126758780942) (lf 1006706695)) (node (lf 15503532199) (lf 1080969473014235200) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575395639430) (lf 8855401012569777553438) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803301) (lf 806234502648332300) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403111059) (lf 3457381) (lf 9933160468) (lf 10403111059)) (node (lf 7449468943) (lf 6641530511643681980440) (lf 7449468943) (lf 7449468943)) (node (lf 121510330785941) (lf 9371981909726180720680) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203907735727) (lf 1044938479656304700) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85232590957988797898440714) (lf 1135014318682636312) (lf 15838576672) (lf 85232590957988797898440714)) (node (lf 9076653869361316282518) (lf 9150539907251877609496) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218715) (lf 8264979110216524578862) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980549813) (lf 8191047997842755108872) (lf 16980549813) (lf 16980549813))) (node (node (lf 855771350710796430) (lf 1135014319756378152) (lf 120958896275516) (lf 855771350710796430)) (node (lf 139100906021037) (lf 8264979100320919928860) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930430971941) (lf 9298167925027583557696) (lf 59930430971941) (lf 59930430971941)) (node (lf 115457101795695841518534718) (lf 846753699786391564) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2751537157) (lf 3162411) (lf 8191093037137563779086) (lf 2751537157)) (node (lf 128104447402121) (lf 1135023667417153620) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695939) (lf 8412490009113151242280) (lf 1695939) (lf 1695939)) (node (lf 16846266603) (lf 16577052686) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516339658901) (lf 3391859) (lf 8707601877799440515098) (lf 99516339658901)) (node (lf 4362444841) (lf 6862945483724127797272) (lf 4362444841) (lf 4362444841)) (node (lf 1108003719927611542) (lf 6862999537914772619308) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926084202601) (lf 15972884590) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 51129237069845) (lf 963877533110681628) (lf 11006197796) (lf 51129237069845)) (node (lf 12953526425) (lf 9372080980121890029592) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 9150593962542034059310) (lf 1826911) (lf 1826911)) (node (lf 136905708437736) (lf 846751500763217928) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10625756950164884652056) (lf 1135014320024813612) (lf 122060555403356) (lf 10625756950164884652056)) (node (lf 9298010295745849426076) (lf 8412724189696705167388) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1099005867797004452) (lf 8855446078252865290324) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70927023743041) (lf 891789696731267084) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 8117459182130410602508) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1144021519413788718) (lf 8560289158177139441734) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 8264898036627138740254) (lf 17114325151) (lf 17114325151)) (node (lf 9076870067985174806694) (lf 9372063005305799114848) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1206988891270258698) (lf 3473719) (lf 8191048004439824875540) (lf 1206988891270258698)) (node (lf 7315234859) (lf 1035953271707844708) (lf 7315234859) (lf 7315234859)) (node (lf 6375989263) (lf 8486340035802906968104) (lf 6375989263) (lf 6375989263)) (node (lf 132507057823917) (lf 1044933530176258074) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14429659287) (lf 3506559) (lf 891797397205205018) (lf 14429659287)) (node (lf 93091568025198314593337380) (lf 7084333434206809341976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 794649) (lf 8265096202707324796972) (lf 794649) (lf 794649)) (node (lf 2007219) (lf 1071978769118249054) (lf 2007219) (lf 2007219))) (node (node (lf 103914386186381) (lf 954870333990141982) (lf 8707863092075386617892) (lf 103914386186381)) (node (lf 35738222026797) (lf 8412471988117571960860) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161194702) (lf 9298167918430513791028) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889607277) (lf 8781650052977196253192) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 2483101701) (lf 3293455) (lf 8781695091172493295628) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 1080971125435793466) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 6862999530218191224862) (lf 581699) (lf 581699)) (node (lf 66527500738601) (lf 98415417835528) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13892837519) (lf 3178845) (lf 891794094777778196) (lf 13892837519)) (node (lf 103915460010125) (lf 1135039060579942512) (lf 103915460010125) (lf 103915460010125)) (node (lf 1974477) (lf 8855446054063609479208) (lf 1974477) (lf 1974477)) (node (lf 69826438291503) (lf 1071955128611618852) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 84122707067016) (lf 864774700667502616) (lf 120952453414944) (lf 84122707067016)) (node (lf 1515687) (lf 9150422813661565763608) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 9298194935630231552044) (lf 16846119067) (lf 16846119067)) (node (lf 8389566565) (lf 8190993954647226564616) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636831121423) (lf 864783496760524840) (lf 990900775847247914) (lf 34636831121423)) (node (lf 68723570810909) (lf 6862972507520915324956) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838113) (lf 9298276008120105762874) (lf 8657838113) (lf 8657838113)) (node (lf 139104664395965) (lf 666609719254876172) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4764852231) (lf 3490079) (lf 693632416530776078) (lf 4764852231)) (node (lf 15503581351) (lf 1135012668542779456) (lf 15503581351) (lf 15503581351)) (node (lf 7047012361) (lf 9371954882630858309662) (lf 7047012361) (lf 7047012361)) (node (lf 1117024664621465828) (lf 12013633548) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 29138736029715) (lf 3457383) (lf 8707854076080038838292) (lf 29138736029715)) (node (lf 131404458745999) (lf 8264843990133075312664) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098999269653364884) (lf 9298275998224501112872) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140203773452463) (lf 13288529990) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6862900449933387776138) (lf 756690508633669660) (lf 1044943972181000224) (lf 6862900449933387776138)) (node (lf 3825639449) (lf 8855401009271242670104) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218709) (lf 7822284274044454305838) (lf 139103322218709) (lf 139103322218709)) (node (lf 9298276040562678857908) (lf 846751500763136008) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 999903581552427150) (lf 878300894926897196) (lf 130854501072956) (lf 999903581552427150)) (node (lf 139101174472885) (lf 9297996768450533867548) (lf 139101174472885) (lf 139101174472885)) (node (lf 13134604255219359170596) (lf 8855473088855513284672) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 1148555360443678942) (lf 1044912086343483404) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11342520455) (lf 3309867) (lf 1062927584633110542) (lf 11342520455)) (node (lf 128105521160329) (lf 1026938375871692886) (lf 128105521160329) (lf 128105521160329)) (node (lf 1794243) (lf 9371720700947792756776) (lf 1794243) (lf 1794243)) (node (lf 1941613) (lf 1044933529370951694) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 3424633) (lf 1062934181702877210) (lf 117110136316053)) (node (lf 1369129474180087848) (lf 9150341748868272947224) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 712789) (lf 9297969755648862617644) (lf 712789) (lf 712789)) (node (lf 8657969261) (lf 1048695) (lf 8657969261) (lf 8657969261))) (node (node (lf 18143888187405) (lf 1026927927893983260) (lf 1071946878649974820) (lf 18143888187405)) (node (lf 16711622809) (lf 6641539521041959993372) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418591) (lf 9298194936729743179822) (lf 69825364418591) (lf 69825364418591)) (node (lf 136905708339384) (lf 1071931485487185928) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10625756967207516209176) (lf 864786795295408174) (lf 14764998748) (lf 10625756967207516209176)) (node (lf 8523358271) (lf 9371954881531346681884) (lf 8523358271) (lf 8523358271)) (node (lf 61029942616135) (lf 9298185950421209350228) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926889590849) (lf 1062926485121482764) (lf 70926889590849) (lf 70926889590849)))))) (node (node (node (node (node (lf 286725) (lf 70926621089857) (lf 8117414146134136815628) (lf 286725)) (node (lf 15235063971) (lf 1008901983371526190) (lf 129757942218856) (lf 15235063971)) (node (lf 8523341871) (lf 9150666010240467468316) (lf 8523341871) (lf 8523341871)) (node (lf 128108608643271) (lf 8855446079352376918102) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 756688309476966532) (lf 3260721) (lf 122055320911886) (lf 756688309476966532)) (node (lf 1044936279962452104) (lf 1135024766928781398) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8634058124478226382986) (lf 8412499016312405999656) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 68726792429613) (lf 846775146168942612) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 8560136011600552755226) (lf 7822122132367603810436)) (node (lf 1369155863667114024) (lf 6862963498122637312024) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 6510272537) (lf 9150422824656682041388) (lf 6510272537) (lf 6510272537)) (node (lf 16175177961) (lf 1062958375723958342) (lf 16175177961) (lf 16175177961))) (node (node (lf 51131384602653) (lf 1134992877333479452) (lf 120957285662756) (lf 51131384602653)) (node (lf 94905178124558541550665754) (lf 8264852999531353325596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862875) (lf 8264979113515059462196) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114833147) (lf 108860778528776) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1597575) (lf 3293449) (lf 891789700623810572) (lf 1597575)) (node (lf 125906229436579) (lf 1026927929504596020) (lf 8560289170271767347292) (lf 125906229436579)) (node (lf 70922862567457) (lf 7084324430306089467934) (lf 70922862567457) (lf 70922862567457)) (node (lf 57731273498665) (lf 9298240002412830916708) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13758734477) (lf 3522875) (lf 846758097832902676) (lf 13758734477)) (node (lf 59927477723179) (lf 1135032459752079460) (lf 59927477723179) (lf 59927477723179)) (node (lf 1695887) (lf 8412580081105698816040) (lf 1695887) (lf 1695887)) (node (lf 139104127393965) (lf 1466400) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14429642887) (lf 702645109250031640) (lf 990876589007536154) (lf 14429642887)) (node (lf 101716973625493) (lf 9297942723055982067736) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376104027) (lf 8265105209906579554348) (lf 6376104027) (lf 6376104027)) (node (lf 2056419) (lf 1112519965682810988) (lf 2056419) (lf 2056419))) (node (node (lf 121508719730837) (lf 1035914785042776094) (lf 891816085010481194) (lf 121508719730837)) (node (lf 68723570860085) (lf 9371702679952213475356) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371950412022486253726) (lf 8855301948771138011194) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 114852675792889672658419804) (lf 78074720927756) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 10000343173) (lf 3277077) (lf 5682263785514463297550) (lf 10000343173)) (node (lf 1368103) (lf 954870336271843392) (lf 1368103) (lf 1368103)) (node (lf 6912860231) (lf 9150422816960100646942) (lf 6912860231) (lf 6912860231)) (node (lf 8121032745) (lf 1112516660436992008) (lf 8121032745) (lf 8121032745))) (node (node (lf 1155209) (lf 3162463) (lf 8781496937186935144468) (lf 1155209)) (node (lf 129754989961380) (lf 1144050657881211000) (lf 129754989961380) (lf 129754989961380)) (node (lf 14295916691) (lf 8855464068462118993960) (lf 14295916691) (lf 14295916691)) (node (lf 110621361578709332299202606) (lf 108863664209962) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 32437673631771) (lf 1026904287253135384) (lf 990895278289027104) (lf 32437673631771)) (node (lf 1466519) (lf 8855301930079440338968) (lf 1466519) (lf 1466519)) (node (lf 68725987057693) (lf 9372062976718496792620) (lf 68725987057693) (lf 68725987057693)) (node (lf 7852433461) (lf 8559955857719852957704) (lf 7852433461) (lf 7852433461))) (node (node (lf 87421577519247) (lf 1026913083346157608) (lf 1044957166320730154) (lf 87421577519247)) (node (lf 106115557187757) (lf 8855220867485170778140) (lf 106115557187757) (lf 106115557187757)) (node (lf 15772459235) (lf 9371900858127027437632) (lf 15772459235) (lf 15772459235)) (node (lf 1139548160517701820) (lf 8117261023746805940236) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 10134610055) (lf 3293473) (lf 990869989521358862) (lf 10134610055)) (node (lf 2751766537) (lf 1008922877850550356) (lf 2751766537) (lf 2751766537)) (node (lf 876635) (lf 9372080983420424912926) (lf 876635) (lf 876635)) (node (lf 1117024664621449384) (lf 1071955127001006092) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 83417800140907063963435012) (lf 3342701) (lf 846761396367786010) (lf 83417800140907063963435012)) (node (lf 1071961176664227982) (lf 6862900447727854010392) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376054855) (lf 7084333445201925619756) (lf 6376054855) (lf 6376054855)) (node (lf 9372026984762365821102) (lf 14899634270) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1286173) (lf 878300893853155356) (lf 1071977664975962144) (lf 1286173)) (node (lf 8120639529) (lf 9371954879332323426328) (lf 8120639529) (lf 8120639529)) (node (lf 139103053717661) (lf 8855301942174068244526) (lf 139103053717661) (lf 139103053717661)) (node (lf 2089207) (lf 1062924286098145288) (lf 2089207) (lf 2089207))) (node (node (lf 53328528793625) (lf 1008913530458210348) (lf 8781695117560772362300) (lf 53328528793625)) (node (lf 139100905971885) (lf 8855301932278463594524) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081112293) (lf 9372026958916594040896) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023841393) (lf 8117306059743079727116) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 286739) (lf 116061638510497148122693696) (lf 108861046964236) (lf 286739)) (node (lf 55528894275619) (lf 1035935128356700206) (lf 15838740588) (lf 55528894275619)) (node (lf 12953575583) (lf 9372062967922403770396) (lf 12953575583) (lf 12953575583)) (node (lf 128108608413863) (lf 8855464099248444571744) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 352267) (lf 3391797) (lf 9530507278) (lf 352267)) (node (lf 90068884532267570048622602) (lf 1035951072684589152) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15906611405) (lf 9297942731852075089960) (lf 15906611405) (lf 15906611405)) (node (lf 13429788193594314358828) (lf 98416223846420) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 7822230220957885309060) (lf 3441021) (lf 122056126218266) (lf 7822230220957885309060)) (node (lf 1482931) (lf 8264916047727113371672) (lf 1482931) (lf 1482931)) (node (lf 794709) (lf 7896071249239915102252) (lf 794709) (lf 794709)) (node (lf 1007715) (lf 999920075568562268) (lf 1007715) (lf 1007715))) (node (node (lf 51131384569869) (lf 774706006654812190) (lf 130852890460196) (lf 51131384569869)) (node (lf 855787295844221082) (lf 9371657643955939688476) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862863) (lf 7822284277342989189172) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114816747) (lf 129751499767816) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1335443) (lf 3260685) (lf 8781641047976964751372) (lf 1335443)) (node (lf 99517145063557) (lf 1135014320561684532) (lf 8781713149551467921500) (lf 99517145063557)) (node (lf 106115624304824) (lf 9371720695450234617886) (lf 106115624304824) (lf 106115624304824)) (node (lf 8121032807) (lf 9298276037806919712880) (lf 8121032807) (lf 8121032807))) (node (node (lf 9961593097067773902854) (lf 3408193) (lf 1044916484389994516) (lf 9961593097067773902854)) (node (lf 7315234853) (lf 1080990367493259366) (lf 7315234853) (lf 7315234853)) (node (lf 16040845519) (lf 9298023796645367906344) (lf 16040845519) (lf 16040845519)) (node (lf 9298240007368015970476) (lf 127555362160672) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 18143619751945) (lf 878296495538143256) (lf 8781713113267584204826) (lf 18143619751945)) (node (lf 9002857885867424759972) (lf 7822230218754297856024) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853203) (lf 8486511174787770613804) (lf 14832853203) (lf 14832853203)) (node (lf 1859763) (lf 5682236760618164142088) (lf 1859763) (lf 1859763))) (node (node (lf 990895282651873428) (lf 1144001176099864606) (lf 13288128554) (lf 990895282651873428)) (node (lf 35738221977645) (lf 7084324429206577840156) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690051105) (lf 8265105217603160948794) (lf 53332690051105) (lf 53332690051105)) (node (lf 114852565098911132447113276) (lf 6936642381429482881036) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074183301) (lf 3244315) (lf 693632410088325134) (lf 11074183301)) (node (lf 11342766243) (lf 1026926277485690944) (lf 11342766243) (lf 11342766243)) (node (lf 1035945575865442498) (lf 9150449838557864919070) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905372803303) (lf 806222408020246540) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10134659219) (lf 3514795) (lf 127553281785876) (lf 10134659219)) (node (lf 1433647) (lf 6198808653873847435288) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 8855473075661373751336) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735783) (lf 130853897093162) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85231410240267290920763402) (lf 1080971123154092056) (lf 14764703776) (lf 85231410240267290920763402)) (node (lf 1368215) (lf 7896161310237346398232) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441861148) (lf 9150395804158429397038) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16712114357) (lf 6936669400828223897608) (lf 16712114357) (lf 16712114357))) (node (node (lf 122608365592731) (lf 1080956278874701864) (lf 1071986461069115434) (lf 122608365592731)) (node (lf 103916399665309) (lf 9297969746852769595420) (lf 103916399665309) (lf 103916399665309)) (node (lf 15772442787) (lf 8486511185782886891584) (lf 15772442787) (lf 15772442787)) (node (lf 115457138711704186634747998) (lf 8781343810401557757964) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 738668407033200654) (lf 13356032135)) (node (lf 89464347826474012186542088) (lf 1080980471888609364) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1794253) (lf 7084324435803647606824) (lf 1794253) (lf 1794253)) (node (lf 7449960491) (lf 98415820488718) (lf 7449960491) (lf 7449960491))) (node (node (lf 99516071190675) (lf 3309935) (lf 1062934181702795290) (lf 99516071190675)) (node (lf 4362461225) (lf 8855148807692109463576) (lf 4362461225) (lf 4362461225)) (node (lf 122609976533143) (lf 9150368781461153497132) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129856946281) (lf 16577790056) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 51129505521691) (lf 954848892238331932) (lf 1071984262045827104) (lf 51129505521691)) (node (lf 12416622745) (lf 9372026936926361485336) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811278492) (lf 8265096203806836424750) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658034793) (lf 90169080578056) (lf 8658034793) (lf 8658034793))) (node (node (lf 53330676293661) (lf 1080958477897957420) (lf 129755660517446) (lf 53330676293661)) (node (lf 9298023808194401697964) (lf 8412670146501176623132) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099008067021611234) (lf 8265105231896812109908) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023808609) (lf 738667313292935180) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1106053) (lf 3326211) (lf 129751768203276) (lf 1106053)) (node (lf 55528894341157) (lf 1116999921649516590) (lf 8707854103567829532742) (lf 55528894341157)) (node (lf 17114325179) (lf 6641584558137745408030) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394278) (lf 9298240000213807661152) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1155085) (lf 3359031) (lf 693635708623208468) (lf 1155085)) (node (lf 3020251173) (lf 1135030264486920288) (lf 3020251173) (lf 3020251173)) (node (lf 7449731143) (lf 8855247895680004816936) (lf 7449731143) (lf 7449731143)) (node (lf 130307900350637) (lf 16577151002) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10268893331) (lf 3383707) (lf 10335813658) (lf 10268893331)) (node (lf 1482805) (lf 9297933715856727310360) (lf 1482805) (lf 1482805)) (node (lf 696345) (lf 9298023798844391161900) (lf 696345) (lf 696345)) (node (lf 2056437) (lf 120958292590684) (lf 2056437) (lf 2056437))) (node (node (lf 86322065875085) (lf 864777999202385950) (lf 8707854084876131860516) (lf 86322065875085)) (node (lf 1126004372998078618) (lf 7084306414808068325404) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245099679) (lf 9298023803242437673012) (lf 122610245099679) (lf 122610245099679)) (node (lf 16846119099) (lf 8560280116893024223240) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1089541) (lf 3211535) (lf 8781650055176219508748) (lf 1089541)) (node (lf 125905692565637) (lf 1008908580441292858) (lf 1071986462277091436) (lf 125905692565637)) (node (lf 12953567416) (lf 8412499010814847860766) (lf 12953567416) (lf 12953567416)) (node (lf 7584161893) (lf 806222407751811080) (lf 7584161893) (lf 7584161893))) (node (node (lf 10671480967) (lf 3195211) (lf 90169885884436) (lf 10671480967)) (node (lf 33538124849165) (lf 1117024658312331376) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843407) (lf 9371900844932887904296) (lf 1843407) (lf 1843407)) (node (lf 69826572574823) (lf 12013830180) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 84122774184073) (lf 878300893584719896) (lf 1062939679260966944) (lf 84122774184073)) (node (lf 93696104730989123072213014) (lf 7896044216647034552344) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 9371954890327439704108) (lf 16846151899) (lf 16846151899)) (node (lf 8389599349) (lf 6936615357632695353352) (lf 8389599349) (lf 8389599349))) (node (node (lf 18144022454287) (lf 878297596123529256) (lf 15838576682) (lf 18144022454287)) (node (lf 68723839311917) (lf 9150359765465805717532) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838173) (lf 9150620990736868098106) (lf 8657838173) (lf 8657838173)) (node (lf 139105067049149) (lf 8559955859918876213260) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1543577607) (lf 3440925) (lf 84671925010446) (lf 1543577607)) (node (lf 11745419427) (lf 1080971125838446656) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489704943750) (lf 8855446048566051340318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388457) (lf 98415686270988) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14161240211) (lf 3539301) (lf 8781541973183208931348) (lf 14161240211)) (node (lf 25841409253391) (lf 6862891440528599253016) (lf 25841409253391) (lf 25841409253391)) (node (lf 134705007206549) (lf 9150666016837537234984) (lf 134705007206549) (lf 134705007206549)) (node (lf 140203773485287) (lf 1071960077420576828) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 85232590957989897410068490) (lf 1144021517937393688) (lf 15972810784) (lf 85232590957989897410068490)) (node (lf 1515577) (lf 9298113859841822457880) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 8486340039101441851438) (lf 123709890977949) (lf 123709890977949)) (node (lf 16443547861) (lf 8707556831907562078216) (lf 16443547861) (lf 16443547861))) (node (node (lf 999886538786652302) (lf 1144021519011135528) (lf 122058407919676) (lf 999886538786652302)) (node (lf 139100906021021) (lf 8486340029205837201436) (lf 139100906021021) (lf 139100906021021)) (node (lf 13134604257418583777378) (lf 9371954901322555981888) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 140204578824415) (lf 9395503116) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 2751668233) (lf 3195179) (lf 8707601871202370748430) (lf 2751668233)) (node (lf 101716168319113) (lf 1144030866671910996) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794255) (lf 8855211866882985787432) (lf 1794255) (lf 1794255)) (node (lf 16040943843) (lf 891811142040076302) (lf 16040943843) (lf 16040943843))) (node (node (lf 117108525703317) (lf 3252619) (lf 8781388854094412939290) (lf 117108525703317)) (node (lf 7583670313) (lf 7084306412609045069848) (lf 7583670313) (lf 7583670313)) (node (lf 1108007568553853078) (lf 7084360466799689891884) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7584211049) (lf 16577839214) (lf 7584211049) (lf 7584211049))) (node (node (lf 33537051025421) (lf 1008892087766876188) (lf 990882084149346340) (lf 33537051025421)) (node (lf 16711688377) (lf 6198817663272125448220) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 8486529190285791756334) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121531563521933496) (lf 9127149576) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 87046201075363972919820312) (lf 1144021519279570988) (lf 127558113624156) (lf 87046201075363972919820312)) (node (lf 9298023808193998979228) (lf 8855446047466539712540) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099008066820260004) (lf 9150593983432754987092) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70927023611969) (lf 990868890009813004) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 8191246158425383026700) (lf 1597573)) (node (lf 95119098552483) (lf 878304193998700596) (lf 8707863110767084290118) (lf 95119098552483)) (node (lf 1581121) (lf 8412471989217083588638) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 9372081019704308629600) (lf 1908841) (lf 1908841))) (node (node (lf 9887652997285959254020) (lf 3522871) (lf 8559982885914686996500) (lf 9887652997285959254020)) (node (lf 33538124898341) (lf 1080989264223535204) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449731087) (lf 9297996775047603634216) (lf 7449731087) (lf 7449731087)) (node (lf 139104396091597) (lf 1062947928685772826) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10671546515) (lf 3539327) (lf 8191345245313766752282) (lf 10671546515)) (node (lf 93091568025198314593337364) (lf 7822203197156533583896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120967193) (lf 8412670155297269645356) (lf 8120967193) (lf 8120967193)) (node (lf 2056439) (lf 1062977067421630568) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230797) (lf 963857191004717086) (lf 8781650068370359042084) (lf 121506572230797)) (node (lf 35738222026781) (lf 8486258964412544385052) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265145767599913156766) (lf 9150666023434607001652) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889492573) (lf 8781713103371979554824) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1409392645) (lf 3326223) (lf 1044912087954685964) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 1116994971498381370) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 7084360459103108497438) (lf 1630403) (lf 1630403)) (node (lf 7047258153) (lf 12013600776) (lf 7047258153) (lf 7047258153))) (node (node (lf 7600842271574514024582) (lf 3195229) (lf 990873288056324116) (lf 7600842271574514024582)) (node (lf 130304812884133) (lf 1144046259834699888) (lf 130304812884133) (lf 130304812884133)) (node (lf 1974497) (lf 9150593959243499175976) (lf 1974497) (lf 1974497)) (node (lf 110621361578709332567834702) (lf 98417297588260) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 101165338640532) (lf 878307490654584856) (lf 122052099260448) (lf 101165338640532)) (node (lf 1515671) (lf 9297996766251510611992) (lf 1515671) (lf 1515671)) (node (lf 9224371956933029675162) (lf 9150666019036560490540) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566549) (lf 5682263782215928414216) (lf 8389566549) (lf 8389566549))) (node (node (lf 52229017165839) (lf 878307491728326696) (lf 1062958370958917674) (lf 52229017165839)) (node (lf 95507501207548606221221916) (lf 7084333436405832597532) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15101321437) (lf 8265096213702441074752) (lf 15101321437) (lf 15101321437)) (node (lf 139104127525053) (lf 693631310576697356) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 9597689991) (lf 3178785) (lf 738668406630514702) (lf 9597689991)) (node (lf 15503515783) (lf 1135014321366990912) (lf 15503515783) (lf 15503515783)) (node (lf 860169) (lf 9298194927933650157598) (lf 860169) (lf 860169)) (node (lf 9150666052579048063144) (lf 16577036300) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 29139004497941) (lf 3178861) (lf 8781641052375011262484) (lf 29139004497941)) (node (lf 104465350049934) (lf 8855139800492854706200) (lf 104465350049934) (lf 104465350049934)) (node (lf 134154714497172) (lf 9372062974519473537064) (lf 134154714497172) (lf 134154714497172)) (node (lf 140203773255855) (lf 16577511494) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 8043492070650799079562) (lf 878294296783290396) (lf 1062958370958917664) (lf 8043492070650799079562)) (node (lf 8120639541) (lf 9150548914451132366872) (lf 8120639541) (lf 8120639541)) (node (lf 123709890928797) (lf 7896071250339426730030) (lf 123709890928797) (lf 123709890928797)) (node (lf 991351) (lf 9127067656) (lf 991351) (lf 991351))) (node (node (lf 18144022470681) (lf 878304193461829676) (lf 12617515068) (lf 18144022470681)) (node (lf 106115557073053) (lf 7822284264148849655836) (lf 106115557073053) (lf 106115557073053)) (node (lf 13134604257418583777316) (lf 9298194946625347829824) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 1148555360443678910) (lf 1062926485121400844) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 92919001325703) (lf 3326251) (lf 103363622961166) (lf 92919001325703)) (node (lf 828755251310133384) (lf 1035945575126450262) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925315) (lf 6641611585233067819048) (lf 1925315) (lf 1925315)) (node (lf 68726792478821) (lf 1062947927880466446) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 99516339626117) (lf 3449251) (lf 1071941381091835930) (lf 99516339626117)) (node (lf 11216124835161132335144) (lf 9297915701458217795608) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 8120885333) (lf 9371756731943835041836) (lf 8120885333) (lf 8120885333)) (node (lf 8657969257) (lf 2023552) (lf 8657969257) (lf 8657969257))) (node (node (lf 33537319477269) (lf 1080949681804935196) (lf 103365099356196) (lf 33537319477269)) (node (lf 9150449853405299277976) (lf 6862900449926877265948) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105784551419033653416149022) (lf 9150666020136072118318) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2056315) (lf 103363220307976) (lf 2056315) (lf 2056315))) (node (node (lf 1335331) (lf 878307492130979886) (lf 127558247841886) (lf 1335331)) (node (lf 4228341807) (lf 8855464061865049227292) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798886) (lf 9150666041026793046100) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926889525345) (lf 1071933684510441484) (lf 70926889525345) (lf 70926889525345)))))) (node (node (node (node (node (lf 155655) (lf 70926620958785) (lf 8560136003903971360780) (lf 155655)) (node (lf 15235080355) (lf 1008913530592428078) (lf 130857453863016) (lf 15235080355)) (node (lf 8523341855) (lf 9298239962830412316700) (lf 8523341855) (lf 8523341855)) (node (lf 128108608643239) (lf 9150593984532266614870) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 106507) (lf 3309873) (lf 127552879132686) (lf 106507)) (node (lf 32438747504683) (lf 1144031962425442390) (lf 32438747504683) (lf 32438747504683)) (node (lf 1810637) (lf 8486285992607378423848) (lf 1810637) (lf 1810637)) (node (lf 13429734148749317144620) (lf 12013699092) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7822230220957885309074) (lf 3375485) (lf 846761400931418138) (lf 7822230220957885309074)) (node (lf 434227) (lf 7084324427007554584600) (lf 434227) (lf 434227)) (node (lf 991319) (lf 9297996777246626889772) (lf 991319) (lf 991319)) (node (lf 132507124990184) (lf 1071965574978715718) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 33537050976269) (lf 1135014318951071772) (lf 122056797306916) (lf 33537050976269)) (node (lf 105016045559963) (lf 8855148809891132719132) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195679) (lf 8486340042399976734772) (lf 123710025195679) (lf 123710025195679)) (node (lf 16980599019) (lf 120955406614536) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1204363) (lf 3178765) (lf 8191345237617185357836) (lf 1204363)) (node (lf 99517413531813) (lf 1035935128759353396) (lf 8781650099156684619868) (lf 99517413531813)) (node (lf 4362543137) (lf 7822194193255813709854) (lf 4362543137) (lf 4362543137)) (node (lf 66528037642343) (lf 9150666050922397696102) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7527046286980775231620) (lf 3178813) (lf 9932374036) (lf 7527046286980775231620)) (node (lf 59926403964941) (lf 1135032463510175844) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972615) (lf 8486367057400671240232) (lf 14966972615) (lf 14966972615)) (node (lf 9298240007368016167116) (lf 2023456) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7895918115861830975622) (lf 878287699444989976) (lf 8560289133987883630618) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 9371729699350954491928) (lf 103915996881045) (lf 103915996881045)) (node (lf 6241869851) (lf 9150548925446248644652) (lf 6241869851) (lf 6241869851)) (node (lf 2056403) (lf 129754385612908) (lf 2056403) (lf 2056403))) (node (node (lf 121508719730829) (lf 1080950781316562974) (lf 1044938474622779434) (lf 121508719730829)) (node (lf 33539064438813) (lf 6420241642551826022428) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 9150449853951027707962) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419772) (lf 5682263784414951669772) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11074084997) (lf 3326229) (lf 666610812324053006) (lf 11074084997)) (node (lf 3154452519) (lf 963877535526600768) (lf 3154452519) (lf 3154452519)) (node (lf 6912925767) (lf 7896071241543333707806) (lf 6912925767) (lf 6912925767)) (node (lf 132506789404901) (lf 1062947927477813256) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9530605704) (lf 3277151) (lf 108861583835156) (lf 9530605704)) (node (lf 129753983254668) (lf 1144052853146370172) (lf 129753983254668) (lf 129753983254668)) (node (lf 14698602707) (lf 9150611973642008690728) (lf 14698602707) (lf 14698602707)) (node (lf 132507192090855) (lf 120958292295722) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 50031738724379) (lf 1026927927625547800) (lf 1044938474622779424) (lf 50031738724379)) (node (lf 1564839) (lf 9150449835259330035736) (lf 1564839) (lf 1564839)) (node (lf 68725718556701) (lf 9372080991117006307372) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980582645) (lf 8707529810309797806088) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606218076311) (lf 1026927928699289640) (lf 1062971565098647594) (lf 122606218076311)) (node (lf 106115557187741) (lf 9150368772665060474908) (lf 106115557187741) (lf 106115557187741)) (node (lf 15369789603) (lf 8265105220901695832128) (lf 15369789603) (lf 15369789603)) (node (lf 1139544861982818492) (lf 8191048000041778364428) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 11208351879) (lf 3326241) (lf 1044913185855111182) (lf 11208351879)) (node (lf 7046766629) (lf 1026937272601968724) (lf 7046766629) (lf 7046766629)) (node (lf 12175328519692063621130) (lf 6420241649148895789096) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1925227) (lf 98415686975500) (lf 1925227) (lf 1925227))) (node (node (lf 83418980732527781374738436) (lf 3162479) (lf 10335027226) (lf 83418980732527781374738436)) (node (lf 3154485289) (lf 7084261376612771282968) (lf 3154485289) (lf 3154485289)) (node (lf 52232641470535) (lf 8264925065921484406828) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372026984762097385646) (lf 15570108467) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143888236565) (lf 878304192388087836) (lf 1062971565098647584) (lf 18143888236565)) (node (lf 8120639513) (lf 8855464059666025971736) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811344076) (lf 9150449847353957941294) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2023655) (lf 74775380885512) (lf 2023655) (lf 2023655))) (node (node (lf 53330676293663) (lf 1026915282369413164) (lf 120959567364166) (lf 53330676293663)) (node (lf 139100905971869) (lf 9150449837458353291292) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307766132901) (lf 9298276011418640646208) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023841377) (lf 8191093036038052151308) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 548883) (lf 116061638510494949099438144) (lf 120955675049996) (lf 548883)) (node (lf 29140078370853) (lf 1080959577409585198) (lf 15972958318) (lf 29140078370853)) (node (lf 17114341567) (lf 9372080982320913285148) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 9298185957018279116896) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155211) (lf 3424565) (lf 8191246159524894654478) (lf 1155211)) (node (lf 90068884532266470469812234) (lf 1080987068958376032) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832738445) (lf 9371729708147047514152) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091627) (lf 98416625795098) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1237015) (lf 3473789) (lf 127553684439066) (lf 1237015)) (node (lf 1532083) (lf 8412490000317058220056) (lf 1532083) (lf 1532083)) (node (lf 8120967253) (lf 8265006130714777223212) (lf 8120967253) (lf 8120967253)) (node (lf 1007667) (lf 1044956071842349148) (lf 1007667) (lf 1007667))) (node (node (lf 85837127663781805736280084) (lf 783713205909569566) (lf 11006902308) (lf 85837127663781805736280084)) (node (lf 1126004373065261234) (lf 6346436651858344083484) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025097375) (lf 8265006135112823734324) (lf 123710025097375) (lf 123710025097375)) (node (lf 17114816731) (lf 130851011411976) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1597587) (lf 3293453) (lf 990868892426141708) (lf 1597587)) (node (lf 125906229469349) (lf 1144021519816441908) (lf 1071977666184069212) (lf 125906229469349)) (node (lf 106115624304824) (lf 7084333437505344225310) (lf 106115624304824) (lf 106115624304824)) (node (lf 66527500754985) (lf 9372063014101892137072) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9961593105863866925062) (lf 3440961) (lf 1062930883167911956) (lf 9961593105863866925062)) (node (lf 4094009357) (lf 1117019164512288870) (lf 4094009357) (lf 4094009357)) (node (lf 14966972559) (lf 9371810772940340330536) (lf 14966972559) (lf 14966972559)) (node (lf 9298226494919463764140) (lf 135805256138784) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2214797333) (lf 783709907374686232) (lf 1071941382300352538) (lf 2214797333)) (node (lf 9002857885867424759956) (lf 8855247886883911794712) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846135515) (lf 8855446056262632734764) (lf 16846135515) (lf 16846135515)) (node (lf 1728691) (lf 639585916024897544) (lf 1728691) (lf 1728691))) (node (node (lf 990895282651873420) (lf 774711504212951080) (lf 14764703786) (lf 990895282651873420)) (node (lf 35738221977629) (lf 7822194192156302082076) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838175) (lf 9150548933142830039098) (lf 8657838175) (lf 8657838175)) (node (lf 114852675792886373586534460) (lf 81373255860236) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 738671712145571973) (lf 3277083) (lf 6051225688587089690638) (lf 738671712145571973)) (node (lf 11745435815) (lf 1026927930309902400) (lf 11745435815) (lf 11745435815)) (node (lf 963883583311200390) (lf 9371810767442782191646) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132506789404841) (lf 806229005090111500) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403094675) (lf 3375461) (lf 129752305074196) (lf 10403094675)) (node (lf 3154468879) (lf 6346382606463792283672) (lf 3154468879) (lf 3154468879)) (node (lf 1744981) (lf 9150620980841263448104) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 12013535274) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85232590831888008332066826) (lf 1116976279800709144) (lf 14898937888) (lf 85232590831888008332066826)) (node (lf 2023591) (lf 8265096191712208519192) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441811996) (lf 9297969756748374245422) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980549861) (lf 84671522357256) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606218043535) (lf 1080971124227833896) (lf 130850474541098) (lf 122606218043535)) (node (lf 139100906021045) (lf 9371756723147742019612) (lf 139100906021045) (lf 139100906021045)) (node (lf 8634112179769926238370) (lf 8855446067257749012544) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 115457138711704186634747966) (lf 738667307118886924) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 7305658333200028598407) (lf 3457321) (lf 6936714440123032567822) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 1117009268907638868) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925325) (lf 7822194198753371848744) (lf 1925325) (lf 1925325)) (node (lf 16040960235) (lf 846775145766289422) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235091) (lf 3342703) (lf 738675004102967322) (lf 117108257235091)) (node (lf 7583686697) (lf 9297870665461944008728) (lf 7583686697) (lf 7583686697)) (node (lf 1108007568553951430) (lf 9297942734051098345516) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926084202605) (lf 15839158380) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 15944730714125) (lf 954870333855924252) (lf 127551939608608) (lf 15944730714125)) (node (lf 16711622837) (lf 9298275989428408090648) (lf 16711622837) (lf 16711622837)) (node (lf 9298154428528259072156) (lf 8855392014166615818286) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 113643749955258445950943288) (lf 7305649318299359805448) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 53330676293657) (lf 1080971124496269356) (lf 130855172161606) (lf 53330676293657)) (node (lf 9298023808194401697948) (lf 8265105201110486532124) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9003074085041039229092) (lf 9150548947436481200212) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70927023808577) (lf 846753699786473484) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 130851279847436) (lf 1138821)) (node (lf 55528894275589) (lf 1135014320159031342) (lf 8781641079862801956934) (lf 55528894275589)) (node (lf 12819226783) (lf 6862945487022662680606) (lf 12819226783) (lf 12819226783)) (node (lf 9076843046387410583718) (lf 9372026976508780085344) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1206980094170578948) (lf 3408183) (lf 84672327663636) (lf 1206980094170578948)) (node (lf 4094009387) (lf 1144037459983581280) (lf 4094009387) (lf 4094009387)) (node (lf 5302181903) (lf 9297969753449839362088) (lf 5302181903) (lf 5302181903)) (node (lf 139104127639725) (lf 891811142845382682) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671562903) (lf 3408255) (lf 8117459189826991996954) (lf 10671562903)) (node (lf 33538661720085) (lf 9371720692151699734552) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120868889) (lf 9371810775139363586092) (lf 8120868889) (lf 8120868889)) (node (lf 2007267) (lf 1044957171353976926) (lf 2007267) (lf 2007267))) (node (node (lf 103914386186389) (lf 878307491057238046) (lf 8781641061171104284708) (lf 103914386186389)) (node (lf 1548349) (lf 7822176177757792567324) (lf 1548349) (lf 1548349)) (node (lf 140202699612319) (lf 9371810779537410097204) (lf 140202699612319) (lf 140202699612319)) (node (lf 9372081034554964132026) (lf 8781641045777941495816) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 872488965) (lf 3244303) (lf 999876091680899084) (lf 872488965)) (node (lf 125906229436549) (lf 1008913531397734458) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953551032) (lf 8855220868584682405918) (lf 12953551032) (lf 12953551032)) (node (lf 62129454227497) (lf 98415417753608) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11745222791) (lf 3342667) (lf 8781388850795878055956) (lf 11745222791)) (node (lf 59926403915789) (lf 1117024662070427760) (lf 59926403915789) (lf 59926403915789)) (node (lf 1974479) (lf 8412724196293774934056) (lf 1974479) (lf 1974479)) (node (lf 62129856897071) (lf 16577232932) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101715094446217) (lf 837753102903230488) (lf 1071946878649925664) (lf 101715094446217)) (node (lf 1515699) (lf 8264979098121896673304) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 9298185928430976794668) (lf 14967070875) (lf 14967070875)) (node (lf 8121131093) (lf 78074452492296) (lf 8121131093) (lf 8121131093))) (node (node (lf 52229017165851) (lf 878300894658461736) (lf 15972810794) (lf 52229017165851)) (node (lf 33538661785629) (lf 9297933718055750565916) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510321697) (lf 9298239979323086733370) (lf 6510321697) (lf 6510321697)) (node (lf 139104664527069) (lf 8707529812508821061644) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2617319431) (lf 3490077) (lf 8117261024846317568014) (lf 2617319431)) (node (lf 15503515811) (lf 1116998270033264704) (lf 15503515811) (lf 15503515811)) (node (lf 860231) (lf 9150593953745941037086) (lf 860231) (lf 860231)) (node (lf 136904835899561) (lf 135799081615372) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7748434236364146507923) (lf 3359079) (lf 891794098670321684) (lf 7748434236364146507923)) (node (lf 61026049810447) (lf 7084252369413516525592) (lf 61026049810447) (lf 61026049810447)) (node (lf 134155184283858) (lf 9298239969427482083368) (lf 134155184283858) (lf 134155184283858)) (node (lf 131407411994799) (lf 13288128563) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 102815008792731) (lf 711654512359882780) (lf 1048608) (lf 102815008792731)) (node (lf 4362543157) (lf 9371900836136794882072) (lf 4362543157) (lf 4362543157)) (node (lf 139103053766869) (lf 9150422825756193669166) (lf 139103053766869) (lf 139103053766869)) (node (lf 16443547829) (lf 8781343808202534502408) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581552459926) (lf 783720902490964012) (lf 127555966140476) (lf 999903581552459926)) (node (lf 106115557138605) (lf 8855274910680699322396) (lf 106115557138605) (lf 106115557138605)) (node (lf 107598678076773038304280612) (lf 8855464081656258527296) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 140204578824383) (lf 990868890009731084) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9740061028098481635332) (lf 3244331) (lf 9529802766) (lf 9740061028098481635332)) (node (lf 128105521160357) (lf 1008923973604081750) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925327) (lf 9150359772062875484200) (lf 1925327) (lf 1925327)) (node (lf 16846282987) (lf 990890333842407438) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516071190661) (lf 3375481) (lf 10335109146) (lf 99516071190661)) (node (lf 7583834157) (lf 7822176175558769311768) (lf 7583834157) (lf 7583834157)) (node (lf 9076798001593970114710) (lf 7822230229749414133804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8657969263) (lf 1048627) (lf 8657969263) (lf 8657969263))) (node (node (lf 51129237069837) (lf 1008913529384468508) (lf 999889283538305060) (lf 51129237069837)) (node (lf 12416524441) (lf 6346391615862070296604) (lf 12416524441) (lf 12416524441)) (node (lf 53332690001951) (lf 9150611976940543574062) (lf 53332690001951) (lf 53332690001951)) (node (lf 136905708437688) (lf 999873890375516168) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10625756967207516225564) (lf 878300895061114926) (lf 129757136912476) (lf 10625756967207516225564)) (node (lf 4362592315) (lf 9150593952646429409308) (lf 4362592315) (lf 4362592315)) (node (lf 1099008067021611172) (lf 9298167936022699835476) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70926889590897) (lf 999876089398771724) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 8560181039900245147660) (lf 1138823)) (node (lf 99517145063587) (lf 878307492533633076) (lf 999907977518104646) (lf 99517145063587)) (node (lf 4362592289) (lf 8855193846986918133790) (lf 4362592289) (lf 4362592289)) (node (lf 62129454243941) (lf 8855473108646722584676) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10537246853) (lf 3359035) (lf 8781343814799604269076) (lf 10537246853)) (node (lf 24741897609229) (lf 1080989267981631588) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695943) (lf 7822284270745919422504) (lf 1695943) (lf 1695943)) (node (lf 139104396091565) (lf 1112519960179884058) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14429642899) (lf 3211649) (lf 8560280126788628873242) (lf 14429642899)) (node (lf 93091568007182266614972436) (lf 8264925054926368129048) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 991257) (lf 9150539918246993887276) (lf 991257) (lf 991257)) (node (lf 2023651) (lf 1071984266676387944) (lf 2023651) (lf 2023651))) (node (node (lf 121508719730843) (lf 1008893187278503966) (lf 8781713118765142343716) (lf 121508719730843)) (node (lf 68723839311931) (lf 8855193845887406506012) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194654) (lf 9298239976024551850036) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889492541) (lf 1071931486695702536) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 2483134469) (lf 3178773) (lf 8781713105571002810380) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 1116999922454822970) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 7084387480700872769566) (lf 1728707) (lf 1728707)) (node (lf 8121098345) (lf 16577003528) (lf 8121098345) (lf 8121098345))) (node (node (lf 9597722761) (lf 3277149) (lf 1071938082556952596) (lf 9597722761)) (node (lf 130303739076749) (lf 1135043454868357240) (lf 130303739076749) (lf 130303739076749)) (node (lf 131956429406412) (lf 9298167911833444024360) (lf 131956429406412) (lf 131956429406412)) (node (lf 110621361578709332567834670) (lf 103366105989162) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 101165338640520) (lf 954846693215076376) (lf 127550328487968) (lf 101165338640520)) (node (lf 2023609) (lf 7822284261949826400280) (lf 2023609) (lf 2023609)) (node (lf 1810525) (lf 9298239971626505338924) (lf 1810525) (lf 1810525)) (node (lf 8389566517) (lf 6051198663690790535176) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915343) (lf 954870334661230632) (lf 999920069864292394) (lf 52228882915343)) (node (lf 95509714830349899919622172) (lf 7822203199355556839452) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15101313244) (lf 8855392024062220468288) (lf 15101313244) (lf 15101313244)) (node (lf 1139548161054703836) (lf 693631311247785996) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10134560903) (lf 3211553) (lf 78068144406542) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 1144019867797536832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 745551) (lf 9150666011339979096094) (lf 745551) (lf 745551)) (node (lf 1080992019110461608) (lf 999897532962947084) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 46731190542357) (lf 3195245) (lf 8781650059574266019860) (lf 46731190542357)) (node (lf 130854635823270) (lf 6198817661073102192664) (lf 130854635823270) (lf 130854635823270)) (node (lf 1098999269653364884) (lf 9372080988917983051816) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372026984762366017742) (lf 14764703795) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8043618172539944263818) (lf 878296495806578716) (lf 999920069864292384) (lf 8043618172539944263818)) (node (lf 4362543145) (lf 8855446045267516456984) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218701) (lf 8265006131814288850990) (lf 139103322218701) (lf 139103322218701)) (node (lf 1040503) (lf 990866690986475528) (lf 1040503) (lf 1040503))) (node (node (lf 35736342749213) (lf 864785695783780396) (lf 8191345264005464424508) (lf 35736342749213)) (node (lf 139101174472877) (lf 7896071240443822080028) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307766132963) (lf 9371981922920320254016) (lf 130307766132963) (lf 130307766132963)) (node (lf 1148555360443547838) (lf 76974404141068) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10268778629) (lf 3178801) (lf 846754803861651470) (lf 10268778629)) (node (lf 1044936279962468516) (lf 1080981567642140758) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1925339) (lf 6862972514117985091624) (lf 1925339) (lf 1925339)) (node (lf 68727060930661) (lf 1071955127135223822) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117110136348821) (lf 3473785) (lf 84670985617434) (lf 117110136348821)) (node (lf 1369155862459154472) (lf 9371702677753190219800) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 5839167513) (lf 7084387488397454164012) (lf 5839167513) (lf 5839167513)) (node (lf 132507192107241) (lf 990900781685899334) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 51129505521685) (lf 1080971123422527516) (lf 8117414159328276348964) (lf 51129505521685)) (node (lf 1531963) (lf 7084261378811794538524) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 9298239972726016966702) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523849851) (lf 8117414143935113560072) (lf 8523849851) (lf 8523849851))) (node (node (lf 2885984291) (lf 954858787842981934) (lf 129757271130206) (lf 2885984291)) (node (lf 4228341791) (lf 9150611967044938924060) (lf 4228341791) (lf 4228341791)) (node (lf 108203214755541699262988326) (lf 9298239993616737894484) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70926889525313) (lf 76974404222988) (lf 70926889525313) (lf 70926889525313)))))))
set_option maxRecDepth 524288 in
private def p40483 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a5601b826b25294d363048450910f2324443534b804e006424880a6a69309ec09b8084a68f021c01e817b012d4d161249238a68700f404e92590d0d4bfe46488e28b470ddc09f459f8b4611d42cf4ac788ee11fc2ce4ac38da21b242424abf823e13c244ac765082a22523efc7650fbd0e361e9878b0f810cb618783cb065e0cb41c6804d0442033c0194a5f861e4bfa52dcac3157e296c3f18a5e957f1fbc3fd8ac695732ae452b8abf0ffe2ad292bc1ff24ad20ce419890310394d06049809103a922de45b8466a5ff104c1c647778ec61dda410c8f510411dee3b1877a9493120423c85a11492166a489d2ff12254cfe41a931b920a237a4a7c519129d49de3b19276a62b024c048931aa5eb0dec93b4a4981260244206893b8246074a494c92914924c544a04929a5ea24a449d52f583de4bd299ec65926594cee0478017003e024499cc085018d4cde207933586ea10d21c2c309028a0e12999c30907094cc60498091265f0cf419c81d2a647024c0489322922b2454489532b8ec61d2c3bb837b26554cb63b183790ee94cae00b801f0e961ddc1bc8084a65314a40df814ea64f0d2421a53258196053a97ec40b25f94c8e2068435067a074a990c14f263f497c413531d898213ca98dc41705ba4c661a681d2a0b711c423c84be91fb416c16790fe911f23f4447531781c20c7244fc915113d24a60f38928a62b078c0f7899ea627093c16e833904fd3f6620b82dc9f47024c048808f1fb23ef40df8fa2a5d3195497453118c9e4c32987c7650c9e1b34142530d84a6185a985d0a71f5e05a484b488d82d2427a40bc817111a0c72984c5df0e614c1e07090cca5a31d8c1bc92d0a60b1d942c487df069213da981c7630cae1dd21b3c76325a1070618483ff028a1d741b3811103814c063a786990f7d4bee2068434a58f1d8c1bc87470cb21dd284dc65925b1425639387c291331064371485986e2103c21741c183820cd444c88589f4f42547d34893882a4bea40cc81911250c76183831ca08f1d943c287da9f67024c0479047258e3ecc0b4909aa58f024c04881bd036e411284ac0d90126023c9638093011e4252855c17321cd42560bd816702fe3f12823c0930122411c85581bf21294bfe48a88f695732ae43fd87f714a52ae655c880514b521be478886ea5fb024421a833b05b94bee049830f0f220e527dfcfd11fea05b47df48fb91fa23ea97cd2f9152e1f8c54952f98ff21fb456352f381224bca97bc74f0f854bd60f2899486670c3419952f38da60b8296ec093061e4b72978c7850f814b8e16186a3047d076696988f883ab07541a481d8a58f4b8c0c481731f793e9e049808f1f4e4b1a977c1f325db20a4975c90510bd4ba63a786990bda4b9e39287bea5cb1d4c3e152c78126023c9724fa7a58e3e9a972d2c721314b8e049808f1fae42a40b790e8a5c3103c21a52dfa23e40a40b49160a5bb10241c648db91e2236a96dc7630e924b5c19d8774a5b31d8c3a6836f0ee94b5e2e18616a5ab22b4969c90b111922563c887de9037206c44a833491af245446b52d18e8e1dd2967c18321294b363c28730a597182c1a952c98eae0cc27d3d09503063e9a963d2c51f5205b47d852c582ee05a4854524f861e493a961c30f0eca1e4439852c1861a0cb2198c30d06614afe0478029002e08fc11e83e505912b0e55f8ac30fd2295a1fec3fd050e1e041c1c3090705493e3c8924e85c71e143ee42e185c20d1c17152bd9626143c58452bb8406097a422c8eb10894ae626084dc8f8f14c40ae47c58f8e1c543e252b7861e1e2c1c952b58ed2046c26084f0a53b0c3c1c647798ec61de2650c763253917de3b382570b9618522f8ccab194213f464f44378e2a1c9c26d41418be21c5c2fb413b82820cf409d4433886e0ce421952b3995e328c3f68caa8ef30de43a58778a563375470b88051c354abe6f08e2d0fd238ba956c7550bd94aae20787dea5530d1c21752a786ea1dea44cc8fd1131114621e8450a5371d8c1bc877a89c34a6c1a487e089b3136438c84e0a54b1c5439384d6a547046c09f529b8eca13c439387da850b094c30c428185020cec1424b53a5362d4c5ae84f916c14a8607d84dca53f0dec3bd529d86f61de294dcb4d16b213f45a74b4d8a06143c5a649c98c5a19144e452998e921dca94bc03f05564a5604c929385fe4a46414890511010a2e046828aa51f240c439528d8a9a4a2e41688bf91d622fa43dc74f0e61204e409887aa51319bc242486d919221b2943c5330e614a16380866f0d5521d64828874a5070b4c0575281815e496e92d8874a4ff14dc2425257807e495c04cc087013149f625186e2a4f71c1435552798cda0b4414552778e8e1dda057c089015d49d61bc827ca4e70dcc21a52718de21a1a937c66b0d0d49b619a888b122a2252935c8731206209a934c05b015d499e20d878524a9499604680af08c20a2a931c82724c3240c419525f9206212292ec84b24b7241441a525991c623244175257843620ac434c8f510d149563b285910fbd494e07580f1006549463b3825306a5493e20a8394a49b10543c88390a49712c405e524986e604fa923c7650db6491612d861aa487490c7138637199d490e30f862519a949061298614a47f187c2e085d6a47b028c165523b823613c291cc5c10bf948de10e82290065) (ReplayFast.packedGroup 6 0x50ee2d4854aa4ff12b493f543980c600caa1bc79d0df61a22a1ac2cf08ce20d4057446790ea022433582cf08ce00441454013802622daa19c2cf25024d7aa18c28b10fa22daa17c053250550b6304865ea8570184042538b840a4e2aa14c7d906a5509e16b828aa84b12ac03482cd0179508e452891ca843062401e809ca83f11942a6541d8196054aa0dc0cf02b9506630486e2a82f014c05653db85664da29cdc4a9089d4e2e2f086030b9d4e26255806901794d8e00080aea6bf19ac167828ca69b16849a2c791082a0e3a994c2d324d14c860df89052623001c05652c58cd20b4c36152a180d222aa93cc0af00120a2a91cc30f27b5415e045935e969b059c9cd4921807a4c82485c2b120ad07060ee81c0921312b49c5490581164ca2481c761268923d60b792c491e31d6495044e18eca1382473c51d16990a260468288851f023414748d38ec248e22ffc7610bfd18063b086008bfb1d842fe4291811a0a42146c08d0519233604692788edf1d743b747d18ebe1f423e6c75f0f991f4e3af87d28f9f1d7c3e74155811605520a6c08b0299054e045815282a3022c0a8414f8116053a058c08901610c66183831886370c1c18d431f860e0c7a055c089015502ce04480b2815b02240564097810e025a04dc08701350276043809c91630c3c9c448ab89524d32452c8b1114921c64588870802722ac009487d915621f2429c8ab10a5211e4558846907b22ac41e4467920a119a42bc8cd10ad234647888d28e23242c38848c992162422462c90b11a1228648588a09173232449048a9919222a2408c8f5102122d647a88b8912f240c44b48b39206239a44dc9031189119e45a8466912f22cc233433591360cd240ac8970669004e40a8012902320440095269892e022493452f58ec64bd2986c76726194c0e3b39310957f132455f42e38eca0b8a96dc37926054b5e32492daa5571d9c96b52a78eca4aaa3e3c0930f8d4a7e3b1929ea5331d8c94c524b8ec64a9a142c7670509057e049815e82b7024c0ad4161812605820b1c09302c5115621e8454889b10f422652458122492a05ec09101791f6e3b287da872b0c3c1ca4393861e0e4a3eec7650fb90576049815c899b10fc26640a7811e029a3bac7630ee91dce3b187728fc31d943f040d78626035a197c30d065d185e3b38616a4831d9c922461b8ece186a309c7670c2548ee3b392408c2b1d9c30a46198ece1862229c43d08a5113e21e844e8b9f11042e7420986220822475c769247513be3b484ee89ef1da427b44f18ed213c227ac76909e91c8e3919362918f23ac4635321810e05bc0659321013950562548484a80714bca01541388d211d42b448ed919223b29a1c0870cd60a9c9a154118f961b0aa07c04d0479503602f806106a5502e33486c2a8131e8c2a65349826616dc0fd4243808a4d2211dc243003608eaa03c4c30a7950160e28352a80714b4398540184f60d4a9ffc81310a14ff616682fa913b0cd4458889c9097241442553fb805a0422975c54d03f622f697588bca207199433185c30c353f068728fd31f8205b480250e5a1ca05a40c19102a1cb45140bb90e4a0af0acc82b53f9903e20a64828828a7ef08ac14053f5887e12128d4c2b3053246a29f9d1d327e31e748ee505785363fba825c42923b94116825817903164112825d04b02e2415a9b6c09326d94936187924ca7df292c53087ed14b14fb62958568a7d71e3c3ef53e98f461a229f3c8950dc94f9601b826b01324f8e9488304a7c3336c65f87ed19bd4f7e9488300a7bb1f141648d3ea7b74e242b653d986e64ea409c4391861e104c1c84fc5897a378a7decfbd030205ac0c28fc49f7b4f640c681791f794f667eb817521d14f5e4d889e127ab0bb44ec44f38ed21c6427953d38b7215329e8c30f07214f3e14b82af1ff524ee2cd841712754f363989395088212129e5c86303e14f2619d82dea78f09ac18253c588420c02444c8ab11114eee00a93baa787130439848f3826601da388c8f30e214dae9b58be8a78301240ca93bf819e042a9dec02304794eee011823890b7233442d53b98a162f7a9dbd25f114d118e231809aa76b174434353b382d24ec60db85b1275f04cc0f953ad825e00e407353ab804a1212420c90510814ea61a4842ca74f20b443181faa74b04bc07353a38e0612fa9d0c59b0ed2048c279484391ea210a9cfcb2b074a2cc29cec24f05bd0e3e187838ea73704b4992939983e22126424890310b94e5e1c08b7c90cf22ac433531d8ed24c729cac6770cea1cc29c9c42103ed4e461648baca71f032c072538d805e12129c5c7d90b414e263c5838ea70f110439853858b62327609981fa91bf241446f4c97993a0e6464b48df91be1a229c1c37308594e062d5854ca6ff04dc1a9532588c6117c992537d85620abc8104831915620c2431c8eb10c54dee440830090e721cc481887ea6f3241445e53778ed213ca9bac52b0b414dce3a887c0a6e306142a6536f8126033c3e3536d819e14dc0ae536b814634529b4c03701314d9e3b487650b494d963b487650b354d8e1a1872d0c294d8613a8084a6bf05a49a380cb2641213e475884ea6bb0e0489c535b80c611429acc267252d4d5e12d82dea6ab4d3c04c53538f460ae40c6868924b2026a9a8c313062200ca9a7d2590d11238e46488e30d11)) (q (ReplayFast.packedGroup 6 0x3f867f0900905523fa2ae9c053015557463bf95890f522d76464891696b35744ae98b590a322d72ae9c51f0a36381aae8c5010a0e14245b04fe185660ab41588fe0ab9f2c54588867f161d545639c9514ab9b206448855cb8c5218fc3218cceab9311fc23a95c78ece1d9436f55c582ea026aae1c06b08a157060268102ab7f11ec240834500de4d4292ec5d31d692d4e180954324d1241692e890491cf2d4c47395bf0a0a13fc6fa55bf9bde144470348e78a2e239c2858decab7b56f4adf86430c6a331aadfd5bd19aa18f471155bd8c7e191431c8cc4ab77503404255b989a256d2adbc2b30de21a22988d311029d56d60c495a32b674a2c2a555b18a4e15322b8c063089d15ae2b5846d0ae1512e14d82cf0602220443f887524c2512ca9055af8602220443f882924c2026400080aaaa070b4ca8155ad82d20acc04d55ab813a20c4477534fa69e0272a1dc4d1287556a609b83230205569e417883b0132000405655a58cd60a3aad1c03d0312025aa7fc12d02ce032c073883f24c2497ca7f55a1847208f432992d88d631f843ed83390e2a1dda354c6a908de1ac2acfc6cf2b3b096c30a559b8a6e057aaccc589254e1c9c475425580664d4412a8352ab2f1e1c3c48484ab2b0dec09f4405880a1f3aac9c01500460902ac8c2d10519563e03188aaaa9300fc2e99548ab1b1e143df53338f064ccaac5c73d0a8e1ea2ac4c77f0f9d561e8a6879d22a545be8b5916f0f3a4582ac2c4190da60b8aac1c7150e32162427883490fbd560636687e0aaff2b0c3ee557d8e261c8426e557b8cde1ab2abcc7850fbd55de3829575891212fa9c0c525270155ce29584ad090955c601f82b7013155be0008096aadb1334a49556b899a5252563c477158e166c20d87dcaad319bc353486f90de2242a85d50b2835559e295954aaacb11fc355556388fe15a2ab0c0490346029aaafc5372abb0654a0d555b806e55660c18096aaaf14c40b055558ec61972a49c6b10d561e1ca4955538e5619e2aa8d2ff0d0d553e0da80aca4af0a7c92b554d83fe086aaa5c4af0b39552634392590131551e01e8098aa8b077c1805543a4c221fa9b0c13726c155061679261251e4a0c0049520aa7f18341a9553d86da04f2a9dd2612a4d54e629b81daaa6f0a6c029935f059e54d6409883b015550ce14d8497286554ce33786e4916f20f445b536d83964db2a98c4750176506aa6cc2cd29b154be1c7879309095466045866b116e214c43e9518aa5b001c03b552b909621d4a8cd519029d54a644e8900aa4f016c24b80aca9f704cca7d55258afa138c227552385a602c2a90c66b05360a2aa8fc2cf2a3b19ac145551b82c252a40ae5519801a0a2a941c49d2505545e3ce85b90a9d54561ae876eaa270d3416f55118ada15a43a887870e61543e06594d2882b1e4420a87dcaa1b14c40ed950b8826058221bc4370cf1530e0de85ad2985542698d9270aa0f514ca5b883d11855416a13925b24d1540e0da849d01621b04a80c8ed107553fe02994baa9fb06d4a0b54fb80a65312a7cc2570b960822a7bc12309e949c63349270a80309cca0054f58932225aa79c36d065d211e42388c2a9e3020c11f54ef85b20b6c1a954ed89a65252a75c4ff03e553a60e781d106a5539e2649376a8a716b4a2954e585da31c2a71c19929c3033c0b054df890a05843c9838ea9bb14ac2b354db859a07c4a6cc1b30179535e06884e9099908961128032a9ab0ce40eb54d3836e14a40a754d18cda0a2aa67c06500ce0d4aa02c1c9280953369a285a4a997149c0da814f109207caa24c527036a51240a754c9804608fa9d2c4d12749531e92d80b0a94710f4a5154c5837a16c4a61d4b7298307cca5fc863107152f60368352a96f126ca5b54bb836a4c9405654b98196039aa5bc1bd015952d6209838ea967016c24b81b502d202b49318096a96303240b154af891a1edc26a856ea95b19bc93fc09324fd52ae2b781612953104c45854a786da04fa2a4c5ab0a91204616781ff24c9036e0ff82950432036c40854a589220afc02580a6a94719bca0a54a1908a20b2a4fc2ab0131527633186990cc1520e3a69482a937126c0df80b0a933024c0678103043f087c019549782061d6408254958ce6524e3388730a923040c082948f8eb24b02a46c7570665522e14f94278cda07fca135489a8061cc43398484a90f0d24171547f812212c437f866f0bce51fa5d0c6391741521639584f0a83319bc25486ff283120cea17883300ed51d624d9474a9070dbc3bb548181a21332a07c02d04790436a07832e820f043400c8106a8ff4e2ca3c547d8a721cc2a3dc8d9118a175aa3cc48d0d4e4fd63db87b128064fd43985477882222c29fcd3f9012d51d60df80aca8e7209c930945ea8e3498c934546f9052027293cc82f104e204c9309278a8db0024057546b807e07fc04e926b119951a6a2f9467906a20a404d5465898e164c2785463904e0272a30d26301394c262f29308a8bf0b3c934545d88d211dc355545b91b60cd2a2cc4c109e150be24e942ea8af19bc37f86aaa8ab149c0a954538a4a152aa1dc525287551464188096a89f209c04b544d8ea21f0aa25c0090155047608e81210065512642788390159511e059925b051551163aa84dea8871e7437d868ca88307fc145543f8e5617d2a1ec6090899) (q (ReplayFast.packedGroup 6 0x5b2620c87e0ad8f1fa4b62c77f0fa15b0e2088394a5ab1ce418d92d508555b0620886e4ad7f00a400b96bda9064a6c11f56bb811e00a400b82c904815ae616783008c0318ac30056b781260f4c95b56b582da5932b59c98b05f2269a146d28f24be0a341448465001a054ab58c7a91193232447c54c7893a531ca135665893a5992b20c4192af14c7e2939641263e026ab57c7830fa14b763ac92b8829f4b740a756ad86de1d3496056ab87ca15bab54c1ff04314b7622f80ac9527023c11382c294c70f0c96e4985930a2a4c2a38a62ad4f104494e56a582d206d44ab56a38f7a1ab2a34c2a7013929c614c9468930b26142a1854514e126164b6854113094d8e2ba85791339220e21e843f2bed118e4418f8d08c6030c844446391063e3423180c52029118e8da82cf22a6483421486eb053256bc18081b3036a06f4440887f222247fc41492610a6e118c0b2817b2836433a231c46326c602722b8c49f0ae15a861829291013532863a58ca0acb359642be569f907a232ab4ec3dd08655a6e0589543aa860c02b4cc18301355a5e17f835f06014f3e9e791d8ad2b069cb425693833a029ab48c1ff1199527e01f949eacff1eec39853c78a5612849e34883a41a220c21491529107220c8da567384ca0aac1824883ace6220c80a82992cfd58261c382de80ab0154b04568f80aa01dab46c069006559ce44088291106405401b962f2369595e8a981692221505e190827704714f1e2de85a091e7099403b4883a2a6505c88880c12112122c441918b0096595c905942f05a620ec41c888710c659cc0538165033a06540cd91f7219e476409684212d1a07ea441c48b22a6505c88880c12112014c375826500765a3c9058703241a481421496912d264f1c441882111e55a4e14982a9014e066c8ec5691807609948a980c12112014c3758049219e04b403b8825110e59d4182568f84ca454c06090890dd650bc169883b110e0c0c214920cacef50bc169968aacaf1c0cb2b541781824224a0b91d92cee433c8a98b4d82e206d4210812d169959dea0b91d92cee47dc90687c50f42108c8a984330b7212f46e955eb893657aab46c5b9241959de024941723b2030484486eb091e068c053829322a606d4210816b2cee20ec41c888710c60c1403a81f0acef06d4b3b568baa860bfab42c04b2d09505e906968b23ee03048449153036a10a4b4690cf025a059c5a6cb4d03e252fca0b568d834e123c06090890092029c14991b5059e59fcaa195d2ad175a2c8a9567780a659dc055568b818242240b6920d0b7210a4b3b964cad1311f437456878392033ca6f5349884206149a456858576029ab41c41d07e9594e2119652ad0319b4ac8567f8dd60c14180826b05a24814381920aacfb0ddc13e567b869a09f2b3cc45923d9036e04680daacef0b3c8da5675852a46d2b39c6eb05260aec9e291d8ace304bc0f95361808e4d82b37c209006559b633681ff053e1b04b2f828aaccb5994057566b825207eab34c47d006506e602c81b90159599ea4b84d702094ef600a93bcaccb20ec47686c2acc7008c2fb8450acc31b04b2fc87d11dd597624f935aacb7170c30953f9a7f201dab2cc8cb107a02b2b2bc45d24095956949809aaca71e841df5651a02a0a648da564f870205e40a9564d836a07dc42f885d1096498405880ab08be001c0a7564b830a4e4ab24c3270471591e0cb936cac8b09bc1018238ac87033409a8108ac8305dc0a7563fa516026ab1ec2cf015d58ee2f585e30e6155962369564ac730d7418f489d86120ffc44e5637849258d62e085feac6712c4034860f08a14e36049853b07164e32b18c4bf0b1250f2b17c299013158b611e823b040a0ca4398562b8a4e05b40a75629830a16b42929408ac4f060404e55258a4a226c93085ad296e06f40289524ac4b123423f868f0add588e1598098ac4310a4b01561f8f1a55fab0ec4c12c37048c27856198bce1aa2b0bc18328a31534a2888c2ac2b1cac38b84de89b71d4426d5613830656cead9809a8f9b1dfc3e654bd80d652f2b08c8031a2104e604183770271583e24f84a109ed58360e581628d7b12643e586bc9b833704289850d1ba137066de85191b81582e0ba9320ac13015c40d5607805a006c08453fb809a4fec12056059a62145c68d56038b7607eaaffc86f063d57b61c781609b1b57b4aff80df01ba3632affd5ff15ad505621e9414ac0304b4569c31715a557fe59580e3167d57f60be90ceabf701a4255844ea87b12a4a1e55f9897a1992afbc11b26ed57d61a48339027d57ce25a844e858b08fc162538da71a0582a64c015299157c602681092bdf00b411f55ed95ae2f2c0708bdcabd706fca0b55e98f7a1eec2f655e7834a041aaf2c55b0ea21efaaf1c59108361f82679c48f034e029a1dbc34708690ece07c80ef00650e9e1d983b7074e360a5d4ccf32baa2ea41cc8bacabab33cc1ce83a319e94026065803d2baa054a679cbab19e60ebc67f4fe1a0123f8267dd5e31a2a33ec1cc8d06abc7578c67f83a519e9578e1cf83b119e5460607d9180823311648f541158232045401955e19cd6014c71c55df84ce3312804c2b3201157762e99012a643497c930849b26413d1613382651e89576e2ef9402abb3047c01955d78c1e1152aeac84f105a02728c0c7590661402615782ab2301) (ReplayFast.packedGroup 6 0xdb48c056bb82364c729c5c67527152afe3b48abea5b71d2496d56b788ee1ab2b51c48d2d450436086823aad4f49ac1475667822e076ab2cc7cb0b0159262148300ab13011c13c85e70e0a55dc04286650b7a23ac1bd87190eed543e3de92f2a9e31bc436054ab8a4a15f2a11c7930cf14e8e44d857ea70f046c27596669133226436f536f8b86192c91d5323809a592297ec12d01c94be60cc936e86170c2c183803f04314bce298819f0add4b56003885f1082039a91cc4870b7a48e295fc5b109ca124c2be52658bce08f28a0c7170e92441e30d865ea1ff0dec3bb487790d221da87dc0ed006543ce2a98484a0ff033c0e585370b4a058c05e84190f221b6c3ee507b80a652da83ad4830cc94186292854ca05f12147e0c43f270d3e9e25193a296bb123c0d180cf0a6252acaae4aa982ce543a552c12d1543059ca5c4a9d8e961dca10dc0770012086a549c43b0a4a124c44b4a8982ee56ca53cc49b2a49299e0de849b0b5a1494b2c4a6382be058c06781b0903b01240534811903a498440f8875102129361679264947305eca7d4a238b7a12fa504c4c109dd279e33486ed0d0d2726155809c938b0f4ca3b46e788021e0c1c194230f9d1b8637384770dc10766b6d81d92a29268624880a692f3033c0ad4945823604f236ec6d90dba121248cc7810f5123f63a1831c915f024c04788ad9f7a3f023bcc75901f653ca215c3650edd0fde1dc821506350d8e92c809a850f227c445402986c6120c23880290d561abc1438aa10e8e1c143b9428788e2120c1b180290d5612f428c8a8880530d8c0478029002e02441438241047a2514063428788562a841fb8a4d06c6279c049808f1fc21de4531836907b60f6451c8aa512f24c8c97e8435134228242078145050e2aa43f190fe8ef30fdc526877925fa28223bcc08f06c6279c7f083f7149a0bac54e877907c225e49919061097a26840f08a888ef30fdc526836313ce0b9c4e283710ef2224e20484348ef30fdc526836313ce0b9c4e2837105d62a74047842b154228e4143932320c212f497089a120ea4be47ff442b87ee29341b189e725fa282417382eb08550fde1b189e707ee2a8417982f708572714b6e8a9c87ef0d8c4f3801f08f2024417982f705d2271454e8a09049e0b8416e86cf0a0e144c1a4845114f24c745334363811e024454988fd149a3e9c5508363115a2a943fd877905920b1c4498a3907ee2d7450482e10d66272448c88af2b1210ac55494f108322a7416e82f9049e27124e4c091152623f45268fa7154222b455287fb011e1de416482c7112628e41fb8b5d14120b84105873506c6223c47d96e12db61dbc54e8a230d9e089c4e44b5d84160d8c17682f1138a2a7411394f125aa288a3bccfa7154223f452688ad154a1fec39a8a93090611c433d86a716ba282417689c5097a1c143bc4b5d81220b8497986b315520fec3bf958916ba1e9a456c8fd149a3e9c5508363011e0244b5b8a39205e22b416382c30d3e0f9454e8a23100a1ce41788a09049e4c4c16e861d08321dbc55488f7122a5b32456c8fd149a3e9c550902f2d6e28e41fb83631526024c048820b044e288cb6d92d3115a41ec15e869f153a201483f910708560bc40da90f2a0f72a4c7d38aa111fa29341b1820b205e089c51196db25a622b4b5b8a3907ee5aec1f4897920f62a74402842b05e2077c879ca09262a268283dc8fd149a3e9c550902f044e5aec54983630416288cb6d92d3115a5adc51c83f729e210ac403907aa05f023c4e282f9153a1a7c95f82c69f4f23f452680911f4e49dc19d833906f20b7487989c49f4f520c0478029002e3e9cb6e823f058e1c1494f933a9f4f520c2418471011e00a400b80910d4e0b1c11f96bf04f2031a47ec48308e2023c014801721f623f455096d506ea492c3bb874b1f4e0b2416186a70cb208fa7d3c48108e2005c01383dd12f2042c2b78fa691fb43ec5118a930126024421983df078a0f745528a3912f21e04817932325fa12f44d08a09153a05143fb88fca05f25e4552873906ba12042388093011e2a242b687f90a8a40bc89287a902de5b2c48650fb87ae10ca549c397152610cc5264a93872e45045118a9321f627128a0c3992da143ee047839705920be454e869f154a0e7c51c96a721e70bb4504489391262aa4b5b8aa50efe023c16482c7072e0f141e5820b149a288c1fd83570e7e0c6c44592d31032245445689112b1210ac3d394f10de22a72877c41105b941ee25e8a88a0eb024c048907b21de0a9c87981b520e943be049809120da06d4877507b8126024415b829f20f606d487d506193ce450483047798ef22a224a2c36b04f2020c4a2851f2dca2a82a78c08f0052005c04884bd018e2a240f681ef12f225141f194f0adcb1d343ba56e38e6a19043b756e184162a94b7083e314460d5c39f831aadc310741f782f9044e2712b6fc73f06395b363c183f701225b343e78a090d660b82b6ec65925355b6e39c831aadb30da4b6bc75325815b561ba9276a0c3023c0148017048241847e756d1876228e4b5b8aa4a0c300a400b89e704825b42826d05f20c20e0482656d3822e074a8a0d6d3056e0a7c8a056d3811e3f447eec2a11fb95b4689a82a722611de628c850d15421de453356cf8e8e1dcab66c6b90fe61e0c20256cb911e0c72b53c0932d4d)))) (q (q (ReplayFast.packedGroup 6 0x3414757db8f424e02becc5a72aed5f5e23f856ea7db16f49f6512182d244828b1c25b0cb943b68b1817721d955b6ab2956cac5706d4b1551cb853e472abeac7bd091a1aba390c72109ad43963de90e4afa706f4a9357d1a9061ddc3a4823eaf9f103c37257cd8826076abe5c17b01395f260cb941aaf8f1d9c3b18662af8b0c341888238af8749dc3bb874b0add52a697c909929525caabc7c30d2f1d288e2508a22af834bb404b57bf833e1f1aad2c3812b4a00340a641d98fc60762a7ad4f5031a518abdec79f0ddd5eee304943d2b861b7c44c84f10e4e1f7abdcc79d0ddd5ede39387beaf6b00842274e458e9e1efa721ce451c860d4abd9c7650dc15ec6016801b02155ebe186830f07d55eb6a41823ea69f1e7c0c3934eaed321d414546ef8dde5da2bd5c2d724f349e404c546d813220bc413881324c251b4a8e57a9af521d3c33257a98cca198c2e185f4af4f17a42f08730af4b01a422757a383064f4ab99c169036e5cca9e9c79d27a55d3e298819f0ad95c561939714ae570664b9554dd890e16f4a6e46bfac6e0fec35f54eb8b625d3a27cc4f929d55e860b481f2af3f060c830c5ad20c10a361c0828cae0314dcb80536d83324db2bcec409079222c2bcdc42903f55e66220820500655e5e2d9842903f1592637d9648af2b14c40b1579382d2534a1bec74f0be90c86190837caf234a4cb11578f86d20d4a8bcc2ab053245e2045c4990115039e098817301cd5e3606884d6af170e04b4057898da61b6c32e578789c606cca5557858cd63ff2bc1c7a302f21532bc0c40b085d4e3e0b5812d062e4e3aba4c7a32e6d5be626088eb020521260b596f910925d22bb1c6f12ec54e660db939915515dfe3348495112d5ca60979728910b218c442577d881e1f82bbdc79307255de60b596f987025be2951cabf021604141b692a2aeef19ac14d8688a9eb0234a7a577588425d8abb9c2d12e395dc6130823eaedf0e040b58bd0aedb05ac0fd480d88521f2c406576b86fe0efabb4c6690d115d9e3ea8796aecb08fc016810aaec70b4414b8300a9c31b6c22a547b832a538247fc5c128f617f246dc8db11fd0c9638888d9120504de09b8324aec30f8c11f55138692544abafc3b103b15d761868311047d5d6e001962aaeb30c34188871b0e5a17b411f5757808a04d4066810484eb0d1c0eb426f84ea09bc1a9575586fe0a42ba9c4d50e615d460cb8160ae9f1394b91574d85e60ba4641574b822e0d4a192c3252b814f1615893c4824f04d40668126ae9306dcb9f5747834a15a2ba2c66b05425102a9fc2432a7e1142208c41105bd5c7614b971cae1f19b4b875727808e09d4b935425860206cca125743805a08e2ba0c3272bcd5cfe0b59392ae7b0b6c9c4514589564512b9dc2b127d15ce655f8032a4df0a6c937454b8a4e152ab90c6fb08525c84a21573783f622f42a756ab825a2aa4428884d043721b4410821a96bb4f040ca848f0a625584b558b5c8a9705b42a55735822e034c3e35693891e5a4ab99c4290b6607dab98c2730c16198ab97c0d302c55cb60ce972b8a6215bab94c17d03f55c9e1928238ae4b0a5c0b583812d024ffcb7c5723836e14a42be5721860a5c7e98d8880ae3b10840b5838106020a3443f571b91422052b8cc4291ac95c5e3e58de4ae2b033c0cb95c0adf70674298815e8117022cb7d56e78a6e5b9ab89c32702795c46a888484ae1f0b44360570d881a10b2b85c19512f15a1e2148304ac5306142d69629117a4e4a459c8b311b9538e3dd9402a59f06040fb50e98a625a1a84cc53129c523d62dc842503ed08de47a823702f60624874423791ea4b3c84c4225846e0892a07c019281d5c26186831104815c1eb7a816101aa5252b82c1b12dce06bab81c52702ee1532b80c1cb2c4b49148efc02102c54596236847f0d5945163b3876900d21152872c48d0d52589435750a982ca06040bd90e523be4db486150a5a15206340c490a4a15345140c390a8a29345240c69164adff130426b50ada2c2062485654d183fe5342a44c48d29115bf60c19452ad6f11a4b5b56fb8a52225aa7ac5250cda53d2b7cc529036e0542b7bc30d061e0fcab7ac313061e0582b79c0cf032e0134193810aa8fb14eca3e56f188da5bbe23f86aead0f024497c81992d0d5bb693b865cadd700740188238add30c8411d56e7819e058ab72c46908ee1abab71c47502b94b063ab92c0adc301a42558450adb71da40918352adb31c5439285f2aaab0fb40ab83f4a8231d9caaa4e2b89325042379c5fb0de61f2c71556d1822e04f2b18c32704754e1e08f9386a0ff12bc83f55d5893e58c2a5dc167297551260b69448a9330134a4c54cb82da532a233c29b08cd204614a8810a98f0b5ca63531f82ee4c7a1d3c3a72ba940260b79008aa930adcaa4543380b650caa35c29928d54b1637892c4a6a7021c9a941d986ba07621fbc73b07ed18061248600ac9f149cb27498582ca2612b66c7f72dc5589e01b96268233117408c54ff807253faae2c2b92b8956a602295a8ab7f0d0cadf535f85364d7aa11c5cd2845590e0229642ad8f0d74b6d5645808e59121fdc3fb2d8d5abe20096aeac6f1894b1b56398e7258e2aebc4a92bad565608d9594a667100499949038c4a240ab65c4af03a2106405e5561891e5582b4ac48f2d295afe1ed96d8a303) (q (ReplayFast.packedGroup 6 0x20e2bd5c2a72f5501ae03580d3089e048c3e358c1889a570ca2c58bf8b1651626fecb510a3e37f2700c34905b937fe6ff8e011b8a1ffc7014e018fca1fcc6e14dff9bfe36fc3f48e00a2f30acc8bc58bda9060de443e8108a51b06249469420b17762ec90286fd241962ee37d86f924115d8601f80988ddb1bb42fd8669092a1b02703d761047937b66f6850d09f6144c70358b98da662de20c87dc9bdf479c22b91f49bdb37b428085191bdd46563a792e70be937d615582b3232937b66f685071be95696ad28462b16b403c2688faeb16762ac95798afb15662bac56d8b3255e62acc5658b38fd61fcc3f28de6b163105c17258af8ffe38cac55c8050fde62aac56c7eb0fc6378ac55c7fb1c6162a63f187ed1ba51cbe1a2872f09e1629e1b89780b14b1fac3f98d12b147344469f87e91a816286806805b1f49569615b95a4b13f0ab47f1568bad1602bab38c5b12ce162760bf94c2a877568c0c4943ab13714c40cc8568b1331b5c12d9834aa0f5bf40c1950711860004c4bc8312ab15d4629d9750b12b1084b4d5893884a07eaa36c2b3059e51b2c48c7012ae9004600888ccb11f05fc00393a4b11b5c14acd4291a4b60a42bf9c08f2ac2068cbf9588b867660d2c44c2d10532214c21493deb10f221c18057478b7a5d1ab9dc6690de25ceac42c6f12789620e3a58774b103072c2d057a385665a64417882d25fe22fca1b84652f4561fe14d82cf286e5c7cb24587d8852512ac3dc5bd0a561ef40d2856ca9c3164ca7057f3afe615b2c3cc037013961de0cd9684a83f06d4a93468b813620bc41692ff117e507c34558758ca61dd2c39c6412a295d7e1ba87490eed5ade3fd975e90df0c6c437826cabdb19343b9877b0e2e0cec30a43258ec217041924ba9ad6e1b92137c4d9019e04dc049872117524a94023940d2bda03ec09a835304de080c11f80330eaa3f02af6c4d9019e4a94a4b971509ae130caf647218e261c825d4c72f0e36135a1d3cba9074e61cc5e4839b179561ce1d683a117a1436686c98731ba21fcc70d58738fe220246f450d9900a200c3f58dd4a15b01341938240a05319c42e74fb59f6a42b47ed4fb59f6a40a40bd90d89f6b05fc0c18fb487071e0c1c1458d8b1a1614242587182ee025abcdc5b92f3561be264811f01ad21f63a5877690a70a64b4c415390a621f40a958698cde46da04fc343066e61a404f85e705054eae04884b127564912c36c71b0e5e0c3418984d7021561ae00288cc813f0c4418682bf294a027c120586986220c3402582bf0471619e1a082dcb0cb0a64764586384ca4a5ab46c09106220c4c21e968cb0c319bc2469572b0bf0b3c765585d919a0b44c2dc87305fd393e72681b51c9d616614d8e56b0ab398c14c8eca9cdb615416882d31cd9615e15e83ec9da33c4c1688ec69d2305a45384e85861e060c0bd81691da23a1484c8e90b0ab39fc1678eccb0a70a64760585185520a5475f584b88422782bcac0a316f15bde0cd9538adeb496cba241e5adea07940ee8be0adeb2d0c0f08ad6a873023ca1c4f19861e0c4cbca4e9d861e0c4c74e984b1e3150e602194389cbf0694b7b4e4f83660c3c1898e4d1c9e06f40b185371cbd54e61a08345061e0c4c0ad95392de954eea9d8826b09f0c3c18981b3036a06f4749984b1dc95bde3de96f6a8730c44189843d2871613621e831106260114a1c584b8a6e058ac24cbe9074a2f426cdc19f1b35611e19b8345027d611639f8918b08704fc0814db3858226826cdc5312de9363e187830d1b1e610c6d983991b35610e187830d073e0ec46c24d8f861e0c346c78da3074a374ac20c10506da042aa7ac2a329e95e9624694930f6e1aa2b37c069095610f404897a508a22afc306966eb07f1794a44400f82d2003ab9cc069095610f404897a52cc65ce2c1ec18102d24402c1dc85d03e5003e92f808b001e534aba8c0cf07165d42c1cc79926a9554e3939552b06f51642b758358b921852c19c1f3295660c644d885cb05f05fc807582da516153ac15c37f2e09576e2f295dab05305a4885582788ea15bac12c2a70131608e0e580bcaa9714dc0e5954aafe31234bf8582186fe058aa58c37f036652c28efd1df0179607e55f87c6b03b14dc0e5815cb037072cb735819819e5d429e9c52702da4f4ac0bc2a11ff160563c68678b0271f2c5b658118ea60ccac07c4d115b1603622c8f5cb0175254bea57cb807a5f2ab91d723155160260c49421287750ec4164581892a1f2c2d784e50b01601e46e8686ae475c8c42988caacc319b4b3094d0aff75fecad28fe2aff70adcbfd580588ae452ac01d01308ae4032c00c9db042627a2bffc04102fa0c5c07257fd823613d2bfdc2a11fe156961539172856b569415a82a322e556968be829f23455536150954ca7ff0a94ad2414da7fe0532a1dc8bf28755fe638f85f29caf395c72a8352a00f401c0b58fdaa243060c89057f782d2448abfac11729215fce3d887b70d2e40ba792cf231e4a0d4a84ac719212942a60c190a8afe31ef4ba757ef8b1613c2935d26b29a159fe3da967eae6b067cb9a57ed8e2e19e2bf5c37302795fa626980d102095f9e3aa84d70e5617ca0a8c14d02a20034232828eafcb54e40b057e387c60422bf0c3c702c55f7e1a6833b02790966a5a87c684ab095412c8352afbb1d1c3e1415382a6) (ReplayFast.packedGroup 6 0x110439580472c5a087c03e91c5890215ba872d4032485424eaae8434928b10cc1ec83db325a15aa10fc46b08e201f6023807d043d15de21983d707b215dcc9690e48aef10cc1ec83d7294e424c4a28576a127010c4d0494588660f6c1e183d907ae5bc40af840d17e515dec98843307b60f5cc958e21325e0c341b696e52de2529cc99807901060f6c1eb86a9294264a4b7783d906da1c04244870501861abc96c8671306a2e84b2e9935128a15dc81891c5212629c490d593188660f6c1eb992b294e1aa4c9892d925be020c31f8701091260d43575935864e082487d5933881a5b6c2cd81d6b2631c14354592f88660f6c1eb84bd0d5164b61b680fb027960a6c14914cb2570d1c5f952dfa5be443c0b681771fb53fd67f282951fe964a623884830d5d44768af902702d24472b77c46b08fa1abaa50d6e52fca5bbc2d040e98312568ca5080e898030b4494b4bf386da10d25f6cc0117da15045f9438587fe0e1248cc3ab12315a262399688b24f241c48c5925810604fa5dbc2ef176510165db8baf17722eac5d38bb5171e1cf43f1840511ee10aac91c365048e09b2c90c7f90fce30325fecb9b0c862ff25ffc6350c7a2e7a5d0cbff0c7a2e825ffcbff0c8a2e6ac8fc61d0c2e18fac13c4910d4d383e23498269bf711c424085689be337c42a185451bf537c66f885471c1d6476c8e9919229a05ac885591da3a644040b69142b237122c0535919830a05e48735917859e5c72c82ccb10a8e32fabf2c46908da1682bebc40d03ad572eae58980981f1fb46074bf997ee2fe43f18bfaaf5745843fb87e31811572e4b6850f12e94fce0c0817521cd4416076813ca1d7127433497aaa00f11bcbeb47a591921e927e4d0eb200e3f22875d3f3220a060487553f382ea05a48a351e1a3c24fcc8ec51e18f421e7c8fb5161980e302c3f58c0e999b33348a3910502da4782666cccd21d605e48b0511f8b724e9a666c18502d6447a661ccc32b9618b43228cccaad71ab48b2956aa79f10343155243899a1e5c3984e218eca103cbc74ccf88161d9c12d978e9987572c713863119a918ae31581d297e31f8c660463f8c7e188c31e8639199d18fe31f862d0c62331a31fccc30c8a3882314cbf10c52387c31f8e208c5318b43148e2297e3188c31a86391c4d18aebf2815a8c4f189c9218e230c5638825f7c63d0c463332485c6430c6a18a4661468b85721e8c3454577921615dc5f7857b17f515de2bc857717e1242e5c28b830aea2e3247fc90b279d1ade35b88feb1632ec45db8541175d43ee07b90fa84a30944c82567b849e02e4c58413986ee04e4041967a880b1e0c44f891507060b4420240e780721344073583b836a4c84c1d5915a4be2174b38591388fe169436c98b6b22319dc2425897b12e230ac87c79d27014b560de94c525aa59c2c1cd83929b9643644c9578b2171dcc94c87470d4d4e9eaad8183274d64260de9522b20f089c3d55905849a00cac81c5c7006564061d180dd11f963fe3c687dab1fb069487258fb864e5912944c09109624a22ab1c46f2ac563e61ba97c2b1ef00ec03b4f81b1ee3e047b858f784ce09947ca58f58ba647d28aec45922b9456622c9158b1e7336c3f58cdeb1e346cc1c0910eb1df45f4878838122e5639ec739150b1db171c10458eb8e561c9429e535da6ba439a632c7150e4a17d261ccc6118721ae463258e98e561c5c26b462b8c56331a893c43d31d118ee0de81b5224d189e313863b198a1884666463b8c7618bc70f46278c82189c3198cc2b1cf639c8a958e9893e1212c73c5d32265639655f80330896049427a58e380e204fac70c63d042646223d7c1a10f5d55761a3833904f9054e0a988c2aa5f14dcaae947b039a61dca97502f8f621a3c3db902eb1bf14dcb7397c9269902ce24d81830165637697c9099033201acbe658db80b65312c6cc5b731af13445a754278f1a62e29b1c2a1284d34ae0de96709a4b1d4495c4a97825e2a8240ec2db2489131626284c302c11ebe24882c110391eae1b596d6850b193c14247098f561c243d74a878fe6387253bc3b90752360a507c4a5097d27b63f787f319a926b64d68a9714ee15ec4cf49ada6c62a1c2bb89ac939b27b450789b305d62732507c2f505ce283a4f6c9ed135e0bbc4eb4c2998523494615857b1a6930a66958c290aea30b2695c5770af234aac55c39b076a0eb46c552afb15a4abcc558de4b1ab0cec1a6813eb1a7018c0424f6b9ed663461328f8184d646227b5cf8104ce3daa861c18302f6430a8d4c2af235162b63e498acb1531fbcc545845874a6112a16c70328594b1624e92c4ad230a54b48587586ea61d2a85c0cf2a153a160c08e84870710041c154d78a66535a093c05f024d62fe3a596fead9b0d94b6654e7824662fa08fc11f29cd48e62959238a9bf024ca6f5431811a50c2b16d75d2c59544623f9510a86b0a6ca1a58cf8f1a1212ab7c5b72b65549616e8c20aa33033ca85826e8167549453388272add002e167849b037e119ca8c8835001602caa9fc0632a7d6336334849929e15dfe21d977e949b00040028a4cb19706d45c2583f8bbe60fac64c2bf0d55617637a985ca67f49c499f9328b18f226416e58c58dbe22649f555b78cd256da9acc6f505a64d62a38c2d328e1630e37e9686aa471274a915603885204ccb0153cba796))) (q (ReplayFast.packedGroup 6 0x3c5c2de852b0ada069475694bb1d15232672d88c92529273638089cd0e061cb438d834306820cdc3ba85ed178e030c141975912320b1c6398c77097a497463884351e42201c6364bc78186007400a871b0e061cb42f683370eea12c404883430506292425d991f0c7e57ec36386cf090a49142ca872e975349741638c7294931c0c77449cd8e061bac7318f270186391c78e93e508523ac24d6c62d154526163808e46923363441a18341066e0d1472182671c71241e025975c91930b3c76047cf859e5bd4a2f473d8b32106c09187df0e4e13da35cc4030222206a03ec07d249111e60b49124848b433c80a817b22a503de14d82b31fe101f6219836d2e2601f2076c43f08d615b426f407d80fa1d5c23c85f308660f0c03e836d080211e41ec92c90d7203b407b918101061c7c39584410b86171c92892fb0e7a103c03c843307b20f6c122856b290600ccae58985149223ac4d6911c8e7b0c34bc7940d04bd1ba620092e10e0e190625186e888f30db403e8479086a0d1cc76447986da01f496480ed01ee091421a840d25c211e42cf8a49110601e40194479861a0db421983c307b201f496480ed0c8203dc1ed83d7290609148c084350696494420692e10c8e15ac3ab873d00f2441424187971f8200cc23c808f130a11447fa911d2ffa448239ed181061a572c03c9105090600cc3cb8fc08c830db403e92c901da03dc8c080830eae10cc1eb83db061a10d420589cd00f20d1c1a590ab31da00ca122c36d324a0912225c537303109161b684bd027a10cc193807d0eae09142e185f500fa0db421983db07860f641eb8757290664b432083270e7a10d420582450b86103c1a380ed01ee0c342448ba931da1ab4ab5861b0896120a39ec7670e3e5f1c66192430e7a17ba122c433064e1904122992d29060f5c1ec83c307b61f3c04a86631986462439e82b723951f3e3208245325a520c03e843307ae0f641e183db06da198c661813d064e462435c873d302e40e239ed16530324b7c39bd0072d451ae63d781408c830db42008641325a10cc1ec8bbf2906144c5e34641848a10cc1ec84bd05d60b9c5cf44058fca3032122d92d290610cc1eb83d907860f6c1cb836d048a10045c78bb5086a103c32284048803102c21a4245b25a520c21983d707b609146a185131a410916200948308660f5c12284bd1a790916289992d290610cc1eb83c3072e0db46378d1f1a020d943c082451a461f8c320853f1872228448b96af0ae616fa122d92d08660f0c1eb8d010612520c68f875d072e0db4710959925f6091468c8c2707fe0e14089971a8c8364b421983c307ae34043c094831a3e1cd41cb836d123231744834401b25a520c21983d707860e5c1b68641199e10046378d1f1a025b3439a87f711922462200c36d08660e5c1e183d7290664b43208ccf25c21cf4a41843307ae0f0c1cb87371a0a35143f284012ba21ae435a8d1a8e6f1fdc684890d120e23ec44f89152d9a31ec635877f22ea0e1460846418dd664b4a41843307ae0f0c1ed8c791a86348468383650c821cdc6948d470fd61f3c47b876e9a5310cc1ed992d07ae3484a418d432b3213f46944ccf8a8e31bc68f8d012d9a1e0447b8c5d913e30e61c292fb184d1f3e44f891508660f6c1cb84010f060e1499996af0f9e050c2b997d71872318466786b518b945d699996af028615ccbeb4d098e7a3422855c88321553fd67fa82ab053245d2921c7af0be9486ec14900ea24315cc9538c28a1571104235956b0be941d6c8d80c6975319bc5d4503da2423f54c178fae97db08dc5f64d378f1e4a1a5f6cfc3201e05cc7d7407db25a01f25d7c16d31952e8e335987e8aef15dc85590a68aef05b40bf909680fb10cc1eb83d92a7a03dcc8d807c88d311b4234840d081e169203ec07d2a7a10cc1938baf0aee0f5c1ec83db06da64945d18bed290641d469b95f9207134de5f699252bf240f48c4879d055a34da5d1c36d2a7a10cc193992500fa2ebc2bb83d707b20f6c7f190152bba41d46598211174541d625e907480fb54f407b8433175e01f41eb83d93236403a684c9192b161dfc6844baf86da2ebc09e5121a24243240bd914ca243060c0c490a6a1db44848764baf86da10cc1e183d907ae486c9218baf294e01f421a840d12f260a2afcc4bd2b79529e0bb818321ce494621a840d12f12ebe5da8513175d490e2bb84332a7a0c9c8bc40e9807a03a290dc74d06da1dda8e2c5b9226937c68c58d39853645ca68dcced199e34e25f6cdf117d932cec588cb3238a34ca659c5470a8a346a5d1cba3243615142a08b96974732cc65f8543174537d66fa902b055a3f9290dd905173147162a18d208907120cb345105890211ec01949458cca494432d407d86da2514a53953d08660cac3bb807d010657e27eecfdd1f9d43963f195d080fb0db4882894508660f641ed807d0b7a121c47584c7306d01f61b6807d17e70d2c21a407d80fa103c5f9407d88660db403e832b027911568a8817b219901f621983db07b264b410f94a71c1e401c2bb83d707860db4094830d21ca110403e833101ee4264ab08777238a486c206840b248614ac03c8441006602f42e584550dd21c1c313901322a247f48f5910f210e05a4c6d5243890e121290dc441061a5e3ca06820700654716128827e843f11c48e2407d8e4a) (q (ReplayFast.packedGroup 6 0x39d473688c91cfe17ec6438ce904ce39ac66385d10d3639f4376950911d1241e23081d90c3a0d0c1a088c905ca1c6c19b890718ba31ac73e4c5d920e11840ec861d06860d0446482e50dd61c6c19b834518ba09ac0298d091e4a31ae3ba8e6d14993176483846103b218741a1834111920b9438d83371c92391c16989cd8eea2932483c46103b2232437589071ce238f413580531a1239947369294920f11840ec861d119219ec50c834306820b94396871b139a17b448349cd8c3a232437589191ce227342e98ebb2bc234224e6c8c90cf6187438d872d0bde24647368c8488c339c446483430e5a186c39187050c8e17e450c86eb08c250e466389011e46617c7318eb9093a59b4765490191921bac77882d3093a19a436088e91052317472d44619c7a2324391870514321bac778805305a63424230830104ca27320ecc1d9308e24024e6d42f106a20ec414931b11da4da44e68ebd08523a824e6c9cd0cd24b146358e67276a241a635c7e90ddd27367938e630846012c8ec82bb2f8924061a0872911921f740ec8a1906860b943758337068a273478f8e7b1c863c84169942f1076221c18084bd083a24024e6ce710e0a0d044648a1906860b9473689cd1c92392c7238e3b2a8221fcb248e36939b1c141a0872911921f74375846106020bfc20e8265139a50bc41a8829263612f44808f271d7a49c46358d28939b2324778446180a60d0439487dd06860cdc1a2888110fe4c6c930942f2ba602bc7928f290366118424d94371e364f1c7894901920201d45938b1b0fea2c7a480cc8f19021fd464141d9acba07644808e712cba3b644648e6d06821ca43ee870506860b9437592691076221c18084bd018a0b1c6788ce70fea3c9c75e87cf1d9d24064648f1f1cf63c0c8c48ec910e35a44409883b26510766b2e8071143223240238cc72f8a1a6c676975904160d0c1a082e50e521c6c19b830f061a194c21787c103b224046408d4b1aa2358c6b483590e7e21c2480c30f061a24041af89cd1a9e35646c08d7b07321ce421549cd86be0c3c18689cd1af2355c6a68249073e1cfc43749cd861e0c343fd96b723ba0e7c6a4490198fa322cb5b8c8c83b3076417689cd1daa0b4c73741d986821ca43ee830f061a07646f48d971bd636ac6ef8caf06ca1cd4438c3a50857092443741d983b210ac6ee8de7097a1aecc548f288857091c187830d0856364c6d383590e7e0e94437442b8e6a648c3f18871120210aa0ecc30f061a324c64c8cab195a0e940ec4ced9432331c02397c50d36174415d8e71119233b47668ecb267e3b12676c8c90dd633b47328e630cda5504c034ced8dd62f1c2314a4d949a188c3168ced0d3635da526cce91af21a6c31c8d7494331bac464826114320cdc1a182831a0e59745268ef09433232468382610dd61ca438d834306820cdc1a286550cb21c143ee8d1b04f228647928f291c92348421787c11daa108c3cf84bd1bd662a46f34d219a4239949b4882f110e39b417f4d2180960aecb844a198dd6232468386550cb21c1468d830d1432127c228959300a209e41a087290fba098419b8d091cfa38d425e8d8f085e34826c7c2bb1c9a39b494993da9a433a0473e87290e361f0473784230f3e363c6f587ed1bcd3426169849d2d15286637582610e0a2324683861d0caa196468d82791a1212f4334834306820b941a2806f0e521f74736820b04c20d0419b830d05fe2204414931b0d122864047804b26a210d450a89f72d6e27f250ccd21045234a471c8a1914364d4271cc7e30fce35ca694ce6726d2392a690c311061a09046768cf1006a1f8c04c8e669a3709841a1833704fa5974526834306820cdc1a28f251d7639fc78387cf1d9929367388a4d1db1342673e8a4d1e09341e327872299c31a7c3f18a5c999f0b1c6704cc7808e5d72462c5c111b223142ed4c979c7a099475a4c6b8ba2241a608cef105a23b025d4c66b0cd23b32439c87305f9293602d849705a65a2a524c59916b12736187830d192e0c3c186839f07623242464c701119126162148c6c9193273446487030e360d0c19b8a49130a3c741418775149a09ac7828ba90e361cb42f78f1d018209ac1a1834105ba39f4c2f8c850c72322a5d4cf2706860d0419b8311061a012c11c968d1d960aec16e8e7d059e10bc8ec84231901292619b8343139a1c0c14188c90e5a1c6c3ba8a49097a2ea448c85ef0c7e1b3492e8ccb196e331c3f68ef897530cdc1a1828300965d62526c33706860a0c38d877508861cb41a186170e3617b431f49cd818a232638089cd0dd630444648261175230e473882cf05fe220443f882910ea49845264c39861e3b3c75197a308523b1c182888110524d1cad68e8321323a3a5d4c34306820cdc1a28c6a91931c0c38088c918722ea2635ce671c9a394472784292896395a5d4c6eb0e0627343808c11175246247358e5324ba2f1c7594ba98dd61c0c4e6870118221c6c39685ef1dd2099c5d44c5daec23ad2608ce631cfa3c9c6088eb09873011cbac4c11b0be10a4ad781b3036a06f474e48c98e02273438186eb1192398c78e89851cfa617c94a4bc7a4de23744729261251e20c4526ca4d2c4523267388e3d00a6232473093db105e209c97f8bc70cd63b225e3d25f24c21a243cc88c91e4250dc3cf8f0f1da6121c6cd8e9b2bd6) (ReplayFast.packedGroup 6 0x23ec3169514926f28d428e89369e1b1e343c7851d167224e4785cd772b013c1e28e8ad49e0b14745798b29167a18bc39c87f90a8a5ac43b74f038a3e2cda780c24904962e4276ac59d090a10f49bb4ed384920702768cd77155e2a3428e8948988319843834ae5988a310428e8ae49d9f3f042f488969d9b0da41eb842e9d974cbcb864ec98dbe096c3724ec782fe06147d64ec58cde1bfc36f4ebf89a613549e64ebda3ee63d48c24ebb88420604b504eb985660b3ca368eb38cd60014000828b24b658f2385c4a1093e47a22eec2ab052a3fc22ecc5d90e161772758c2cf05a646da756c0c51cc339848bc8ffb052a3fa2730d179313d002e294800a9a87350c7304eab89ee583c2d04ea99ca64a2273fc47b1cfd1cde3de87369d4707f4bb84ea1857a602a694cd29200d3a76455943d002a4a8a74dc52f2b2e15ba39bd6a31a521cda74cc327057a0fd274bce131c2a1fec6e74e8facfe15b2745c6ff2af53a0e8848457221d3a060bd816f21cd39fe72986a69cfb0b3c94b4e7ba8065c4273cc7690ece113273bc459223139d622c91089cdf544c2784e6d8e0a127caba4e6bac46387693192829c37386c70e87fb1ba939a6244927a9ccf0cf419c81da9ccb038c18e4e638d261a842424d439a8634543f18d129a871fbc3f48d429cc3351c68b87fb1a89395ebf181049ca714b42408475307d39460d09684912f0da41b8823e828f051c44b4e4f9c820b04b774e4daa364ada725ce41057a5bba724c2bd2159391e3a884d69c8743fc04241d9857e5ab49a281d914b139063d987b91f8138ee38086ac8a9314943ce8548865f1d4c1974ced852a33b271cd59726e538de1a38339050538d614f94c69bbf1654b0d4d978c9e48ea6c9c40d03b5363e33784890e02642a6c0c53702b90a8616b82a12a0935ee159927111ba2394930883125060004b114d79833214c497c950b03b5323e1568265191d35de25084bb090910c61ee84309aeb3f747e84d07849e341c1414d69833e555a6b1c0d1009a069419384d3021535662508533090912ce259856c990b122438285e5190a1ab26a7c2992271353627485be981b30345f38beb0fda2f82606cd4d181a1fd45fb4d4d8fde201c5fd4d2988fe52bca764d2189360b4c3e586c49a3712249424d0786720b92036c06d0c221142678c7010dc933b6168966099d30afcab04cc7b0b65a4264cc6093181323e3789676991719ac15293e8990f0a64c35962e990b1ecc39843f9860e0fe49368c388abf157c8794c7d86ea1dd2635c40f27d53176193804d2ec930e639f83b106351d361b7874d021a5ab25e3c74b21fd297e0ab8a5e97531d341b78330824b0494aec4a4d91a22242136c743042657fc1364a23b1fe411c3564a19820a042419381ae939b127c25f49198ab6135a483c0cb2995240604f84d6919323240de81b71cee3c6473448c99cf23c340da8f191d311cb618783130a6e5832073c0cb01cd1bb60da816b272d1a1ec5698b31bd5027e2438a2280871bb40218687013e0a543828ec8813f1a1c04f86ed0e0a4622343c09f00861a1c156829b1d651a1e04f80430e5a3ae204fc9010d0e027c38286ed00866194730468780861a1c04a88c88d0f2404343804305260d0c1a0833706220d1418689190caa241c120491980860a4c1a18341066e0c441a2830d0472241e02598591cc51a1e021829306860cdc14186869203010c14980472f8a09e4376804330ca031473046ed8086614c37648c985666152376c61d06860d0419b83450dda23244808e5700860a4c1a18337018a0a0c3438eb29203240414d80429203010c1498343066e3ae47318687018a0a0a464c6ed11923acc72a88df818a027a464c6ed1cb6187419b871b0eea0d04380834305be0314141809f1d763af448c82d10eda322a376c6ed30a2010a376c3370dda0d040218293061e0c3421a83ed0d32187437687010e460cdc1a1820b04fe1c6c3ba863e8ddb010c376872d852a3b2a376c2ad00851a1e396871b061a17b411d40879cb60a9c76040438086030c37688c90d0e3c1c04387051e3e116c72446ed9192021c38287232dc2010a343c0870e0a3ba419b8343010e1c1402180c305060d0421a871b0eea2324391830f061a18fc34d869907da33ec16f8ebf05a229322f7c4292565021e043846288c316b4a55408788c22324375872906860d0419b834505be2ea425e80871cca395c72882d10fba10d473384292c9235ac6af88810fce237a043c043018638f42f7804309760d04464834305be2ea4394872d0cf2118425286eb27b620bc413882d25fe221c43186870ba23bc419b8341086a021c04883451202098437684850a4614ac298977f03ae4e247808f0b1d525ccc74b490185fe0b4461c46ed803a4f5cbae82c68bdf010c46480c317521bac2f78ef90f3a5e8c9aa80371c6d17be02188c9018639047688eab27b620bc44396491e291186060804283b31f8c53040438086232423081d9120e5974736861d06860d04172871b066e115c4e68f0480871bac4648a1908c20764483965d0dda39b402180c50cf61874396871b0bda3b6466385fb1201010e33d861d06860d0417285ef198e17440218e65178e3b32021c0432eb117be33d861d0e5a1c6c2f78ebb04ce174c64246ed88c2241cb2e81d914320d0c1a088c905ca))))) (q (q (q (ReplayFast.packedGroup 6 0x26f404184bf0b4e10cc8ee8421127a25ac678801d005e423405692030b7a06c4c5e851f14b136c66a491dd052636bc8ab8dad01860604177908d28ce49a26d6d1dd22ae10840c086eb19e211ac23980c7097e169c6d8882d1b5a218c0fd80751f2136c6b138f909b5b10840128473105e20b4443886305f653649c94d4999e240646d68d4922ad36b62198daf23ba0a4c8ab8421030236c48468dad110221fc41492612d320274a0f952723f600f488a81b325f2434a6d6c43d060a0c04169920f0e06482431e8dac9b63455c0c08421004a11cc0618f912c4e20bc416888710c60c14180807529b536be21e91f09b5b18c43228a4f14a24b5c52c4d8b84a6186a6c4c5e7058534c63828d309b0f028c518896b18860e8cc838a1e9b0b11ec017896b0776393452e4d5788fa11ec2358031003a10ccb4282bb07b20f1c1f096eb04820dc421a834b0682103c71b87970bd23f026aac371212533c60628cf087370e6c4f083a1143d0e6e1cd839913b5354e235801d005e029c4bf81dd03d226a452a83c518764f3a6a4d1dd0866108452a4d3188fa11ac2f398c8925b24b44af80dd13b514462888517197933c621e8cf09a13110421f8ef91dfa59fa678d1f1193711647c84c918e9e17b2622cc4523f531fe53891b8988b13448694c4392d628c41d58a5c829f0034004925f24c2053a4bdc4af012214d4c884231844208c40194225806625ec112820880bf018c02f937698770cf49934bdbb0920e641d88bda982f00bc0ae83d102c52fbe2f3901297b319bc2518cf097ab1f9cb3240ad8926016c0de80ad17a752fc9c940ff8ace03fc2b64bbb820e5e34081414f836a053a5c9d43b23f52df659e86128efb149ca28418b83161df40c0818502fa3ec259ec4a316733b2495586de95cb14d4b1d4a4d949a2b9469a87eb1a612cd6758908a96534a646614b198aa61584a8d4af3855e4772572c7f110063512526cd3d1a821fb46974a3d86ce0ce41714a35868e185c44c49a38106198a4bdc441320524e60848e572d5924de5f78cc50c62387a49ac0290c6a18e455a490d89361494a1a48fb8de20acc68482d300025e4247bc0830b45236e3c287470f8122ce1b892e0831742943be8fa903163f5a3eac7490bd9147695e85110a3a347a3d4c29b1fa104de50b87fb142900b6b93802d026d1df63be90c31d8e40123bed0a51fa51c3e29b84af31011c3626184d68d6f1d0c12586b68e131c24ae6831a8da30c6c526923e8bff048cbf745d781460b1a2ccc74930e90d7e1af85c10492084c3a1831b1116224446b88d1120617fc2eb82ed0cd21254179940b11661a22123c52b0ad907063a58c7c8323633cabf418f831e3a040c84111a99e02f2076c0ed0222103c21983dd1d9a091c16082bb014a070227bc14503c2439a0e0c08f081e10d41ba833d24e612f425b84f703821f74393878f0f1a3b520e0c40f24e610d419e837106ea023c25e84f70382164c5ac41c18e061b243668573097a2b0c0a08ed10c7e462428281c1132626dc49a8ed3145507060e089d1125614744e141c18492084c4d1894703822a8a282c95d12ca084c4bd44f798d64a9cbbe87270f1a505427b8b58848f103c21a837101da49cc25d933b048e31ac953977d0f1a1b4c56193ab004a007499c4247881e49cc0768435067a0dc41ba84bb2676091c2c984bd16b1091e123847d2c3d091e25e84b70b3a35dc21f912726ed03b621983dd078a103c21a833d266203b436482470c56364c01785971aed091e07686d3081e10d4998833d24e610cc1ef83dd078a3b3412387df0b2e16442cc9701097614122a2d30b1d0215147ea4505958615b4017801d020617f44b989270a0a25da2fec577219245340b3910a8a8b059c7e142478da21b243ea870f03ad03b6207843506ea49cc21983df07ba3b34bbe87dd2bc6091c2cb85990e2a00bc00e810301da239a088c5450222103c21a833d24e610cc1ee83c50bfa1e3438681db03ae02ec387c4bb27191c3620781110a8a49cc21983c50b221f541238a370a3a24e22fec7df0b2216642fe86b9966e140c59a45fd8a1614746d64545881e044421a837524e610cc1e28b3b0a8a1f7c2c885991b6214146d745458866103c088843506ea0f1451f93310f1e091c25d8ac2848f1e343c7840f086a4cc435c411188660f7c1ee83c5072e103c7668111048e4cdc6c48a3f188a2f646dd8a3d060e0d6c06e96df111617f43c7878d0e1a355c2a28f0b1b691c3636986b99aee5df22fed8b90fba355c3668db50a8b1d843d4440386ea1dda123c433078a103c9398111266e2cea088c40f24e615143ee86cd317210cc1ef83dd078a0e5c766843506aa0dc42fe84bd0eba1ae46488c3b1792362c6a48d871b0a044439a8247080618bc3be87f90e1e54a43b746b98eba0c1c3868bdb17aa2df45e98b9317763c0431787f90d7223dca8a470d8e720c1c3ae80dd063a222c3868c9b182e31fc3d4c24b0d711c3639c80dd063a222c183875d0e1a310c6aa82470d711c3639c80dd063a222c183875d0ed62b9412486b90a3a354a2fec6cd0d662ca456a8b3d16322ce457982470c5e12f459b877d0ff21c34a8a88db0bf9151625e85448efb14747828b388a8b10cc1e283dd07be24dc2078ecd1e060e5c7868f070efa14745948b3d0e721fe42a287a9121a) (q (ReplayFast.packedGroup 6 0x29521dcc5991dd23bb405689ad0772390434f91d71fae108c4f043b9935a27acb7783b925b63c5a1dcc0ad0b3221647ee96ef088210fc78f836b14fa296450f89e10fc61fe41dc8a611496475c1f68895258616243aa8f249fbb29f452e49eb935a21641aa833d0c62166433d80ad087a1a6c4f5837906d60ddc7808fdd158229745538a2d12a61ce421185c10baa235440c931714e6142c98e8a849fbb21644d6869b13d60de40568fdd200a2964849c7f9149540163fd880115213f7605689ad10b21a6c4f5837906ee424c1b58599200a3f72849c9510ff624f2802c441087e108c3d08a59143e47d43f183bb074a29844b58a310aba1d6c9614fdd815a26b431888590d3627ac1bc8f0106d6166433d8f07149e170450f8a5906aa0cf421e873f0baa235440c9317148a142c98e8a469e0f16640568a7d885245424f5c85906aa18c42cc867b015a272c78f89bd13a6271c96c837b0846170439d89b71256175454e88d5137e206498b49ad90b202b41ba837113a226b44e987e313aa03b442c837106d21664018801d136208e48c48295236526b634f8fd71361216631885991dd23bb40568a7d1c82475c2118f070d3e3f5c4d889e113d626b4c538859240e276435d89f49faf16647748eed1c823f4e8eb829723653c1e05685991dd23bb472091d7084611cc235844108fa00ac9fa83671e0e295452c86f71b6a200c9038785149628d43ef944d0b123c9652284fd148d3c1e2cc91d7015a11f423d8473005e5e0421786e3081a102490381630dee63c451d4a7d8c6202b423e846b14fa3c1c35686a71da210d41a38f25155d29f653e87011fa616647748eed015a11f423d843f22a210a47eb8433086a0d1c204827f0f2e58ec7254fd7815a298452e87e30ef629627e9c599240e02b478c9151116610a44fe82d123653c8e53891b29e3310649ce4aaf93960094239840b081e10344da89d52d1202f435d8b3494fb18c42cc80ad004a11cc8a88429137a10d49708401081a5a244da80bd1e1918c60568441087a17e4309930d0c2e0cec1a3863113a629f43668949086a2a3253ec0ad139e3c1c535c7f713a118c62fc85991dd23bb40568e411e32475c2118a8c8b3318743188f230b3229ac34f8aaf0c7229f2557c441087a2abc4f88613261a1b3c4e882e714293eb636686129e33110421e87670c2e3904683c33b25512a36220843d14a24c344de4a7d8d32010c0568441087a2a6c3b386130c2e1b34720833b068e2aac21787ef149d29ae791843d0c3a1104318859914d63c64380861294d7166479186310c3a02b45358aaf1e022ac44e587e306e24b845594a6b888210f43098441087a4c3436689d113a61f8c4ea45998c3a110421e85990c2e289e19d877a9293274c3f489d48b33187496c87631e46010c3188031003a289c2cc869f0d324b443a38e41047a27ac4e58c7d041e341c52845998c3a18c40568ab10b322acc3f4924b14a116663188ab11e46187423e846b129229442cc80ed0d5d2526056843f087a2004546929f153a252453584ff14fa3ca62c484ee9e4702b437e8f22946b11f42208473087a28d2791c61d0c62110421e8aad0c2e0cec7838f229e4b08ac13f46318c62187423e846b321618c4791c0ad1e463c92793c3791e0d3c9637e8ab69e471db40564f1b8eca1e147e04f0f94b218845274c3986ae30e24d6d8a710b25a22318c6311e1e188c4d64f0fadba18c47874d07875a45f2318c69b1a0e187478b86311e353c7607090b49e3702b43b689d09aaf46b414c900c9a0f1c0468342b5856a40041548fe29a0f4b6c34c869b0bf23c146838f1d05323c6a683c61d015a031406082811aae341c78d8f2105a22cd2790c13713f93c7e78189d29e3b10f480685fb202d3c6e21e91ad0bf646da78cc645155d3c5e2208031003a568478ac7490be53c3e3118631138d18be55b8aad0c5e273a786d20723660b5c8434f0b942228543fb8a169e0f11f423583670eea1d243534f019e022ac2782c9f10c5a27aa781c9bd0ff62742780caaf0ff6294276ac0ad25ca5ab4769c7851b69390e7218ed19b5e2aec55b87fb14a93b1e4c3897f0fee260a726c7851c7736d455e87ef156d38de51087f5145d387e4fa89ef0fd627c26dacdb50fe620145624dbb9b761fcc3ff8ac89b772af43f48aba9b6b29843f58a589b5f36bc52e87f714b136be40287ff1581326e4028a90815b36bc64d843d015a47c26d8c4971d71352623e846b1c8238ea684c2971ffd220e425887527fd02b66a480ad08fa11ac44191571df23bf4061908d097a342490686ad1c82477457984333095342624b8db095070dc42004883a2ae2a0c2db888323f52a0e05689e51a9211cc678957705664832441cd49015a11ec235801d004a11cc67884bf2aee220cb6e8085178e4bd42b34883803a00945418883010a09e428c95a513e12a0e28c8501150533c622b920898ff11ac220843f2cfe4bca60bc47b182d02b60568cf11a1231fc8464d09887a47c40618c9a99e333c480c8efd22ae3be4235818302d205ec6da91fb222a434c7e08d0909aa4bca63fc43d23e233c463f90189b6b33c480c915708fa11ac239816502d24e3488a4db19d7246e26d6d3090d4d02b60568d4999e24062056cd4908661bac6d791dd052611ac2399157084206046d680c31b62) (ReplayFast.packedGroup 6 0x26e6752847d08d61a9c7278e4b0dfe44e47ea913313724552318c4291d4a108c8a18dbb0c621bfc4da91550ca6393c72591391faa44cc4dcd26b293d24b64008807158124ae8028ac1100e2a52487c47d08d6110435686a7057a3c52318c7ef0c6227d235bc0ad0d6e24644878e40923310a4753474d992e390471f82651d6d1ade05686b7084602b21dcc031003a179c11f43ad81860b720a3c3ad028e1d1c3b1874d08fa11ac220801d087e00ac239802f24ee520c97a833706f224ac72093f5136e29f426b89b9137e04241cc82b581c243020a3c3ad056a0ee4220843d1232051cac292470cb5051e05683b90e9a24640a38db50e0a11f423586ab0c622ada48cc74d075a051c05686991c760eb41dc874d015a10fc3b287852612243e2148ea48e9b051c1dc89bd0e9a243c52c843f087a147c49e95f713a11d360a389bd075a02b434f8a550e9a25746da474d828e0eb44de869f14aa0ad405684192af21d344ae8a588e9b10fc4018a4b0b12291c27e8a450ea224621d6c2b5028e0ee405683ad125a27ac76886ff0e9a29644d18a5d2d921fe4525858913a3141c523474d815a051c1dc83ad13d636bc496874d0c6226d656287e915811d3615a83ad077202b40a389eb1da21bfc78c43ad856a051c1dc80ad137a274c78f89490ffe20044e789c30dfe62e4b6487150b1243fc4e0850912550ad60a383b9015a009423982b5137a26d41d689d312921ffc40089cf13861bfcaf18aae875b051c15a89bd136a0eb417889ce875b02b41dc8147056a26f44e8876300620074021869f0d32568472089b10e9a1abc1d689b693a326d44de802508e63c7c4e888070fde20144e189d5139e499c37f8aaf817a258a53ec76308fa11ac220802b08e61e2c9fa97dc934729646da8a6119c22952318c7fb0fde2b2434f8abc856b051c1dc80ad056a18c44fe89a313d63c824d1c0ad1346286c3b2847d08e639041a0804305c6284437188050ca228524d1c7f30fde284432c8a148c630ad40a383b9015a11f423989a30c6229f43b186591c821b946084631804a11cc3b286311c8202f476082cf1ce129f6220843d1b6a29f452a8a6100861bfc9818e4114a21aec77a463188fa11cc3b28a6b1c821bfc37183430c6129f66da8a7d0fde2adc34f82e913e129f655e869f05d227d2535c41b05c5268e0a383b9015a009423989a313d6258c05e89f914d62b0440387ef152a578c5644a6b815a40143fd87e92bc62b124fcc0ad14ba29643f187f914c2578c52542b5828e0ee405682b513d61c1476849eb88fa11ac32c86570d4d272e52e80a3188636140ec8a1e92c72cd475882d120ed0bf68d782cf21050ad605683b9028e0bf415a896311620314aae496385fa1eac05683b9028e0ad44b189cb0d5e450c21489e093970e6c2118a3092c702b44b184231b0d258e8d1896313fa0b3c060907c92c71adc056495d86f249da357d1a3052a45f215ac47b004a11cc01782c3056a243c49689e113e21eac40387ef100a27944fa934524ce27740b180bd073663bc8d1907d1cfa400217ec3b9028e16640568d3105fa09e438280c708fa179c23586ab320e09c4105867b004a11cc05e86310d5e21ce21186b78852450a357ca55143e27f452786b714a118c62208473087a186ca9992672aed0bf62f3847d08d60bf20a3c3b908fa11ec235843f0c620dc43578147085e0d2c1a0840f08121e5c98482fd8e0a1a9a0a3c3b90c621abc4968293083a02b423d8439005e10f415e83dd078a0584439918322e643c4541808d1346463437b82d10cda125417e89f912c6051c43f4873805e0ee431886af125a0f1423d83dd02c20b044398ff112ba43da4d1c47d08d611cc37f86e30c961a9a4aec371004a11cc89c8435080205a42068959017a06d483b487392ba0ee431886af125a0f14160829306e2107423e847b08d610fc0128473086a10041a0840f081a1e5c05e93090d4e1bac37f8873202e39f48454873ad220b44439495d8c620dc45f9492d88fa11ac35686552ddd1abe3188371077202b4018801d0d5e10bc1f083db07be36cc49686eb00861bfc34c8e4104823bd475b8e5d18023b0a496c90f0f7a11f4235801d0d56179c325895d1c820d0c7608eb530da3a1c13e8295134624b24aec7651d6e3b0c14a8e1e921f11f423586590cae1aaa357c34b06821aba318c3b9088200c400e843d0c62243c4ae80430dfe1a7c34c89b1138e08f4b5f89b7042a3adc720842f068e186c557495d92ba275431880ad139e1facb6a89d092bb243c318801d0eca103c2178e4107be3b04be28eb5052a26c2487c63110b30cfc19b86af9c8210ca318c3b9015a274c31886ff0d5e27443f187f913aa270c20787e10b12270497083730a1624aa357c3b9015a18c44e985990cf611f4235864d0ca60dd44e586af138e170439d85d511a2243c42c8aaf085d21661ba839707ba0f144ae89b90f021eb42a3887d137d18c64e989cf0fee1f944e8933713a90ee60568859077218c44f5841d06ea0dc44d6c9ad14d6274a4f5c0ad1da23c9c4e789bd0ffe274a318c3b910b218c42cc8ee91dda02b423e846b088200740158473005e4fd472091d7084626b437b92070dbe1e14972944d14fa26f450f8a4506ee27ac49e4a7d803a00bc1b88373136e26fc49589eb82124c1a4d6c9cf06e2))) (q (ReplayFast.packedGroup 6 0x3cc1dc83dd07c20f64c5d8329261a0dc421a84010dd21662194c02b31760ca4b7583ff080611544d88685138d115635b9173053627a4c7089da8807274c55398e114590ffe231918b04ce273a194c441006200740a085ed065208e21dcc3b901e600ac01284733176100c1ff8455086a10042ccc40d146a2abc5084455888210f419d83710c2e18ba1ffc3b9080611ac00e80a701e600ac05684630e0e12f407b83ff13c9100e96c837506ce224c1f943ff888210f44f88f050fda191498686cd13a90ee601580ad07be62ec1ff897f097a0ee21ffc02b317600bc23d83c502c20f7c1eb80f308d600741ff84bd157628a42018103129a151406e9685216a433c0a085d3153d100e056929f24e62adc20787e315790ffe017847b078a05841ef83d7015a11ac00e856d0bfa040c0858bc724e6103c0ec43b992fe25dc4c380ed0fce262219ac0f708c5051e08184dc81e710f48f5802b240a11ac8a880f3066a0f7cc5d814720265a148d991890f9e03048434147a2a200ac90280ad08f611ac0a397a312fe47d41d6c4bd0ad90cd6235801d014e404c0a3895f054e46ca0a3d1511dd23bb422a81690306443c8fa975118fe13547e040f3815a0f742dd91b30056481405680f320260a9c4f284bd317627ba079c66b003a33cc06091f530fe421a015c0f3075a102c93983350b3200ac0a384331dd23bb4130801d004a352415e98d1010a3e2a1d6c02b01e60cd423e844108e610f43808a350dc610d419d8616866b00ac19a80ad0b32481c37b83ad210e0b4c508843d23d6016c7748eed01e610cc7208a17236612f43368bd5140d0eb60a38261087a00ac2208613004a00c419a825f015a166490386f71dd23bb40798473017a10cc61d840d1c820d4c8d9837505a2284450b8a150ff212f4503433581e60c9620593c9080107660ec832515321f8c54a43258fda1fe456441d995822b143f38a9080571c14079847d08d600ac35385e5080611f4235802b0d4e179407980ad087e07641d68325066a4c22192c32508650eb60798365868210d219ac47d08e60d2c1a78ec32b8e3bd416f82d11e150c9623e846b0d5a0f1423d92e10f2d076623e846b0d5a03cc056801d08e600bc19f833706e60da47e0843307ba0b049c681030a8a3b1a015c0f3028e098401583ff10b203ccb5f8147064a27bc51482e7041e284475a8eb703b10c9617a82ef080227620ecce412f0100ae07996d501e60f7c683814704c21a8ca0885990cf602b423e846b088200c400e802b08e610f432e81d90c3654cc20597811d9a0cdc1aa889727ea0cd41928aab153e1fac5514325887e084c3a185d9230a235440c831f01b2134426d8324866b28a451587eb145d0c965378a6d0fd629d20ecc14704c21a8ca0880f307be11f42358441003a00ac239802f087a103c3c292471d9a10bc1dc833706e64fd4a268109064a0bbc54f8a29129a07645364325803a00bc0848a0b13ee24cc50081d984263c72079c0f3028e098405681d9064a1abc1d689a30eca0cd452a8ed105de1bdc72086a313fa5e247784335828e03cc1d68a5906ca1d74056832513461abc2cc867b0d3e1a6c37f8a5d149e27e43fc8735132e292c3a688cf31725b2452887910b1209242e08a31148e175418483348e9b00942398aaf13f90eb635787050ec6076419282bd01e6051c52a82ef13fa243c720874d06820d0c1d6490f81e61abc0ec8325057a051c130847d08d60074012843d0d4e179431890ff230602141328f848d5f076419282bd01e6051c2cc80ad1dda3ba48c48e410d5e287c1098a4f0d36243c76846af81e616640ec83250582404c23d802f07960f8c4b58161221e05a48a8432583b203cc0a382610b3202b44f082f514aa010c1928eed1c825bbc52e8f1713d50c964f082f50e0a29520ecc0f3028e09840ec89e1064a0ffc35782a9052e45ca1ffc031003a4992192c0f303b227842cc8fd283b3076419282c2866b0ffc468811306690c96079832514ba272c056847d08d608cc353891913d729644e8c7f9097a292a48cc47d064a11ac4e582330d4e4b6432689cb0466051c13094830cc1233e220843d0d9e4902192c9cb01e6051c2cc867b015a110421e86a30d3e293c52a82ef0dee0c944fe820b0bb2233c46b890314a2491c48c49cb83b2051c1308031003a4b8c0a38261015a11f42358031003a272c11f83b90d36642c76849cb83b20b0a1ddc93d0c62021403a8f8483b303cc0a3847d08d610f415f81d914aa0bbc4fe80a312d60c9450f89cb0d4e29741dd863123a1272e23d802f0d462714a8d8a4f1462084cc774325815a11f4220802b08e60c34b568ed11b6a1a8c76a876528f107660798147015a0c940ec8a1e864b1a6c527869f057e084c4e5917c83b303cc34f8a5d0d36293c39d82bf028e1664056843d2d5a076452c89a314621fe418487811496274420d859113f21cf4ac086b30dfe291c528832523d6139c8fe49d1946211ec017899702c6028c621896b137305148804919a906268a35bd801041e0844512463194ba02b421f843d1da2295496b87fd0fca29445258a61088e3ca452340f38d6e10740a38261015a110400e843f004a0bb4211842905e60be47839143123218c44dc85e70bca44cc96182651eba390c2f285e7003a009434d808507da0fc41b680f30661) (q (ReplayFast.packedGroup 6 0x291c63293048dd302b43cc80bf0dd229644e88ed08f23291c2c488eb0a3e24f2374c0ad0056478422086e90e9a1f54056802b0dd24784018801d2dba381a3a6c031003a194c32c8e068dd302b401586af0f3202fc52a87fd0fca292c5308613148e520c05f8a55005662ec318c031003a18c4223823f0ca22942079c02b015a03cc21495868da3462c3ce91848d5f10f48f6879d23cd184e21f843d1e5103ce0a380bf005602b4018801d01e6184c3e283e707d21abc36882410e9e4ba472687be8da300ac3e283e9015a1ad44f88807100a279425e89ee8d6b37c415696748d5f184c0a3802b0f8a0fa401883e701e602b400e8239232a1abc1798031003a08e44db820f138d1abe4f889b10fde20144fa89ef2b0a4f52309c0f3015a02fc768892d097a2a521c1c02b0bad03ce0a380f30706137c309865d87c65ab2309c4df0cba0de4309877681c3038422390c68c271d2c53986130d371d2c539843f087a1a6a32eca2d0056195c553843f087a274c109865d178e29cc34dd5f70d0313ec542465d887e19743a584d68cbb254c00e802f14e624e478e46578882166226fc02b0882137c96d874913a617b4329862f85f22aea26fc031003a2a9ca418a2d047e0de443e8a7309be184e28a895289bf1d0c1ab820b015a4a7c32c86511576108c55886fb0da10e0e0798031003a27cc1c184df048208f496c865905ee2aea26fc031003a4b6ca418238870703cc4f981470056110426f83830b331d242fa44dfad5a2ea40d08e60870703cc55389f3005628b4107c2150c5e462a079c147005602b4018801d087e1f143a387bf0f160f9c1f483830c26090407987f30b322a7c51289e9258e4bd473089c7128e068410784df216a038453445998fe60f9c2cc8a21097a28a22ccc7f307ce0fa4018801d0e8e184c120839706ae1d0c2cc862f13de277496389b10d6e46148b9831b0cd6222c344889f11c24ccc45f95b08c5f085469c459988c6462c10a89ee81e7051c01587c507ce0fa4018801d0e8e184c12087bf0f0a27d4517859915561a040794613888217b42fa86572dd516663a3802b0f7e1e140a387c507ce28bc1f489f500621dac056801d10162af448f8463258e4de4ad089d52ff6083c0cd90f12b6246121c1c74700561efc3e283e90f0a02b440487f513ea2af496382f313a9051e05f802b015a25ac0a3859913060e0c40087f5130e2624282c7472b190e0e2cc89830706520c4b243838b32260c0a380bf12d600ac056847d08d6007421f8473005e0c541ab8505124e040c30989870f8a1d1c1cb84df0f7e56344b7938d0f1626243a280e1262e0fac4b387f3219e432484b888b0526149c44f854d0706230433588e28c270c542cc8983028e02fc4b5802b015a110421f87990ffe1fa48f0897f13120fbc23192c30f3a1d2c86480e112dd14162cc8983028e02fc4b5802b015a00c400e929f25ea43fc4c387490ffe25fc23186590f3a08fc28291848b3302fc4b580ad100e20144bb84bd12fd051e05f896b015a11ec220843f004a11cc01781470b32260c40387ef100a25dc4c4897f0eca56149338785008602f40ae89592cfe3f04926875312ce25941cc910120fa06d48a14599817e25ac0a3802b015a110421f87630b3225dc40487f512fe26242eac0432cfe236a2ccc0bf12d6051c97a89270ab625bc23d846b087e10f4be1833d26ee13fc4b94147815a11ec235801d087e00bc4c3856f0ff6260c5e394830e96051a2bcc75109b91156743967e866b03dcb2842bb88165f3a0ecd64d222103ce10a918a817f076420e802b015a11ec00e802f086603ccb4e83d7078a0f7c0b08335086a0dd41b883731d8e26b40818545057602fc37d91532222059c86740bf803a00bc081894d1452037485a90a704ca354c05f8f42866b11f401284730816103c20686e5017a258c5088a1b0fca285a079c1d9005602b423e8441004a11cc21e80f3086a0d1c205840f081a1b9405e89630c36284450d8a0d0d6a1bec90540f388660764079841d005602b4018801d067e0cdc1ba837106e60da4a0b8579135a0cd422a82e71e1515e6235801d07c2029c730861288ab10cc00e80f30062505c1ba83390676076401580ad08aa030416e44559cc20cd64f989f10fee27ba0ecc0f308d600c400e8455066a10cc2bc80a707c2166419d833906e2505c25e802b015a110421e81d90e06186c3ee8c651881166605692e10b3115e621984550baa02b219ac455015a11ec00e802f086615e4200837306d20cd4b4e83c507be05840818545130e260c3f180ed13110cd62bc840106d20dcc1b8833f119e00ac07984550866010c0568031003a0cd4a0b89f10c2627cc3f189f53172319433046138882007421f802f0cb915e601580f308aa10cc0218441003a10fc0128473005e15e405e840d086a49cc19f83690c260cd44f8862f13e619761f0967f12be040c81e462f815a1fe425e89e48c270cfc021847d08f600c400e83c507be03b43cb8ecf058d15e601580f308aa10cc05685790bab0f7c0768599897a07622bcc33513b21c0c4b1445586ea1004079864d08f610fc0128473087a30ec97084352d12103405e84bd12c616847558991143628345038a030af2111c8f443ff88160b721dcc59111290ca6220843d1f5903ce219802b08fa11040128473087a) (ReplayFast.packedGroup 6 0x4da079c025015a083c15a80f32dba36ea15ac025015a051c10780872906137c3ff8397041600ac2208031003a10f4703874925ae17b487f861d0e9a253451489cf155a01d41b0873f085503ce0438147056a00940568147041e021c26f88010ffe04dc00940878026051c04380f32d5a06945d440f3810e00940098147017e00ac05680f307073b4425e892a81e702b42b083e70ea64bc40a440e19cc227c2043c147017e00ac056808701c20e64768846307062b0434280f28707038404385d10732051c00980ad004a24ac2ae875b017e110421f87fb0fde2b24961887307060fb21ccc0e1004a004c0a380ad0ac20e641cd8c9b151d0e6e4048807156d0e66056802501c2051c009856102921d94220843f06fb010cb3f88728293052454c87ef1521052640387f5158903860128013028e00ac05680e10ac21d1c0a4820f11b6084499e89c30fea2752108c1470026158401280ad12ba084211ccabd0fea2a3a108c9cf1012270a107c7630026110421f820dacfe0cdc93b414981c21d1c0a380130ac2021c2e88025005602b40a487291d6a1f041f486b682931d1c3b18441087e59fc7e088db0f1638dc109917d073228dc3fa8a4081c3021c2e88025015a038451683570e8605244e98403042618f4106864d156217042ed88d51032108c18d420d8c5e274a0a4c0250026051c05681490aba29ccb6e8dbb0c261a020a4c0ad08f611ac54a856710121d2c99e8aba81c3021c01280ad01c20834056802b08c6021c3428025028e05242eb89da841b1ffc5148149842610a489940e1804a02b440087ff0026051c0708dbb026f2a3c309855d150213ec53640e1804a02b44008013028e5b744e189490aba184c4df84fb1381021e0128013028e02fc01580ad08820074017843d026e021c0a48657154e28944e387ff10021fa454f8a8b15564c0c32c855d0c262a6c94f8a6914f6251c08480e082933b4478f8149154e1fec55141498caa050209bc4410ac204dc1be8a8b100e2a8a09bc441087e1d8c32b8a8b10121fd454f85d51555021e0128013028e02b40438aa710021fa45458aab0aba184c53484fb14f5021e0128147017e00ac0568c650cae3b4404389b5317204dc17380f38bae27c2043c0ad0056009422085f50eaa1fec2898a72804b02fc0158441004a021c2fa86570eaa10e2043c013028e02fc5278087029229742b085651496291410689bd258e03ca106c0bf149e052452e802b010e118c02180250026051c220843f041a0fa4107967f0d6e3ada106c0bf028e004c0a48a5d0aca29142b08a4b01e6009405f814914ba051c00985611496083450f821322fa00ac3a387c10f1628c491e839a841b02fc01580ad0ea65ab43e08a590f0a1fb453041498056021c23180bf0d0a27840128013028e00ac0a48025028e00ac91e4149834e0b1a043c0250026051c05f802b015a10f452a808714ba3b4433f91ed231605244de82130422287c32e89e0829302fc05681492535021e220843f0ac2292c3f8880314c229643b288db2cfe069c1f48eef010e2782012c14700620074012820d088a08e41f383e9048111160a38031004a00741068e07072e02fc527802b08c6083c50f87430776296415ac74d2535083e1f383e314ba1a144f0420d817e004c0a380ad041e297415a820c8777293c10584410062007421e8a1f047e5b1c981889114a2234431085c10bb50ad61078239004a004c23d846b0062007415a85670e96520c99e823e856b10f405680bf041e2974015823908c61e7c8e880250026051c00e802f0aba29141dd92d9253e287c49e810905690eee0568031003a0524bd64239817e00945278a5d005602b421e8a551da21ff43f2867f149629848f68613148e08e4a418630847300c400e96bc841f004c0a380bf0ac21594525850d148903ce2878a58804b004c0a380bf005602b422080f3004a15843a787c1149617b43c28a610fe21fb452a865314b1009605f80ad003a009421e820f1da24b6c3a490ff077626f2107c0bf14ba00ac056843f087a118c3cf91d1041e194c3238a5914a21f8c3fc844714c21e44525420f94ba118c3cf844123ae17b43a4876d14b103ce10580130a7e051c05f802b015a11041cb80f307d20f8c1e8822b14ba287c51889bd0e7e1e041ac831b103224443d68239041e17b49568749087329142898a58841f083c52e4239817e02b410bc6fb14a903ce0a38013017e00ac07989e0841f1d34106ca590ff2292c2ae814b8a262912079c1a70669004e0a380bf005602b4018801d01e6004c52e87c507ce0fa40a5823904821d3c97492db0f7e3b4c52a414b817e004c52e802b0f8a0fa44f083e7143e46541078a4e802702fc01580ad0dd2004c0a08a4f1d7a1e74231920514aa187c31b8a8c802702b401586e90da21abc8f080bf0026195c5278149137a084c10887d4829319643288a5514a21ff43f28447149629843098a46802702b401586e90da21abc8f08799017e248c2208439087a296476887e308c629843ce8797260619545288a4f088e111422486850cfa291c4f0873d07c60f4460b8997143e28c48858217041a05240a580128f2f02fc0568a590ff2292c3f18a6100561e6476884631e06202c52786470f2e2942405c68504261f564f083e3143d1e5e05f802b087e10f42fc84470cc2)))) (q (q (ReplayFast.packedGroup 6 0x40a012c0bf028a04dc50f8a5d010e004c0b2802b015a110421f814723c20fbc961874b148a151c0124145810e004c0b2802b08f611ac3a387851e361efc19b97c2826f021c0098165005602b423d846b026e2f1c2b781490ffe051423191f70a8e29b20a4c01302ca0074070802f010e04dc5e3810b08d611ec2b78a2d14e6038c8648543152a0ee41cd4137826e004c0b2808701c200740178103028e00ac05687ff028a118c8678a2901ba25320a3c47b08d610fc2b7874b09b90516056879d0852453209bc01302ca038400e802f0206254c51680f383d2037485340e1a906021e05f80ad07060384017801302ca11ec09b8161010e02fc01580ad088210f452c8a310eba0c240798ed114ba310c23183290e6a1e6c3ce87f91e02292c0a2899713f2106c39e85910d661b4c52387df1e421c5412585ed149e3c3c2e088d323d647f446c84e70e2103ce05f8a5901c200ac05682171e361d4c0a540e1815a02fc0a48db5087202b405f8db5002604dc043816f01c21fbc5208abd073a010c07981470eda475a0a3c441087e59fcaf487671dda2aac3108ab281e703cc211839881e702b4017801302ca11ec09b8161089210ac5f640e1815a05bc05f81491b6a00bc009816508f604dc0b0802b08d6007451f8ab7073a010c0a3818f01e60f94070838481e710fc72380f2831f004c0b28441003a10fc01782b50ab659fc515810b14de038c744414780260594015801d005e1f1415a855b1456042c53780e3218104de0098165017e00ac056801d005e063c6da8149026e05bc3c583612bca042c1cc8a6f14562adc07183af028e08e48604137815a02fc0c781491b6a004c0b2802b003a00bc52c8a5514c21f8c52e878b06c2579450f810b148a1ce41d180e30f8a4c041cb83d30776293c09b89e0829305249f7418f817e02b4220843f2586063c201892b14b2424c52e440380260594015847b08d6007401783610ea2042c2b484030f890e160538bec831f004c0b283b9249d021e0098165017e02b4043845514b229743f187f914c2292c1dc924f0026059405f808708aa29740568a590fc629840158ed108c61e7c3cd879d0ff2292c1dc8145132e1c0c4fc41459462059423d846b087e05141c291012216228c1f7856f10ae063c0ee88f11279115605680bf0707021c1c14445864e0b1a1dcc47b005e05841dc815c82df26d43fd87ef1591021e0098165005602b423d802f010e052c186875306c2058478d842b088a1fbc0a4844917da05bc2ad89550a2e29d2224c16508d6007405383e510e5111618687531e36004c0b280bf005602b4235801d14c21fb45258445014e0f943e294f30ab624f428b8a44888b00bc009816508f600ac1b081610a8910ae0158013017e02b418687531e3636d42158a610fda292c21cc4bd14a910ae0b287ef10e60c343a98f1b08d600741f28327014e39844fa414b8026059405f80ad003a00bc21e814b0216040c3a896bb0846156c2158807100a052454787650f0a010c7e0442b948e140c52544238026059400e802f02161d4421f84d6829702fc1cc8a1f074613640a543a3815a00ac05f8013042e05942118a610fda292c2ad8a4501c608e486083a31b0a28c210bc043042e3bba211c7850eca059423d846b088210fc017967f1f821d44522856901c6499c860815d074649345184399815a10fc3f788050af2004c0b2802b08f611ac00e802f07321f1481e80a707a605842fe440387a6029c81e439b8aee43221ccc01302ca02b423d846b0ad20e641cd90c1084a429a1cdc16508f600bc1be926702ba49341cd8403143a038c5194403873a26e21cdc99301c6266a1ccc47b08d605942b48441087e00bc3dd823906fa1d9493392c32cfe05740218e931352051451d437d94ea038c5174239888210fc7448454810f004c0b280bf015a110400e843f005e296404382390ab629bc15a8a2b02160ebc0718e891d0e0cc215ac0ad002602fc52c80870ab629bc0b2802b08f6110421f802f061a0d840b08a3f073a0ad40b7895101be3a24198d67f218105be3a9830d02ca11ac220843f06da53cc198967f2d0a3a54744816f1cb90d863a9878b079e1f0215ac16510e60386235801d01c108e621f8e47047103861f28327014e038211cc02b0f8a02b400980bf14b2021c0b2847b08d600740178239156e36d4ac692670ea6057408580f317da0f4c053423980561f14009816508d6007423181470f1603cc1f280a701ee27c2079ca6f02ca00740178a2b0216038c079414794de00ac3e2801302ca00c400e802f0f7e4c043a98aa31456042c07180f307a609044f88137842a42d2079d0c902ca11ec01781610aed021e0b2847b08d60074017814915221d943c2839b00863f043a887530ad2042c5378a2b0a86009607190c8802702fc0568441087e051c0098025010e0e0c2b081490eca03cc548837d073503ce05680bf028e004c0128087070615842b288070a262992043c087005600c400e813701e65eb4107c4410e92194c2f640f381e600940098147005602b4107856111b6084611c88090fe62a62107c137010e082c012802b015a1104018801d087a520c11f84df0e924b5c3ff85ed21fe2ab4514894d139e1874124835707621cfc03a886e826f02b4b6e802504c208446dd80870026051c26f87ff1002) (q (ReplayFast.packedGroup 6 0x3fea4dec41b1039047608e81da936326c435349b9819e042248fc91f106926de13082f92cd602124dac2c7176126c63de82c2935b0634bed49a9a93e45ca4d1d5fd23b1266e0ce8531091e5fc42b686972696546a4cbd31b2eed264e41d82cf310d05660ac8032932303540b149898fb21b924c3c2cf1ef521467b685d31f190a260ff804101960e04b27831710a221b4409821905de0a220dfc05b037d25ae256896a930714d4242497fa3c247ea4bdc4af304525de1738d5e92e7591cc0d8537039653324b7c2bd2c6125ae29a86770909259e433934892cb07f4baa495f852e4762482c3510696074c9b346b78962123433786ff1182571c35b95db1209221644281f082a3212c43a815092bb12b42959365091e023c42c867703463afcab146818cde1bfc34084b12b8d256621080f292ab1084b9449538a5612bc24249518d2e34a24a6c11f02c522de29288b72fa525263d19370928f04ec0978adc9287065449ec0cf1273542c40c493388425db2496c2d12a41244e489922692571084825492785de3392491c4ad2b8e4a1c242491f90ea5a447f8491d8cfe46ba48cc18502da3d32489c1b3036a557c891490fad223d02482c7bd0d4d23d637280b92fc908c6937913a8027004c118422580260892478c01312f5238e0098e6291c3004c74d48d9802639ea0c8c013032123560098e388abf004c2af48d3802635da08ec013023909560098254824b004c09248cf802654ba128c01304a1045600981149193004c87d48c180264a22451c01331c9227600994ac8b1b004c2c6489780266182449c01329111b7600986dc8767004c1d9486f80264d42434c0132b2d2166009957290af004cabf48198026537a405c01324fd1f5600994988f5b004c5614485802612123d3c01324a51e6e00992368067004c019479782ee439a3c8c5372fc236023c0c2bd2c311ade00986ff091a4a2472986b68edf004c87480bb25f106fe482947482ab0b3c1c08529037e526c41a884b10ea055400682888ebb105c98c82e48e9b1e541c94681802619bc24892890dfe12c404798610d02394c3019827321a3b1239ec7672f651ce609890a68e23103cabc46e9a9d20442368c29b22a51ade16195648d5f00dc7ea469b831a5022340c0130cde12c4048848d1d5251e203ec13500f919fe1688265052a331a11ec23d047608143ac87308cfb0f94b6b465d84a6192c95546578cae306461782ef1895195e32b8c1305e2307a32bc2ed05f230da0f2c1e503ce078c0ef8ada8cab1d549e14647834655840478531065b004c067804928f60574a8581db1cce045c0909497065a040a280c6471ba214046e446478a32141c6e3463780b6125ca248003296518c627185708c5f004c0cc8531019e546ca8592f9091e0124a6f856d2a62163c315ce672fea076a310c48d29521ef4b95461f85922c32309c3df05910976009825704ba00ca2f6c01327d6633c3ef45dbab7a4aac66145d783ae04422eac16928ce507a12fc06104bd165e2cb93ea8b83096c208446b876211aa2bcc09105c115de37c93e48a871aec9034503a2665a4489c44df89ca137a273d1e708b23e1a26fc05b14cd124e19e93a888fb0cdc216447b87be10ca239c3e1086511ae39f8c392b9a1e9a22ac19b1b6511267db829b1f550d9619b836488834cbcb68443f870250ca21ec33f17e510e6041967c88570cec1b5816e88470ac48a944038e0a1f121fec40d022e18aa1ddc10b17d90ee69bb81230b4109b61ac826c876f227448e43b592261dba1d7c47f158d05d615c8174829f05a40a743a9852e5e2a1d1c7451cc90e7621f8d58873706cc46443998eca34da1c2c35b32010e0e1da8a7682971fcc0a5437d892653aa0a4c52b02910cc61b996d086530ea41fe430989466242162c48727d90ad62638dde80db12a4036424b881e0b8a11cc0392d55036e43480da842f1244bf942118b5a60ca107c4a92f75083619d83b6831f1bdcc444175807a4d3a0b8c46f2a2105bebe3910282971bacc574149890e5d1a0a3c17f2749051601c92fc826f00ec9c740f382ce4e62070c47f2e0d02fe0c288f4815b1c0caea408782c22fb2018c1bf21cd00be2048369078610ba015c8d7120500961e89344803b106c92a4013815a00ac0098165010e00940708137003a051c0178dbb08c600c4564879d219213641be4031815a00740178013026e03843f48a2d006203cc4a94031810e007434d90fe805f004c0b28087003a04dc0a380e1004a02fc01580ad14c2297450f87e514aa118c3ce90c901ba038c49e8bc71489007609b80e1004a021c3b1801302ca02fc01580ad08f611ac2208031003a10fc0178747028a05bc0a481711f8259fc3c581610296029c0ba92c7041e0b120bac21114c21fc452a41718086084410b416f828a021c3b18441087e08340a2855b010e4bd43a3813701c2004c0b280bf005602b423d802f0f821e2c0b0816f2182425c0b590a682df05944398d8c8297052c740900102e23f0a0a5d0c1212e05d47d74149828a04dc0708025010e1d8c0098165017e02b423d846b088210fc2b48a4b14422f1c10883af1286010c06e8330828b021c3a3813700260594015847d08d611cc3e287bf271a17f209bc0e1010e004c0b2801d005e04da012c0e1010e004c0b2801d005e009409bc10b178e) (ReplayFast.packedGroup 6 0x19926d7c0372c2d36a673396d09b2b5a7ca554d878dc6105c9654b5b96b6147c7044d859a9247f26bbceb923613566a7c88a29aa706d4b9f4d498ba6461a46cc4d509a6236269cc2b123a9016615986f10cd20b4c24e8d7b11f64a0c96293292a465a5c36082492c6e0164203945a991700f454b4ac588420ac464588e511125ae2543cac5150e374a661ce791e1105ce0b98cc31f7105ce740902d02e63f3269bc2d1053227c49bd47db8a5206dc9d1885c8f1f63fc3ed878f0909270e4e18fea9a63158435446c385a21b0a1ded3b7077934a62af8e7e8d8719b436196909a4321d4b4891b09a130b3c8e44d079c2e5df46e746c3acbe1b0a608cb4b00ea32ba4f6cca913da336228ec51d1821305e3a38c1717f5315670b8c550af638123f7cd3d0fde344267dc6710c352a6686c8a9919f6201c3fa8e2e99f72a6486c8de50fda3782670c2cf239d331e3a38bfa998743740bb909e946f301451b8be49937123423f852f0a5a58ec3534c97a8fa057a643ca8f253a024c2424c858fc21f6c19c87150ee9262625882db13112bcebbd8af2945b11d4c624a25855e289235bc47f14591a0634086b693a7366c4e945db8c3a176a215c36f085531fe0b4983a8e6f397c39b49e193c245225fbd29917ed2b1e3fe8ac6958b1ffc5624aa78eca2a9a500c5e7140125ce25789728cab1da432a4c658bbe32121afc62506bd28660268a1898b7010c8174b7d8b862df2384c73f0e111cde0d2873698b30abc75d43f986ae0fe2005c29b0015315e37b8d2098871dacbd548cf8126233a620c477322530ae9538aaa98330d3c60c4c1f89e61dda60cc34b05ba1cf260bd48324ee09dc11d4ab38e2e1c943e14977ae9a25dc65149fb892263221d5cde317ca0eac6d249d78e2e1dd21ffc3ff0dc126ce19d893681ff159c07f92dc935f27ec4eb89af05d226ca4ebc2f305da275a4fdc9df13760b9c4fd4aab85762aaa1c4c66f0f660e245594c11ac0a2c32607cc0f210a453c0da910c981f00c483181b720a9302e62d8c590fc6315a600c1cb0f212fc67098bf11c292ffe6e78d2f05e632ea5fec4170fb21692572c53315c928ee1b88a3a97ef4b6494d823a97931ff45e44a35a7c21f9c3fc8cdc90132fdc4048c05100e2f92404c80914692fde5fb8bf5100a2f825fdd2d9265a08ea5fcce171c2a1fa46e7496d9302144c4b64bf380325d0a5f8c7e31c2d124e24997ea952301b45484bdb97fe2ff25eacad727722f9a5e6cbeb17d21f8c5f34bc9900620246f34baf8952105cb9e4b35966a2f945cf82ed17892cd659a82f105de2e5259acb9105f22ef2579d3452d824a72564ce97159238644028dd295931ffc3fe87f71ba12b1e40487f11bd52b163f287fd1ba92b0e5ed8bc9179a0e7c5e54ac1a7c22fc465e4abd883617b255dd1dd15e6342255bcbf93242303c6054ab38a6a5d9a558c1c910392abe70d98a91c321fa46e84aad9bc218e46eb4aab9d920b7437244178836105c3724aa78ea24b32551d47d02b92a7e3a896fe953343649588e130fde373a343cbf517ee1fac5fd43a195962e0428b8b8887072a6467d83831b2a0e846d4414bb15a1a1c957814b0fee37a254dd6072c864dfa54cc41d315633ea54ac0cf009a54640854a91adb652f49cd4155852e0552547c795071d2a363dc873095174d14b60838e95032a046514a85809206544d0489980da24da37fc6ff095219bc3048899283201b416e4a81997e1fa46604a7d900232a205fc7a1017e10940d99821077d29ee012816294f306d45d780a31855118641688bf10c6209c44d8183037a126c23096fc94ef217c42e884b24c24c4253ac1bd030a4e4c53c885c94e701145084a6f808a53e45084a6d82fa59c24dbc9b705f529a60de939294cb16dc097890694c310cc6124a5d88424b3a52cc2ab052a3fca52ac2cf037a5a6a230c4f908c129469f1809c949f0c8c13f4a4b85560abc8bf48a785861aa2146c1ff2d4d05e61c0829702f2594c14688a6948f1c4cbfc4a45adb2281c3ef8b3894832824277852d0add28fe128827e94770af4b744a378fde30220dfc48d0a622302001c1bf2642000ca314a3590062f9a189c313061a0d1419b9842909316c44244a3390c659c212cc727098a035412c4a3185825a8a06dc03b01b511f61a0847c806306f40184a2fad3e15f2516c47518d61b92139c273126d1adea3f86b6945706045384125824a13d2514d4732c5d28960c6965281b70994b1e881101b620da491c96b1245036e06d8076944310a42dc81f6943f00f40bd9461296d2876c38955921cd286e21485b91b9d264e4c9963c942f10a418094d903ed28560c1956e8a7b5b64c75853d0e3217ca508c093019e00ca49bd8c70dc5242e4858936941b1bf463a4a0b866e0d0c14197c4940f0d1c95588989407218cbcd4a01857a515a4fec2991ee927e612a811093ef59fc398835307120fca4fac25d0c3527ce75c90b893e320a443a8c8693df060c0bd90da93d706cc0da92f9222127960c089e493d3060c0bd90dc93cb05ec86249e1830606048f149dd94e246d24edc2af053246aa4ecc48d2a1d275626a94ec93a7358cb7997512ea50fd63de81a5057a0c9c1f983f508120e524e8d51b2dc9273e3d091d89397149cbc149c7803257ba4c1c6731305270e14a8ffc93835a447fb49bf99da))) (q (ReplayFast.packedGroup 6 0x406207bcf2f01ee597430280471c8615c424f84870d660b4c36088eb0e4e14b41708679090a024c9a08a588d830b4c30285f9093e121c35985bd013e193436085791426146450246c18dd60b4c24e86b3094e199c36088ef107a548c0d9981526e903de80a82d301ee40947f99541053621fcb2440f78de20b4c80c842901ee2d4a797cfa5008e1accc0185712cba17dc17089ff1146024c9a082d314b3263c4dfc1bd137d27fe24f8e7900c659742b886b30b7a13a452c82d3125f24bc502480f88521db43e5880e925f143428d851913fe24bc6508a12899317dc01988a30992296604f85bd0a5617dc39188d3306a172419d834704a605c4add87a72fbd16062c080c6937f06d47e3414d82d605324a6c415129916062118fa51e5e12744df8705013e1604b2e85f914b23fb4c848835107621d4476969118ae3ffa7f6d0371fee1bdc6764a599fda425c7f345819e5e26fc382809f1fd23f8c169849d0b02407481281bd08522964b4d4fe98dee40622c0c2d30d6649a441a883910ea231c4e081bd0b0240624dfd04b05a61274b2e85f91fd2424c82086f7137d425ec84950118ad26fe24e89bea12719a415686f10d8223bc444964920313fa6169849d1fd23fb433486f10d8223bc4448ead2c91412e7f19015201a1bc415682d316a6407e2149018a00b10a45a94f2fa0263f8c7978ff09d0f14c47434fd78b7a091a698cfaf20225c8c7e1442388464532694c4592429254622c91e688473f5c7ea9005018a34c402481a306262544211906292a3127c73c848f011e1c144a895771a52449a211c0c5203e5a54211502f8b7a0b1446a8246a03f03146474d31a0c6127c062901f205e5a5421187052aee0afca5285e71a61108e8ab86f7084540be24786b3011e1e3c647870502763d748ab90a7229e04c437b9812a03f16f404f95770dd6323cb4a842385a63d748ab9143285e21cc2119542991f44cc7ae8c8f22a540167ea80c51ff9400e16282470ea24ae47e04ffdb01a452a7fdcfeb1e553f067e0859c9fd711648064fd79faa03147eb4fdd88ba3d72253c4a70a5612127ebcf5d1fa711748a84fc194d6166a7d6c41102c525de8c18f2f235924b64bb892c9f5738dc8d94f7fa19225548e94f65acc629ca1d4c3a922713086bca8c2093ef0c9c6b181a513ed398e0498e629ebf123c2988f5e952b065c54a4f61a78a550443f4f5f833a15b216ad1ef00b6422a057c2d5015d3d6e0da97a09e5f099c7974f53a15a4dbc99141fd83fa5da27a6cf6d2d2a3df2794c66b286d24b67948ce6840349bcbbb873b125a5c3c10088c5918a58d27a3c53709093cee71b8f749e5f07fc14a985c9e5353946874f27a9c21b72792c1331e49055684191af23e6474c0aa910a8753439c85383a90f5e450a254c609095250f4ae184f08c5f0674a52862e9e4b04c485848fd911623f23b0d42503e11b163af87610d893c86b65935682a314c40cc893c829b0e040da8151106a553c0048007029a0a3a018c0311ec23d4c0da8f3a923324647bf8f5f02d63d4248cd91912323d6a78bc4a71e2d3c7e24684850a5a137438b875528f125460d189512ac1054e33581529e3b05940d3892b03f53c6e2198a989e3310cc4958b449e2f4ae42274f158e9a5deca0a4f0f836a5304a7e4f0b807600e485a4f098eda35ca13ac34d04e93c1ea2e8e792f49054e0b68527054a054a782c07519753c0e38b92e69ca72afc278853902b91e56414884b2eb65562018c0311ca51e4e3c987949c3304cc70c4ac3874e1a5c5614c87871e1e4c64349398a6e24e2780c459203d1a6e22c902085730ae434d415382a62522777c54b108e2a824a1c53712853bb684494a520e1054e1c081529dd34d748a147958f2a1212137c327057a5bcc0cb8a9504de63a4a3e83870f720fca54ac32715292ef667280a317792396378973b05a6239444493c497a7129c9ad806314dd16b60c285ad17a53b5629b988c97a706f45e99908938340d44e08fe690ef099c2e98041288221dcaa64ed380b239ea768c2af0532468a74dd0811d3647ba767c2b300b20262766c0b11d8f0b3c1698ffc9d8b4df48ec82b320053b0ea4b870d02091b0e3e586c280b320bc02c88269d831db46be4ebb855e4f7c04d4dbba522527a5adcb5b0a1236ea75bc5d328853ad6abc8a989d5734f42d388070ff22934688824b1a7d111622283ee9d530b3c16991c09d3738dc8d64e97808e390a4e4c03f13913a568d88e3785a61274336829913e249e441a8e369d274a4417d4e89aa76026a743c1991c8139f675c913880b3221c476926100b1392e0cf85311c9539ee15995469ccb3f549f991429cc7033cbcc89d2823b047497c4e5fac16209cae24e539e5e06dc7964e4f8b6229da726ca331071392e97c950b2cce5c5208ec531012601340cc950b023929de24d852902d629da721c27931a529de53b973e9c83506ca85975703b538ee1a2834300de21ba71cc2cf239938de000928282c3131c26481609c3f3ae48d74dc98df2372270dcf47025e3d9270cc131215d226630488989c2f0f840ad4e1396be147c7094e09abf65e1c9c44e058042042a6f8c955007a51bc42f4ddf957e5be4085469b831a58fc34d4dd199d60bb46884dc98ba6577a6ddc50716d136d60de962895a705f45694db38a4a28526c5c65b1b16) (q (ReplayFast.packedGroup 6 0x59740548e9b200a46e2124c0a901ee09248fb918b13d638d48da4249815203dc169849d0de25fec6bd88fb10763bac1248625231200fc4194249815203dc47d849d05a61bc4bfd883b1dd609242fc82611af6174406c86b30c3a1984136948305c2333a41dc8e911de23b441488892b4e551404d45038a0640547f88ba32031140e01d84551c6e46d402cc2b300b1115679d8f2a80b31bc4169849d2d3220bc41388ed24c21b14775932900b217e4b2e8ed681cf12847a3403b80e21acc05491210076108c29f82d301ce04ec85384d9026213441d4c2e11639039e073803b285e20d443a91211faa036422a94a5032a0ea222ac03b285e20d443a850281cf00eca17883510824c6c8908fd5091602a4211807122a6323cb9d91431ca261dc85380e721cd00ee099849d0152116422e9125285e20e4431883b0076012ca5282bf02ca53ec38589a31fda3c748648f7f1d9611548854f1da94a3cbcabb85a71e393dfe8fa97d91efd3fb63d78a850346474c80e910a934720ec892803b294a059415f804b285e20e44318133093a16dc45b93492f36268c8bf84552229268e3d78a85220100ee41d942f1072218c099803b224a4484038849d227646142db88b7269243c48be819b0f5e04ec85a84d902fe603a41dd42f1076221c892848b026612748ba91792396268cb4a968530ee43240b28ecb2215268e0388133224a50bc41d888722ea45e48e5813b05a612740549181134646ac80e8fed2181268e02586b3033a5a4c14982e115a2268c3789649278a47728e5c2d3091602a472891812ac20a4c82591ab203a4764b2491dca3574404c429110a097122c8255181a3ee62148e95179a2ea50bc41c8863107623b441a8875263604cc01d91250916117422c849d0b6e22dc9a4917922fe5a14c3b81652f3644528bfd0c102fe5e6c8ee51799ca2476410091a2a2eb50bc41d88ed106a21d498d81330076117422c849d231608048b951498152031a547c195019e0574547970aa27702a429f8290a24b02a403880c6a24301c40548095018d44662149104829b05347a74a3382f64d1c0de8a331059259608e89652131441609985b7274d43aea7d91fc9d6702540c1921a93cf026c92c89e685af127416b90eb054e3aca881d47d224d43ee2db84d902763d0c09798d6a1e73db47ba803f1c6a522c14f81b3036a204c7a7882f25f202740bd8f42a1d35f544ea98fca1b72d8425e8b68a1b301c47fe50c38a7214ecb1d956480df024c0378a109e1f14dc9a696e6916f05b478740898876022445b50b19c6e42e25a9c6f716a542ae7c584571f09211e26880e7108e153a775c66929e1361e22e91b290673bac41942018de2080239ec73d1b0d40be250902e91eb12c447a432d832a0cb270dce191c3520362d9880c9d9f4a7c7674a2d88fe28b2317c7af0c5d28062448a009f8f128ca994e8b89123a2a7d9c4892af53e8e24494a291831224460489d891222727d0c0910126303a740cfb301263a047d1808f02ce3f1c04881bd1f4102fe0c280be865b024c196423daeba08f2632cc651cd12a6e1888a9a98b719a4bc2480d8dee2032144c29705111ba625786e88d3b1a7462d4bfd895a2ff2784c5b51e11429643487be80df04540374581893a160284fd1f526b24612658ccb72fce32c2849d3091cd13d0622c91ac9e7b11748094ee78dd62732767d2d9153a041a715c459230529663cc86ee921f116491048339dce3b3c902433388420aa417d4291884603dc24780c5121e067429882912ac2191ca3d950b0b7a091c1e9923885232964419813b14b21acc19982e105a606747a18f75025e0a541488b0115a206cc0ef96fb078a2c6a199c13b033a0ccc7a18ad31ef90a460ce94c705220a4c1bf96930032555a52cc531091e023c6108f6d00a60b4ca17883b107223b443184592306449c333918f08521bdc2dd8e2b2cca07e452c9186921f03144878f3d106603144878f3d2ac20a4c79f81b51e9d3cfea638f749e7b55841498f6d02660b4ca178f3f22fa20ec3d78887231659248c7490f9e82424c419813b213e3cf40da9523106a21d4487509f85a6069c359812f1e9e425e0da816715961d745685093893a3db487890b51fdb059c7654f419fda3d04419c133007700ec029826510653b2e0998ecb29fd3d067be8f41025e409680e8f4e9e833cf415481b5298e3d027f6cc2122fa3cfe80e90f08523127433682d703fe0a440584333891e0ccc3a987592e593b2e2868f0e984304cc0978f3e95a704bc5694bbd872e06d40b58c211d962ef2797cfed210e3cbc7f6c0c51fda5a547c591d7285e04cc210883b110e4074887819d294a46ccbb19204a03b10840da816b20393fb606296951fda0674a529024a097191c2508150a04b1acc4b186f508ba3df47c68f619ec23dd27f6d6951fda52940b281a308ba3d3c7be8f43036a1084097901c9fdb5a5424e82d30dea11747a78f7d1fda3e3280ed3cb2a453fb615881b531293dbe2d8983a9e5f03147214e4d837a3934c844e4388ba3cda62bc4571edd03de07b900e8b030b5c940936281ef108c2c080f7018d203e2d886f5101d29663e481b3278d284e1a686152b8504fe08a813e907b052c1c191dc81ef03dc7d246c18ae2018cac440f79e5e03dc2f382790e0a197c2fc809f2022642441d88ed18ae) (ReplayFast.packedGroup 6 0x7fc409884310e20a3ca58814691cb117c82b90d09113027c7c34871a5de026a21bd615086d20ee792812f1e9120ce29f80952de62a5419a84cf0a462852385c48702a1022624b80cf0076060cb4c80891d1220bc4169201036622a443185372f92476c1fcc0bf241d07ce22e920683733e3c22c91ee815f05ec01e812f0b6e1344ad195b901d2209c415882d08be49844218863117e06e40a381f303f6153c00380af07f11b060da879510be3d6a312d28b2d3101667ee8f6280771894062805900763d72317c49f00c63d92312c0591faa38dc89c458f818a04ea145ca850c5e1ebc24880c5093a1284145449d819e0654024832d1d8657d4b338a8e85a712f455b40f781ee191a148c1b3036a06f47a8955f1f2507f624e8b4e81ef068c24796950a56557c06788cf2a36163c7af4059807602a40fe8059012a0b4c07b812f0c4a14fc14894a52d2a03140ce90251ef9189601d81fd00b203dc06284d9025e04ec7c390fb09a212f45a885798dee3e42169c059018a00ec0fe805905a614fc04a80a905225a5407b812f0916023c7be817d203a39347a78f89033a40ba169c05903fa00ec16980c5025e13647c6813b1f0e43ec37884d1093b12f45a844559f0e16b47c442d380b207f401d80f7818a3d0a02cc6b301520164169883308aa04bc063849d094216f417095770d8215e402c80a90c4a03dc419845502f6127425085bd2aee115c79146c1894216f4abb86b301520b84244965d13fe2734af6807f1646146458f449d8152016431280f7106611540bd8e4d018e00f424e86c123fa1bd422b91e92cba17e48d882992b565c3a360c17b236251ac538918723d21c2c36048338152189407b805903fa00ec24e903d1f0e43240978e4d23e620cc6f791f52cba1bd42fc91fb235e10a42dd970f03f6219c47748338942432401e95770b4e47ec21481fb10be20a48d7829901391b1642e926112c602c2312c1fd0d6602a429f85b709b20b4c22a84d10c4a0b846b684bd1fd235ba22ac1fd21623eba02cc1fd0152016429f80f7216204bc0bd8e4d08aa118c2fbc09f23fd11560bd803d05a6127437882b31cf639ac41d882b000e1b1442180e5060e3b4a02cc1fd015240f402c80f721923b8c76f8ed323ed01660fe803b08aa17dc268862500b24052312c03d2b46209c41592611086623c941405985a612740548059106662849418625106920ceb2e85f91dd623a4312d3792a2e40622fbd0cf00b23eba2d6c4d102fe04bcc4e8503800204bc96a44c99fe6115c7fc4451825e4bb4bcd42e5afbe0b941a4833902790a2e3d789428493033c49c41fd83fa0254124803b01521144062828b1f0d114612481fd0f5e1224169803b0b6e114425080c51efa1084b5a89431e9d11463d780c51efa16b47c441fd8492122416986b30152114407b81fd05c213246f785030b7a17dc22b91b314e205940c082470f7a475a2fbc5bd0af347ac8f884290b761db46af924b1ae5140e054845103fa03dc28184571f55140e22881fd049213246f780a90a0603dc24e91eb235a355c8f486f50c4a295415e8327034a1ef4b4144c98d664524022845103fa597403184c90bf217dc8fa91af14221bd433695032215140e22881fd015203dc84f84c90a06115c8c488712365140e4bb91ea8993452402281fd05a61acc24f965d00c615c473c84c90af227fc7d09341131d07f6054845101ee092438285030bce452413c896f03fa18942c0809f23ce46bc51591d28c4b16c40de99091072218c52e8e37234516068d891d5145647a20fec5e704f225bc76882d3093e018c2b88e6d1d2e56242d38129235e474c80e866d0842060488581fb14e607f442f450384921c14054845101ee0b4c28185810c4a20cc04f918523ce47ec155842916a5189605484510c4a03da419d1e9230e4ca469088348b0302a407b82d3093e39b42d386250b0216f48fd8bd30852442c90d964c8c4b642441a88291c6e26a22c0c0a923e6461cc6e82ab2362303ca6345038152114407b803b21e63e1a228c24900761acc2db8451009a16042818f2b20263fc4c0186f50cda127cb2e80632cc617e450895031f85140e05486b3049201342db803b0a0638dc74a8f752366128422b8e9b2cba598c31291a3057a3d4a2c0c6b301520b8416987050bce1604795827912de4004210901908661bdc6b245818bce013471b8f7504f225bc31291a288a345242db80a908a216047f198a1123e4a0a2c0c5b7229211440c18e37235a16048b9462585a60abc16b969900a23872281c1830b6e06f4c8495070a0620e443184f88b0351c44e4445185a615c427184510a0640445e990191f8610a4b5a4503893a06f46ca990888a3018cb2e804505a6060c71b94f923722844214964d21ed0b5e0c18421055e3aecb4c882f105a221c43189b6851733a414842498076092414582a1818a3e32145c249091600ec14580c51ca21bc41698f611ef90a2e1458249012a00ec89d80c51f0d0a2e124848b007623941458e51018a3df2145c0c50de212747b682ad1eea3cfc150858119da06f47c280510bf21c2c228426d8942233a124c03b0152140c07b824904da47dc4f59523106a21d4425846305a602a404f91ff066a46d4336828b12ca0034bc9911084db02a407b82d3093a1acc37882b305ae20ec77585f91eea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f1c11d97c50bd227da0c8c05b008a069407d8c8f01520a3c0ea8191090e18ec3818935036a05a480c86fb18a6142427d850715da31445e38c5e926b02a40ea8fc3222a10a437d8c0f2b5e312c62982cd0a0e1adcc7c8c5e8c77016c07d81910c76016c054828f01f63a0a31dc169300503ee054828f034a121c022965d0ae2018cac787670c22183c4d18b771d9e05040ea8ddf0e5e2afc191832b04fe500c04280fb058e3ab4a7c8569006612f449a863b13190646054805b051e069424384a316a60644159829b136a14ac2de81491fae24144ba87b51caa3afa4dac05b008a02a40ea8c8f137e3f0c5c18509307640420c8c05b16a602a414781a503222e842de89b49743016c02280a903aa2e84647c4ef2ffa5fa20c8c05b16a6069424384a31ac6323c29585bd1fae253c5d8897508f61f6436e819117c22f041788bf4991f016c1938b5301520a3c0d2804503aa377c5d0cc8f0e062e840da8b83170e142437d88fb3076487a5d0cba11f8532665c1850910e1323e05481d500b6303c5c4cb831d9e141c5c44bd3b0062e860548c0f1d1244225a9c0a9051e0694022965d0ae2563c3b386110c1e3b3c4d1814116ee5fec5a94b77890e3f5c274809f008659fa5a9c1a5015207546ef832304fe2e8431d82c716ed268e0d283271bbe027c0218818851f128c2988d9b03b6268c1474a2b91020bfa1fec195019e0f5c1e2810307fa5c2a408c265102263da502c9cb117a354a4f9c127317e590a483c045026a5d5ca4b96fe91e72bac62481e91709016e02d90cf11e643248698ba3217123ce02d90cf13e6241c24585bd217203147a181331f4e23ca4f9c90700b6257e24590cb0b6206f40628f4300a604cc83d94fb106e20e40b2882110c607e421090c12d0a42d44a8c26531ed241e483805b219e3ebc4a890c92f46434a4a8c2b30946121c2de90b9059e36c48638fa7219a1be494a8f4326b627344db860f2b3e216486985bb1409241e02d90cf1f5e432c24d89f2815b1184b4c405b945616dc097890709a205fc4a880ad00b6136488880c5027646d456c80a30336257c5844a2b815a016c8fb4951815a016c8fb812f02fe4054ad1882d10c65e6c9064683a23611647ac43ffa38648643e7919882c34bb4b1040ad82c2016c09784d91456122c062813b015a16dc0bf84d115b2028c0fe8b0905ee1a0cb9b40ad825e02a47c389511f0e47ec21486fb08ba01b48fa87030c1202b41ff8b449457016c81e8a2b16a63fc4bd191b896a716dc5d18877203128ae097900f1cf620b4431962123f524ee8f38db1235d21deadc845f1d71058602d816123ee16b48ff445594e2471a0b0c05b10ee04ec09780a909b2058422a848b127607546078ae909a247cc885816729f524ee097893b23e616dc0bf84d113d6250656c819b23a924ee01c8053025e16b483d94fb106e05f441091d300ee61dc132918490ef031402d816088833f64877816282c305848f990110b6e56e422f8d7682c316b4519900e80b7016c220816108c6027a0b0c0a91f1a47fc22c94fb23da05940b3845d222205849024441890e016c09d844110ee16f47d389408db316f429584a30db224ec9e34941825e016c220813b10ee2504479c4a30b7a121c047885902760a6c16788f312ca28ac365809e9457028c5804965890e0b146928fd691e714ac2cd98bb0f5a1b745904877825e02a443b81d5181e2594565817d02ce3d3c886910100a600e483d9695106e43c441088f292cb069c05189651a722b8243bc08f090e128c054819d0a621214333887702c228ac7a08f7494570a6c1678a2b02fa2a3c5e991e923aa1f3c5a94bd380a606f424d8459288e47440ff8b53ad2a38aa547cf851efa1f3cb4a8f6c945704bc51594fb08b247a2515cf8931b63e1243bc487011e128c2988485033a21dc4a0cd871ee921de333812f05360b3c4a0817d10ee3e2c8fe91d700a606f424d9695288e07fc8c4487790ee11747a6494195a21b2c56e86f921d63e2a220d14900b70314243805b088216f42319015048a46d44e68a7123d9110602d91ff1466405202dc0c5025e02a402d8977088225024a7c5bd0a564e849e34941825e600c0bd8e7b105a218cb108cf123e1110604f85bd12ee121cb2e89b70d9a216440593c708824cbc4a0877b129d287e4ce85071355016e0978a8f1456016c0978335143e29548084a1f837a52dc50f88392032218cbcb4a8f8ae2138cac780a931762a3c2a28c0f16a6480cc3e91b096a716c424d983b1a623ae487b4a8fab1e62ecb2e84870946024c29889a9282a067c3638335059224ac2198d1094ab36c48d84a2ba01a28cc8f44877853621da4ffc8632c4127ae210974892ef121c4bb492f925e21624dbd65d0d8e27324d4c57100d62afca868e52934716f49b2495d8b7a25724bbc5bd1f4d25960de892b08662b9a0b0c4a3095250f403581612f9a394a1c5c5bd090e024c0cc92f92132039cc4d902f038e0e2c98e83ae9033121c0d28d632cfe3f5a1b0c9651d39076e24384a3012614c40cc80cf25f24264a85881903b60e2cb3383511d7e041c1b0972a92cb128c64c49439c961c2a49cc5bb20310a3e2de84870946024c147491f9ac659fa47dd4c12a4d23be22c901a91d31e8c9f848b7892e22da256c4ad12850a3e4b5853101263afcc4d4147853e) (ReplayFast.packedGroup 6 0x956c1e980280df002c02d80a900c64d8447f82c900de064e0ed80aa827f016c026800b059e04fc2db819123aa2b1437c81930b0240420c9c0632b1e0b5c8184191859e06f424d85250162119c41a4155884206142198bac827f002c16482cf0536128c02d80a902aa04fc385834106860e6c0ea952482ab403c75c849b23e504fe02d80a903b6002c164829b015702a40ea892b0866303c612406f815206440aa402d88b246ea005c02d00b6122c728813f001601bc2458e51015604cc0c9825521ee06d413f91b884ab2e8c8c781ff80a620420c9c0530342012424580a705263944067844b1b02202c1bf81b30cce54dc8b9826531ee207c98d9437237102ae0d080490916029c14980c51ca2064c7b68f751e9e07fc33582cf036a05b4293951f2a5621e441a884f0156001cb1541938342012424580a7018a3944067844b1b02202c1bf83cb036619d408198d50412120c0288f75059e54d49af400b805a016c2458e51001601be12a8053026646d4408918a801704fc2db853f005a016c0d0848b018a3944054800b026601bc0ea8c0f03260d8473a8497116e47a20c9c281052263440b68b7480df0684024848b014e031472880a9019e0ff41968ec30a7257d4c6a84392cce0b744bc837f07964f04c7484d704121d54037942d31a2361c16795371722077c640400b827e14fc016805b018a064c7c48f751e9e05b400541938342012424580a7018a394405480cf07fa0cb476185392bea635421c966705ba25e41e593c131d2135c104875500de50b40c982fd059e3ddc7bc8f69037a0c7217ecc351ac2077c5e1413f805a016c0d08049018a0c4c09f895d23ee016c016804903420314189813f12ba122c72880a90a963e1c88582fd230a46bc0da96f52ba5152e0d080c50152033c147844b1b020dfc0d98f872a6e46ba09fc02d00b6122c72880a9027e47dc147825500a604cc88881b5236a0b3cae98837104225448c54255854200b209fc02d00b6068424580c51ca20e5c09f836104aa125c8f491b10f9e461a24bc13300a641ec22c8837230620844a842559f0e2a3c7ba413f815204fc0ea802d00b60684024848b018a0c4c72882810282095409998d1052206d456f8c1d2bea63546c282dd0b62304c60d82cf097a46cc6e491728523117488742558282031414082551e9e0a440da8f8b18ae174c18ec267183909561408f8104a90a460a080c505020124245808f1f16128c73c8ecf0c7e56f430794f9097a23644518dec832721447c5413f805a016c0d080490916029c0628e51011e02541cb80d90152050c067828f07fa0cb429c8ec3025257d4c6a84392cce25e41e593c131d2135c10487330eaa2844037813f285a01441aa8f810522064c42a888f063a30540ef8c92852353145cd8d49244909561488f951ee2174c60e402d8152031c016854b04aa125c2cc91ed0c6e44422ccc1830566026c4178813104e166431b814f2a3e46b22ccd1091b6243da24bc02d04aa060c2a5805b008a16dc29f80a9019e065ca9c95a9092e1c0c2cc85371b022a54a8581b3038e306473094012b7604a4438459980b600b42a58255032e02a4a9c84970e06060c29f8c190bd2398404d846123d229548ff4497819e065cad48093030601142db853f0152125c29b8d81152a542c0d98e61058e28fc4388bb1025212f460c95ba892f033c0cb95a9012601144198141147e125c8f684df23fd125e0c182b3013611848fe91871b0a099c5cd42558a9600b405482551f86405480698a10a4e125ca1a8ff084ab016c022802d0a7e128c0548093019e065ca9c95a90c761c0c33e85371b022a54a8581c71832500412a83530e7a182cb9886750b3119f62a5859d005917a613c938b152a5bcca3e874b0bd2199231dc54b3005167680884df2019152e016853f00b602a4031958f00da03ec2ce81830a9644440da879510be2884906454b830601142db853f0566026c41688bf0c7606d4360931f0a9604a406484cf010a286452781088c775e8c88a459d8152016c016853f01f63f0c80a81b5203209fe0b693d3117a288207dc06d094639e42b880cf032e54e4ad4890703220d4c0e68d80805b02a4063802d23ee016c054828f01f640548f6911102d22772016c27f005a403c15980a9221656b441788271026053c8d782fd2a3909fe016805b0152033c0cb95392b5209fc29b8d81152a542c0e3859d0c761c0c60c940d06a65004539860b2e62081c2ccc5990cbd18ee49d98028b3b59743b38a9084ff403c8f9849b1c3d0646022965d0ae21d9c308938709e20d4c29c950a805b128c02d80a9090e069414780fb005a169c7d3805f0a5605247eb890509a61ed44a787d903221674b5d931d068a30ec4948ebe83231ed40d28045265e4bec0e98345069a033409a8ebf05ba040c193867d04fe26ba02fc5b1221a017c093c2b30baa47a202fc5bb0b6240da016c05b01f602a414781a5090e128c016852b0b7a05247eb890509a61ed44a787d9024e167402f96bb263a30ec0f241278946121c14781a5008a074c09380cd026a3ab4193810280bf134c29580450b3a267c02f886f1d7d049e3da81a5008a4cbc0e98345019a04d475f810313c60c9c33e402d80b603ec054828f034a01140ea8c8f024e064414982b3055a600c3818fe3064e09e49c598fb005a)) (q (ReplayFast.packedGroup 6 0xc44220842903d2473c1678ba6888334342858d12862302a41708b07160206ee2148ce080bf002c01d90d1001600ec905803b001606ec037812f00be10741888e7b07ff20b443181f12c4206d424b41bb80be121c005803b0a62067c61d98f92fd60a840dd812f21a10a860cf8531090e0a820ddcc3b033e14c429f839701525df46c9815f0f8e0e1c1e283c9078610d41b88bf31cc22c4c5708b15162e1cd40dd90e480bf002c01d920b001600ec02f83ff21a210a4005803b025e110423382b3268e00f4413882b24c2210c24b81b511ca248455080b108ca133c1789838892f00ec89744678016115601d9016888300ec005843f1466480221fc03b00de04bc7e68f6f20690ffe005803b21a2017c005803b025e01bc1889347105a218c0f8839b836a444a188c03b00de04bc7e681b503e2217c42e884b24c24c9476642b9836a06f4894406f82f6059c7e6405f890e002c01d8531033e434402f8429208628cc150923280bf067c2988487001602a4097805f02f6031c03782a1894207662de900280df002c01d80a9206a16c40de81f910ba4984a939023093e26a202fc19f15ae031cb9a808305ca04f459a837b097a0a8202dc1850b6e04bc26889ea8017002c21981d900b6002c15c805f00de122c0ed87c512563e9c16b85bb23c2374a0ecc05b0016017c037848b095a076c25e85a70f8a24ac18891e1323a4dac6f182eb0df60762188c2b906220c7622c91f08623016c00582b90152017c038806f091612b404784bd125604cc251806d05960b5c304943d0dc2162c16e95f515ce0bf60da911485af117490442b9801610cc03780c500be002c245805b095a24ac0ed87c512320ae417e82d71ba50bf615c87c5125612f47c88f8705fa4dac6f182eb0df659347aa42fd91d2273a165c58d0b121b5422641db8916023c0d1902e8157024c45781af12d101be02f800b00b602a4037800b0866002c0558487097224ac3e288ff0592343c68a85b712fd02ae05480c7001610cc055805f0016016c054892b06223f8416582fd1a26076cb5689df12d61f1468a80450946033c29b893d063a1c0c688839b23b20e0c52f838f268a27cc19c8c1f0b490e6e47486fb07fd0c7694f8a9d02110c4618881af115a23fc9c84311819e14dc47f82c905fa344c5fb94830e0609e4b228d1118da110449342fd8a0e144c28f8d0d1a165aec58340ab80be002c02d825511fe0b24219892b0b7a02a44ef8d0f10b216ec36c8ce5059e46e2037c06f01563f8416580c72cba018c495843314de076e0d788ad175902ae05581db018d0b5e8f08f90857316ec2db8f9883b711c4b2e857100c661343b3861109da4d841a981558fb211bc23684710946234c25c84172fc902ae0378155018e4764210804d2cba15c4031958f0ece184427693610ef61f14219920d015606bc456986d28522f320aac06f018e5974031958f26c21dec3e2892b086605548ee82b10592076a150cbe70a322f820edd1dd0f8a34543d1897e82ab16ec37d80ab035e22b409fcbe1024f12f45f240ab901623fc16486d51a8501be47f82c91256031c2de8487136e216421989de80bf017c055813f23fe002c8ea806f0916016c0548155024e3e9c2d3910d2362054c8f94155809201c408e413f801602ac8ea806f00b602a4323813f23fe44348d8843f23d104fe054806f00b6191c0ea81a3001602ac245808f00be01c41b091d51e2a049c88886ed238d049e88691fd23621be4c8b40ab80b6017c0998071001616c40de907b29f620e40b2886308b207e4210845d23a20d848eb406fa24a017e02f80c51f12017c0628f8d037a16c402f80c50016016c0548f7d1b6a29dc7c386471e9d017e02f914900160b2c7f0806f23b202ac0939033243a060422a41278016016c05481db23ee09540ea82a08157002c03791d905963f8425185710e5e04fa037c00b05963f8403780ab23aa10848088181013620bc41688a910c647cc2db87a302aa0ae4b2583bf0a4606ccc1540ab8b6206f409380ad0156474a093d00f1b6a4002037c06f00160b2c7f0805b015209540ea82a12022049c88642a1837a24ac5304255890e128c0a8406f80160b2c7f084a30ae2563c397806f04aa47548f985b7030a40446c2868a84ab138c2d881bd04aa36d4148c0b3200109568e9900f0157060404d92ed14b9017e02f82a100be02ac7c641db89be3b1405690208157076c00591d911fe0b2405591f7030a0954810921d237a1184429425589be115481940ab8946016c0548943001602aa0edc00b23b2128c2b8872f11fe0b2409fc06f23ee16dc53a91fe80bf016c026800b0152017c062811d03b60a6c09f41db9e963ddc7b9814d836a393a09fcf890cd6126c0a68f7c823b412c0ca849d20e9017e8a4800b027e017c47f811d2d3211848d84193ad3211848ea411d9fee36d47f7405f801602a402f816503260e6c397857111fe04748078e891dfd04760c9872f0ae20c4402f8165027e016c026800b015204740ed827905925f120edc00b11fe13245e985d5024e397c8d24193827e002c47f82c9235e01be005805b0152064a02fc05b009a002c054806f0e5e54e4c36857100be23fc5d08e851f8605ac72c406f827e002c03788ff235e016c05481db009a323c02f8487027e002c5d082550e0624d40b4816b1fdd) (q (ReplayFast.packedGroup 6 0x6c40c583d721b9017e00c84930152002c17280930076121c03f80790106017c2de80e7013e199c37582c9125a16ec05391a913ca125c0a79235013620bc97f86890f3253743bc838323b5053e049942302b1029e01d903f201610841588ec719c9017e00c84930252002c01d80a91b52017c05380d38b624802053c019001646a403ec03b13ca21c404d81bd105a437c8ea886312a9017e01d903f201640d421081bd07150066005803b01520064069807d029e122c72881a1018a029c1e185b707fa06d40b68437265e017c0998f9d04fe119202fd2fb00bd10de05482e100762b2c5bc8133130d0ff601d8f5702660ff21e1c03b1f2e04cc1e140a7801602a40a780d30092068424580a705c20a4c0628e5100fa006401d81292bea6354b698439078616dc1fe81b514f205b45bc84bd16ea0bbc5c343fd9eae43d40ff90fc87873e5c8cb81ff2381053e03e8019001600ec0a785b708ce07a436083c305320acc8e643c38a4e145450a41e98076444a0a7d22d205a0ea489195ad105e209c409814f2a3e47020efc1df02da060c7e641dfafee40b203ec0d30032033c0cb807d0916012405381df02060f2c761947a83bf034c03e8049032e122c05397510126006400581df0896039c1e5867931d24f020efc07d0916034c0cb8e51018a635421c95f50152012405383fd00160b8400c803b095a599c0dd85bf03be0b3c8bd8f7b239209940de8c1a83bf30cc0ef8d5e83772cd425e8be117820bb45cc407d8152031c069807d2e2a02a40cb80cf0032002c01d804502060b841638e61086e112c1e181bb23f2060c7638b0103d233920ddc0a905c22e9c0dd8bac886f002c05482e1007612b421b85bf19cd10de01d82cf1d8e3aa405691c880fb02a406380d3026a033c0cb95a9008a02a4a9c975101260064005803b00fa1c84c7484370a6e0b84a858a9506a60b1c730867904a2039c26484b923f216dc0c18ec719cd13265d38b8f11a62eda21bc03b256a15c417591f880fb034c0228197019e024c00c800b01525bcc085807d086e112c1e583cf05c2398424b8079010629cca1180e7097224b465981ed1d52339224bcbad174e020c1768b8e886f034c0cb8019001602a4720853911d615c41cdc17305d700ec90084df23dd05ce01d91f881a7002c01d90d10076002c00c80d302e604bc21b83310152136424e832901462c241758b1d0eba0e6c57442eb872e00ec16782e905d60b9c59f81fd15ee0f1c2dd88b316661b9c5ab44378032034c2c78172866305fc0b3912282e7002c01d90d1001600ec0b981ab0152064609781910653136424e8ad8832305cc0d580c705ca0f5c61d97ea81a70064005803b01260644069848b033661dc0738437018a20ec09d8329217e42dc0ff8f48865300ec24e80a905c22b6458e817f1d51034e005803b21a2034c00c800b007602a41948330875348b4159902c8653125c09784d9093a2b641f083d9078e0f745aa8b2d16662c241d482eb065207f445285bb0b6e2444c22433180160064069812f007602a426c849d167e0ea417881fd0b6e3aa2069c00b0076434401d800b0032064409d80a905ca034c26c8083066200ec24e84c9085200ec9179043246a21dc8e743318b6e47e2069c3312fd6034c3c843d789b212745df8bdd05da020c5cb41918032002c01d83d70916066cc3b80c5107604ec28190dd21c2437c0c890be8a0702a4170803b0a0605fc2d68d0915a1140e05482e1244e3e5c75491c1232e126c029893101b5017e56d8ad7097a017a1ebc00b003200ec1eb8497025e00ec256849d0a12140ca624509807648c481a922710ee4722264cc9f1ab636f417784bd1b7d12b62d885b7244d127626891f8892f27a40bf902c87af00ec86e90e11f72437c15980ac80bf2b7402f82f92cf62b3202fcad105e22b7200cc00b0152121c02f9695034e031400c956105c20f5c2de8fd707be119421485bb12c6357a1ebc0a900be006424b800b00920b84ab081a7018a5a5401d81d50572119424e8c3b07ae49246ef8eb115c614246184465807611940998f9e893b02a417084291d6230ba24bd561034e121c5ae90990c8e13541c68fd68033017c0d384870016006425081d98a56076200cc01900be069c062813b0076002c41d96950152075415c8acb092e2b9c6aa8adf054216ec57584bd15da1bec17790e1212e44b224bc4290543438c0b3912e8033002c150805f034e02a424b8c3b1b265bec3e383c5003233ca24bc03b0016017c062883b02760c42232d1a11f3e07fc8e7431181520b8401d8eb1093a2c6a02fc00b007602a402f81a5062212b40ea82b9092e30ec06384c908aa482c159920f0b76119464c44c9808a13c46ef807d2fd112b60d28487094214ac0a48fd7120a134c26484ad018d132629585bd09423f044a79487263912b629585bd0942121c7eb8fc12cba27345bb86050e0d125e188805f034a002c01d80a90572125c24ec429241d07be09481ef11e5125e0ea8b7f092e40fc0b4912c892f0e2c232c1692225110697681f8871740d42d88c49097a410c37d8c4a8623017c0d284870152426497c831107924bec7eb8e668623017cba88093090e002c054831101ce0e2c33c85c92cba031a188c00b0152017c17081a50a62542c97c84870076392c6bc96671cce398416381232f86) (ReplayFast.packedGroup 6 0x48042d690d080270004049800b015214c402f8397016203ec067819925f20114a8584a100f2399cb33834d0242040ca4882250026274207dc03b093e128422a818101a7434405fc03b015204bc90082d5298902c602f83970a62002c2468001012600ec0a880a70162434401d817d202e46dc53891ee816316f49b29577091a12141cb85712cba2734c1a869d0d2210cc1a380ff190e0e0a053c03b240200ec868849b037a02a43628a6c80bf14c40008093001600ec054805f08ee029c067819921324be4022950b094235e4b33834d0242040c11291db07965f52053c03b0942029c22a405f8a62002c246809301521214338805f0332426497c81510c4252bca9c97f109a62754a7392c306a215c44a78d7880bf0004005803b00be16f4bf891da80bf000401d805f014f480401d8a3321a1017e0008454803319bc24480930946121429d889d0e02033c0ca8a8b014d00060008019001619bc24480930946121429885230e02571c44e80a90516136402f8185018a04ec05890cb1dca04bc2688ad90146430c58482a9230d02c60c294fb0b5a3d0a02fc00b23e616c40de805f10ba29b486440018016227433784890126128c2428523003202c40c285b70002108415795b3013620b4431851503f500060059011030a02fc0de85b72a0e118402f955910ba000427c8a66817f16dc2518a750b3902c6005889d0cde122404984a3090a148c298801923e6002c2d881bd201e060402f885d2725017e24d870124c2226c058857f059a1f247e34019801602a400c828b00bd029eb8584170c55017e8a4805f0032002c33784890126128c2428531113a02a405391d501f640440c191e914e246c2053c05f0032137c05391d1094615c42718290814f137c005866f0912024c25184850a62227405480fb0b3a355c056405fa292002c33784890126128c2428531113a47cc00c800b0cde122404984a3090a14c48e9849b037a002c33784890126128c24285310a4602a407d91af059e02c441c88c7257e479a00cc05f014e006409d800b0cde122404984a3090a14c444e84d9017e04bc0bf85ad09a2250205fc05f001622744af40a78032002c33784890126128c2428531113a017c0538f9323aa04ccc3b91bf03fe464a053c05f003204ec005866f0912024c25184850a6214e429d87012b8e227405485b123a60b04b7b9877014e346c84982811f0216fc6c785d10a2232c2053c66f0912024c25184850a6214e429d87012b8e227416096f730ee424c1408f810b7e2be202fd1490033002c33784890126128c24285310a462274062801900be432c2db95b92021017e26f85ad218e128c2b884e301663eba00cd1f3219240f4097849b037a16c469588fb10ba226c2be863123cd002e01d800b0032017c0d0815905ca053c21080d3014e02fc2db81f1225a38e4b5a41f18b6e00ec5029112817f15cc210803b1f2e448c9168913026605ac0f8885f11064702053c4210076029c25681f704fe281405f912882b3017c245801905ca06540ac84a10491056602f82e500920654c8d80d302b210840d0800b007602a4256827f065a148c1948f9d017e48c2194c03b1b6a25247cd896711850b96005803b21a2002c01d920b02b2002c0d0803b00b647e213fc03b1f2e02fc91341a180be0064005803b0342053c210827f2ac20a4c05482e12226258c5de42b181520b842108f571ef60b3c5de427f801600ec86880190016034c0d0814f084200ec41d827f169a444a13fc03b1f3a3d5c0da816b03e2217c4418f7a83ef00ec7ab814d1f35068602f848b011e00640ce902f01a6017c00c800b007602a4323883b0276056421081a102fa437c05f8f48834306742198ad682b300ec005801923b5034e062805f8152017c06340bf826616c40de907b297e07e202fc05f0032002c22a91a9029e060421080bf0a36060404d882d10c600ec6a99112817f0ffc04d40a780764764896814d246101f601d843f1f71017e00c800b0076017c03e8537014e034c0679017235227840ac922d23b25a64417882d1152218c05f923482b300ec80b91a90a6e128404d882f105a204c4548863029e10840ac81b3039a071c0fb8e890b4e16dc90b93651e2654fc317415980765b9c1bf935f077e1e8c8e0414f8076476a069c0d32352053c91690e123b216dcb4c92ed12a9053e0c581b1013620bc41688a910c6053c0ac85b721ba064e097832882b310840c58955272643740d987a32ed63b520a7d1e32f464772069d03f205a402c02d8fb8814f01f42508019090e054401d80190016017c03e9017014e16ec90740a7807627948d4809b105a218c05384212e524342053c5bd218a04bc30f407d8032002c01d807d014e46a44f080d3007612b404d882d10c64e4c0de920081a700ec0c991e2814f40fc053902c80fb017c00c80a900fa0114067819925f235e474381031cce0484a4787d5010901f6005803b01a60064005803b08ce46a44f2807d013604bc41690c521be218c534405f8032002c01d805f0b6e14fc094901723522784b4c882d10c607ec21091da814f402c6da903480bf04a400c800b007602a402f813500f240b41d491e313c2108404d882d10c607ec0f885a7095a06cc2508f0e80f3121c2988199213235e4a8588b11fad017e00c800b007602a4172849300be)))) (q (q (ReplayFast.packedGroup 6 0x12c005805f0002031441d813b015201bc0ea82b905c201ee4b18ae280bf002c025800100be01bc5f6803b01520644868406f894212240ec405f8002012c005803b0152075415c807b00be1c1403787bd2d9e10cc4958b7f189a0a843b68fc880df017c244806f08ea12ca037c05f0e0a03ec54e80a7091200ec069807d09021544907806f0f1e2ada07dc05f097a15aa053c05f091211fc34783ac80bf00ec15c80a700be06e407d855b034211520dcc03b0572154c03e81a1a41e01bc2dd8b8481f712242b484b501a700ec15c8489090a01f4037895680bf029c02f848900761a9c07d8755257215c422a806f01a503ee01d82b90912087c707878f00fa03ec90740a780760ae4c7f80a700fa476c90787bd01f701bc5c38b8d0fca2e2a037c06f111901ee5f684d917021274868404b801619bc24484a300f6023c24287012b8e000405480fb0a560e7426c81b9035a0b0468d80c51f661d3c09d804b18ca0cdc1a083430eee068416e8fc680971c047d980c51a3619bc24484a3011e1214ae38d8f03421b7c0f7804b14162b920dcc00b0cde1224251807b011e121407d852b09b20e744b587012b8e000405480c5027606e40de81c724ee1d1c19b87c30582424a0e3c0c5294a19bc0478489073a25ac25184850a561c0405481a11f8e3b240e382dd2aba19920dec0c502765294337808f09120e744b584a3090a1c04ae38fb3304e0b042f29309291a10cc49583371b1a1ddc74681a1029506e6062813b294a19bc24484a3011e121429584d90e020a046c781bd03421b7c0f78d1b05822aac0dc41ef8e9e170c2f941a18b0a06820dec0c5294a0a0409d866f0912128c04784850a561c047d982c1086606e649581b912323334099826b15e9048633784890946023c242870103dd03ee03d800b037a02a40ca80a18cde128c0478701041e03ec062808f0e0219bc7d99827014204820dec00b032a002c3378489094601ec04784850e0206f40f7c55901463eca0dec00b00f6031409d866f0912128c04784850a5e1c04518800101525294615892b037203ec3378701146224ac05484a30912023c242852f18560314a528281145a53e46c78af31f66609c2e185f3291a1d546c680a1114617c47b5816b0756190c84e41b9850204ec56b8b95025e3d1461041a18b26239a09cc9710a0e2602056c1e5159607bc5bf407b8152002c056800103562fb426c81a10372031c24487010cde563c03d80810d4e4bd493b8747066e09ec32f86031246007c00b80848103128c380866f0bca4b5c4d9877680f7128c2448fa70cde1c04ae3896d090a25ac1ce858d0b061b7c30181bd038e346c332847b010201ec13c813917aa21bc546892a838f19bc25187012b8e4bdc351930915565eba0dec4a3091219bc38095c70d4e4c241a28337068202c409e842f12562f520dcd14900160c2400580ad000206ac5f681a10152363c0dc8d1b037a136425184890e0219bc23d896d090a16342c185871f8e3b2436f85710c2e2acc15e82dd26260d2419c8bdb027a0e845ea81b5085244aa0dec00b015200040d08d8f015a2fb40d584890e0219bc35380c70373136424487010cde0c24251896d090a16342c186df0ae22df20d0c0ad001606562df830882b315c4451965c82a32ce45039578815b02b48a441218cde128c38095c70912121471d95da81f7157c18440ad80161c0405688970b7a416a056c00b0cde128c3808489000202a40ea80ad03520484219892b01f612140a38fa70abe053e7d98d890d4d051e29784a309121c04337806b0d4e154c184406b80d62ce2090c1a90152075433784a30e02571c244958f0ae259744e6872f0c1e363c219892b01f612142af8f1f28f214b464d9403291a23acac18d8d0296434a07dc9691d022652056c0a90002075400584a309121c0433787bd2d461a9c00980ad1f4e179407d855507ba121400f80170242021432e827282435ff487f8a1f15720bf207dc00b091202a400980ad094619bc38087bd0d4e00040ea95c7148202c4aed84850ade4cac6078a1e81630c341878337068210d41f740ad8cde1c04b5182bd09121ef435384a3148901ae3ef8a2d068e4aaa009c66f0e025a8c15e84890f7a1a9cac785712cba01b44e6860f0be61c64ac184f11c023f1a000c013001602a41458001007602a4056813b107601ac26c82e121a2258c24e8b1c80d7002c0098491012601ac07385bd133501ae01d8001015a01ac0dc40af80763e3a035c03b000202b4009800b027620ec0ce94a5093e01ac057918d03fe46da057c0a905c200ec7cd8eb1062206f46c98ae2815b0314009408988b2488a009c0a90026031a03cc531012612144ea862080bf00ec22a92011f1e28e486840138002004c02f849f09420e6a02fc0130002024c005803b00be033c24480790a6e039c04491f9202e61a41519699105e20b4454886307f10226049848901ce199c29b8045019e00ec22a91f923b63bd47789869032e2a54be495a92a1646340e38353053e0974044965d23dd01e60098001007601e422a91f924020abc056407980be004c000800b007647e48ed8ef105d6011404984430ae25974661826f1ab1017e005800100261224049803b00be14dc073866723f2405c77990d1207a61a42db95a3007a04bc057882f028e20aa02fc03b23f2) (q (ReplayFast.packedGroup 6 0xae473685a72226480453b91da8007002c000801f005245240018e6d00bd000e00f80010006017e01d82b9222647bc90095272d3e0df2001c0290016012c0228003093e4d6c0318571157e16fc38284892b1253e424189b11cd1000e014800b0002007c01d85e700be39b4001405f801600a4000804b003e02a40ea80c70bce1c1402284b500760ae405482e100be115488991ef1d2246da02fd35b29f2192c02f81588007115488991ef240246340b482ab000500a6014804b0016000400f87af007603140f980a68053000400f803b057202a40ea8029241e16ec1708963186500a625e80a9018e00ec00f8001009602a40ea807b05720114055839b093e15c4b2e966305c2228c4d38029131e18d478640ab8096011401d801f0016000405481d500f60ae490780ab08aa0b8405784331256258c61740af891206943de8c8f0ade02c43538b8913aa05a474f40ab893e15c4b2e966305c2228c4c789a70dfa3c3203dc00b0002007c24480a903aa01ec0558699253200ec15c920f0b76302c4cf84b70f1d02ae03d800b0002012c00f848900762734175817301561a8c3de8a2325323c6c90740ab807615b40d28081a3b6444c0a6920080f712f400f80010096002c03d80ab010200ec3d780490922023c89380a70d2a014c0999561134205cc0b294c3240102ae03d914881030464057407b8096011401d801f00020ae405481d50016122403d965b05d605cc94c920f096a0b840408485134a263c4d5862d1e19020633986950d2663fc0a584330e6e0fd4523407b893e15c4b2e82e12cc6228c9b7805f934e263c177898a803f002c184807b001616f400f84a309121c04337804b0152020402f808f00921ebc242896b073a1634adf8fc71d9202ac33784a30e02571c9848b3c810301ec00585bd0b4e007c25184890e0219bc02580010152017c04787af090a25ac2c684330b063f1c76486df0c120204055cd1b304e0b74a2692e52bea028c08340819b1e1c047e382cd12564bdc7d9814b057e4fdcbf385f11f026344b5a8f5880f7002c184800b00be012c00f85bf09461224337808f090a012438095c70346157c296852f0aa2529418992a3145a609c98485c300d617cc9cd87571c09017e8a4801f818a01ec02f804b008a002c33784a30e02571c2448001027a3e9c0a3801f115a06bc219892b30da02ac4b5839d090a4c242c186a717be513427d8bdc803f1224251958f1f4e011433787012b8e02a40b58165017e177c2f280812e62064400f893704861974042813501ea03ec3ec858906a6613c06940fb8b4e128c380866f01523f1c55582cd01f61c040a786a302a1064624487010cde163449198671f8d05ae24480450e0219bc0b58d1b0d4e1ee41f28bbb21fe020c332416b808a61b424484a32b1e19bc38095c70152177c2f2808112465cc4013801f090224dcad4865d010a04d41a9838905762ff432a896d021605acb52816d201d05ae380814f07ca05460a88429222905464dd8a5305ea277a0a7c7011572445209ec00b0612002c000805f00f604f40a781af115a10cc495814716fe06d4741414f89121c042b889cd0b0610cc49580ab1f4504f60058309001619bc38084a30002012c03d813d02a202fc59c8d8f091216440a7415180160c24000805f0016012c03d813d008a363c24487010cde051c0a88d1b0d4e0af43dc83e51d0606d40b5802912ae269c4d5863325bd05ae5dd81290b4e1224380866f01520e742c684d71f8e042c98980c9299656f48fa4151801601ec0258001027a051c6c784a309121c043378b39029f16242c68e83036a287a0a3c4a309121c0433785870b22121498a8fc6827b363c33784a30e02571c24480a90ae2597427489cd00da17fc2c1860f0b4e16247d18fc715560b3487782dd06820e2439887b90656296cc2b83ef2626059488a80fb836a5accb2640d3933a13ec4cc40bf89121c043378d1b07d21a9a03ec4a30e0219bc0a88a45057a3eca03dc00b032a017e00584890e0219bc02f85bd20b62162037c48930f5017e025800b09121c04337805f034a01bc7d38561029d01be005804b015200040ea805f034a01bc25184890cde3a0c0da8147086624ac4ca848480df1224380958f139a10cc2aa855d1b1e24ac7d18a430a26295a02fc00b009602a400081d500be10cc495807b036a01bc5bf407b80023f0cc1e80a9000207546078b7e80df05ac0b4900080bf19bc25187012b8e02a439b8013057a017c0da84890f7a2904380866f0d4e128cae38a450bbe17940589403090a15bc9958a1e80bf19bc25187012b8e1cdc15e84890f7a1a9c0548013222a29142ef85e50162500c242856f004e4cac55c95a9057610d2025c001009601ec02f803b03d2434401d849d14ca53fc7cb405f8076012c037807b00be069c09d883b015201f2053cf831ef60a5c158407d85c210cc4958963163501ee062806fa292002c000805f035606a43de804b007602a403794dd00f6434401d8455007a444ca5991ee80f712842de95770ae259740318f1709da1c5438b8615068e1f740e993c680df012c01d90d10096002c000805f00760ae405481d502ca04bc05f85712cba0b8403d97df11d6046c39597eb027a18541bb87050cad017e02580010076017c062813b00de01f419890d080fb064c868406f8076) (ReplayFast.packedGroup 6 0xc4c5ad8a090b120c443ac87510eaa1c5c3998573263a0d341a4833d021e101c0f198ad0656147c6ce8e231c5a1dfc0e187d30d66186c71386bb080235f20e1c00106b6245c48d92d310b60fdc0e18d3d03ba10c4602432b96d61f8c5b441e3880e078c5978b6b16d22d9cb62835d0c720ed20f1c001080e147c6ce8e231c5a0d6cb62891712364b4c42d83f7038634f40ee81e3180a10c46f0432989ea5ff42778a09067a1c643bb83139bfa144c28a8b68862338bc28f8b6c861f29fc3c78e0a85fb000404f82b905fa423435984290f9616cc68342fd8002027c842421f8566087a175c00120f90b96000906285bb000484242d580024202167c00121110ae637b82b180024232151cf8701860a86000908284ff09fc242429f989e31243f88c4a8523266c005428f8e561c5c2f18ea085171f2c2d98dd484ff0ebc137859a84f7099419942738e4e14d413783b90b3509be29a878d090909b6395867907390126245987704da012212fc7cb0b56097666c84bd198107360e698de8493405c2fd901284875e6c82042258dee5c5a10fc09b24b256da10bd55b25da2882107c42b2dae4b0445341ffa2a210a490441f7aef23dd20f9c093220507c603a8cd883d3121c2b341df872e0e040598ad483b316dc9d741c78bf263320dec2af2c4d06e6378830107f6502a0dad8d50871068616886f125fe221c409927105fe23342e88ea2800b0014a184193812227e20c8c6f12e765c7cbba417982ce06dc565411dadc604720bbc12d08524e9a08ec15d02b611fc9f340298126128c01484870a6219bc24240498092031408e41738e02118a0b5cae51a35056604a921b1d661e5a0a8c1830f2d053eb1d89fa829b180ca3e40198f5e012454282bf0031051e3ce86fb1f8a374a09ec1b1031610cc5f241358c16097a050cf6d1f1a3e2c0508f9080f71c0c02f809f00f502c63ce80b081f7127486e40db8ea21c32069c4a30e0219bcc8686de81675dec3a6848481630624268982d284102be38c97b6815716d43be40a9897a32f2050c2ad1d6d020633582a726a901ee254806f8e3250fa02fc06d0c121c0ca1692750cb500ee24388588007121c253400180760004001915480a7099c92b401f8e06128c304844d0dbe570ca324003800202a4001866f0e0201ec7ee806f22a1000e0018001229a44e400f91530cd60b3c368805f00a624348a78081014244ccba2928f11ba50dc8ab40818002007c040805f22a6000c8a69151018a1c0c26c90a700b204ec0988b51014f1bec8ab40a18916128c72888cf2286439c0bc9156810300047ee807b818a007a037cffd09462262025cf67026242ca00fc003000202a47ea914d0096454400f958f018d007e89c914b003e28a4538803f031a44cc5009142809700047ee80011faa000c8a691391d4a3a9c037804b229628a4538803f207a06340bb9133228609bc873404b89121c0430e80010ae2273403d85831b1e455c0258fa280f71c0424489cd000616fa037c0011faa353c001914d22720b3c0549153003e19ac37c8eb92a924d4c22f849b2266450c8a7806f099e0164b7990e702ee026cb2a882f0c7a5542037d65d0c3a01bc25e86cf22ae16d47848a9d1ad901be2b884e900da59746a7806f00f6055425c82dd1ae216d48ab407b939a202c2d38a8921cd01be7528ea70dae4e546b7874b1d82455a031c0932186238a02cc4d1214d000e01d800100064552009c1a30092257406283128007004c001848f0b7a3e9c02c845d0002454202cc0030026123c00085bd1f4e031402c401380060004054801300c602848a8406380c601c400980030002454403781a306c23ff2037c0630002004c8a88703229e126c8a9805300e2000c09d90a70262455c37d91391296036c368913313265a5443940638002000c02fc0c51eb9004e0018001018a3f72001c03b0002455400191488017024c298848480070004054800b21ce128c00180132aee25dcac785a7229e303c8a5849b0a52139451795268027000c0098701013d004e38080010152454422b914b1b1e455c009876d0dfa21cc2198de080971db437e8ab48007000402584870002000c02f85bd003e44e4b2e89cd136e0b3c367892e80bf000c0009153229e126c73e400b8002024c29884a3090e1214337800b0097563c00f800280530a3c12a400b8a62128c0498487090a19bc0008fd5001616f44db80288017000429884a30126121c242866f1faa02a40058029b00a45ac89f8db122b5007e89c91531b62452a005c5310946024c24384850cde3f544d4965d136e067c2b086c70daa0b248d4843322ae62ecc5140039faa000600f804b0002002c01d80a9000607a401487af23f2476c2db842112c65ad2001c05f0006012c000800b015214ac014804903460c4c25085bd120a085a02fc0c50053000400f803b0052077c889901723f206d43ca885f1442483a014c03b003e002c000804b0006122405485bd00de444c80b983d23b646dc4b18a712e3a3b9c8f74003803e012c000800b00061ebc01d80808007000c23a800b0002012c00f803b00524524abb85a700c61154889920100be47e463f950709fe02ca031c52d0aa21554bab84f10ae2017a014c0a9018e000c24084750002012c00f804500be598c0ac400380160004025801f0052000c02f803b0f5e))) (q (ReplayFast.packedGroup 6 0xee401a829781823caa01ac297006a3d3a14bc2c11efa0a5c7c686f11eba5dcc7ba42c1852e3e343348f5d006a3d3cad688270582003c7c442c19eba0a5c7c680351e9e56b4415884302d2087c3cc848729ba3f5c26781a519163d0a14bcf7513fa0ee425280911c7e38f414b8f7d0f7a3d7401a8f4f02d251ac7b682bd092e3d0c01e80cb013a209c415925f1086534c7c494dd099e2a5a14bc2d11eba00d47a782c12e3a1bac14b403593fa0ee4252848700163d7471f83171f1a0c3c41797cb01360264ab88f43030200d47b692f91efa5c5419381c51cc6274c2d185c529910c3e18b8f8d0de23d74443830f1ee90c5e7ae84870772129471f8e3d00f23d0c7ba817b007a027441788870af20c3e168830108523e42160c30f05823caa187c0c107710b067a785a71eba0afc15185bd1f123e4424c97330f961f6a15fcf5d1f22063c7ba429d89120e746d642978912283c00380c68513067c643414d913a1ee40a680d2847315cc22184e506520c3a0efc4a5012212e43c741db980e378cb4e8d3e835b5a64945906082f301f468d414f8d4e19240a541378dee618a090c071027503ce2578982814b5b0c1ca84130179028e8a8915722961bcc8aa408f86562db2020ccd919aa1f8c66b40318182001a00fd189234e0d8c8f24019a73a458a003c2bf05d6028c2518491011e19bc242801f0a7214ec0a783fb05ca031400c8041062e0ee41328007053a10aa00fc2bf0146128c248808f0cde1c0400c80d9003e21644c181ad15165294175846500620efc87383b508ce0e7c1448bd68063124400c80c50146128c15f801f01b2023c3378859035a5294018817d062e029421b83a907fe032c21082a907020e22052c4910032031405184a3057e007c06c808f0cde21640d694a500620c5c02080a5087e09940ed40a5803205f424880c50146128c15f801f01b2023c3378859035a1214a5280310a4604dc41f884324be2184a0e83812692105a018c0d9011e0fd421883f707f204b40b3842103be0a5c9ec80a4803f0afc0518701018a006406c82e50242007ca5285d1291a00c41fa843107360fdc09689588063075406c80f302fa0c5c5bd813b2c0200c2079c1d507fa11348ea8265025a059c0db823901e60bdc5c3401f85ca04840ea82bf01461c0433780c50032036468d89fb003e04ec1608ad307fa11348ea812d02f1048615f80a30032036409081ac85830fe4218839b10920fda15fc2e5057e028c38082c11f661ee468d84a30922023c33784852b8e202cb7b947d0b86034a15fc0a30e0219bc51882a1014600640bf82bf0e020b047d987990562112c2dc8846857f03141dc401f8e0219bc16082bf30225234c13401980320b7417280a309461244047866f090a147c062801f0a05147e0518701113a128c1e1844b074a1ebc1758af3086610ac21083811b4a1bf4158414f894619bc38095c711be053a051c0a30779006605183bd05ca0f0c00c844b0f5e0bac424842a8a2363445ff8c7105ee328a284c6f72e3113fe0478091079511de65787e7195909ee21485b91436328c38298d0814703141dc80a309161acc047827b0f5e2a14170896308560b94175844b052e5c941c082dd19c612844c1839284f70ae406286b308ba04ec17082e50266258c1d287051641028e06280a305820a4c35983b912c60bac172842b04f65342051c0a301ee11da0edc007053903de28480f683230104132812d2a5a4eb207bc1db05d60b9407b81910855076e17280f7091603140ed83fb2d0a39440b283b90786112c158812d0a4e1e742dc842388524baa0edc48b30ee0fea07bc0c50772025421182a101ee14241fd40f782665a5417584210de2031433d82b1086616ec07b813b168612f478c40f7ad2a0bac07b81db089613fc16e450b88ba0a8a284c0c507721bc433f842a8a0f06ccc0f8c0e8a0712b41dc44ffae4a10aa27ec8692bc913e63a890a489df1c04ab444df890e15a41f081e8804f009c72b44d7832e041a264c79d0b721bec50d8bf507c2385225bcd37085512ce22e83a4895b116416a44a9890e0a8424583cb0912127616782e52f460ac214ec29d2d51126ec4b96fc892f0a3c8748d630bd6224a249c09112a5068614d81a084f74a3c43f827a800f04b4435886d108a2094bff800731ed0296bb78bad014a02ca247c6fb0101120e2c595f280030004721447780023bb2233c00120991196000904488c30004739445f800241a222ac0011ce1113600090528897000482a443f8002414221bc0011e5910c6000904e885f000482c442b800241da20bc00120f10ffe0008f3887fb000479a43fb800241c21fcc00120d90fde000906e87eb000479843d7800241aa1e5c0011f490f0e0009048877f000483243bd8002422a1dcc0011e6d0ed6000905e875b000484743ab800242421d4c0011e650e96000908687430004833439f800241721cdc00120e50e2e15785b11be10e261de945486c7126437b86c286bb0c9c11f820315350d6e15983630d190cce1998b0b1a4e145c68c433386662c242858d1e866713fc27e8b128663344c6858517160d0cb6c8a8aa88623134477741e3873e0e9459541d9aab620b443181d88207008400a810283872d6c189931d0246078c50483111c26070c26089008623146428d8b6883c7317c28f8aec8387) (q (ReplayFast.packedGroup 6 0x3141e5833b00fe620c1a38343069e0d34add8017008e011426c848702724c745ac85bd097a156c25a84350bda052c1584139890e0d1c19d834d0ae201b495c94590e2a1d443ac809f12ca129c33381350d2210d43ee93c703a6055caaa838305d504d637583a508c655241fd40d181a2094c03080c5079601fc12b8347069a01c4539804503a6021465080f5076611c415181350ae201b495a93c705c63f5a09ad31d027204d40b48e82826b60141d040d184a6018406283cb00fe096c12b853f09b229cc0228151010a328407a83b312b604e44c089612d7619140368f0c80ff0b940308253018a0f2c306825704b604d419d807100fe0344151830f013e0eacbef83bd057221f41b143ab80c2094c03f807104ae03141e580d105460c3c02283ad010a416c1d9430f890e0d34306931d0c0e095c1a3833b06860d3c32684bd086a14045ac892b2fbe03d41d984d309023a3a068c34d0c1a4c74129825b04ae018429f818309b2011406880850c9a03d409c83b281a3011404280f50766256c4be82ef12c101fe12980c50796095c12d8135061e094c03080c50c1a181c12b825b026a0d0c1a7807105460eacbef807f07ee1c1432684bd041a034424089af1bf60b241f481e881a31e9c4fa82c5191e15ac06885012cfe24aa1fbc06104ae0eacbef80710546121c1d684bf20b61e9ca0943ad84ae096c12981350c1a08e625a80710546027c24382d5077a0b7415882b904710eae038825704b6094c09a82a3090e18341a3833b06860d3c1a695bb002e125427a8535077a0ae417e8313096a10d435883ab05ba08e415843ab875a0fdc1d545358c9a12f44734495869e1284a6e852b0b7a027c34e826c8373235c48a81b88257109c40a812b2d1d06e6378866903720c0417f84950d7d14be15583fa8a53116401a451f818e13961de84c1800e03dc16741758df605d224bc41d059a0bc4176892d097a31d223bc61307ca3632233cc49189e15d46234465ac12056a226c6fb2d0d10fe38a97ec886f072c4c844319ba621a485282a50ea23702216c16300425b2a20bc6fb26a9104e04896332dc257ecacf86c72712165446943ff8fc62d8a1fec33b06e205ba1fcc79307290fde214822487731e8415783b887eb072c38793451da9039e04980e6877f10cc0d78be0877316e41dac1830c4a15321d4c86910f50e7e95095fb0912449c15a84c71cde4e221cdc091094a12121c4d27712890da63378cfa86c72d6c504831284731f2c11c400589321494336800529e90d6e26c8ad884e70a641688272865b187425e8b2912150ca604880e7313225ea18bc2e5000e0f2c187c3bd031f0ac40c7842a85830feca35842a854f115c16a427393e228aa136c487094214ac13f827304da0a9a15fc52b09424d9416284c102e10a9e9bb894f06921f7200cc01905bd0a963a387be830f10241e38c868303061c85981811f75061e0be81871fbd012e038813300950a7630b86e0852f11dc40087f519bd0956908845b244907de252809108fe310413785a4814316ec6e7408d836e0cb2029c4a501221a740f440359eba07dc04680311e5609547c380351f1e0ee4460866f09120a5c14e8f891c7e38f40c180a10a7214ec7ba8299035a1e647d986a70ba24c247c582bd00a5028604680311e5609547c3829d1f123d3c0db879510be028212ac1f7011a00c479580351f1e0ee4460866f09120a5c71f8e3d0d021ef47c586a719360b047ba408d877203047ae8f8d1e560a747c4808d1e9e56b4416886301435ccc7c8408d877203047ae8f751f1a3cac153866b03ee023414e8f89006a3e3c1dc82551f0e36ccb4c84cf105e209c97f8a931f0a01a445580a12de660247a142559eea3e3479582a703ee0a5c01a8f8f077212940488e3f1c7a121c0cf853100163e4433b867508521bec12a8f432132274c75f82c725e65e74688425581b205ec4a341f7853a3e2401a8f8f07723df40608f5d1e5606041528f8703ee09541c58f4283ef0ee47ae8f7d01823cac0c082af0136209c92f829d1f1207dc7a742a587723d747be80c11e560604157829d1f1206b43d08f90852f0a947c38f5d006a3e3c7c8817307725e8c14b42a59eba00d47c78f9102e60a747c483b9054a14c47a780c11e5656b49769732854b00d47c784870e060ee42528091090a1b1cb7090aa853b00d47c783b9012238fc71e829d1f1a0a947be80c11eba3cac15982bf1f0e00ec2de86670cea3dd47c886fb061e1c0c3648f8b0e1e55247a78f6d2b5a05a440c882f1e86221c9a1863d31850c3e44482bf87720a747c680c1057e3caa152c0351f1e0a947c8829d1f1a1e7c3818f8b0dd60ee40608f5d1e56060462c863d06b50a9614e8f8d1eea0a941cb8f911f1a0ee406082c910e610cc37d8d10853b00d47c783b9094a02443808489113a260c33788c1112e3d3c4c485231f0e03047ae8f2b053a3df49e881af055e5a64413925f1e563df41578f5d084205b47ba83812c9e5dbc8048bab01924e0c21683691e865704161429d87723d7401a8f8f0122225c7c38f750b6e00d47c783b90122225c7c380c11e563d7444e8f4f0cde122425289830e0238fc71e8853105a22fcb818799053a3ecc3538f8b057a0b062e8805380a63db215fcf5d2f463e4201ac03505460ee406082bf1e5502360468f74806b) (ReplayFast.packedGroup 6 0x1cb40e584af090e16f49e3803b2a96242436e86752e020a2415f405b87aa51da024c003000201a429b897b097a234ca13870e808f1ef4022c7050f0100a60008003095e14ac2de9365090e59fc274827e804f000400185bd090e12bc295896504fd005e03882c702820a04c6898e718e5004e0608000800f030c01a400581860002001c09100030b940008013000a000c44e82dc8007001c0008003000a0a844bb82dc800f00040098489002e000c0028fa70b4e19bc02d80450e0a001c1e5818308aa0b7422582b10a4e0ee41758a010a5e026c1da9613105a1e6426788631d161a9cbcd85df0bca04a401389228003004c0018489000a15cc7d385bf0026001402d8001000e0f2c01482e50562112c1be98312e65001600180130e0a0ef400282dd05ca027c02382a0800b004c0018017077a01c4382800108860b9400282a304720bf2002c01305ca001c1e583bd03060b04009805b0006005c1de80010876001c1e585e704f2258c215896f1da200141754017806a11640004003874a115c000c001074a0b5400986ff0006147c03880170545011e0098007031e0f2a001c00100261224003805b05aa127c1de845508c20e9403c87051cda16f460781d505620b7406386f70f9615c42708c628003000c1de84a300261224000866f00161c0430e809f1b1e0ac40ea8c0f0eda1bf462f400180060ef415082d50002128c00987010cde571c24485712cba2734172860f008e01242c1858905623e8c55584290dfa294a024c013091227342d3805b05ca15c40228455000e0f2c049842b05320ed43cc86a70d5a17ac11982bd03e606bc6ef40478026001c1e583fb0a5e011ca4f40038006142c3598017862e004a001c2d508ba187401a805f0ae259743b482b90d6618743918013000e0f2c001861505ca112c21581692ee651ac175828f07f5004e024801700b60e9403083cb0982068c06283bd006a004c1b084ac80c3005c1d282cf00920b9403083bd05720ac421484b680c3016c172802912ee112c16e80612b59012602482a0802f0b9402482a1059e1874000845705aa017c22580c50796005cad6405f80b600a43174017800203141e5882f110e4bfc15986f900be18f400b4061905a218cb9982b080bf49bc21540498092000424e806080930b3c1728049074a12741e582ad09ca082c06280e5006a017c13285d12e420ac2072c0c50a05012624e83cb08560b9402d848b00920bac72883fa809316dc02d815307f6012422540adad22126410040938a4614942938485012610ba03dc0ad03ca23cc0f581ed15cd016e02d807b0541016e02d82e4819710541f6405b80b600d406283cb01960f0cad1812f105a280c158405b80b612ca065c18300c102161b486a680b70ac417283c301ca0f2c02d80cb01090396062805b80f613641e180350a3e1c0c09d805b01ca04b400384d116a20ac437d82ce81cb001c1eb845f09a204c437d8b5080b704ec28f8703006a0f0c1e580e500b6128403d84d905ca04cc15884d1220a11645a8893f0fe60b5425482cb16ad039609d8035078601ec26c82e50266636202dc07b00b60a82065c18900c1016e16e80cb078601ec26c815105ca04bc0bf94531176230c92f88311552112c07283cb01ee016c17540f7818a066c09d8ad881cb00f4a34842a81970b742d48525078601ec0a882cf000e56d41e5408d82ce023203dc2e500f6055c1e182cf000e0f2c0bd82dd090e032c1d2812f01ca03dc251866f0016023422540f781960e941de8007079605ec1c586f5011a0bac225819f05c2258c5e240e582e60ef41589621101e22e443240cb8e0a001c1e5817b025e0e2c17587bd0f020ac41fd962125da272203dc3c3025e01ec06283cb02f600f40f4407b878604bc0ab82dd0b6203941d2867b006a04ec01c81d3079603dc1de8703019605f4175969500f612b2065c0cb033a2b7437d82b083a700e416e817b08b2023404b82d5089620b424f853110c659c49c282b103661094175819f02ba141cbda40e583a60f2c062800081970b7422581d5181e032c5548acb15d6213492f81a70ac2210c42e82eb15de03941d881f483a70f0c097803d02f6074c04b41e98856074ca34415782ae07a414c842a83d30f0c172812f02ae00f40bd809d03a720b443196210561055e1e584e50796001c2958487094213fc24282e50b7a031433a803508aa0b3c1e1842b053604b404f8fa70dd61b2415883a5278e166c214826b03660afc18281651109003e007944e826b265c44040d18b6e0c42042c4512b4501fe0a58ab90bd901b62b494e30ad5018606283ca8007018412b800314e60344225807f074a03141e582e500da0214030825714e6112c1d28253077a1bd40b48045068e0d3c4b1842b2e3a0a64175835d31f6174415e89e7059d021630882a680db05a41d283fb0a5e2724023c267105e221c00bd8c30561000e03f83a5054e01fc068801702ae289cbef806d00060ef425e82b90625000e24f857104a601840428047018a0f2c243834f069a273400184f10a5a121409a81e88007127ca6e852b000604d634e86670269055ebef80d100fe094c030815682a305441504157810a011c15083c309a20b941d283fb025e099c57b415189a20f0a00bc2532fbe005ca1541398e561c5c26e40d182720344bef413984a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9c6f440f7aa2603da09dcb8f00ea2b3a061c0010172096c23240518002030c7fe800100a2030c25280692bf622ac09d8be129ce068c05e951328b104ee28d851902762b5a0d1c4bd0b7a162454f98bf0296455a09dd59517cd0146000801300a20b145ee80c30a2a2b5c7fe813b2bf601349514051800600045ee80c3006a01440d68bad214e068c5e58221064e089c8a18b951faa453403a987915ae20bc46488a9016e0f042a081ba835b353c7ea41a380020c540288bdd018600d42528293214e041cbd8804d0216008406480cf21ce068c11f8fd5229a0984c3c931f105e06cc44393fd0179068e0008745006a082c2f3822b172a0d6418f888b11ae144c5f386530c9256545f28be32dc22f7c22386010de24572028c0d909b201445ee419d856649c4378821f05a25a040dc97750e765924c93419b8fca0caa0c8c5bb3125003e0b4800e831f310c8b084051809061e33a829c82fb175c0004167867a535203cc48d00f105862928dae82af000429b81cb082a10b417140e980022afc2989459038a03a43e3819f0ac6321a0aad6e10001054e39387190f820e346b44151ac4a00020a0cac91792050440087f91bc105065e48de3100e38b2098c037093504be5438bf881f7000425882a50f0a19dc37240f780020cf41a481c5022103a600081c52e5d039619184d6818b46248098d8531ce031415b81ac81a3092480640c7974a300c1098bce818b45440c19012818313c4058d5fb000102461e48e1680b70b1c7308b8e80b32d945b187e91685001e00080c1000d00661fc83ec800f0004003801917da06ac061813b006a00ec26c98b515b100ee09981311f510066009805b000f00040038095018600d400c845900de452a003c001000e006439c8019229a006402c8237012a06ac038813b06b500660008003012a12bc04885b7030600ec0d58005006a04ec09981d9220a02c456d81b300d24e2425c84bd2dc2113c56e986f0b060e6c36b989905f20bdc5668acf0f36192c328955d003102c60c185b700e200dc09991052ab6116409d882d15b6218c45f84bd15ba02c4bcd90d6816316dc26880d10a9e1ffc341403b800202440c185b7039614dc01280c300760e6c03080350cce138c09991052ab61164417882b105a204c4108843116a22fc058811f02c60dfc22e80c509a203a4290854f03225ada062d0d521760a64ac840b1812a01be000803b004a01ba048c001012a024401280c30076139c037c049141e01bc02fc00103965b8402f93890c1a1042048c00101860004864812f012a06ac11b80350276117422c84d923ce47d456c92a101f6143456d84bd23f61bdc56e406f8002009401d80610b1212f42d3805b09c614dc1cd80c3027600d40e584372b363b540b183970042047c4bd805f00de0242049c13313fd024600081cb2b3605940a185730122454c8a69157214e0acc058409189b204cc0488ae916a22d5c59984070f064ccc45089170fa21bdc3e94091826602448fb91fb02c24f6a048d10509a210a4869406f8002000c0b284d9004a12bc29b81cb26ce1cb44c1949526120c943dc86a905260f8cc3c875b105620b43b588b510c601bc09985212c423112037c4d9229a455c02c8dfe80c3000429b839b039612bc2d281f7082a477a02fc00100d20ca4b70405b800262d401284d9018604ec01a90171faa04cc80785b71fd207f201dc001004a12e438781cb007601a49c48f212dc1014602c914c807700040128537039612e4387894d2a95009644e805b09160cd4000805b039612bc01284b931bd009602d803b0972000401280510a6e072c387954b023e29ecc0e403b8002030c01d802500a2026c02d848b00c204ec0e584b92a960fd402f811f1801016e0018001113a030c01280510136072c29b82db095e0e6c0fb811f02c6321cbe4981d0336018409d83cd07a20e5c0c3805b0dba1b2c33a82d90d6615cc05b833516222c545818b07162e1cfc3ff87cd06ae245c969831b0416000c104804f00650186099803480a30004b70800100d222ac19486db09721c3a012c001039612bc05e8021303a0304032806700460054b8093890076030c44e853726ce1cb4028846f097212ec0aa86e50dc6552c1fa98df022200949bb83c702761cac30b94171cc2024c04d40518002072c25780bd004260740608065002a5c049c4803b018600d444e818700a206c464383f5268a1f144b995f5097a4c74084948302963fec8ab91fb12564412028c001095e5c040e580bd004260740c381650182014401180150076030c01a889d0a6e4d9c39697c9070e0f4409d811100de552c2d380c51cc20184a0b8bf7064209840638449026600e403b882310c602440fd829b08523ffa063c035006e4fe41598e1a818b00040e584af2a9612f40619701017a0084c0e81872712026c09d8093806a04cc5888b0105e22c1a037c00103961cb4257853726ce5c041c3811101865f2409d80bd004260741ea83cd07a20e6c33a818702ca0304032806700a2008c00a9389006a22749bb80930e1e12f43708617282e3984785806f1ff661e44158821013604cc5888b1516062c3c58395cf162e01dc3bf82130ffe11aa04dc00101863ff2049c003000214dc2c487ad141d0246121902a80c3454c15987a880bf2c3457081e7160d00ee00180010a6e) (q (ReplayFast.packedGroup 6 0x4cc07c80cf02e621944768459201a096c0aa81c7202905ce09596032031058e16f80bc81f304ac26c98b5024216fc5a740ef8b6e16c4813405f81de14dc0e5802500be0c040b193c7090e0084137828f0fb9017e07780f9000e14dc0e5843b004a086c9a280f707960d8425c84bd190e10cc02f833926ee1c6484a877702964062093cb11160e0be457840f981de072c9a293c681df04ac07780f91faa04cc123900f024e405c8008fc31266217c9bc89cb02e611e2123c0ef1faa16dc80740f981de06bc45683811faa10cc4958bd081df0e04295812b090e16f41e38445072203bc7ea813301f203d4bbd824713aa23fc1648b04848f396423e8421166103e67ea84870b7a0e04a6e80f9070204ac7ea8133090e16f410d88ff059202cc5828d031a02122cc71850f06f6341207cc3c704361a5c0598433125633fc6d185bb157503be09580ef02663f52077c2c50722121c1e38247061e5aec07780f900d200cc16a85cd05450c3e24383c72ef60e0421985bd166e2b5459881ed1fa9091e16285bd090e091c10d83af061d0e4609585bd090e0e0410d8121035200ec123896504ce125412b83910d722cea24ac52b0b7a114446d83af890e0f1c29585bd08a21e3417083ae89272c3458381ed159d124618b86970475122e0e7811b04ad121663b850f18dd0fde29585bd088a121c1e389d51cda014ca6e94d707ee1a5cbd24477890e0f1c2de81a912ca0eba1c0d0011f860e047f843bf86e6638a093c8ad035e16dc800842120320efc21986f7024d0c060e58ed485370cec19c82de8507100435b40718de20b4414d8300809f01c4027428180e20a0a13ec07104f901760388280806b017401a447588ee0b22035c47500d512061f6883c877f22b41df426d8b7a09b2031c6a300c50c4611b831085a745040b742bf85d2125a0a6c14d05c10a8e2de82be84ab0954151411d878604720c7c2d3031d061e1a3818683371e640cd43fd86ea0ff21d8c21b1f810e3611b83b0836b11bc1c640f7868a03da041c08303690f4613f83d083ef11bc0fb429189220a42105c20b142511e611b8af287ef1a4c1fb415782ae411a0e6c21b0399036e2ab80da88e3121c7eb42bb846e0aea235c03117dd119611b8ec888c30804aba445f8416598a22bc2012aed115603392ba88a708dc36f44518436166a227c21b0b49112e11b86e48893086c2d0426f843609ba222c21b26c9110e03495d6887f072cacd443b84364d9a21bc06908a510c61588edc885f3f0c7ea816d243510b621f955309b910ae2e48170884b013473144138b7e2a62208c47f29025252202d47d02f90e7e147826f0fb90016002852884b70a740aa825b073e11fc7d6430b8e023eca02bc057002607f60028ffa80af015c095c0050069015e86c805704ca00fc1558ed91dba080408c91f107ea10a48f6836300f247bc88486f702d2294202bc07123ce3ff4132803f0556556c417882b03fa21b441098f70012015c10c874305560994aad882f10da0c2c41688631056208401f80d9220a4d2476d841f084e205c09543ff888a0fc21fdc2cd017906c60d881af009a26e21fcc2b90b3d0a5e14b8a8087ef171464841df806e0aac0ef43f5a7b64a4422641df83fa2722001c003157900060ef800087c7000c3c943d780060fe2194c32900010f462098000873f0004001839e879b000c21841f783ee00021cdc39b00010296052800087970fd400043c7892600021d4c003075103ce00180f30001014e029800084db000c136426f800609ba1e1d81d00010f0600190a48327064c00043bd800627d2059c00301650ed64bd800087671d8400043b180063c9a1d6d73900010eae001878e824b000c09243a59c1200021d0cab100010e7600188d8871b23d4000438bae7a00021c3c9bd00010e165d7800086fb285c00043638d0200020dfc1bf00010d864b9800086bb000c491435b800617b21abc6e900010cae3b7800086431c3c000431f91e2000218bc00311c50c5600188e08623000c75f411182220002187c00311a90bf6001855e85d7000c1ce42518006094208ac00302290b9600188c885c3230400042dd941e000216dc81d00010b66001858c85ab5a3400042cfacde0002165d36d00010b06b238000857353a400042b7a9de0002158d14500010ab6a028000854f42a400042a1ae02000214ed38900010a3eb6580008513000c36e4287a0fe000213fd2a1000109e600183b284cf000c4344257aace0002124c00310ad090e00187ac839307240004239a48a000205ec0bd000102de05b800080cf019c000406580ca000211bc4b1000108ce001848484630b6c000422785b20002110c0030f35017602e80008067000c01941cb839600020e8c1d1000107160e28000839f073c00040b5816a000205cc0b9000102ee05d8000843712bc000420b89560002100c4a5000101a6034800083fb20bc10d882a83eb510c11841f3a3124b7c8b68fdb28d644fa02cc05903e62dcc4008b4a83e71f9c3fa8b4883d72d941ff90da83d3000c27c41e599be334435d8c8c8033000caaa8018830f102c20781870575076600184fc83ab346c380866f07be1a9a0e9cc7118f21fe463b41bb813a287423c4093b0f2024c41641b9870a0a1c99941a3955e068c3fc87ed100e37aa0d1c1a30fea200471941a39bce) (ReplayFast.packedGroup 6 0x123421986b12906028c45385e50c92576c3bb815507360cf419c82c309ea321c1c191dd0136275420840a381fa0c3c1c886b1290601ac49584330ec604ac009801b091a179cb0c8c9b0d4e19cc051827704e208a410e821110fa5f0c0aa812501c2043404d81a92406012c1568b4b168215ec573410d80d624ac219830f0402006c03c8393021a37fc09984fb16810436495843323ba04cc9cf8b4881c3045447b40a3803612342f386a70ce203f4a418763072201ac4e3865f014601344ea83bd02120b5405840a3925610cc090809b23ba012c57a8f1916920bbc0f18b1b0b822cc204dc121125610cc0998f1916921f945a5406b80d6027c8a7406b80361234187806b01fa1d8c04d8e7f0735026e035812b061e0e442b980fd01360a6ca8987770e3213c405890d8813711fc035812b08c20c3c1c8857322ae169c00d848d00261abc7ea809b1a9e02c414e84e3024660dc0d98165013a209c44d91550932596203fc33b06f20da432f406ba2ae118421985730036123400f8d8f0ef61ac4c85833b306a0554051401f840201fc0a5841b083200043eb829d0cde0b8403584ee8037118400f85bd0aa60b842b087b7091a08041cd8317086619c434b801b24ee5b3c19d833906f2321c070829d220d007e2de855305c21584246820107360c5c219869705365f0c00dc01b0ac2118200dc0fd003e0724a2e8d1b0f6e1ec4095801b030252d405e401b8536544cc71820f04760434a07832f0036080c16f81052fd20d2c11e420f849e0a020e4c067006a564c9de836b0501060607e8d1b091a1aaca2e83ab003e00c433895650f6e02f407081c923ba47540958a990ab60604197812104421244495923b0c52451a0c0d099009a09d41d682810bb606020e4c3a702560cbc84c8275306a0a0431381819f922cd2070c33f01c2059a00fc48d28ba346c1d580fd041e007c54c812b0a2263440c08565090a004c55d4181a3ba5174ab2848d0d5615a40c083a7061a5b5cc08833f13a906068ee92b728ee0a4438581811669007e07e8d1b28ba083cab287b10ac20c3c009812b2b7a462400f82a9045a0e9c95b838f28ee546c0e48021017908b6b6b9811067e0db403c8fc90275007e8ee801f23a9083e02e812a81fb0804187812b08ae004c04f83910866000417e847f0ce203f42ad83170d2e15843328d8b1e0e02c42758abf11ee2c64bbd820f059e1eac083804e841f10cc13b820f27f60e9c8ee91d510e608861128d8d2189083e197822d020903f622b8013013e10cc17e830f0722000429f820f00d202c455f80fd0d2a0b0c110866481fb14fc0958013061e0e4404f8457000210cc17e820f01620ac433886730402586435482cf0caa013c803807901fa5dec240420f8866052c55d91dd0ce2187433d8d8b22ae179c34a8421041e344c68a8cf51a2e1cd4a8a877f0f490bf618783910002080424682fd0736052c3538efd2bb50e9613e816e87230b84ae4836286c3045c1624345a72a0e6a19ac30f0402044432083470c2d0c66295845082d705ac170430f80860c3c24382dd02560c3c1a085bd0e521f7c19b834531c60d0421a871b0eee010c7528ef9026610a45a58b450fd62d1a187c0130256396c7708ea5220a10a477c4187830e10341c5430784ce0a92151c01306690a7e81f827f2071091e1f681e7ab2607861f180a482bb0f6420595930179044e17b81e705d230da028c0510256044c28d8af48227045c28c82c51955014624384bb091204ac009826900ea0bbc13282f500a202e4183836080a3014417a812b04ca098c177807504d212e424384bb091211b4009815d03c230bc0898c2482bb0bd4095826505de01d41348487097612242368013048e05741518ad705920e5c1f28bcb0242036418c92d311f20c3c97a8be682bb049c5d6812101ea1434685405185ea04ac17780750972121c25d848908da004c0ae8361053e004c24484bb090e04ac17782f506c2091c135846d0546454402882c686c302e4123cb35048e33920aec2f502560994177807504d2121c244801302ba02e4183cb1b19ca0b240b2839707ca0f4c6a58d51060e0c6c18c83a30e8603646ad8d610bfa1314a22430791164b4c48a88f9061e359c28282d51ad635743f885752d5d05760b2812b04ca098c177807504d212e424384bb091211b40098201060e044c05e8c2f0042057445684f707a63542183c2f500ea0a7e093829f0a32344a14fc50505aa1124614914e822705944e2815f17da3ef445680d907ca044c5738c3f187a0c6444592d3122a23e41878c4d0a0a0b5414f8c4f08ce5aba089c4f71b062cc4183831911164b4c47c81131b4e0c3e40198728227141416a8dab1b421d7c203811310350b5608d82c586f6638a151c9c507d25c1212dd1530de24552115c22b0c960172123c3e905910846328825306f20a020fecb4900ea32b20e3cca91002335a0c2cf0516bd05ce5a180f980ea328a077cd171a261fb468740c3a03e403c077812b026603e422e901102e607f48098165030a10bc0aa827f2002033c80b80c309320a741d281b31196219c0fc417382563cf4808900f025605cc7e18feb038e09fc24c901682e74044807812b02663fac13f901702e6126414e80b10366138c10841c782663fac0db821109c602c20b9c0b9059a404480b80ef0256))) (q (ReplayFast.packedGroup 6 0x34151830f0ada15a43cc957d027210b40b8802504b2131401d889507a60f2401b804b161a2c5c5678b070fea07b48ab404b8256003470c8417009500ee008812b0242004c7ea81330a62003415184872e9e15a43dd84dd01aa13140a983c90925009e0998738802304ac008812100261514013803b1faa3ebc7e1808d202216f449c8ada804f004c00885450256048400682a330f2209c013807d21ce44e48a791530e72117422c866b124a45448a5808b04fe455203ec01300221514095800d054661e4416886300fa4ec40959603222901f6095800d054661e4417881311da221c97f853f236247fc22c845d033a47a48fe827f240101c64218aa12229011e87387392972429a013c4870a5616f40138965063e095c18c81d10492027a008c013008e04ac006801105920b1c79e8013009a0c9c002809b2019011e00682a30256011cc3c93db2cad011e095804708b210c2023c013001a004416382c9064e04ac05680712b820324081882724be121c023807d04c209ac4e385e10b8a454488783c702d2534c8fe407d815a0034009801105920b1c193812b00e2040c02387250402121c0f095c1019a20bc44382a3009a358c18784590166156c2ab839b062210ac03e812b001a377c21b967922960fd48f840b3840211c41f7841d2fae0fec17d40478402121c0f0800d0026004416482c71ac60c9c187804680e3004c0068011058e013409580b301ae01c410e80e080e3004c0068011058e01341648d63064e121c1878201047e532410281e1008f011c48f839d07de01c401e40d786a20cfcc7140b38026003400882c7009a0b246b18487061e08040958223022a09e4c7183bf00d20cfc19c83d702320ffc13397a6815b00340098011058e0b240958037009a358c1938487061e080418a97412f62042c08a80e100421174c7183bf138e078419f83ff2f4e1e64c5d9205010246ca04dc0ad1bbe02c2038c487061e13542a88344808f0c3c29585bd088a2062008c00d05460044038809b008e02cc0959879105a218c22e9603241102ce0098f3d0255026e0958459002640340958071002200341519879105a218c036c4592c0647c2023c047015a026c03640ad82aa181413f830f005211c2036c1550c0a183413f8201090e01a40f082b1008e0c3c095800d007a0b3c1f583f102020c8ca41806d04fa12f4bd4409b8402121c03481e10562011c18783271ac601341f583f32cfe377c221803c80e30044023800d090e0c3c1008071078e14ac2de8149088a0e742e4867500fb05541364071801a0a8c009812b00e244447e190f7221a4da422c882f22124bfc476881308ba443c13f80ad222501c6009812b001a05a480890151fe206dc2d88459201a407c029c133002607e4432888700e2117480b827f202500468738053002101de247915680a704ac0098fd50d5e003423891570f3244e42479152802304ac0098fd50d5e00341519139229e454c335982508b220bc413914b1026014c8aa80110115014e095804984fe3f4a023c013008e39944958201090e02cc00682a3002610cc67f983d0701011e00682a30402121c0598bab1dd20034151843312562eb2021d8370161007e6a78d74801f045cc71400d8256003c00687050231003e0588155001a1c14007820100621c04021848d003e0f1c29580f307ee0124348868f313260d407f8477053a0d1c1068018803f02c40aa800d0e0a003c1588701003e0a7415a961d00a5007eace95132909003e25e800d801a00c4007901880371fdc5b0400d801a003e095800f0162046403e800f0162006c3de8077013e12341008461003e0eac0a58763290604ac1878031008e026cc71887d0eee01e497995e70e320d1c13a80d7009e064a04dc0b10ec61184187820100361ef424683390ee20a6c04d80bd00425efc1eb83ef0aba155426694950735026e19c809f0402006c3de848d03ae5554005869500fd01e603c877680fb003c058801b0f7a01dc04f848d0402118400f83ab029604ac19e834d0ef61ddc023807984fa0b4a007c461013e01dc00f8201001e13d4a7b80652a2602f2007c12b00361ef403b809f091a0804230801f0756052c16a8769290600c40aa8079008e18140a782cf001e013a03cd90b31161dea00fc30f00361ef424683911b1e007a03bc09f061e006c61d807700f20b841c8807d0a5a030203cc0772ebe083461d809f0256080400d807900d202c401e945913b101e600d8119008e0ff41d240779876027c095801b0f7a123435386a909de11fc338969d31f260dc035c0b11b16046201ecc3b064a5f5c05e400f861e006c4ea95e6801b46e4095800d22ae0c3c00d87bd091a003c1358efd241e0b840df84ef193644542e8918f02d204cc0ef400f801a0c3c77e920f06c64822006d157001a00f488a800f013e480a01ec30f04023bf403c90d2801f04ac01b866d001d003614c803d02f651ac04e882f105620b440988211086218c4668009001a04ac06c801b0f7a0e5c33d853f025a01dc0a282690e1211842d3812103f60be45b5401b813e123416e809b086601ac00d848d0ef6007c16b812a813701ac009830f0402006c246833f06760ce41ad812b0136326c170839b306a028e0aa8118813704ac21988a72532052c16b406b81fa1d8c18783910256004c100806b0036) (q (ReplayFast.packedGroup 6 0x16fc162877b03a201e4034829d051e1004080812b024a10a48aa91390cfe44ca037c00b010e0ce403e887d097a0d1c1a480130256080408685bf29060b143bb877b0e920b4ca6495f100de0a3c0f081ab02020fbc439410d86720804192840d017a005401197d080fb021c19c820102720c9420680bd002a008cbe8808702720b741a38325081e103414e8201017a0604095841d00261bac086870505460b1c03e81911a6a31c46738d2d04ca052435d879d233d064600982c705461bac095841d0fce31ec0a482650f3a471203ec013058e0a8c375812b1a8e34cc63c8cef1a76099435d814900fa467cbd19136830304ac63e92d90c321d24a6498d1032206046648cd103ca188c90341919972330465b8c830c46150a0c0c00b18fa1d240e087e7196a334c0c08cca828b336466b87e71975022609586fd0dee022209cc087067204ac1008139028a04ba09cc087067204ac1008139004e05161d5828f10fa008400a800b0692520c1628109000d04e60058087002604ac09c8705032210a40a24191810e04e4382801302920d2409581710b720b140b94149801605220b8c00b002604ac0a2cfd50d5e561c0254139825604340aa833902e24b643ba874b0272321414794c931a2002c0a28177194e32b464f8ca50303150431191f482ef04ac21481ff08b6452a0a2cca3197232dc31181fe827304ac19c8347061e1d8c14b826b00ea016416a83f903fe05d48a881391ba9043619c83470c9a275c30a408784024cd407e810d010e04be3758ac7025d021e005812b266a080407e810d052e09ac0138073010e10a40ff87052b0e02ce009804b1fa9021e99a810d040203f4013812b052e01d402c837b02e22f1c04382d504ca098c13581451ba6372c6ec874102ea19340598ddc82eb002c8a885b923e905c632987490ee90516005810d040203f499a812b052e01d402c8bc7010e004c0a28dd502a715040a4d1f90016403c69b91ae828b043410080fd266a04ac14b807500b22f1c04382d50fce13ec6e341398016004c09581390f9647e49d390168273002c80893a723e50436005820101fa04342df412d96d601d466b41258ffe0be43f98cde820312f4080812a822f002c8fc410d897a4cd408687770ef61d2432f9357266a04ac18782010ec6044405a848306c20412086c29b06f6041403484830539041625e812b21b210a4080cc1103fa1f9407fcb4500ea32a207ec35b04de1f72074c2f505ee2e52070ce450475035e6a78fd1052a3f3a06ac7010cde0d7422985c31a3503362ee917305323f8a064ca35158102ce22388c4815b002c72340ab995627b43f58cae813f16d400585bb0b5e457a04dc00b1faa1abc873914d2b0e0564055408d80161c4c38e87be810f021c0468df90fd237da046c7f51002380a043cdc51b861f9c6de407d80163f3c2dc900e80e3002c0b2808680db62943f740438b7205da013c027025e20043fa8e3080731fd46544027825e37943f38de280231fd4688400d930a005a005c0270016004400681a7034a067c7d78fc3011a404429585bd203204ac01c8011034a0484005813302ca16ec21496031686217c26f8841099e2a92006c00b0256009c0088165001a004c80a813300be400480c901108ba06443cf901310ca22e44068459202e09fc806402980264052013c00b025600440b2800d012a009c01488ff30f220b44319603241900a6005800d004e118c00881a5033e433c888808d0bed009e095801100da0694013819f27b620b4431882b006e002c0b2830f08b2580c22e920921a647c4021807104fe01dc267802929b901b609593db105a218c005801102ca01f4036408b856615da03ec01102564f6c4168863105e221c159800b02ca580c22e920900220594005812b2c0604cc13f892b241e1bc41d94047863a04aa005c011090e0804006915300263f54023819f001606648a18667214e05d48ab40478256436400981ad02563f54006915326d220ac421882f11da4bfc357801102ca05542fc807d22a209fc12d915522ae19a410f97bd0f32450c0d28047099e537435e914e80fb117409540778c0a055202bc669082d014e30d82d30bea197a024c1692f825cca021d1152766480a01dc021002a0194c2098e30209004624382010256003415180110016199c01d832b21324be41bf80b5008600dc02980491dfa46e49068425304a0a348c74053825600dc84c837f0402121c0058667001a0a8c753913922a61094c12828d22650126095813300864be40d9800d054610a409585bb08824da2021d2f9016a06cc243832b0596004c095800d1faa405472e8ff12022406409984250b6210a47f1805308b2015a01dc0110a6200341518013090e04ac090803b0b7a12f401380491faa405480c86fb08b210a478c8b451622403461d83df0085012609580270242080424380110016199c2988013001a00dc024842d062a15bc33c87990b92012c0aa8077063901260958037004e048410084870022002c333853100260034024856f0f32012c03b845d08b2482413f91f080ef1e641518429082e09148678475159d012e89c807722a50126008803b0b7a012c25e812b009204ac090800d08b259e486391f10df605ec56e404b840201a405883a101d1012602490d8807704ac0908201090e004400586670a62) (ReplayFast.packedGroup 6 0x58eca50402d8256003c021977d005a1bac05d402f80ea03fa016c0490056010cbbe812b001e0c9414e802d01126344020402d805608040218433005a0c9405e802300425df4009800f057a45949dd9323005e0f64038818e809300ac0168043041a003c3828325053a05ba021c02d06ca10f400782e106161c046358a2d2d3a063c08080430016122427785c305c21794a3e81588087002c01682e118d6003c185969d031e10cc15e83c50e0212242778013005604acc68853d008225e437e8fb4805b002c00980e50016010c219802b011e0a8c095809923ee002c8f9800b27b620bc4439649059a0a7420e808b005a00dc02493db105e221cb2482cd25fe0fd413286fb24de174422c800b0472008c00a8021053a484c8c891170e06381c08e409980164532021c2a30256010c0808037013220bc97f810d227a3ca48b341018016004c07240438016004c02180e581863f52021c4330056023c151841d0256010c8a98037013220b445f882f110e4bfc2d585250df61e743468549321e59cc040928d0ba2133c0b2913118ba428a021c41d0256556c4168863105e221c2d593a7025204c42678183008600dc02497a3002610cc15181011cee433c07296f3032e1c0cc68805a81cb10ccbe480e505050406100806904fe62ec1be408f80f25df4095800f011e02ee25e80bb019103fe07f8b730ff22dc207fc7e70fda2dba05dcc3b077e027c059c07503d5023e005977d001e16fc04f8bf080e701d4047406f881e03f2015c12b005612f4015800325f60dcc007806f00e62bfc0cd8afc80e7002c01580730b7d0286005903b245645b4043c183042d01ce05a848302664362037c02b001e01d400192fb06e602e404782ef16462c943f18b26800702ec2c884b9000500ae97d8373001e00ac03a80b900de2d8c58f8b6105ce1f8c3fb8b0d16ca03b45af406f817201bc5b78b2510061fb45b58b7301da0b9c58a406f8ffa1f9c3fc8b6916462dc407682e7162500ae97d8373001e00ac57e8af90ff22bea015c00f019210342cb92fb06e602ec61d84330056072cbbe8003112a0c2425d9819013e386437d8cba805729240eb402786ea4bea00ec12f004d003e005812b00de021c09c800f00e600743a4802b21fe03fc21485bf02e21614170402b803a01bc09c800f00e6021c059800b005604ac2e8801308520bcc7ea929904fe11848ae9369105e4bfc0fa402b8e9200ac009812b061e1d8c324846105ba0a8c03a846f1a222d1493e82c7046a088c1bd8115056d00ae095877506f601d45a2401d80de00ac1708171010e04e4037800f00e600ac00e80a1025602cc13582ed02021b6c32f81fe820335c44008d7e803b0b841518073002604ac10084b907360a2433b86d5003a197c05e92d9253e532407f8429002d00ae005800f08da11fc01582d90b7d00ae037846d09de0a8c09c800f00e6021c3598013040202cca4181011bc634446c88dd7058e0b2439f821306b253241cb805906361b6c445802b1bb5040623684ef05461acc0098201020220046978e0d1b320b1c1098c392992222c02c88d70db6240c7084101801611b427782a31a7e4f7416383971c4a1f246cf94c906be016436d8e288167071c65d40738d9a1c0c0aa8119025501661c385970179003e005813900de04ac00784bd0e021c0c14b826b00e601d402c82d5016204048b780b28203004c0958f01085205d400593a723e9003e005800f0272021c03786b302560804225802708a602dc05c82310972040494f82d502420b142df814f050e043c2b9817107ae10a46548de31bca3694625826904c61d7c3bf8407076e1f4a080c027020204aa007c139010e01bc095847f020a1c0c013810100160dec16a800f089e16fa082c139010e04ac0828027253e0406080812d0fd207c45b641058256041409c806f061e08043b184bd0d961b1c14b807531a2016422a837b2e960442082c06f06720d2409c808702561dec162870304fe0414013413980de004c0958375266e4cd497d840108120b6c5ec8021002a008c0a2847f02a204e20a2c38b06ea1d8c15d870318fa1c5c19a413980164cd42048375187610cca4183bf10fa5f4408482c703560fca043c00b00de1bac0438c3b06ea4cdc99a92fb05760e2c237847f05ba16fc3bb84f3089d021e037807d0dd6021c27782e10cde049496b8453145a161418441258cde09fcc8540878dfa1bec037808704fe4812086d119025503e60058d28810f04ac37d967880fb002c095848909721bec37e807d22ba10a48fb80290b7203e203ec00b025609fc058922922d60b542dc842902e501be037808700f903e607c93a6810f122403c407d80de12e425d807d1976051466b933714f901f6005801300de122425d84b9054601f4164846d0256021c70a807516be0dec16a8bc71be6043499b933525f65a741e2846918aa057c5fa8547223904366e7842902e1021e0378489097612e4151807d0256021c4008073085202ca043c01309120b2415184bb08da021c0ed8de302ca0dd497d83c502be318427b8db6810f002c0098489059212ec236812b0fce021c03a8b45178e054c6df408786ea4cdc97d969d078a318c0af8c0909ee36e203ec0791a7e34bc40087e71a224cdc6a040798df61bdc905406f801601bc03e84bd010e0ce41a383490256)))) (q (q (ReplayFast.packedGroup 6 0x5c4151842918da1984c6840038002000c82382e3051e0d1c19c827d0069000e007837706f204ac02e8003067e0cdc00087b30f721c142308045000a1bdc0e14005800a47ba022c00b00ee02c46a687308057002c48e91848007002c009826100060b3400d8df5022e1bdc17f8881263647dc52c80008037004c095801b00561bec0228fd5252e44da022c0132f46405a015c12b22e240fc8cf84292ab60aac749401b80261bdc00d802b08520c0c44088292ab64052015c0131faa04dc89a401b802600043cc866900363f546a786af082d006e37b80010f3210a4181888126361ad43774003801600040578003001e0de4100837706760cf4095805d0036193c54c84b907821c5c30d80b10bfe0a7200dc00b0002465405781550cb612f49bb8b58801f04ac02e8003000209f41a6834f06860d1c1268253049e0804009800f00360a8c01584b90976010e03c8d2f1a221fd46a0402b80160a8c00080af025609f41008253069a099c0f482a502aa020c9bb8332803700043dc870500361a4c1c4401b8912080463282330e5614cc202400f858e1a9434b86a30f661ee4119902928fa1cc4299817c80070dc4106827d02550006001800106e208342198435025601bc13e80450086003c000800306e2107497d812b15060a74130801305460c1444088292636006c9ed8c5b0055010e007800100060dc420e92fb025610d40378a83053a22cc1308bd900260a8c18287031102112c414931b0cce006c9ed802ba86e00ba00dc0f922ba556c34d400f80020834219800306e24bec095827d086a01bc541829d11661bac37d86f70f02004c100920b0dc2194432e802d031e0f740ae400180c2004c0958085000200ac34d4001800204ac00d8049000500060428061025600ac0218429000216e4009800f000601cc045900d202e3fc422d8f010f021bdc33f8fe28117004c25e8705050a03446e64085808610a400085b9028d01ce030812b0056004c34d40498e0213bc185866f08c208ac024845280c3000409591190085012617084ef061616141158a2c808704ac01590d88003002c095802b00024562015c01b025608040018069003200ac020838706b6010c1e8814080830e7c1d5401984220552000c12b0036004c0018261005e010407c8019009200040158253261e08ac0424019801604ac0018261002600bc02080f90852006c100800f061647e437b8061097a1c1403780fd00560a2c96d909b04aa0064a50406f868e0ce4140406180160c2c009800f00061aa46888ff525b608bc065814a800304ac0018261002600bc02080f90036003c15e805d0e0a115c024814b0cb61a541cd82d9145a0002024c00b0256000c1308013005e010407c800f057a0174382801b06f24b6c13e84ef049e47e428482d1235d010615983f4805f002c477401b8016004c095800304c212e425d848902824b6c1088155003600b437d802f008210a46f18dd70d0a0fd4807404180164562017c12b000612e425d8141042205540098489003600b437d8a1b02e100b68ae869b030603e200dc12b000612e425d814104220554244846f0026098400d8429005a1a6c01b8097105e221c01786f7241649f416682a305f500be005812b143634a2016c00b0256000c25c84bb028208440aa826108de122400d842925b6004c00784c90df6378c6eb868507ea23ba00dc00b0256004c7ea8d4f22ba4da4053882f2caa4bfc166927d229a5ee48aa400f8036002c0078013115a06bc001887317c22fa43fc87fd17ce5b745f2401b803621cc00584bd001e004c45681af00062fa45f287f70fca2f9c5f5837910fa16245ee84fb17bd006e00585be801f002c00d85bf001d00761a3833904f9006e005800f000612e409580130602009420a806100560de410898bf05aa520c3bb81550e32047c9bb83c3069a06c413e400f8016003c00983ca801f003c00182010256004c00d814109760d6c1d5834706721c0c140401b80160c3c44a876506f2084400d865905ba11b4237801d055a298a00ec347049e49f43f0401b86f24cb41408715068e1f7a007c00303465b7400e40038256006c0078003005a00bc66d8807100a32fc25e8cd6805f1fec3ff880101523352016c00f195632b43fb87f9195212f465140038036003c015800302821bac1008013097600b41d580fd06920ce420c81d1051e638c14e8021005e1c140b8842902e616e40a4402f80160d2419c98e331a22d64003931d039a2862016c14100561c0c36680a28007002c00185bf040212e425e858900860b640fb80bd0232019c0b786d50cc500ae0d184bd0295006e00d802f025630ec00783bf005601cc020402b801e00ac03a802d0fee1f9466e402d801e63ca015c02b16e61fac5b7402b8fee1f945b8401b805e00b4015812b001e103c9398049097201bc0c2801b00ea003c65f87f71979006e00d8b6280df003c03788030ffa336c03a8b6e80df003c09687f919aa01d45b44049881e080409580fd05ba012416c86d50cc60462024c069071a0a72021c589016100be021802b025612f4375802d18760834007804901920efc01780b2809312ec25e8201001e103c71080ed04de62e407e82390e064eec15198d103a5010e25d84bd005a0804015812b08660d9421e80f30e021c14037800f0892032429998d1057a) (q (ReplayFast.packedGroup 6 0x31a46118cf703ba037c0074023803e2c246378c2703ba0374007401f8746222c44f9333160a145c682401b985a348c67e8b1718f6038c0ee800f84ca4282001c12b003e000400d8003001e008c0298073010601d42148305110220a4042807f2ab600aa03fc003001e007c029802300360004039808300ea10a418288811052021403f887500262702042c013202e002caad91f880eb01d43e591548107336434f8c7a80eb004c7ea916904e644f2039c013035a014c00f8003001e004c011807300ea020c14a8ff700ff16cc03f40838016004c7f2825f1fcd01d6155829900ea45dc03fc7cb04b901d600585b30b72464a039c02300021e6403a82ab00e616cc8ce40758026270a029c01b0046014a039c00b055646740b0919680a7002c37580398b7e118200fc00b0036634401185bf08ad006e005801b0e0e025c0009195015e000c0078023003e56f401c80b1041613c201cc00b0e0e00048ca80130f320224c688cc51d7a0314487401f80161c1c04b820100021d1c1b38c7d07820cec1bd84b90c2a055404498d119b200e40c2401b812e0004001800f0026006c25d97a9003e0004bd492f500770b1c151812700ea31b463d87f318e9007e1068027266a014c205829c8037002c001800f004601fc0009195007608040f483c10106436403480770162004c00f810126d220b445f80990ea602bc3cc84f1013e23ac0919703017a439c16684d7003601d403940838016000c0118001232a00ec03f820107821d1c33080970852020c30d85bb069a0834c7181728107002c2148001232a00ec0578069016201dc04f88eb02e501de100807680ff002c000919504020f043a38661012e02bc19e833b0182186a039c01300021e640398fd5003e02649b4882f105a4bfc45f91550dde42bc8b38189270101ce005800104020f043a384290bde0994039807f0106447c8cb4083885200043cc828b043e466a03fc0131fc501ce005801320790186005801303562fb4606403b8016080403980008047002c00180010436008c8ca8061007601ce25e84b9060e199201dc00b0002008c05780610006003c041803b015a004c190809b00e65ea425d842900fd015e01b805680ff002c000821b07821d4c3cc80070b760f341f08373020d01ce009832101360dd41bd84290b7605ca030c023012e000c007808300760cec30a80a28047000c007808300760c3c10d80010f661ee401183170a661cc42e1806100d2022c21b40618002008c3518003001e020c3d9830f0d26086c18b853321261ee439885c725320182011c0010f72008c3b98003001e020c01d802300021ee43d9804500161c141bd836f0676000432f807f0c3639a4c7483e9020e001a022c30f008a39b2011c00300461c14332402380e6122400087b90006003c041803b06760c3c10d802300d20214347839b0162022e2ca829b017902163559493306a13a421b4023b1a201cc001800f010600ec19d80010c320224011862713da331463a918907b6085464a40238016000c007808300760cec30c98d100e6122400087b90f66004c187821b097a1a3c19082eb0c7e1cc48c492df00c2008c14d81f3017a17bc0d983e107b602845ce80c70d762e42041c00b00021d9c389871f0ec60ac421e808d293a17ccc6880890c7e27b47888eaf097a09ea01dc00124ee00ec00982c700e7000423d869f0d46021201dc00b001e000c000803b0046020c8ca8073011e53e4330808b043601da04bc00b1e060002047d2770001020e0009277001600ec00087b30f721224047802300260c3c10d800f0006020ca4a873118ca039c2e385cb040e524c15c98d1097a02f431f84010bde07ca041c48900020bac041868f0d260212047c30f06920d3416f83568077086c01d806506920d340e7816280e7000493b800b00024654187821b00e6002c10d81cf00ca02f461d834d00022a64bf283f90e0e0f0427686610e2e4902039c00b000212f425c97a907821c5c10581188077002c009821b0006000403980af011e0f841e492fb080210fc05e82a331c602b401d8bed0275023e0009277011d01e621480791a21023e0008073001e000c04597a90016086c00084bb03d212f4c7182a30a39022e10d80010e0e2a6425c81d931c662ec1894073800201cc3478693010649dc042c00b0026003c00186652b7a634400380ab058210a40f940838016000410d83e107b64bec20080bd31c6040c0034073891200043dc87b3061e086c07382eb07363194398836700c201a40398077a5f6100405e407380020d9c00780030162160c005801331a217bc22e81f280c3002c00087b3001e000c04498d100c212f498085cf0c3208340bb92b280c3002c24480e7002600043558cd516fa33644f687ed07c232ec5cf832d25bd003e005800300021d94823878505c629ac0ab824b051e62dc1a0834700d2008400a80230026003c39587170f7e1224338839b05b20124632892d147a0224c68861920521a647558ca90226035a024c00b07ca0fa434f8b3517da036c085400f8eca000482382e30682004c3c2800f058e1ee4244869705d61cc2007c00105c60d1c823828f00d2186c3b2834106721e14c5b821b0496000c00287b909121cc41cc82eb062e1a3c007808931a2322463a82e91951003eb768000800b002c00091950a0a) (ReplayFast.packedGroup 6 0x16005800506ca10f400083c907b60f8400182bd0f665b5400785e70d3258ec008823705c205ac0c384c3098e16fc93988e68023002c00086990d261a84b6a8365087a092c100839b05d6018c26185bf013e00f401d8686801f000400283db00060af451d959300ed001600182bd00021ee43d980051402179c3828e690ce2003c60b8d8a801f0ac40224005800a000c15e803100020804187800f00221a6400a876325b64b641b3806315ca4eec14d81670179005600580010d32148c006812b061e1e640368a990b4e00542358d4f1b5e10a4788922b15ca0894912401580162a642d380010f3200549b7845b02aa06b48068daf23cd005637e826b13d900460958119001e11fc2448003057a1aac25e80010f722fec0e48005001a0804158845f02aa02c472484c700c203dc19484f0801f000c15e8005001a04ac244820100021ee418b839b17f61a3c338800f2476028a007c003057a01b40188001047625bca0783cf07ce01c40748a36801b1224095830f040200043b2904705c6010403793bd15ca0c5a002c00b00060af4000870105c219bc68d830f2b922b940bc8bf70b7e0e1475a40038002000c095830f0026003c002800d0e020b8433787b30f7212245ec8453016e004400a83e507d2005c301805d31a22e945cf87f31729005e005845329f2572409580010e620d7426184cb0066013c08385bf25ea303200ac00b00220014001800d0e0219bc229848900021ee41878d1b01aa07bc32484128023002c0018005001a122400087b9061e0f7c06a8194801b0014001800f002604ac000800d0e060b1c151801107c2008c5d98bb90e8e1fac5da401180160a8c000808d015e0c3c11b806d0e8e0f049ca84b908a6084403e8d4100222ffa006c00b00024654007801302560174c68802b001a0fa45cd8b950852639a006c0010026003c095805d31a200ac151800c800b002c001800f002604ac00080150db6005c8ca8505058e007402e98d100b611cc002401d8db61b4c32d40178006005436980012c820b842c28460802b002c00a8765001e004c1878003025608dc00080170e020b8402c802100ca019c00e9579067200941f4801f0355007600587010cde49f424487b905c2013c3b2830f113a14cc1cc859309b6170c301956d03aa01740244017801600540078013000604ac00091950a0a005c381805311660074abc8073101212e416c86d50cb501ce00583d5054206aa034cbad176a20145d940538006005c3818001002a003c095805307c20f7c0908171054604cc5674017801e004c095800100ba634400b805300570f8402d4017801604acc68805d0002465400984bd058e0a8c00b8c7118e616e475e4015801600043c2830f000604ac11b802b015e025c3df8aa70ea601a403984bb0e061b34121805d00b2008400a810b07d20012039c00b000200ac057830f012e2a9c3c287bf0ea601a4282800f000608dc029807307d20a8c03a817108520cc203ac0f1087203ac12840738002202408392670872019c05e406980020f842079273020d014e59a83e90546014c0398dd080571d940078013061e000c095823700021c04170866f24fa148c02c8069004200540328067005611cc1f483e7017e07bc32e8c650612130c2d38109025201d400580010f32035c2118ff48057009406d9840804b1d941a9827d081e2cd2007c003000200ac17080db00160094001802b001e000435187b90cde0f4c1f28013061e00ec03f8bd908ca02e481e800b02ca004c0008979020e10e497a86652b7a4b7a03fc00b05c2059411b800100b2590436d889d07322fb4bd890288077002c0b280130042005405a815b077500ae0078013058d0096007801300061c04163400f802603340b28003001e0094015808300fe00ec68d866f0912049496b84528077002c001807f01061d8c009830f0256000405780970f7e03ec9ca878b016e089c22983eb041208445d482e5007501fe0058237000212ec03f4083801608dc000801b00da01fe1e084bd061100ae0058025001e004c187800300021d943c287bf0e020b8468d802b003e034c29e96410c96115c2d3807580a601cc68882bf19d501ce17c892680a731d463382f118d900ae0058d1b05c21c0400087850eca04ac44e8533261201740154025801e0594009800300021c543a887530e8e1ee41f5805300e6009444a4073802604ac03684bd0e060174c6885ef002d01b60368d171a8a20146a040538016059411b8bed00e60292007c00b02ca004c001800107b6003c5f6805300461d44083837300ee01ce01080150215014e0058013001e2fb421e800107b60594187800302561c041708d1b0cde1ecc15d9273086a041c1b884c3261200aec688a0d25bd008e005843d061e08dc00080af0f7e0f049ca87850976006c15d9334801f10f400083c902ca0c3c001843f003e025c0078747004e325a007c00b0002000c187843d0792059421f801f0e2208dc00d800f0781007e68d814d03de034a00dc4b909762932007c00b000246541e48165087e1c440a1820d087a0f6c18783970ea2003c156835506e6006c6a28d230a2e2c5a00dc01b003e2c2468081b91a39006e5818cf70a2e33e2007c0010792059421f871102860f6c001812b072e25e4048802104720b6c03b8a8324e60d5400d80231606))) (q (ReplayFast.packedGroup 6 0x3c0038005000624ac187801508fe005c34c8ae50071005e15e8327009a09044b793fb1cd209341bb8281025500563dc82bd09120014193830f04020e6c18b8411092200849fd400f80160034001892b000e0af42448005064e0c3c100841d254a63a4007816b002202b454f80db062e0bac60b868f00d604aa008d857057a0042007c00b254a0034001892b000e0af42448005064e080420e800f30ae004612381e1072a179c01a806f2775003e0058005083a0804001892b000e122400692a5280e003c07a85bf057a2a7c18b8c1716b1003e15e83271d320fac18b81e6801b002c0038489000a000c4958327061e080420e80cf032e5c54b798e990e4263a43dc80db15460e6c0e28016800f0014001892b064e013400382c1032e377c058800c800f001c006c001008d001e0958001000a000c4958327009a004c0039019054600344178001241a46e40d0920e800f09fc22e8006801b002c00080370375001e0009208800b00040028013203100160058001000a001c90140058002434c00580011725000e8ab8001800621cc005800f012a000400187c5040204ac244843304ce4b940068005003220bc454801123aa0634157965306fe005404383b90366148c1cd970515850056006914f0023001400c882d117e003c00080030f325e7c4d69142800b002c0068001000608043e2848904ce4bdc095800f012a1e648a691d323e606f4417882d1172218c4068005002247e2002c00b0006003c04a800104021f14244826725ca5134002812b0b663272006c0150132002c00a85730256003c00182a70036003452580928037002c00780030ae60a9c00a800104021f1424482670f861d1c21980950dd61bdc08b82e1113a06bc5f388090fd616145f54015801615cc000800304021f1424482670f861d1c219812b001e02543cc80150dd61bdc00d85b9054e36bc29182e10736276c34b806900da055c0d7401b8016006441788a90002000c3e2800f22aa450c44e935d14490066007812b006e02549b4955903590056007812b002a36ecb39401580160034000800304021f1424482670f861d1c97292f70866005400780950cf64624382813d1bae36446f080d92c72224446885d8801b002c001800104021f142448267289a4b94219800f012a00140068701113a06bc5f2400d8016000400187c50912080413387c30e265134972800f012a00340d781b101ce14dc07b801791ee1242006c00b0006003c04a800104021f14244826725ca513400287c30e8e10cc5f284030d3e12f40068c0c802b00540018872802b002c000800304021f1424482670f861d1c97b812b0dfa10cc1358015155a002c00180010f8a04ac30e8ab30e02365c0514015994a18e465540118586346a007c0030026017c080400580160594456818b009a4efa001c00300220a4c0958005006e027441688632c060052002c00b00060054000801107d2004c0078005201e16e421486fb027d001600280288007002c00a8001000a005c3df87510026000c00c801b205605b40bf8fcb2de63eda00dc6fb0016001400180110026006400a8001002e1efc3a7875107d20a4c3cc801b18ba5bcc1308fbf026a113200dc00b002a0044009801900020f4c1f48bed087e030a00cc00b002a000400280170f7e1d44001812b0f3200dc0c1816902f6006437d8081217a5bcc87c4019801627bcb7990ec802f0014095800100261e6400b8fd50d5e012a00bc0110402000413384bb09721e141f4800f0852005c5f08be50fe22faa00bc00b002e10a40028011001e0804000826709721e1400d812b07d20f940098293003a007c0588019317e4bd46c6807b020e05cc85e8fb121ba014469b401f801600043cc802d23f2015c017401d8016001400882010002099c25d84b9001e1e1400d83e901f602e497a807a802f10a40028011001e08040008267097612e409583e9002616e450d8be10dfa1bec37b8183053e00b2008c00b000a000c00080170ea61efc3c287870f12004460b800f0736006e25c84bb1531005e00180112b26000400e801b002e411a00dc015000a0a8c0958003002208ec007801f08de12ec00d821108a601e200fc00b002a00141518201001e000413382a500da12f421480ee803b002c00282a3061e080400180110476003c000808d003a007c13381e9054a01b425e832100c242b49fd820306ee0fe4010c11b11ed007e187800108da12e425d801b036a5f941d88cc706f2074413896da803b002c00a80050546004c095830f0402000c0089593001e025c000808d015e1e142828aa7051e1f7400e84b9097610a468996111a1d0076ac9828f0476007c00e83770042499c2c28289017900761ab801d050100869fd802107d601ec0e5924e8043002c03981ab0a6e0a2200fc23b2b26093412790ad076a01cc0f083ea802f0e1cabc4015800a05c2008c00b000a00043a787bf05461e143c38789001e025c1cd8c91097212ec00d864908a6010a007c00b000a025c000808d015e000c1f083db07be0f24100830f001e004400a874f075211b425c84bb0546057cbf28a4d00464b6c9dd803c802b564c11d8a8301790046005800107be0f6c00280030f0a22cc070400f80160c3c100800107be0f6c0028097011a02bc00192fb004e0dc4151823b0e9e0ea43df87850035) (q (ReplayFast.packedGroup 2 0xe0018001001647ea001c001000644148ab40038002004c80c800b0002000c002800d000e107c210842701b247ec77d8ef7231e060c155949f007e20bc415886d104204ac099826531ee077c004805511fa0862006c0011df9001e00680031256001c2448005064e080420e800f30ae0f8c008400f8016) (ReplayFast.packedGroup 0 0x256000c00980012031)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40483 : (runProg 6 (evenMask 217) (s40483,get4 s40483 0) p40483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h34 h36 h38 h44 h72 h80 h85 h88 h98 h104 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40483 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3280,(R (R Z6982 u34 34) u98 98),(R u1 Z3 1)⟩,⟨(R u1 Z842 1),Z4388,(R (R Z7761 u34 34) u98 98),(R u1 Z842 1)⟩,⟨(R u27 Z1566 27),Z5181,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2619,Z5813,Z2619,Z2619⟩⟩,⟨⟨(R u72 Z179 72),Z3546,(R (R Z7128 u34 34) u98 98),(R u72 Z179 72)⟩,⟨(R Z1038 u88 88),Z4636,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1902 101),Z5329,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2766,(R Z6166 u128 128),Z2766,Z2766⟩⟩,⟨⟨Z505,Z3864,(R (R Z7343 u34 34) u98 98),Z505⟩,⟨(R u24 (R Z1225 u8 8) 24),Z4952,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u44 (R u36 Z2228 36) 44),Z5445,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u104 Z2888 104),Z6582,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z685,Z4178,Z7519,Z685⟩,⟨Z1455,Z5064,Z1455,Z1455⟩,⟨Z2407,Z5584,Z2407,Z2407⟩,⟨(R u57 Z3112 57),Z6835,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3353,Z7006,(R u65 Z25 65)⟩,⟨Z914,Z4444,Z7791,Z914⟩,⟨(R u24 Z1620 24),Z5208,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2649,Z5854,Z2649,Z2649⟩⟩,⟨⟨(R u72 Z285 72),Z3591,(R Z7188 u80 80),(R u72 Z285 72)⟩,⟨Z1102,Z4682,Z1102,Z1102⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5365,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2796,(R Z6294 u80 80),Z2796,Z2796⟩⟩,⟨⟨(R u91 Z555 91),Z3891,Z7385,(R u91 Z555 91)⟩,⟨Z1344,Z4975,Z1344,Z1344⟩,⟨(R u44 Z2246 44),Z5479,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2937 121),(R Z6698 u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z714,Z4230,(R Z7566 u128 128),Z714⟩,⟨Z1505,Z5085,Z1505,Z1505⟩,⟨Z2432,Z5655,Z2432,Z2432⟩,⟨Z3174,Z6885,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3413,(R Z7035 u128 128),(R u1 Z43 1)⟩,⟨Z934,Z4512,Z934,Z934⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5251,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2665,Z6006,Z2665,Z2665⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3747,(R (R Z7238 u34 34) u98 98),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1141,Z4724,Z1141,Z1141⟩,⟨(R u121 Z2093 121),Z5402,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2829,(R (R (R Z6410 u34 34) u85 85) u98 98),Z2829,Z2829⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4094,(R (R Z7420 u80 80) u85 85),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1383 91),Z5004,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2341,Z5505,Z2341,Z2341⟩,⟨(R u57 Z2954 57),(R Z6751 u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z747,Z4284,(R Z7621 u85 85),Z747⟩,⟨Z1526,Z5108,Z1526,Z1526⟩,⟨(R u57 Z2490 57),Z5722,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3206 u128 128),Z6921,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3471,(R Z7071 u80 80),(R u65 Z117 65)⟩,⟨Z989,Z4552,Z989,Z989⟩,⟨(R u37 Z1880 37),Z5308,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2697 u100 100),Z6086,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z475,Z3814,Z7290,Z475⟩,⟨(R (R Z1197 u85 85) u88 88),Z4922,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5418,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2854,(R (R Z6546 u34 34) u98 98),Z2854,Z2854⟩⟩,⟨⟨Z669,Z4134,(R Z7475 u80 80),Z669⟩,⟨(R u27 Z1400 27),Z5039,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2371,Z5536,Z2371,Z2371⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6788 u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z781,Z4328,Z7719,Z781⟩,⟨Z1542,Z5141,Z1542,Z1542⟩,⟨Z2571,Z5747,Z2571,Z2571⟩,⟨(R Z3262 u128 128),Z6948,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3284,Z6989,(R u1 Z10 1)⟩,⟨(R Z878 u85 85),Z4398,(R (R (R Z7765 u34 34) u98 98) u128 128),(R Z878 u85 85)⟩,⟨(R u91 Z1580 91),Z5189,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2626,Z5832,Z2626,Z2626⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3551,(R (R Z7134 u34 34) u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1063,Z4650,Z1063,Z1063⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5336,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R Z2777 u38 38),(R (R Z6196 u34 34) u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z509,Z3874,(R (R Z7353 u34 34) u98 98),Z509⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4957,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R u36 Z2232 36) 44),Z5453,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u57 Z2915 57),Z6596,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z689,Z4188,(R (R Z7527 u34 34) u98 98),Z689⟩,⟨Z1477,Z5070,Z1477,Z1477⟩,⟨Z2414,Z5595,Z2414,Z2414⟩,⟨(R u121 Z3137 121),(R (R Z6843 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,Z7023,(R u65 Z29 65)⟩,⟨Z921,Z4456,Z7837,Z921⟩,⟨(R u24 Z1626 24),Z5214,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R u36 Z2653 36),Z5864,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨Z300,Z3603,(R Z7196 u80 80),Z300⟩,⟨(R u24 Z1106 24),Z4690,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u101 Z1996 101),Z5369,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2801,(R Z6314 u80 80),Z2801,Z2801⟩⟩,⟨⟨Z565,Z4054,Z7390,Z565⟩,⟨Z1351,Z4979,Z1351,Z1351⟩,⟨(R u37 Z2291 37),Z5486,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2941 121),(R Z6710 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4240,(R Z7585 u85 85),(R Z718 u80 80)⟩,⟨Z1509,Z5089,Z1509,Z1509⟩,⟨(R u44 Z2436 44),Z5661,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3181,(R Z6902 u80 80),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3441,(R (R Z7043 u34 34) u98 98),(R u65 Z66 65)⟩,⟨(R u27 Z945 27),Z4526,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u36 Z1775 36),Z5261,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨Z2675,Z6022,Z2675,Z2675⟩⟩,⟨⟨Z406,Z3756,(R (R Z7251 u34 34) u98 98),Z406⟩,⟨(R (R Z1145 u85 85) u88 88),Z4732,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u121 Z2106 121),Z5406,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2834,(R Z6434 u85 85),Z2834,Z2834⟩⟩,⟨⟨Z630,Z4104,(R Z7442 u80 80),Z630⟩,⟨(R u91 Z1388 91),Z5010,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2350 u38 38),Z5509,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2974 121),Z6762,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z764,Z4294,(R Z7625 u85 85),Z764⟩,⟨Z1530,Z5115,Z1530,Z1530⟩,⟨(R u121 Z2525 121),Z5729,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3211,Z6928,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,(R Z7079 u80 80),(R u65 Z127 65)⟩,⟨(R u24 Z1006 24),Z4600,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1889 101),Z5314,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2703 37),Z6106,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z485,Z3820,(R Z7301 u80 80),Z485⟩,⟨(R u24 Z1203 24),Z4928,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2207,Z5426,Z2207,Z2207⟩,⟨Z2858,(R (R Z6554 u34 34) u98 98),Z2858,Z2858⟩⟩,⟨⟨Z673,Z4146,(R Z7481 u80 80),Z673⟩,⟨(R u91 Z1421 91),Z5051,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2377,Z5540,Z2377,Z2377⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6793 u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z789,Z4348,(R (R Z7736 u34 34) u98 98),Z789⟩,⟨Z1546,Z5146,Z1546,Z1546⟩,⟨Z2582,Z5751,Z2582,Z2582⟩,⟨Z3268,Z6956,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3321,(R (R Z6996 u34 34) u98 98),(R u1 Z17 1)⟩,⟨Z896,Z4408,Z7782,Z896⟩,⟨(R u91 Z1590 91),Z5193,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,Z5843,Z2639,Z2639⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3568,(R Z7144 u128 128),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1068,Z4664,Z1068,Z1068⟩,⟨(R u101 Z1941 101),Z5340,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2783,Z6250,Z2783,Z2783⟩⟩,⟨⟨(R u27 Z518 27),Z3879,(R (R Z7359 u34 34) u98 98),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4962,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2236 44),Z5460,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2929 57),Z6660,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z695,Z4200,Z7533,Z695⟩,⟨Z1496,Z5074,Z1496,Z1496⟩,⟨Z2418,Z5604,Z2418,Z2418⟩,⟨(R u121 Z3144 121),(R (R (R Z6847 u34 34) u98 98) u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3380,Z7027,(R u65 Z33 65)⟩,⟨Z926,Z4472,Z7846,Z926⟩,⟨(R (R Z1655 u80 80) u128 128),Z5227,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u36 Z2657 36),Z5871,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R Z324 u8 8),Z3620,(R Z7200 u80 80),(R Z324 u8 8)⟩,⟨(R u24 Z1110 24),Z4704,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z2000 101),Z5383,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2805,(R Z6338 u80 80),Z2805,Z2805⟩⟩,⟨⟨(R u44 Z580 44),Z4067,(R (R Z7398 u80 80) u85 85),(R u44 Z580 44)⟩,⟨Z1357,Z4991,Z1357,Z1357⟩,⟨(R u101 Z2311 101),Z5491,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2945 121),Z6734,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z723 u80 80),Z4256,(R (R (R Z7592 u34 34) u85 85) u98 98),(R Z723 u80 80)⟩,⟨Z1513,Z5095,Z1513,Z1513⟩,⟨(R u44 Z2442 44),Z5690,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3192,Z6911,Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z88,Z3447,(R Z7055 u85 85),Z88⟩,⟨(R u91 Z970 91),Z4536,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1814 u100 100),Z5281,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2682,(R Z6042 u80 80),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z441 65),Z3776,(R (R Z7255 u34 34) u98 98),(R u65 Z441 65)⟩,⟨(R u24 Z1152 24),Z4907,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u44 Z2130 44),Z5410,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2840,Z6510,Z2840,Z2840⟩⟩,⟨⟨Z642,Z4112,(R (R (R Z7449 u34 34) u80 80) u98 98),Z642⟩,⟨(R u91 Z1392 91),Z5025,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2356,Z5521,Z2356,Z2356⟩,⟨(R u121 Z2978 121),Z6773,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z770,Z4304,(R (R Z7688 u34 34) u98 98),Z770⟩,⟨Z1534,Z5127,Z1534,Z1534⟩,⟨Z2541,Z5735,Z2541,Z2541⟩,⟨Z3234,(R (R Z6933 u80 80) u85 85),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z141,Z3515,(R (R Z7085 u34 34) u98 98),Z141⟩,⟨Z1019,Z4614,Z1019,Z1019⟩,⟨(R u101 Z1893 101),Z5320,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2732 101),(R (R Z6130 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z496,Z3830,(R (R Z7310 u34 34) u98 98),Z496⟩,⟨(R u24 Z1210 24),Z4937,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2219 u108 108),Z5430,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u24 Z2863 24),(R (R Z6562 u34 34) u98 98),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z677,Z4158,(R Z7486 u80 80),Z677⟩,⟨(R u91 Z1425 91),Z5055,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2381,Z5568,Z2381,Z2381⟩,⟨Z3093,Z6800,Z3093,Z3093⟩⟩,⟨⟨(R Z798 u8 8),Z4360,(R (R (R Z7740 u34 34) u98 98) u128 128),(R Z798 u8 8)⟩,⟨Z1550,Z5171,Z1550,Z1550⟩,⟨(R Z2590 u98 98),Z5796,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3272,(R (R (R Z6961 u34 34) u85 85) u98 98),Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R (R (R Z7000 u34 34) u98 98) u128 128),(R u65 Z21 65)⟩,⟨Z904,Z4418,(R Z7786 u128 128),Z904⟩,⟨(R u91 Z1597 91),Z5197,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2645,Z5850,Z2645,Z2645⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3575,Z7182,(R (R Z270 u8 8) u38 38)⟩,⟨(R u24 Z1098 24),Z4672,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u37 Z1972 37),Z5352,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2790,Z6274,Z2790,Z2790⟩⟩,⟨⟨(R u91 Z546 91),Z3883,Z7367,(R u91 Z546 91)⟩,⟨Z1328,Z4967,Z1328,Z1328⟩,⟨(R u44 (R u36 Z2240 36) 44),Z5473,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2933 121),Z6678,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z704,Z4218,(R Z7556 u128 128),Z704⟩,⟨Z1501,Z5081,Z1501,Z1501⟩,⟨Z2427,Z5634,Z2427,Z2427⟩,⟨Z3158,(R Z6873 u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3386,Z7031,(R u1 Z37 1)⟩,⟨Z930,Z4490,Z930,Z930⟩,⟨Z1659,Z5233,Z1659,Z1659⟩,⟨(R u36 Z2661 36),Z5974,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u72 Z334 72),Z3727,(R (R (R Z7217 u34 34) u85 85) u98 98),(R u72 Z334 72)⟩,⟨Z1115,Z4714,Z1115,Z1115⟩,⟨(R u104 (R u72 Z2052 72) 104),Z5398,(R u104 (R u72 Z2052 72) 104),(R u104 (R u72 Z2052 72) 104)⟩,⟨Z2815,Z6390,Z2815,Z2815⟩⟩,⟨⟨(R Z612 u80 80),Z4076,(R (R (R (R Z7413 u34 34) u80 80) u85 85) u98 98),(R Z612 u80 80)⟩,⟨(R u91 Z1379 91),Z4997,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),Z5500,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2950 57),Z6742,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z729,Z4268,(R (R (R (R Z7596 u34 34) u85 85) u98 98) u128 128),Z729⟩,⟨Z1518,Z5101,Z1518,Z1518⟩,⟨Z2451,Z5704,Z2451,Z2451⟩,⟨Z3202,Z6915,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3463,Z7063,(R u1 Z99 1)⟩,⟨(R u91 Z979 91),Z4544,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5296,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2691,Z6058,Z2691,Z2691⟩⟩,⟨⟨Z459,Z3786,Z7279,Z459⟩,⟨Z1193,Z4912,Z1193,Z1193⟩,⟨(R (R Z2165 u98 98) u108 108),Z5414,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2847,(R (R Z6534 u34 34) u98 98),Z2847,Z2847⟩⟩,⟨⟨Z650,Z4124,(R Z7455 u80 80),Z650⟩,⟨(R u27 Z1396 27),Z5029,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2365,Z5530,Z2365,Z2365⟩,⟨(R u121 Z2982 121),(R Z6778 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4316,(R (R Z7694 u34 34) u98 98),(R Z774 u80 80)⟩,⟨Z1538,Z5135,Z1538,Z1538⟩,⟨(R Z2564 u34 34),Z5741,(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3257,(R Z6941 u80 80),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3522,(R Z7101 u85 85),(R u72 Z172 72)⟩,⟨Z1031,Z4626,Z1031,Z1031⟩,⟨(R u101 Z1897 101),Z5325,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2748 u85 85),Z6150,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z500,Z3859,(R Z7326 u85 85),Z500⟩,⟨(R u24 Z1219 24),Z4945,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u44 Z2224 44),Z5440,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u24 Z2872 24),(R (R (R Z6566 u34 34) u98 98) u128 128),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z681,Z4166,(R Z7498 u85 85),Z681⟩,⟨(R u91 Z1429 91),Z5059,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2392,Z5578,Z2392,Z2392⟩,⟨(R Z3102 u108 108),(R Z6814 u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z802 u8 8),Z4376,(R (R Z7757 u34 34) u98 98),(R Z802 u8 8)⟩,⟨(R u27 Z1559 27),Z5176,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,Z5801,Z2594,Z2594⟩,⟨Z3276,(R Z6967 u85 85),Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3281,Z6983,(R u1 Z5 1)⟩,⟨(R u65 Z859 65),Z4392,(R (R (R Z7762 u34 34) u98 98) u128 128),(R u65 Z859 65)⟩,⟨(R u27 Z1570 27),Z5182,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2621,Z5816,Z2621,Z2621⟩⟩,⟨⟨(R u72 Z184 72),Z3547,(R (R Z7131 u34 34) u98 98),(R u72 Z184 72)⟩,⟨(R Z1040 u88 88),Z4640,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1903 101),Z5333,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2768,(R Z6182 u85 85),Z2768,Z2768⟩⟩,⟨⟨Z506,Z3866,Z7347,Z506⟩,⟨(R u24 (R Z1226 u8 8) 24),Z4953,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u44 Z2229 44),Z5447,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u104 Z2891 104),Z6586,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z686,Z4180,(R (R Z7522 u34 34) u98 98),Z686⟩,⟨Z1469,Z5065,Z1469,Z1469⟩,⟨Z2409,Z5587,Z2409,Z2409⟩,⟨(R u57 Z3118 57),Z6837,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3355,Z7007,(R u65 Z26 65)⟩,⟨Z916,Z4446,Z7792,Z916⟩,⟨(R u24 Z1621 24),Z5209,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u36 Z2650 36),Z5857,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R u72 Z287 72),Z3595,(R (R Z7189 u80 80) u85 85),(R u72 Z287 72)⟩,⟨Z1103,Z4684,Z1103,Z1103⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5366,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2797,(R (R Z6298 u80 80) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z557 91),Z3930,Z7386,(R u91 Z557 91)⟩,⟨Z1345,Z4976,Z1345,Z1345⟩,⟨Z2276,Z5480,Z2276,Z2276⟩,⟨(R u121 Z2938 121),Z6702,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z715,Z4232,(R (R (R Z7578 u34 34) u85 85) u98 98),Z715⟩,⟨Z1506,Z5086,Z1506,Z1506⟩,⟨Z2433,Z5656,Z2433,Z2433⟩,⟨Z3178,(R Z6886 u80 80),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3415,(R Z7036 u128 128),(R u65 Z62 65)⟩,⟨Z935,Z4518,Z935,Z935⟩,⟨Z1765,Z5253,Z1765,Z1765⟩,⟨(R u36 Z2666 36),Z6014,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3749,Z7242,(R u104 (R u72 Z386 72) 104)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4726,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u121 Z2096 121),Z5403,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2830,(R (R (R Z6412 u34 34) u85 85) u98 98),Z2830,Z2830⟩⟩,⟨⟨Z618,Z4096,(R (R (R Z7434 u34 34) u80 80) u98 98),Z618⟩,⟨(R u91 Z1384 91),Z5005,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2342,Z5506,Z2342,Z2342⟩,⟨(R u57 Z2955 57),(R (R Z6754 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z749,Z4288,(R (R Z7622 u85 85) u128 128),Z749⟩,⟨Z1527,Z5109,Z1527,Z1527⟩,⟨(R u121 Z2516 121),Z5723,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3207 u128 128),(R (R Z6922 u34 34) u98 98),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3472,(R (R (R Z7072 u34 34) u80 80) u98 98),(R u65 Z118 65)⟩,⟨(R u24 Z995 24),Z4594,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1881 37),Z5309,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2698 u100 100),Z6090,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z478,Z3816,(R Z7292 u128 128),Z478⟩,⟨(R (R Z1198 u85 85) u88 88),Z4923,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2170,Z5419,Z2170,Z2170⟩,⟨Z2855,(R (R Z6547 u34 34) u98 98),Z2855,Z2855⟩⟩,⟨⟨Z670,Z4136,(R Z7476 u80 80),Z670⟩,⟨(R u27 Z1401 27),Z5040,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2373,Z5537,Z2373,Z2373⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6789 u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z783,Z4342,Z7721,Z783⟩,⟨Z1543,Z5143,Z1543,Z1543⟩,⟨Z2574,Z5748,Z2574,Z2574⟩,⟨Z3265,(R (R Z6949 u34 34) u98 98),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3285,Z6990,(R u1 Z11 1)⟩,⟨Z883,Z4400,(R (R Z7766 u34 34) u98 98),Z883⟩,⟨(R u91 Z1584 91),Z5190,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2627,Z5834,Z2627,Z2627⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3563,(R (R Z7135 u34 34) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1065,Z4652,Z1065,Z1065⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5337,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R Z2778 u38 38),Z6218,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z510,Z3875,(R (R Z7356 u34 34) u98 98),Z510⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4958,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2233 44),Z5455,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2916 57),(R Z6598 u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z690,Z4190,(R (R Z7528 u34 34) u98 98),Z690⟩,⟨Z1483,Z5071,Z1483,Z1483⟩,⟨Z2415,Z5596,Z2415,Z2415⟩,⟨(R u121 Z3138 121),(R (R Z6844 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,Z7024,(R u65 Z30 65)⟩,⟨Z922,Z4460,Z7838,Z922⟩,⟨Z1629,Z5215,Z1629,Z1629⟩,⟨Z2654,Z5865,Z2654,Z2654⟩⟩,⟨⟨(R Z321 u8 8),Z3613,(R Z7197 u80 80),(R Z321 u8 8)⟩,⟨(R u24 Z1107 24),Z4692,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u101 Z1997 101),Z5370,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2802,(R Z6326 u80 80),Z2802,Z2802⟩⟩,⟨⟨Z570,Z4060,(R Z7394 u128 128),Z570⟩,⟨Z1352,Z4980,Z1352,Z1352⟩,⟨(R u101 Z2304 101),Z5487,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2942 121),(R (R Z6721 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z719 u80 80),Z4242,(R Z7586 u85 85),(R Z719 u80 80)⟩,⟨Z1510,Z5090,Z1510,Z1510⟩,⟨Z2438,Z5662,Z2438,Z2438⟩,⟨Z3182,(R Z6904 u85 85),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3443,Z7047,(R u65 Z67 65)⟩,⟨(R u27 Z954 27),Z4528,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1811,Z5264,Z1811,Z1811⟩,⟨Z2677,(R Z6026 u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z411 1),Z3757,(R (R Z7252 u34 34) u98 98),(R u1 Z411 1)⟩,⟨(R Z1147 u88 88),Z4904,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u121 Z2109 121),Z5407,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2836,(R Z6438 u85 85),Z2836,Z2836⟩⟩,⟨⟨Z634,Z4107,(R (R (R Z7444 u34 34) u80 80) u98 98),Z634⟩,⟨(R u91 Z1389 91),Z5011,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2351 u38 38),Z5510,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2975 121),(R Z6766 u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z765,Z4296,(R Z7627 u85 85),Z765⟩,⟨Z1531,Z5116,Z1531,Z1531⟩,⟨(R u121 Z2529 121),Z5730,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3219,Z6929,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3493,(R (R Z7081 u80 80) u128 128),(R u65 Z129 65)⟩,⟨(R u24 Z1008 24),Z4604,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1890 101),Z5315,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2710 37),Z6114,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z486,Z3823,(R Z7303 u80 80),Z486⟩,⟨(R u24 Z1205 24),Z4930,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2211,Z5427,Z2211,Z2211⟩,⟨Z2859,(R (R Z6555 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨Z674,Z4148,(R Z7483 u80 80),Z674⟩,⟨(R u91 Z1422 91),Z5052,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2378,Z5541,Z2378,Z2378⟩,⟨Z3052,Z6795,Z3052,Z3052⟩⟩,⟨⟨Z790,Z4352,(R (R Z7737 u34 34) u98 98),Z790⟩,⟨Z1547,Z5147,Z1547,Z1547⟩,⟨Z2585,Z5752,Z2585,Z2585⟩,⟨Z3269,Z6957,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3326,(R (R Z6997 u34 34) u98 98),(R u1 Z18 1)⟩,⟨Z898,Z4410,Z7783,Z898⟩,⟨(R u91 Z1591 91),Z5194,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2641,Z5847,Z2641,Z2641⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3570,Z7163,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1095,Z4666,Z1095,Z1095⟩,⟨(R u37 Z1969 37),Z5341,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2784,(R (R Z6254 u34 34) u98 98),Z2784,Z2784⟩⟩,⟨⟨(R u27 Z531 27),Z3880,(R (R Z7360 u34 34) u98 98),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4963,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z5461,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2930 121),Z6666,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z696,Z4204,Z7552,Z696⟩,⟨(R Z1498 u85 85),Z5076,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2420,Z5605,Z2420,Z2420⟩,⟨(R u121 Z3149 121),Z6869,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,Z7028,(R u65 Z34 65)⟩,⟨Z927,Z4480,(R Z7848 u128 128),Z927⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5228,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2658,Z5872,Z2658,Z2658⟩⟩,⟨⟨Z326,Z3661,(R (R Z7201 u80 80) u128 128),Z326⟩,⟨(R u24 Z1111 24),Z4708,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 Z2045 104),Z5388,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨Z2806,(R Z6350 u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u44 Z583 44),Z4068,(R (R (R Z7401 u34 34) u80 80) u98 98),(R u44 Z583 44)⟩,⟨Z1358,Z4993,Z1358,Z1358⟩,⟨(R u101 Z2313 101),Z5492,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2946,(R Z6735 u85 85),Z2946,Z2946⟩⟩,⟨⟨Z724,Z4258,(R (R (R Z7593 u34 34) u85 85) u98 98),Z724⟩,⟨Z1514,Z5098,Z1514,Z1514⟩,⟨Z2445,Z5691,Z2445,Z2445⟩,⟨Z3193,Z6912,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3449,Z7057,(R u1 Z89 1)⟩,⟨(R u91 Z971 91),Z4538,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1815 u100 100),Z5288,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2684,Z6046,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z443 65),Z3780,(R (R (R Z7256 u34 34) u98 98) u128 128),(R u65 Z443 65)⟩,⟨(R u24 Z1158 24),Z4908,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2150,Z5411,Z2150,Z2150⟩,⟨Z2841,Z6518,Z2841,Z2841⟩⟩,⟨⟨Z643,Z4116,(R (R (R Z7450 u34 34) u80 80) u98 98),Z643⟩,⟨(R u91 Z1393 91),Z5026,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2358,Z5525,Z2358,Z2358⟩,⟨(R u121 Z2979 121),Z6774,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4308,(R (R Z7691 u34 34) u98 98),(R Z771 u80 80)⟩,⟨Z1535,Z5131,Z1535,Z1535⟩,⟨Z2554,Z5736,Z2554,Z2554⟩,⟨Z3237,(R Z6935 u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3517,Z7090,(R u36 Z157 36)⟩,⟨Z1025,Z4616,Z1025,Z1025⟩,⟨(R u101 Z1894 101),Z5321,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2734 101),(R (R Z6132 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z497,Z3835,Z7317,Z497⟩,⟨(R u24 Z1212 24),Z4940,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2220 u108 108),Z5431,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2864,(R (R Z6563 u34 34) u98 98),Z2864,Z2864⟩⟩,⟨⟨Z678,Z4160,(R (R (R Z7491 u34 34) u85 85) u98 98),Z678⟩,⟨(R u91 Z1426 91),Z5056,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2382,Z5569,Z2382,Z2382⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z6807 u85 85),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R Z799 u8 8),Z4364,(R (R Z7754 u34 34) u98 98),(R Z799 u8 8)⟩,⟨Z1551,Z5172,Z1551,Z1551⟩,⟨(R Z2591 u98 98),Z5798,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3273,(R Z6962 u85 85),Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,Z7003,(R u65 Z22 65)⟩,⟨Z906,Z4420,Z7787,Z906⟩,⟨(R u91 Z1598 91),Z5201,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2646,Z5851,Z2646,Z2646⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3577,Z7183,(R (R Z271 u8 8) u38 38)⟩,⟨(R u24 Z1099 24),Z4676,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u37 Z1973 37),Z5358,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2792,Z6278,Z2792,Z2792⟩⟩,⟨⟨(R u91 Z548 91),Z3885,(R Z7369 u128 128),(R u91 Z548 91)⟩,⟨Z1329,Z4968,Z1329,Z1329⟩,⟨(R u44 (R u36 Z2241 36) 44),Z5474,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2934 121),Z6682,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z705,Z4220,Z7558,Z705⟩,⟨Z1502,Z5082,Z1502,Z1502⟩,⟨Z2429,Z5636,Z2429,Z2429⟩,⟨Z3160,Z6876,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3388,Z7032,(R u1 Z38 1)⟩,⟨Z931,Z4500,Z931,Z931⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5235,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2662,(R Z5978 u85 85),Z2662,Z2662⟩⟩,⟨⟨(R u72 Z335 72),Z3742,(R Z7218 u85 85),(R u72 Z335 72)⟩,⟨Z1138,Z4716,Z1138,Z1138⟩,⟨(R u104 (R u72 Z2053 72) 104),Z5399,(R u104 (R u72 Z2053 72) 104),(R u104 (R u72 Z2053 72) 104)⟩,⟨Z2824,Z6394,Z2824,Z2824⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4078,(R (R Z7417 u80 80) u85 85),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1380 91),Z4999,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),Z5501,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2951 57),Z6743,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z732,Z4270,(R Z7599 u85 85),Z732⟩,⟨Z1519,Z5103,Z1519,Z1519⟩,⟨(R u44 Z2454 44),Z5705,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3203,(R Z6916 u128 128),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3465,(R Z7067 u128 128),(R u1 Z101 1)⟩,⟨(R u91 Z980 91),Z4546,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u36 Z1828 36),Z5297,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2694 u100 100),(R (R Z6062 u34 34) u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z462,Z3789,Z7280,Z462⟩,⟨Z1194,Z4914,Z1194,Z1194⟩,⟨(R Z2166 u108 108),Z5415,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2850,(R (R Z6535 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨Z665,Z4126,(R Z7457 u80 80),Z665⟩,⟨(R u27 Z1397 27),Z5032,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2367,Z5533,Z2367,Z2367⟩,⟨Z2998,(R Z6782 u80 80),Z2998,Z2998⟩⟩,⟨⟨(R Z775 u80 80),Z4320,(R (R Z7695 u34 34) u98 98),(R Z775 u80 80)⟩,⟨Z1539,Z5136,Z1539,Z1539⟩,⟨(R Z2565 u34 34),Z5743,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨(R Z3258 u128 128),(R Z6942 u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3524,(R Z7104 u85 85),(R u72 Z173 72)⟩,⟨Z1035,Z4628,Z1035,Z1035⟩,⟨(R u101 Z1898 101),Z5326,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2753,Z6154,Z2753,Z2753⟩⟩,⟨⟨Z501,Z3860,(R Z7329 u85 85),Z501⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4949,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u44 (R u36 Z2225 36) 44),Z5441,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u24 Z2874 24),(R (R (R Z6567 u34 34) u98 98) u128 128),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z682,Z4168,(R Z7499 u85 85),Z682⟩,⟨(R u91 Z1430 91),Z5060,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2401,Z5579,Z2401,Z2401⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z6816 u85 85),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R Z803 u8 8),Z4378,(R (R (R Z7758 u34 34) u98 98) u128 128),(R Z803 u8 8)⟩,⟨(R u27 Z1560 27),Z5177,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2600,Z5805,Z2600,Z2600⟩,⟨Z3277,(R Z6968 u85 85),Z3277,Z3277⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3282,Z6986,(R u1 Z6 1)⟩,⟨(R u65 Z866 65),Z4394,(R (R Z7763 u34 34) u98 98),(R u65 Z866 65)⟩,⟨(R u27 Z1571 27),Z5187,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2623,Z5819,Z2623,Z2623⟩⟩,⟨⟨(R Z191 u100 100),Z3548,(R (R Z7132 u34 34) u98 98),(R Z191 u100 100)⟩,⟨(R Z1041 u88 88),Z4644,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1904 101),Z5334,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2771,Z6190,Z2771,Z2771⟩⟩,⟨⟨Z507,Z3868,Z7349,Z507⟩,⟨(R u24 (R Z1227 u8 8) 24),Z4954,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u44 Z2230 44),Z5451,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u104 Z2897 104),Z6590,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z687,Z4182,(R (R Z7525 u34 34) u98 98),Z687⟩,⟨Z1470,Z5066,Z1470,Z1470⟩,⟨Z2411,Z5591,Z2411,Z2411⟩,⟨(R u121 Z3132 121),(R (R Z6839 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3357,(R Z7008 u128 128),(R u65 Z27 65)⟩,⟨Z918,Z4448,Z7833,Z918⟩,⟨Z1622,Z5211,Z1622,Z1622⟩,⟨Z2651,Z5858,Z2651,Z2651⟩⟩,⟨⟨(R u72 Z289 72),Z3596,(R Z7191 u80 80),(R u72 Z289 72)⟩,⟨Z1104,Z4686,Z1104,Z1104⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5367,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2799,(R (R (R Z6310 u34 34) u80 80) u98 98),Z2799,Z2799⟩⟩,⟨⟨(R u91 Z558 91),Z4051,(R Z7387 u128 128),(R u91 Z558 91)⟩,⟨Z1347,Z4977,Z1347,Z1347⟩,⟨(R u37 Z2278 37),Z5481,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2939 121),Z6704,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z716,Z4234,(R Z7579 u85 85),Z716⟩,⟨Z1507,Z5087,Z1507,Z1507⟩,⟨Z2434,Z5659,Z2434,Z2434⟩,⟨Z3179,(R (R Z6891 u34 34) u98 98),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3417,Z7037,(R u65 Z63 65)⟩,⟨Z936,Z4520,Z936,Z936⟩,⟨(R u36 Z1771 36),Z5255,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2667 36),Z6016,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3750,Z7246,(R u104 (R u72 Z392 72) 104)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4728,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u121 Z2100 121),Z5404,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2831,(R Z6414 u85 85),Z2831,Z2831⟩⟩,⟨⟨Z621,Z4098,(R Z7438 u80 80),Z621⟩,⟨(R u91 Z1385 91),Z5008,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2345,Z5507,Z2345,Z2345⟩,⟨(R u57 Z2956 57),Z6760,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z761,Z4290,(R Z7623 u85 85),Z761⟩,⟨Z1528,Z5111,Z1528,Z1528⟩,⟨(R u121 Z2519 121),Z5724,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3208 u128 128),Z6926,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3473,(R Z7076 u80 80),(R u65 Z125 65)⟩,⟨(R u24 Z1001 24),Z4596,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1885 37),Z5312,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2699 u100 100),Z6094,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z480,Z3817,(R Z7296 u80 80),Z480⟩,⟨(R Z1199 u88 88),Z4925,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2175 44),Z5420,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2856,(R (R Z6550 u34 34) u98 98),Z2856,Z2856⟩⟩,⟨⟨Z671,Z4140,(R Z7477 u80 80),Z671⟩,⟨(R u27 Z1403 27),Z5041,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2374,Z5538,Z2374,Z2374⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6790 u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z784,Z4344,Z7728,Z784⟩,⟨Z1544,Z5144,Z1544,Z1544⟩,⟨Z2578,Z5749,Z2578,Z2578⟩,⟨Z3266,Z6953,Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3288,(R (R Z6992 u34 34) u98 98),(R u1 Z15 1)⟩,⟨Z892,Z4404,(R (R (R Z7767 u34 34) u98 98) u128 128),Z892⟩,⟨(R u91 Z1585 91),Z5191,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2630,Z5839,Z2630,Z2630⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3564,(R (R (R Z7136 u34 34) u98 98) u128 128),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1066,Z4656,Z1066,Z1066⟩,⟨(R u101 Z1939 101),Z5338,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2779 u38 38),(R Z6230 u128 128),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z511,Z3876,(R (R Z7357 u34 34) u98 98),Z511⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4959,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z5456,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u57 Z2923 57),Z6654,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z691,Z4194,(R (R Z7529 u34 34) u98 98),Z691⟩,⟨(R Z1494 u85 85),Z5072,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2416,Z5599,Z2416,Z2416⟩,⟨(R u121 Z3142 121),(R (R Z6845 u34 34) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3376,Z7025,(R u65 Z31 65)⟩,⟨Z923,Z4464,Z7840,Z923⟩,⟨(R (R Z1653 u80 80) u88 88),Z5221,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u36 Z2655 36),Z5869,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R Z322 u8 8),Z3615,(R Z7198 u80 80),(R Z322 u8 8)⟩,⟨(R u24 Z1108 24),Z4696,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1998 101),Z5371,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2803,(R Z6334 u80 80),Z2803,Z2803⟩⟩,⟨⟨Z576,Z4064,Z7395,Z576⟩,⟨Z1355,Z4982,Z1355,Z1355⟩,⟨(R u101 Z2307 101),Z5489,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2943 121),Z6732,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z720 u80 80),Z4250,(R (R (R Z7588 u34 34) u85 85) u98 98),(R Z720 u80 80)⟩,⟨Z1511,Z5091,Z1511,Z1511⟩,⟨Z2439,Z5680,Z2439,Z2439⟩,⟨Z3183,Z6906,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3445,(R Z7053 u80 80),(R u65 Z69 65)⟩,⟨(R u91 Z964 91),Z4530,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1812 u100 100),Z5265,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2678,Z6030,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R (R Z7253 u34 34) u98 98),(R u65 Z434 65)⟩,⟨Z1148,Z4905,Z1148,Z1148⟩,⟨Z2112,Z5408,Z2112,Z2112⟩,⟨Z2837,(R Z6442 u85 85),Z2837,Z2837⟩⟩,⟨⟨Z639,Z4108,(R (R (R Z7447 u34 34) u80 80) u98 98),Z639⟩,⟨(R u91 Z1390 91),Z5021,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2353 u38 38),Z5518,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2976 121),Z6768,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z766,Z4298,(R Z7630 u85 85),Z766⟩,⟨Z1532,Z5125,Z1532,Z1532⟩,⟨(R u121 Z2532 121),Z5733,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3232,Z6930,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R Z7082 u85 85),(R u65 Z130 65)⟩,⟨Z1013,Z4608,Z1013,Z1013⟩,⟨(R u101 Z1891 101),Z5316,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2716 37),(R Z6118 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z488,Z3824,(R Z7304 u80 80),Z488⟩,⟨(R u24 Z1206 24),Z4933,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2214,Z5428,Z2214,Z2214⟩,⟨Z2860,(R (R Z6556 u34 34) u98 98),Z2860,Z2860⟩⟩,⟨⟨Z675,Z4154,(R Z7484 u80 80),Z675⟩,⟨(R u91 Z1423 91),Z5053,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2379,Z5552,Z2379,Z2379⟩,⟨(R u44 Z3069 44),(R (R Z6796 u34 34) u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z793,Z4354,(R (R Z7738 u34 34) u98 98),Z793⟩,⟨Z1548,Z5159,Z1548,Z1548⟩,⟨(R Z2588 u98 98),Z5789,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3270,(R Z6958 u128 128),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3327,(R (R Z6998 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z901,Z4412,Z7784,Z901⟩,⟨(R u91 Z1592 91),Z5195,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2642,Z5848,Z2642,Z2642⟩⟩,⟨⟨Z247,Z3572,(R Z7173 u80 80),Z247⟩,⟨(R u24 Z1096 24),Z4668,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u37 Z1970 37),Z5348,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2786,(R (R Z6256 u34 34) u98 98),Z2786,Z2786⟩⟩,⟨⟨(R u91 Z541 91),Z3881,(R (R (R Z7361 u34 34) u98 98) u128 128),(R u91 Z541 91)⟩,⟨Z1307,Z4964,Z1307,Z1307⟩,⟨(R u44 (R u36 Z2238 36) 44),Z5462,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2931 121),(R Z6670 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z702,Z4210,Z7554,Z702⟩,⟨(R Z1499 u85 85),Z5077,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2421,Z5606,Z2421,Z2421⟩,⟨(R u121 Z3150 121),Z6870,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨Z35,Z3384,Z7029,Z35⟩,⟨Z928,Z4486,(R Z7852 u128 128),Z928⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5229,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u36 Z2659 36),Z5958,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R u72 Z331 72),Z3663,(R (R Z7205 u34 34) u98 98),(R u72 Z331 72)⟩,⟨Z1112,Z4710,Z1112,Z1112⟩,⟨(R u104 (R u72 Z2046 72) 104),Z5389,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨Z2811,(R (R Z6362 u34 34) u98 98),Z2811,Z2811⟩⟩,⟨⟨Z593,Z4072,(R Z7408 u80 80),Z593⟩,⟨(R u27 Z1377 27),Z4994,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),Z5493,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2947 57),Z6737,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z726,Z4260,(R (R (R Z7594 u34 34) u85 85) u98 98),Z726⟩,⟨Z1515,Z5099,Z1515,Z1515⟩,⟨(R u44 Z2447 44),Z5699,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3194,Z6913,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3454,(R (R Z7058 u34 34) u98 98),(R u1 Z90 1)⟩,⟨(R u91 Z973 91),Z4540,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1817,Z5294,Z1817,Z1817⟩,⟨Z2686,(R Z6050 u85 85),Z2686,Z2686⟩⟩,⟨⟨(R u65 Z450 65),Z3783,Z7263,(R u65 Z450 65)⟩,⟨Z1160,Z4909,Z1160,Z1160⟩,⟨Z2162,Z5412,Z2162,Z2162⟩,⟨Z2843,Z6526,Z2843,Z2843⟩⟩,⟨⟨Z644,Z4120,(R (R (R Z7451 u34 34) u80 80) u98 98),Z644⟩,⟨Z1394,Z5027,Z1394,Z1394⟩,⟨Z2359,Z5527,Z2359,Z2359⟩,⟨(R u121 Z2980 121),Z6776,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4312,(R (R Z7692 u34 34) u98 98),(R Z772 u80 80)⟩,⟨Z1536,Z5133,Z1536,Z1536⟩,⟨(R Z2562 u34 34),Z5737,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3251,(R (R (R Z6936 u34 34) u80 80) u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3519,Z7092,(R u36 Z161 36)⟩,⟨Z1029,Z4620,Z1029,Z1029⟩,⟨(R u101 Z1895 101),Z5323,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2738 101),Z6134,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z498,Z3854,Z7318,Z498⟩,⟨(R u24 Z1214 24),Z4941,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R Z2221 u108 108),Z5432,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u24 Z2866 24),(R (R Z6564 u34 34) u98 98),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z679,Z4162,(R Z7495 u85 85),Z679⟩,⟨(R u91 Z1427 91),Z5057,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2388,Z5572,Z2388,Z2388⟩,⟨(R Z3100 u128 128),(R (R (R Z6808 u34 34) u85 85) u98 98),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z800,Z4368,(R (R Z7755 u34 34) u98 98),Z800⟩,⟨Z1552,Z5174,Z1552,Z1552⟩,⟨(R Z2592 u98 98),Z5799,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3274,(R Z6965 u85 85),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,Z7004,(R u65 Z23 65)⟩,⟨Z910,Z4424,Z7788,Z910⟩,⟨Z1606,Z5202,Z1606,Z1606⟩,⟨Z2647,Z5852,Z2647,Z2647⟩⟩,⟨⟨(R Z272 u38 38),Z3579,Z7184,(R Z272 u38 38)⟩,⟨Z1100,Z4678,Z1100,Z1100⟩,⟨(R u37 Z1974 37),Z5361,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2793,Z6282,Z2793,Z2793⟩⟩,⟨⟨(R u91 Z550 91),Z3886,Z7383,(R u91 Z550 91)⟩,⟨Z1330,Z4970,Z1330,Z1330⟩,⟨(R u44 Z2242 44),Z5475,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2935 121),Z6690,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z706,Z4222,Z7559,Z706⟩,⟨Z1503,Z5083,Z1503,Z1503⟩,⟨Z2430,Z5647,Z2430,Z2430⟩,⟨Z3172,Z6881,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3390,(R Z7033 u128 128),(R u1 Z40 1)⟩,⟨Z932,Z4502,Z932,Z932⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5236,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u36 Z2663 36),(R (R Z5990 u34 34) u98 98),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨Z352,Z3743,(R Z7221 u85 85),Z352⟩,⟨Z1139,Z4720,Z1139,Z1139⟩,⟨(R u104 (R u72 Z2057 72) 104),Z5400,(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨Z2827,(R Z6398 u128 128),Z2827,Z2827⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4080,(R (R Z7418 u80 80) u85 85),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1381 91),Z5000,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2325,Z5503,Z2325,Z2325⟩,⟨(R u57 Z2952 57),Z6748,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z733,Z4272,(R Z7602 u85 85),Z733⟩,⟨Z1521,Z5104,Z1521,Z1521⟩,⟨(R u104 Z2463 104),Z5718,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3204,(R Z6917 u80 80),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3469,(R Z7068 u80 80),(R u65 Z115 65)⟩,⟨(R u91 Z982 91),Z4548,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5305,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2695,(R (R Z6064 u34 34) u98 98),Z2695,Z2695⟩⟩,⟨⟨Z471,Z3810,Z7281,Z471⟩,⟨(R (R Z1195 u85 85) u88 88),Z4917,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5416,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2852,(R (R Z6536 u34 34) u98 98),Z2852,Z2852⟩⟩,⟨⟨Z666,Z4128,(R Z7458 u80 80),Z666⟩,⟨(R u27 Z1398 27),Z5033,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2368,Z5534,Z2368,Z2368⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z6783 u34 34) u80 80) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z778,Z4324,(R (R (R Z7696 u34 34) u98 98) u128 128),Z778⟩,⟨Z1540,Z5139,Z1540,Z1540⟩,⟨(R Z2567 u34 34),Z5745,(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨(R Z3259 u128 128),(R Z6943 u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨Z175,Z3525,(R (R Z7118 u34 34) u98 98),Z175⟩,⟨(R Z1036 u88 88),Z4632,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1899 101),Z5327,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2758,Z6158,Z2758,Z2758⟩⟩,⟨⟨Z502,Z3861,(R Z7330 u85 85),Z502⟩,⟨(R u24 Z1223 24),Z4950,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u44 Z2226 44),Z5442,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u24 Z2877 24),(R (R (R Z6568 u34 34) u98 98) u128 128),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z683,Z4174,(R (R Z7512 u34 34) u98 98),Z683⟩,⟨Z1446,Z5061,Z1446,Z1446⟩,⟨Z2404,Z5581,Z2404,Z2404⟩,⟨Z3105,(R (R Z6829 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z830,Z4380,(R (R Z7759 u34 34) u98 98),Z830⟩,⟨(R u27 Z1564 27),Z5179,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2616,Z5811,Z2616,Z2616⟩,⟨Z3278,(R Z6969 u85 85),Z3278,Z3278⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3283,Z6988,(R u1 Z9 1)⟩,⟨(R u65 Z872 65),Z4396,(R (R Z7764 u34 34) u98 98),(R u65 Z872 65)⟩,⟨(R u27 Z1572 27),Z5188,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2624,Z5820,Z2624,Z2624⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3550,(R (R Z7133 u34 34) u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1044,Z4646,Z1044,Z1044⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5335,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R Z2776 u38 38),(R (R Z6194 u34 34) u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z508,Z3873,(R Z7352 u128 128),Z508⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4955,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z5452,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R (R Z2907 u88 88) u128 128),Z6594,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨Z688,Z4184,(R (R Z7526 u34 34) u98 98),Z688⟩,⟨Z1476,Z5069,Z1476,Z1476⟩,⟨Z2412,Z5593,Z2412,Z2412⟩,⟨(R u121 Z3136 121),(R (R Z6842 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3372,Z7022,(R u65 Z28 65)⟩,⟨Z920,Z4452,Z7835,Z920⟩,⟨(R u24 Z1623 24),Z5213,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2652,Z5863,Z2652,Z2652⟩⟩,⟨⟨Z298,Z3598,(R (R (R Z7192 u34 34) u80 80) u98 98),Z298⟩,⟨Z1105,Z4688,Z1105,Z1105⟩,⟨(R u101 Z1995 101),Z5368,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2800,(R (R (R Z6312 u34 34) u80 80) u98 98),Z2800,Z2800⟩⟩,⟨⟨Z560,Z4052,Z7388,Z560⟩,⟨Z1350,Z4978,Z1350,Z1350⟩,⟨(R u37 Z2285 37),Z5485,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2940 121),(R Z6706 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z717,Z4238,(R Z7584 u85 85),Z717⟩,⟨Z1508,Z5088,Z1508,Z1508⟩,⟨Z2435,Z5660,Z2435,Z2435⟩,⟨Z3180,Z6901,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3420,(R Z7038 u80 80),(R u65 Z64 65)⟩,⟨(R u27 Z941 27),Z4524,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u36 Z1773 36),Z5260,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2674,Z6018,Z2674,Z2674⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3754,(R (R Z7248 u34 34) u98 98),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4730,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),Z5405,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2833,(R Z6426 u85 85),Z2833,Z2833⟩⟩,⟨⟨Z628,Z4100,(R Z7440 u80 80),Z628⟩,⟨(R u91 Z1387 91),Z5009,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2348,Z5508,Z2348,Z2348⟩,⟨(R u121 Z2973 121),Z6761,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z763,Z4292,(R Z7624 u85 85),Z763⟩,⟨Z1529,Z5112,Z1529,Z1529⟩,⟨(R u121 Z2523 121),Z5725,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3210 u128 128),Z6927,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3475,(R Z7078 u80 80),(R u65 Z126 65)⟩,⟨(R u24 Z1002 24),Z4598,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5313,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2700,(R Z6098 u128 128),Z2700,Z2700⟩⟩,⟨⟨Z481,Z3818,(R (R (R Z7297 u34 34) u80 80) u98 98),Z481⟩,⟨(R u24 Z1202 24),Z4926,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2181,Z5424,Z2181,Z2181⟩,⟨Z2857,(R (R Z6553 u34 34) u98 98),Z2857,Z2857⟩⟩,⟨⟨Z672,Z4144,(R Z7480 u80 80),Z672⟩,⟨(R u27 Z1404 27),Z5043,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2376,Z5539,Z2376,Z2376⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6792 u80 80) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z787,Z4346,(R (R Z7735 u34 34) u98 98),Z787⟩,⟨Z1545,Z5145,Z1545,Z1545⟩,⟨Z2580,Z5750,Z2580,Z2580⟩,⟨Z3267,Z6954,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3289,(R (R Z6995 u34 34) u98 98),(R u1 Z16 1)⟩,⟨Z894,Z4406,(R (R (R Z7768 u34 34) u98 98) u128 128),Z894⟩,⟨(R u91 Z1586 91),Z5192,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,Z5841,Z2632,Z2632⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3566,Z7140,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1067,Z4660,Z1067,Z1067⟩,⟨(R u101 Z1940 101),Z5339,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2781,(R Z6242 u85 85),Z2781,Z2781⟩⟩,⟨⟨Z512,Z3877,(R (R Z7358 u34 34) u98 98),Z512⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4960,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2235 44),Z5457,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2925 57),Z6658,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z694,Z4198,(R (R (R Z7530 u34 34) u98 98) u128 128),Z694⟩,⟨(R Z1495 u85 85),Z5073,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2417,Z5601,Z2417,Z2417⟩,⟨(R u121 Z3143 121),(R (R Z6846 u34 34) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3378,(R Z7026 u128 128),(R u65 Z32 65)⟩,⟨Z924,Z4468,(R Z7842 u128 128),Z924⟩,⟨(R (R Z1654 u88 88) u128 128),Z5224,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2656,Z5870,Z2656,Z2656⟩⟩,⟨⟨(R Z323 u8 8),Z3616,(R Z7199 u80 80),(R Z323 u8 8)⟩,⟨(R u24 Z1109 24),Z4700,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z1999 101),Z5372,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2804,(R Z6336 u80 80),Z2804,Z2804⟩⟩,⟨⟨(R u44 Z578 44),Z4066,(R Z7397 u128 128),(R u44 Z578 44)⟩,⟨Z1356,Z4987,Z1356,Z1356⟩,⟨(R u101 Z2310 101),Z5490,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2944 121),(R Z6733 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4254,(R (R (R Z7591 u34 34) u85 85) u98 98),(R Z721 u80 80)⟩,⟨Z1512,Z5093,Z1512,Z1512⟩,⟨(R u44 Z2441 44),Z5684,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3184,(R (R Z6907 u34 34) u98 98),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3446,Z7054,(R Z87 u98 98)⟩,⟨(R u91 Z967 91),Z4532,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1813 u100 100),Z5267,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2680,Z6038,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z437 65),Z3775,(R (R Z7254 u34 34) u98 98),(R u65 Z437 65)⟩,⟨(R u24 Z1151 24),Z4906,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2117,Z5409,Z2117,Z2117⟩,⟨Z2839,(R (R Z6446 u85 85) u128 128),Z2839,Z2839⟩⟩,⟨⟨Z640,Z4110,(R (R (R Z7448 u34 34) u80 80) u98 98),Z640⟩,⟨(R u91 Z1391 91),Z5022,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2355 u38 38),Z5519,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2977 121),(R (R Z6769 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z768,Z4300,(R (R Z7632 u85 85) u128 128),Z768⟩,⟨Z1533,Z5126,Z1533,Z1533⟩,⟨Z2537,Z5734,Z2537,Z2537⟩,⟨Z3233,(R Z6932 u80 80),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z139,Z3512,Z7084,Z139⟩,⟨Z1018,Z4612,Z1018,Z1018⟩,⟨(R u101 Z1892 101),Z5318,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2729 101),Z6126,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z489,Z3825,(R Z7307 u85 85),Z489⟩,⟨(R u24 Z1208 24),Z4935,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2217 u108 108),Z5429,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2861,(R (R Z6558 u34 34) u98 98),Z2861,Z2861⟩⟩,⟨⟨Z676,Z4156,(R (R Z7485 u80 80) u128 128),Z676⟩,⟨(R u91 Z1424 91),Z5054,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2380,Z5555,Z2380,Z2380⟩,⟨Z3074,Z6797,Z3074,Z3074⟩⟩,⟨⟨Z796,Z4356,(R (R Z7739 u34 34) u98 98),Z796⟩,⟨Z1549,Z5165,Z1549,Z1549⟩,⟨Z2589,Z5793,Z2589,Z2589⟩,⟨Z3271,(R Z6960 u85 85),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3331,(R (R Z6999 u34 34) u98 98),(R u65 Z20 65)⟩,⟨Z903,Z4416,Z7785,Z903⟩,⟨(R u91 Z1596 91),Z5196,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2644,Z5849,Z2644,Z2644⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3574,(R (R Z7178 u34 34) u98 98),(R (R Z269 u8 8) u38 38)⟩,⟨(R u24 Z1097 24),Z4670,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u37 Z1971 37),Z5350,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2788,Z6258,Z2788,Z2788⟩⟩,⟨⟨(R u91 Z544 91),Z3882,Z7364,(R u91 Z544 91)⟩,⟨Z1324,Z4965,Z1324,Z1324⟩,⟨(R u44 Z2239 44),Z5463,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2932 121),Z6674,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z703,Z4212,Z7555,Z703⟩,⟨Z1500,Z5079,Z1500,Z1500⟩,⟨Z2424,Z5607,Z2424,Z2424⟩,⟨Z3155,Z6872,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,(R Z7030 u128 128),(R u1 Z36 1)⟩,⟨Z929,Z4488,Z929,Z929⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5231,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2660,(R Z5970 u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u72 Z332 72),Z3670,Z7213,(R u72 Z332 72)⟩,⟨Z1114,Z4712,Z1114,Z1114⟩,⟨(R u104 (R u72 Z2047 72) 104),Z5397,(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨Z2813,(R (R Z6364 u34 34) u98 98),Z2813,Z2813⟩⟩,⟨⟨Z605,Z4074,(R Z7409 u80 80),Z605⟩,⟨(R u91 Z1378 91),Z4995,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),Z5497,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2949 57),(R (R Z6738 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z728,Z4264,(R (R (R Z7595 u34 34) u85 85) u98 98),Z728⟩,⟨Z1517,Z5100,Z1517,Z1517⟩,⟨(R u44 Z2448 44),Z5703,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3201,Z6914,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3456,Z7062,(R u1 Z91 1)⟩,⟨(R u91 Z977 91),Z4542,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5295,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2688,(R Z6052 u85 85),Z2688,Z2688⟩⟩,⟨⟨Z455,Z3784,(R Z7264 u128 128),Z455⟩,⟨Z1164,Z4910,Z1164,Z1164⟩,⟨(R (R Z2164 u98 98) u108 108),Z5413,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2845,(R (R Z6533 u34 34) u98 98),Z2845,Z2845⟩⟩,⟨⟨Z647,Z4122,(R (R (R (R Z7452 u34 34) u80 80) u98 98) u128 128),Z647⟩,⟨(R u27 Z1395 27),Z5028,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2361,Z5529,Z2361,Z2361⟩,⟨(R u121 Z2981 121),Z6777,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4314,(R (R Z7693 u34 34) u98 98),(R Z773 u80 80)⟩,⟨Z1537,Z5134,Z1537,Z1537⟩,⟨Z2563,Z5739,Z2563,Z2563⟩,⟨Z3252,(R Z6940 u80 80),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3521,(R (R (R Z7097 u34 34) u85 85) u98 98),(R Z162 u8 8)⟩,⟨Z1030,Z4622,Z1030,Z1030⟩,⟨(R u101 Z1896 101),Z5324,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2740 101),Z6146,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z499,Z3858,(R (R (R Z7322 u34 34) u85 85) u98 98),Z499⟩,⟨(R u24 Z1216 24),Z4943,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2222,Z5434,Z2222,Z2222⟩,⟨(R u24 Z2868 24),(R (R (R Z6565 u34 34) u98 98) u128 128),(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨Z680,Z4164,(R Z7496 u85 85),Z680⟩,⟨(R u91 Z1428 91),Z5058,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2389,Z5574,Z2389,Z2389⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6813 u85 85),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R Z801 u8 8),Z4372,(R (R Z7756 u34 34) u98 98),(R Z801 u8 8)⟩,⟨(R u27 Z1554 27),Z5175,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2593 u98 98),Z5800,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3275,(R Z6966 u85 85),Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,Z7005,(R u65 Z24 65)⟩,⟨Z911,Z4428,(R Z7790 u128 128),Z911⟩,⟨(R u24 Z1614 24),Z5204,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2648,Z5853,Z2648,Z2648⟩⟩,⟨⟨(R u72 Z284 72),Z3589,Z7186,(R u72 Z284 72)⟩,⟨Z1101,Z4680,Z1101,Z1101⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5364,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2794,Z6288,Z2794,Z2794⟩⟩,⟨⟨(R u91 Z554 91),Z3888,Z7384,(R u91 Z554 91)⟩,⟨Z1331,Z4972,Z1331,Z1331⟩,⟨(R u44 (R u36 Z2243 36) 44),Z5478,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2936 121),Z6694,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z707,Z4226,Z7564,Z707⟩,⟨Z1504,Z5084,Z1504,Z1504⟩,⟨Z2431,Z5648,Z2431,Z2431⟩,⟨Z3173,(R Z6883 u128 128),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3412,Z7034,(R u1 Z41 1)⟩,⟨Z933,Z4504,Z933,Z933⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5247,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u36 Z2664 36),(R (R Z5992 u34 34) u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u72 Z380 72),Z3746,(R Z7225 u85 85),(R u72 Z380 72)⟩,⟨Z1140,Z4722,Z1140,Z1140⟩,⟨(R u104 (R Z2058 u100 100) 104),Z5401,(R u104 (R Z2058 u100 100) 104),(R u104 (R Z2058 u100 100) 104)⟩,⟨Z2828,(R Z6406 u85 85),Z2828,Z2828⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4086,(R (R Z7419 u80 80) u85 85),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1382 91),Z5003,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2329,Z5504,Z2329,Z2329⟩,⟨(R u57 Z2953 57),Z6750,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z739,Z4280,(R Z7618 u85 85),Z739⟩,⟨Z1524,Z5106,Z1524,Z1524⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z5721,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨(R Z3205 u128 128),(R Z6919 u85 85),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3470,(R (R Z7069 u80 80) u85 85),(R u65 Z116 65)⟩,⟨Z985,Z4550,Z985,Z985⟩,⟨(R u37 Z1879 37),Z5307,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2696 u100 100),Z6082,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z472,Z3811,Z7285,Z472⟩,⟨(R (R Z1196 u85 85) u88 88),Z4921,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2168 u98 98),Z5417,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2853,(R (R Z6545 u34 34) u98 98),Z2853,Z2853⟩⟩,⟨⟨Z668,Z4132,(R Z7474 u80 80),Z668⟩,⟨(R u27 Z1399 27),Z5038,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2369,Z5535,Z2369,Z2369⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6787 u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z780,Z4326,Z7718,Z780⟩,⟨Z1541,Z5140,Z1541,Z1541⟩,⟨Z2568,Z5746,Z2568,Z2568⟩,⟨(R Z3260 u128 128),(R (R Z6945 u80 80) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3545,(R Z7127 u128 128),(R u72 Z178 72)⟩,⟨(R Z1037 u88 88),Z4634,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1901 101),Z5328,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2764,Z6162,Z2764,Z2764⟩⟩,⟨⟨Z504,Z3862,(R (R Z7331 u85 85) u128 128),Z504⟩,⟨(R u24 (R Z1224 u8 8) 24),Z4951,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u44 Z2227 44),Z5443,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2886,Z6578,Z2886,Z2886⟩⟩,⟨⟨Z684,Z4176,Z7516,Z684⟩,⟨Z1447,Z5062,Z1447,Z1447⟩,⟨Z2406,Z5582,Z2406,Z2406⟩,⟨(R u57 Z3106 57),Z6833,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u1 Z836 1),Z4386,(R (R Z7760 u34 34) u98 98),(R u1 Z836 1)⟩,⟨(R u27 Z1565 27),Z5180,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2618,Z5812,Z2618,Z2618⟩,⟨Z3279,(R (R Z6970 u85 85) u128 128),Z3279,Z3279⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40483 ok40483)
