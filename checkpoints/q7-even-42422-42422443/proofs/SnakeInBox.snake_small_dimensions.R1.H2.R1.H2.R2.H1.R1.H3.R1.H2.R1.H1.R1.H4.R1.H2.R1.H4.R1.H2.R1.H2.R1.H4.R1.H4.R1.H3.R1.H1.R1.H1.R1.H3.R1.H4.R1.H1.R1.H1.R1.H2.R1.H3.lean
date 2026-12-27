import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s28894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260687) (lf 57349) (lf 57349)) (node (lf 1008911880453079192) (lf 139652204838996) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819226783) (lf 8559919828922833928200) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777095) (lf 140753058660456) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 221195) (lf 3457381) (lf 221195) (lf 221195)) (node (lf 97318121824393) (lf 8264925057125391384604) (lf 97318121824393) (lf 97318121824393)) (node (lf 15906480269) (lf 8560027917512914272268) (lf 15906480269) (lf 15906480269)) (lf 139104127393965)) (node (node (lf 14429708439) (lf 1008893184392585246) (lf 14429708439) (lf 14429708439)) (node (lf 11745419407) (lf 8412580087702768582708) (lf 11745419407) (lf 11745419407)) (node (lf 8120868889) (lf 108861583835156) (lf 8120868889) (lf 8120868889)) (lf 8121131061)) (node (node (lf 121506572230797) (lf 94568469331996) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515577) (lf 12013748250) (lf 1515577) (lf 1515577)) (node (lf 9371954918371161129118) (lf 990879885126402080) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 115457138711704186634616894))) (node (node (node (lf 1335431) (lf 3277089) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 6346436649659320827928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197695649) (lf 8191093033839028895752) (lf 141300197695649) (lf 141300197695649)) (node (lf 860263) (lf 1071986461069115472) (lf 860263) (lf 860263))) (node (node (lf 9961593105864873598986) (lf 3449251) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8560118005452542083208) (lf 8265105201110486532124) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16040714383) (lf 990868890010124300) (lf 16040714383) (lf 16040714383)) (lf 1076488969238724782)) (node (node (lf 720660063086346376) (lf 1026927929101942830) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3288703017) (lf 806222407751811080) (lf 3288703017) (lf 3288703017)) (node (lf 14967070875) (lf 9445723839029763080212) (lf 14967070875) (lf 14967070875)) (lf 2089207)) (node (node (lf 52228882915351) (lf 105563719991326) (lf 52228882915351) (lf 52228882915351)) (node (lf 12416524441) (lf 891811143516471332) (lf 12416524441) (lf 12416524441)) (node (lf 6510321697) (lf 990882084149657636) (lf 6510321697) (lf 6510321697)) (lf 8658083965))) (node (node (node (lf 10000375941) (lf 3522869) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 6862900449926877265948) (lf 125905692565637) (lf 125905692565637)) (node (lf 963883583311200390) (lf 999873890375827464) (lf 963883583311200390) (lf 963883583311200390)) (lf 136904835915945)) (node (node (lf 7748434236364146507923) (lf 13087637548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941055082509) (lf 8264925063722461151272) (lf 26941055082509) (lf 26941055082509)) (node (lf 134155184283858) (lf 87970459942926) (lf 134155184283858) (lf 134155184283858)) (lf 7315726385)) (node (node (lf 120409073901723) (lf 954870336271843392) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482931) (lf 666609718650896396) (lf 1482931) (lf 1482931)) (node (lf 139103053766813) (lf 127553684439066) (lf 139103053766813) (lf 139103053766813)) (lf 8523833403)) (node (node (lf 122606218076303) (lf 98967589650476) (lf 122606218076303) (lf 122606218076303)) (node (lf 8389091381) (lf 14765416540) (lf 8389091381) (lf 8389091381)) (node (lf 6913040483) (lf 1062946276331094064) (lf 6913040483) (lf 6913040483)) (lf 141304359002337))) (node (node (node (lf 13355835527) (lf 3162443) (lf 13355835527) (lf 13355835527)) (node (lf 15503515811) (lf 9150341751067296202780) (lf 15503515811) (lf 15503515811)) (node (lf 647179) (lf 5903651734897633214476) (lf 647179) (lf 647179)) (lf 1941739)) (node (node (lf 117108257235077) (lf 954870333587488792) (lf 117108257235077) (lf 117108257235077)) (node (lf 130304007577741) (lf 9298023798844391161900) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798001593970114710) (lf 1044913185855504398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2007251)) (node (node (lf 6241361947) (lf 1117015865977405536) (lf 6241361947) (lf 6241361947)) (node (lf 93696104730989123072213014) (lf 1112518859728715788) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690001951) (lf 9445777885523826507802) (lf 53332690001951) (lf 53332690001951)) (lf 141304224768237)) (node (node (lf 10625756950164884652056) (lf 126455917625396) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11658900732827557789724) (lf 1112519963132674118) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 134706081112293) (lf 14898937936) (lf 134706081112293) (lf 134706081112293)) (lf 3227907)))) (node (node (node (node (lf 155655) (lf 3195157) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 136354475212896) (lf 11208532131) (lf 11208532131)) (node (lf 4362543153) (lf 8559928836122088685576) (lf 4362543153) (lf 4362543153)) (node (lf 131407143297191) (lf 990900775847329862) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1206988891270258698) (lf 3309933) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 97318121808009) (lf 7896017197248293535772) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465167) (lf 8117360102938608271372) (lf 5436465167) (lf 5436465167)) (lf 1135037413930401964)) (node (node (lf 18143619751945) (lf 1035935127954047016) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452239) (lf 9298023806540972556346) (lf 16040452239) (lf 16040452239)) (node (lf 991257) (lf 127553281785876) (lf 991257) (lf 991257)) (lf 16712114389)) (node (node (lf 121506572181645) (lf 105563585773596) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362543145) (lf 1044933530176258074) (lf 4362543145) (lf 4362543145)) (node (lf 6510338141) (lf 96768029491236) (lf 6510338141) (lf 6510338141)) (lf 141304358887647))) (node (node (node (lf 1597603) (lf 3227941) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 9150359763266782461976) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027620231119008) (lf 108860778528776) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121032805) (lf 9445777922907221852254) (lf 8121032805) (lf 8121032805))) (node (node (lf 113261375897743) (lf 3416479) (lf 113261375897743) (lf 113261375897743)) (node (lf 12550791341) (lf 9371954881531346681884) (lf 12550791341) (lf 12550791341)) (node (lf 14698586323) (lf 1071933684510752780) (lf 14698586323) (lf 14698586323)) (lf 7449976937)) (node (node (lf 828750302635262088) (lf 878307492533633076) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 97318524526761) (lf 12013600776) (lf 97318524526761) (lf 97318524526761)) (node (lf 1810525) (lf 8560009910810986151962) (lf 1810525) (lf 1810525)) (lf 8658034793)) (node (node (lf 88521357615255) (lf 136350046027806) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228341787) (lf 12013928496) (lf 4228341787) (lf 4228341787)) (node (lf 8657838161) (lf 8560289139485441769508) (lf 8657838161) (lf 8657838161)) (lf 8658083937))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 9150296715071022415900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 663623) (lf 639588118269378572) (lf 663623) (lf 663623)) (lf 128108541542568)) (node (node (lf 83417800140907063963435012) (lf 13087801408) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3020201997) (lf 8486529186987256873000) (lf 3020201997) (lf 3020201997)) (node (lf 1098999269653364884) (lf 792711605111881742) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8657903697)) (node (node (lf 981886983818403986) (lf 1035935129564659776) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1482805) (lf 806234502648332300) (lf 1482805) (lf 1482805)) (node (lf 123709890863261) (lf 891797393983979546) (lf 123709890863261) (lf 123709890863261)) (lf 16980598971)) (node (node (lf 7010483411371519295630) (lf 123156845821996) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362510381) (lf 15570108467) (lf 4362510381) (lf 4362510381)) (node (lf 15504007331) (lf 8781641067768174051376) (lf 15504007331) (lf 15504007331)) (lf 141304358772929))) (node (node (node (lf 1122313) (lf 3195229) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 7084324429206577840156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679555) (lf 8117261023746805940236) (lf 1679555) (lf 1679555)) (lf 1925347)) (node (node (lf 7822122132367603810436) (lf 1116999920173121560) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 61026184060943) (lf 9371909854331165917228) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167513) (lf 84672327663636) (lf 5839167513) (lf 5839167513)) (lf 2023603)) (node (node (lf 2214830093) (lf 1117018065000661092) (lf 2214830093) (lf 2214830093)) (node (lf 1515671) (lf 806241099852414990) (lf 1515671) (lf 1515671)) (node (lf 105784551419033653416149022) (lf 792721500716531744) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224719069)) (node (node (lf 106113677910173) (lf 123157785346106) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592303) (lf 129754385449040) (lf 4362592303) (lf 4362592303)) (node (lf 1099008067021611234) (lf 17180917840) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3211529)))) (node (node (node (node (lf 548883) (lf 3162395) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 136354743648356) (lf 15235080355) (lf 15235080355)) (node (lf 8657575969) (lf 7305604282303086018568) (lf 8657575969) (lf 8657575969)) (node (lf 9076870068535266164902) (lf 999920069864292432) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112160656171140) (lf 3457393) (lf 112160656171140) (lf 112160656171140)) (node (lf 128104447385737) (lf 9150422815860589019164) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449862223) (lf 9395896332) (lf 7449862223) (lf 7449862223)) (lf 8523735147)) (node (node (lf 88520954929301) (lf 878304193461829676) (lf 88520954929301) (lf 88520954929301)) (node (lf 1450033) (lf 9298276011418640646208) (lf 1450033) (lf 1450033)) (node (lf 8255168603) (lf 891794095449096212) (lf 8255168603) (lf 8255168603)) (lf 16980549813)) (node (node (lf 990879889489084556) (lf 125354795368476) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8120639513) (lf 16577200160) (lf 8120639513) (lf 8120639513)) (node (lf 6510338129) (lf 11006509092) (lf 6510338129) (lf 6510338129)) (lf 140204578824383))) (node (node (node (lf 1409359877) (lf 3424553) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436579) (lf 8265096191712208519192) (lf 125906229436579) (lf 125906229436579)) (node (lf 581699) (lf 127552476479496) (lf 581699) (lf 581699)) (lf 66527500738601)) (node (node (lf 5570207763) (lf 3441023) (lf 5570207763) (lf 5570207763)) (node (lf 12550791331) (lf 9298275991627431346204) (lf 12550791331) (lf 12550791331)) (node (lf 8043744303020015894674) (lf 9445723834631716569100) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8657952873)) (node (node (lf 85232590831888008332066826) (lf 1135014320561684532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864788446912544936) (lf 999897532694511624) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 68725718556701) (lf 8117360110635189665818) (lf 68725718556701) (lf 68725718556701)) (lf 1153058410315284712)) (node (node (lf 88521357582479) (lf 95668786282536) (lf 88521357582479) (lf 88521357582479)) (node (lf 16845856923) (lf 13288128563) (lf 16845856923) (lf 16845856923)) (node (lf 123710025212065) (lf 122057602613296) (lf 123710025212065) (lf 123710025212065)) (lf 70926889590849))) (node (node (node (lf 2617368583) (lf 3309885) (lf 2617368583) (lf 2617368583)) (node (lf 1368103) (lf 6420223628153316507676) (lf 1368103) (lf 1368103)) (node (lf 581641) (lf 6051198665889813790732) (lf 581641) (lf 581641)) (lf 1925227)) (node (node (lf 83418980840616371656237060) (lf 15033983072) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11879686309) (lf 6862999537914772619308) (lf 11879686309) (lf 11879686309)) (node (lf 122609976631495) (lf 9530114062) (lf 122609976631495) (lf 122609976631495)) (lf 13577380159482921549904)) (node (node (lf 18143888236557) (lf 963886881576763476) (lf 18143888236557) (lf 18143888236557)) (node (lf 101716973625493) (lf 1112497969007476748) (lf 101716973625493) (lf 101716973625493)) (node (lf 9298167940976811344076) (lf 999883785980477466) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 16846119099)) (node (node (lf 8191210140627843072142) (lf 139649520484396) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389140525) (lf 15839158380) (lf 8389140525) (lf 8389140525)) (node (lf 59930430971941) (lf 13288210502) (lf 59930430971941) (lf 59930430971941)) (lf 141303956119745))) (node (node (node (lf 756688309476966532) (lf 3162463) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26940786647049) (lf 8412490002516081475612) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794255) (lf 9445426597056309575692) (lf 1794255) (lf 1794255)) (lf 8389501029)) (node (node (lf 7822230220957885309060) (lf 954870333855924252) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819243183) (lf 8486529189186280128556) (lf 12819243183) (lf 12819243183)) (node (lf 991319) (lf 720657309608706068) (lf 991319) (lf 991319)) (lf 1859795)) (node (node (lf 51129237020685) (lf 1144050657881211000) (lf 51129237020685) (lf 51129237020685)) (node (lf 1466519) (lf 1112510063769780238) (lf 1466519) (lf 1466519)) (node (lf 123710025162911) (lf 108862389141536) (lf 123710025162911) (lf 123710025162911)) (lf 1153060609606975724)) (node (node (lf 106113677893785) (lf 139650460008506) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341871) (lf 1062971569863491678) (lf 8523341871) (lf 8523341871)) (node (lf 1099008067021611172) (lf 130856648556636) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3326235) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 6346382606463792283672) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744817) (lf 720650712538939400) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500755045) (lf 1062971565098647632) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 128105521160329) (lf 8265096193911231774748) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040714439) (lf 129751768203276) (lf 16040714439) (lf 16040714439)) (lf 8523735087)) (node (node (lf 101715631349909) (lf 1144021519279570988) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737416622121) (lf 9150593984532266614870) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846135515) (lf 1062930883168305172) (lf 16846135515) (lf 16846135515)) (lf 991351)) (node (node (lf 18144022454287) (lf 139648446742556) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622837) (lf 1112516662047604768) (lf 16711622837) (lf 16711622837)) (node (lf 53332689952801) (lf 129753378816036) (lf 53332689952801) (lf 53332689952801)) (lf 9445881521099733975230))) (node (node (node (lf 2483200005) (lf 3178801) (lf 2483200005) (lf 2483200005)) (node (lf 125906229469349) (lf 9150593950447406153752) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 891787498379329544) (lf 1630279) (lf 1630279)) (lf 860201)) (node (node (lf 10403094675) (lf 10469531676) (lf 10403094675) (lf 10403094675)) (node (lf 128655344107682) (lf 9371720695450234617886) (lf 128655344107682) (lf 128655344107682)) (node (lf 6241820693) (lf 81373390077966) (lf 6241820693) (lf 6241820693)) (lf 8657952817)) (node (node (lf 120407194837147) (lf 1008913531397734458) (lf 120407194837147) (lf 120407194837147)) (node (lf 105564995944616) (lf 1071955126732570632) (lf 105564995944616) (lf 105564995944616)) (node (lf 12839492372788973043740) (lf 108861986488346) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1153058410315186360)) (node (node (lf 122608365609119) (lf 126455112319016) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362559517) (lf 655411) (lf 4362559517) (lf 4362559517)) (node (lf 123709958095008) (lf 140749300564016) (lf 123709958095008) (lf 123709958095008)) (lf 8658034753))) (node (node (node (lf 11208302727) (lf 3440961) (lf 11208302727) (lf 11208302727)) (node (lf 11745435815) (lf 7895963154052764991516) (lf 11745435815) (lf 11745435815)) (node (lf 7047094281) (lf 8117234002149041668108) (lf 7047094281) (lf 7047094281)) (lf 8255299691)) (node (node (lf 117110136283283) (lf 16913031292) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218149) (lf 9297969755648862617644) (lf 15906218149) (lf 15906218149)) (node (lf 1108007568553951430) (lf 129751902421006) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 111830139851395718072385586)) (node (node (lf 1946378261) (lf 1144030866671910996) (lf 1946378261) (lf 1946378261)) (node (lf 1098979476296319124) (lf 1112510063635562508) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9298154428528259072156) (lf 8191345245313766752282) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70926889492573)) (node (node (lf 35736342749209) (lf 123156980039726) (lf 35736342749209) (lf 35736342749209)) (node (lf 8389042205) (lf 17181892736) (lf 8389042205) (lf 8389042205)) (node (lf 13134604257418583777316) (lf 129755660517446) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 1157564759124213952))) (node (node (node (lf 92369178402950) (lf 3342687) (lf 92369178402950) (lf 92369178402950)) (node (lf 89464347826477860678582280) (lf 9371720694350722990108) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1925339) (lf 8560009903114404757516) (lf 1925339) (lf 1925339)) (lf 13429788191944845590572)) (node (node (lf 14429659287) (lf 1116999920441557020) (lf 14429659287) (lf 14429659287)) (node (lf 131403519221927) (lf 7084387492795500675124) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120967253) (lf 792714903646765076) (lf 8120967253) (lf 8120967253)) (lf 2007157)) (node (node (lf 88521223397517) (lf 116558433779736) (lf 88521223397517) (lf 88521223397517)) (node (lf 1368215) (lf 1112518859862933518) (lf 1368215) (lf 1368215)) (node (lf 140202699579551) (lf 127554087092256) (lf 140202699579551) (lf 140202699579551)) (lf 1153060609204256988)) (node (node (lf 864779649745649816) (lf 138551351017536) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114341567) (lf 1071984266676387944) (lf 17114341567) (lf 17114341567)) (node (lf 108203214782563847118798886) (lf 130856782774366) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293453))))) (node (node (node (node (node (lf 155653) (lf 3293455) (lf 155653) (lf 155653)) (node (lf 1008911880453062808) (lf 123159664394326) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114325167) (lf 9445363544462503018504) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777063) (lf 130857722298476) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155085) (lf 3539301) (lf 1155085) (lf 1155085)) (node (lf 128104984289447) (lf 9150368772665060474908) (lf 128104984289447) (lf 128104984289447)) (node (lf 129757137707148) (lf 8707601870102859120652) (lf 129757137707148) (lf 129757137707148)) (lf 1135037413930598604)) (node (node (lf 14429642887) (lf 878300894658461736) (lf 14429642887) (lf 14429642887)) (node (lf 16040452263) (lf 9298023803242437673012) (lf 16040452263) (lf 16040452263)) (node (lf 991329) (lf 9932767252) (lf 991329) (lf 991329)) (lf 7852564533)) (node (node (lf 88521223348365) (lf 95667980976156) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362543157) (lf 891811142845382682) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918370892693662) (lf 1153009474127659040) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 115457138711701987074490430))) (node (node (node (lf 1597575) (lf 3293473) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 6641602569237720039448) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197630113) (lf 96766150443016) (lf 141300197630113) (lf 141300197630113)) (node (lf 7047274537) (lf 9445732885811436437596) (lf 7047274537) (lf 7047274537))) (node (node (lf 95668115988614) (lf 3473785) (lf 95668115988614) (lf 95668115988614)) (node (lf 8560118009301034123400) (lf 9371909845535072895004) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1071978770998018190) (lf 999876089399083020) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1144045712696787118)) (node (node (lf 828750302635278484) (lf 1116999921649516590) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362477613) (lf 806225706286743560) (lf 4362477613) (lf 4362477613)) (node (lf 14698569883) (lf 8707908119275567382548) (lf 14698569883) (lf 14698569883)) (lf 2023655)) (node (node (lf 34636696870927) (lf 116558836432926) (lf 34636696870927) (lf 34636696870927)) (node (lf 16711622825) (lf 98417297195044) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313297) (lf 999889283538616356) (lf 70925010313297) (lf 70925010313297)) (lf 8658083961))) (node (node (node (lf 11074117765) (lf 3359031) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 7822131141761518780444) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035941177349128326) (lf 1044909887320621064) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 136904835899561)) (node (node (lf 1220629) (lf 13087653934) (lf 1220629) (lf 1220629)) (node (lf 3288702989) (lf 9297996775047603634216) (lf 3288702989) (lf 3288702989)) (node (lf 120960574963860) (lf 90169483231246) (lf 120960574963860) (lf 120960574963860)) (lf 8657936465)) (node (node (lf 837756402579759250) (lf 963877535526600768) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1532083) (lf 806229005090111500) (lf 1532083) (lf 1532083)) (node (lf 123709890928845) (lf 129752707727386) (lf 123709890928845) (lf 123709890928845)) (lf 17114833147)) (node (node (lf 122608365592731) (lf 102266124582956) (lf 122608365592731) (lf 122608365592731)) (node (lf 3959791645) (lf 16577691740) (lf 3959791645) (lf 3959791645)) (node (lf 15504023779) (lf 1071953475720052784) (lf 15504023779) (lf 15504023779)) (lf 141304359002305))) (node (node (node (lf 13355901063) (lf 3195211) (lf 13355901063) (lf 13355901063)) (node (lf 11745419399) (lf 9297915703657241051164) (lf 11745419399) (lf 11745419399)) (node (lf 876635) (lf 6493947545257412608012) (lf 876635) (lf 876635)) (lf 16040943843)) (node (node (lf 117110136316053) (lf 963877532842246168) (lf 117110136316053) (lf 117110136316053)) (node (lf 130303739076749) (lf 8265096202707324796972) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510272597) (lf 1062927584633421838) (lf 6510272597) (lf 6510272597)) (lf 2007219)) (node (node (lf 18143888187405) (lf 1135030264486920288) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515699) (lf 1112519959240359948) (lf 1515699) (lf 1515699)) (node (lf 69825498701855) (lf 90170691190816) (lf 69825498701855) (lf 69825498701855)) (lf 141304224768221)) (node (node (lf 10625756967207516225564) (lf 138550545711156) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11658900736126092673052) (lf 135804450734160) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 130307766132901) (lf 15570108496) (lf 130307766132901) (lf 130307766132901)) (lf 3547567)))) (node (node (node (node (lf 286727) (lf 3227925) (lf 286727) (lf 286727)) (node (lf 1351843) (lf 138553498501216) (lf 1351843) (lf 1351843)) (node (lf 4362543137) (lf 81372987424776) (lf 4362543137) (lf 4362543137)) (node (lf 9076870068535266394310) (lf 999907975236288582) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9887652997285959254020) (lf 3285391) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 128104984289445) (lf 8264952078723155656732) (lf 128104984289445) (lf 128104984289445)) (node (lf 6375989319) (lf 8191147079233580695564) (lf 6375989319) (lf 6375989319)) (lf 9298226494919463764140)) (node (node (lf 2214797333) (lf 1116999921246863400) (lf 2214797333) (lf 2214797333)) (node (lf 131403384938639) (lf 8486529196882861523002) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794139) (lf 129752305074196) (lf 1794139) (lf 1794139)) (lf 16712114357)) (node (node (lf 720662262378037388) (lf 116558702215196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362543129) (lf 1112516661644951578) (lf 4362543129) (lf 4362543129)) (node (lf 53332690051153) (lf 792723699739787300) (lf 53332690051153) (lf 53332690051153)) (lf 141304358887615))) (node (node (node (lf 873787397950718084) (lf 3260709) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 8264979098121896673304) (lf 125905424130211) (lf 125905424130211)) (node (lf 1153027620231053472) (lf 9127460872) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 860261) (lf 8781713156148537688168) (lf 860261) (lf 860261))) (node (node (lf 927837191354310790) (lf 3359103) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 15772016813) (lf 8486529180390187106332) (lf 15772016813) (lf 15772016813)) (node (lf 14295916691) (lf 1152998479011381260) (lf 14295916691) (lf 14295916691)) (lf 8657952877)) (node (node (lf 1269787) (lf 1008913530995081268) (lf 1269787) (lf 1269787)) (node (lf 106114751783085) (lf 9127780360) (lf 106114751783085) (lf 106114751783085)) (node (lf 68725987057749) (lf 738675006653104154) (lf 68725987057749) (lf 68725987057749)) (lf 113643749955258445950943288)) (node (node (lf 88521357615247) (lf 138549069316126) (lf 88521357615247) (lf 88521357615247)) (node (lf 8254873627) (lf 11812134960) (lf 8254873627) (lf 8254873627)) (node (lf 6510223393) (lf 108863462883376) (lf 6510223393) (lf 6510223393)) (lf 8658083905))) (node (node (node (lf 1006706695) (lf 3391803) (lf 1006706695) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 9297870667660967264284) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094343) (lf 8559928838321111941132) (lf 7047094343) (lf 7047094343)) (lf 1117020816129425576)) (node (node (lf 83418980732527781374738436) (lf 14228676692) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315234853) (lf 9150611973642008690728) (lf 7315234853) (lf 7315234853)) (node (lf 134155184283796) (lf 8560081961807954444302) (lf 134155184283796) (lf 134155184283796)) (lf 8657903665)) (node (node (lf 981886983952621714) (lf 1116999922857476160) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3557072917) (lf 12013633548) (lf 3557072917) (lf 3557072917)) (node (lf 139103322218653) (lf 8117459189826991996954) (lf 139103322218653) (lf 139103322218653)) (lf 17114816747)) (node (node (lf 8191075032088930599054) (lf 126455380754476) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362510365) (lf 15570722920) (lf 4362510365) (lf 4362510365)) (node (lf 8634112179769926238370) (lf 8560289146082511536176) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224751841))) (node (node (node (lf 9740061028098481635332) (lf 3244381) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1384489) (lf 7822194192156302082076) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 8191048000041778364428) (lf 1794253) (lf 1794253)) (lf 2056427)) (node (node (lf 7822230220957885309074) (lf 1135014318682636312) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11142112670088899641358) (lf 8412724198492798189612) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 794711) (lf 693635711844433940) (lf 794711) (lf 794711)) (lf 2056419)) (node (node (lf 51129505521677) (lf 1144039662764933220) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023609) (lf 12013649934) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424664121374) (lf 8117360113933724549152) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224653533)) (node (node (lf 106113677910169) (lf 126456320278586) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592287) (lf 1112511168515915868) (lf 4362592287) (lf 4362592287)) (node (lf 1062977070778040484) (lf 122060555403356) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3227913)))) (node (node (node (node (lf 548899) (lf 3195163) (lf 548899) (lf 548899)) (node (lf 1859747) (lf 138555109113976) (lf 1859747) (lf 1859747)) (node (lf 70922862469153) (lf 8117261021547782684680) (lf 70922862469153) (lf 70922862469153)) (node (lf 9076870067985174806694) (lf 1071977664975962192) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112161729912964) (lf 3482023) (lf 112161729912964) (lf 112161729912964)) (node (lf 101716705222793) (lf 7822284264148849655836) (lf 101716705222793) (lf 101716705222793)) (node (lf 6375989263) (lf 120955675049996) (lf 6375989263) (lf 6375989263)) (lf 7449960495)) (node (node (lf 84122774184073) (lf 878307491996762156) (lf 84122774184073) (lf 84122774184073)) (node (lf 26941189365801) (lf 8265105231896812109908) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376087579) (lf 990873288056635412) (lf 6376087579) (lf 6376087579)) (lf 16443547861)) (node (node (lf 990878240020267148) (lf 126454307012636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526453) (lf 98417028759584) (lf 12953526453) (lf 12953526453)) (node (lf 8657838175) (lf 120957285662756) (lf 8657838175) (lf 8657838175)) (lf 140203773386943))) (node (node (node (lf 2483101701) (lf 3457321) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 9150539907251877609496) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 129751499767816) (lf 1630403) (lf 1630403)) (lf 7047258153)) (node (node (lf 1812127763) (lf 3473791) (lf 1812127763) (lf 1812127763)) (node (lf 102266259734690) (lf 9372080982320913285148) (lf 102266259734690) (lf 102266259734690)) (node (lf 1744981) (lf 8560289126291302236172) (lf 1744981) (lf 1744981)) (lf 7449944145)) (node (node (lf 85232590957989897477251082) (lf 1144021519816441908) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97318457409704) (lf 1044933528968298504) (lf 97318457409704) (lf 97318457409704)) (node (lf 12839492374438441861204) (lf 8191147086930162090010) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445854497302812360888)) (node (node (lf 122606352326807) (lf 102265856147496) (lf 122606352326807) (lf 122606352326807)) (node (lf 1126004372998078618) (lf 13289021510) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490593) (lf 127555160834096) (lf 141302345490593) (lf 141302345490593)) (lf 8658067553))) (node (node (node (lf 4764852231) (lf 3326269) (lf 4764852231) (lf 4764852231)) (node (lf 3154452519) (lf 6862945485923151052828) (lf 3154452519) (lf 3154452519)) (node (lf 7047012361) (lf 6493920523659648335884) (lf 7047012361) (lf 7047012361)) (lf 7449976939)) (node (node (lf 99516071190675) (lf 15302418532) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686285) (lf 7084360466799689891884) (lf 11879686285) (lf 11879686285)) (node (lf 122609976631447) (lf 120955809267726) (lf 122609976631447) (lf 122609976631447)) (lf 13577380159482921549872)) (node (node (lf 2214830107) (lf 1008922877850550356) (lf 2214830107) (lf 2214830107)) (node (lf 134702322458773) (lf 98415686582284) (lf 134702322458773) (lf 134702322458773)) (node (lf 8265136760400524181660) (lf 1044919782925271066) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9372081034554964132026)) (node (node (lf 8191210140077751713934) (lf 102266258800686) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389140509) (lf 16577822828) (lf 8389140509) (lf 8389140509)) (node (lf 13134604257418583777378) (lf 120959567364166) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 1157564759124410592))) (node (node (node (lf 83572078723204) (lf 3211615) (lf 83572078723204) (lf 83572078723204)) (node (lf 57727649128485) (lf 8486276978811053899804) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925327) (lf 87970325725196) (lf 1925327) (lf 1925327)) (lf 7315693613)) (node (node (lf 10268893331) (lf 963877533110681628) (lf 10268893331) (lf 10268893331)) (node (lf 11879702671) (lf 9150611975841031946284) (lf 11879702671) (lf 11879702671)) (node (lf 712729) (lf 90169885884436) (lf 712729) (lf 712729)) (lf 1859763)) (node (node (lf 6241361941) (lf 1144052856904466556) (lf 6241361941) (lf 6241361941)) (node (lf 1564839) (lf 1044933529370951694) (lf 1564839) (lf 1564839)) (node (lf 140202833862815) (lf 10738073632) (lf 140202833862815) (lf 140202833862815)) (lf 1153060609606975708)) (node (node (lf 123705863938201) (lf 123158187999296) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575611) (lf 1112518865231642718) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 140752253354076) (lf 1892455) (lf 1892455)) (lf 3195149)))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 7084252369413516525592) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197744801) (lf 90169080578056) (lf 141300197744801) (lf 141300197744801)) (node (lf 7047274597) (lf 1153043558988234832) (lf 7047274597) (lf 7047274597))) (node (node (lf 9961448981879698046982) (lf 3375481) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 6789194545579406164104) (lf 9150539909450900865052) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893165199) (lf 130851279847436) (lf 13893165199) (lf 13893165199)) (lf 140203773452463)) (node (node (lf 101715094446217) (lf 878300895061114926) (lf 101715094446217) (lf 101715094446217)) (node (lf 3288719401) (lf 9372081019704308629600) (lf 3288719401) (lf 3288719401)) (node (lf 14832853147) (lf 1071938082557263892) (lf 14832853147) (lf 14832853147)) (lf 1040503)) (node (node (lf 52229017165851) (lf 94568603549726) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526441) (lf 1112518861070893088) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329633) (lf 130852890460196) (lf 70925010329633) (lf 70925010329633)) (lf 9445881518900173848766))) (node (node (node (lf 9463472261) (lf 3309873) (lf 9463472261) (lf 9463472261)) (node (lf 125905424130181) (lf 9298167903037351002136) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821735768159698950) (lf 8191246156226359771144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121032745)) (node (node (lf 14161191059) (lf 13087506460) (lf 14161191059) (lf 14161191059)) (node (lf 128655344124066) (lf 8265006123018195828766) (lf 128655344124066) (lf 128655344124066)) (node (lf 7852433429) (lf 666610815545278478) (lf 7852433429) (lf 7852433429)) (lf 7449747505)) (node (node (lf 102814874558611) (lf 1116999922454822970) (lf 102814874558611) (lf 102814874558611)) (node (lf 434227) (lf 806222408020246540) (lf 434227) (lf 434227)) (node (lf 12839492374438441811996) (lf 10335420442) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 2056315)) (node (node (lf 87421577519247) (lf 136350717116456) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389140539) (lf 1466448) (lf 8389140539) (lf 8389140539)) (node (lf 140752589668512) (lf 891809488611885104) (lf 140752589668512) (lf 140752589668512)) (lf 70926620958785))) (node (node (node (lf 13355786375) (lf 3522881) (lf 13355786375) (lf 13355786375)) (node (lf 11342766215) (lf 8264898035527627112476) (lf 11342766215) (lf 11342766215)) (node (lf 860169) (lf 8559955859918876213260) (lf 860169) (lf 860169)) (lf 16040960235)) (node (node (lf 99516339658901) (lf 17047249022) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218125) (lf 7084387488397454164012) (lf 15906218125) (lf 15906218125)) (node (lf 1108007568553951382) (lf 130851414065166) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2023669)) (node (node (lf 51129237069845) (lf 1008923977362178134) (lf 51129237069845) (lf 51129237069845)) (node (lf 9002839869819446395028) (lf 999897532962947084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9298167940976408625308) (lf 9445723842328297963546) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8658067565)) (node (node (lf 53330676293663) (lf 138550143057966) (lf 53330676293663) (lf 53330676293663)) (node (lf 8388976669) (lf 135802974240838) (lf 8388976669) (lf 8388976669)) (node (lf 130307766132963) (lf 130855172161606) (lf 130307766132963) (lf 130307766132963)) (lf 1157564758855778496))) (node (node (node (lf 92369178402948) (lf 3375461) (lf 92369178402948) (lf 92369178402948)) (node (lf 97318121824421) (lf 6862972507520915324956) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053962173398220994) (lf 6493992581253686394892) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 139104127639781)) (node (node (lf 10671546515) (lf 1135014318951071772) (lf 10671546515) (lf 10671546515)) (node (lf 105015240155279) (lf 8412553066105004310580) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510256153) (lf 8117360107336654782484) (lf 6510256153) (lf 6510256153)) (lf 8389599349)) (node (node (lf 121506840682651) (lf 123155503644696) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023591) (lf 12013699092) (lf 2023591) (lf 2023591)) (node (lf 9371954918371161194702) (lf 129753110380576) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 2089087)) (node (node (lf 1008894837821505688) (lf 139650862661696) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12819325103) (lf 1112519965414375528) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118569510) (lf 140752387571806) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3326221))))) (node (node (node (node (node (lf 286725) (lf 3326223) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 139652339056726) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 78074452492296) (lf 17114325151) (lf 17114325151)) (node (lf 128108608413863) (lf 140753327095916) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1206980094170578948) (lf 3359079) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 128104447402121) (lf 9297942725255005323292) (lf 128104447402121) (lf 128104447402121)) (node (lf 6376005711) (lf 96766418878476) (lf 6376005711) (lf 6376005711)) (lf 1135037413930598572)) (node (node (lf 7895918115861830975622) (lf 878304193193394216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226767) (lf 9298167918430513791028) (lf 12819226767) (lf 12819226767)) (node (lf 794649) (lf 120956211920916) (lf 794649) (lf 794649)) (lf 16980582645)) (node (node (lf 121506840682645) (lf 98966515908636) (lf 121506840682645) (lf 121506840682645)) (node (lf 3825639465) (lf 98416626106394) (lf 3825639465) (lf 3825639465)) (node (lf 9371950412022486253726) (lf 8191345248612301635616) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358985967))) (node (node (node (lf 1335443) (lf 3326241) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044227608580) (lf 7822194189957278826520) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 869299194036617376) (lf 792708306576998408) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8121032807) (lf 9445777921807710224476) (lf 8121032807) (lf 8121032807))) (node (node (lf 113260302033030) (lf 3187075) (lf 113260302033030) (lf 113260302033030)) (node (lf 8560118009301034107016) (lf 9150593952646429409308) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 794705) (lf 1044912086343876620) (lf 794705) (lf 794705)) (lf 1144045712428351662)) (node (node (lf 828746454143238280) (lf 1144021519413788718) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362477609) (lf 806229004821676040) (lf 4362477609) (lf 4362477609)) (node (lf 16846119067) (lf 87971265249306) (lf 16846119067) (lf 16846119067)) (lf 2023639)) (node (node (lf 52228882915343) (lf 117658348077086) (lf 52228882915343) (lf 52228882915343)) (node (lf 16711622809) (lf 999897534573559844) (lf 16711622809) (lf 16711622809)) (node (lf 53332555735073) (lf 1071946878650286116) (lf 53332555735073) (lf 53332555735073)) (lf 70927023808609))) (node (node (node (lf 11074183301) (lf 3408183) (lf 11074183301) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 7895918118056491204636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575395639430) (lf 6493893502061884063756) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 136355080093924)) (node (node (lf 46732801155093) (lf 13087703092) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315267629) (lf 8265006128515753967656) (lf 7315267629) (lf 7315267629)) (node (lf 1098999269653364884) (lf 738668409583337486) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8657936433)) (node (node (lf 981871590655615122) (lf 1008913531800387648) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466531) (lf 1112473779751305228) (lf 1466531) (lf 1466531)) (node (lf 139103322218709) (lf 130852219371546) (lf 139103322218709) (lf 139103322218709)) (lf 16980599019)) (node (node (lf 122606218043535) (lf 105564659515436) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389091373) (lf 14899634270) (lf 8389091373) (lf 8389091373)) (node (lf 15772459235) (lf 8191345257408394657840) (lf 15772459235) (lf 15772459235)) (lf 141304358969569))) (node (node (node (lf 13356032135) (lf 3260747) (lf 13356032135) (lf 13356032135)) (node (lf 15503581351) (lf 6420241642551826022428) (lf 15503581351) (lf 15503581351)) (node (lf 12175328519692063621130) (lf 84671790792716) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16846282987)) (node (node (lf 117110136348821) (lf 1008889885857701912) (lf 117110136348821) (lf 117110136348821)) (node (lf 1062946280693858444) (lf 9150539918246993887276) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 712789) (lf 8707908115977032499214) (lf 712789) (lf 712789)) (lf 2056439)) (node (node (lf 2214830101) (lf 1144037463741677664) (lf 2214830101) (lf 2214830101)) (node (lf 1564857) (lf 1153057303689166860) (lf 1564857) (lf 1564857)) (node (lf 69825364418591) (lf 738678305187987488) (lf 69825364418591) (lf 69825364418591)) (lf 139105067180253)) (node (node (lf 10625756967207516209176) (lf 105565599039546) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1564735) (lf 122057803939920) (lf 1564735) (lf 1564735)) (node (lf 134705812644005) (lf 15838576720) (lf 134705812644005) (lf 134705812644005)) (lf 3383707)))) (node (node (node (node (lf 548871) (lf 3277077) (lf 548871) (lf 548871)) (node (lf 15235063971) (lf 139653010145376) (lf 15235063971) (lf 15235063971)) (node (lf 4362477601) (lf 666607517010395144) (lf 4362477601) (lf 4362477601)) (node (lf 9076870068535266394278) (lf 1153030364848586822) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552966797) (lf 3408241) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716168319113) (lf 7822257242551085383708) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449731143) (lf 8707655913298387664908) (lf 7449731143) (lf 7449731143)) (lf 1135037413527748780)) (node (node (lf 1677893641) (lf 1135014319756378152) (lf 1677893641) (lf 1677893641)) (node (lf 131404458745999) (lf 9298194943326812946490) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376104027) (lf 130851816718356) (lf 6376104027) (lf 6376104027)) (lf 16980549861)) (node (node (lf 8117288054694580748428) (lf 117658213859356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8120705081) (lf 1062947928685772826) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329693) (lf 8707655926492527198244) (lf 70925010329693) (lf 70925010329693)) (lf 141304358756543))) (node (node (node (lf 1089541) (lf 3309861) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 8265006119719660945432) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602264933327044768) (lf 120955406614536) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 7047258153)) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 12550774947) (lf 9150611967044938924060) (lf 12550774947) (lf 12550774947)) (node (lf 14698602707) (lf 8191345237617185357836) (lf 14698602707) (lf 14698602707)) (lf 7449976913)) (node (node (lf 32437673631771) (lf 1026927929504596020) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751783081) (lf 16577003528) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332555767837) (lf 96767358402586) (lf 53332555767837) (lf 53332555767837)) (lf 141303956283625)) (node (node (lf 105014166282395) (lf 139648580960286) (lf 105014166282395) (lf 105014166282395)) (node (lf 11585104751532957909018) (lf 16577331248) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8657838113) (lf 11811815472) (lf 8657838113) (lf 8657838113)) (lf 70927023611969))) (node (node (node (lf 4764803079) (lf 3195197) (lf 4764803079) (lf 4764803079)) (node (lf 8412526040113556504708) (lf 9371657643955939688476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436399625) (lf 8707502790911056789516) (lf 5436399625) (lf 5436399625)) (lf 136355080093864)) (node (node (lf 83418980840616371656237074) (lf 14362894422) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 59926403915789) (lf 9150620980841263448104) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 8707655914397899292686) (lf 1761367) (lf 1761367)) (lf 7047094321)) (node (node (lf 1286173) (lf 1135014321366990912) (lf 1286173) (lf 1286173)) (node (lf 7852171301) (lf 16577036300) (lf 7852171301) (lf 7852171301)) (node (lf 121510330736797) (lf 8560181047596826542106) (lf 121510330736797) (lf 121510330736797)) (lf 17114816731)) (node (node (lf 8191210140627843104918) (lf 136350985551916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8389140533) (lf 15570231400) (lf 8389140533) (lf 8389140533)) (node (lf 1876069) (lf 8707863098672456384560) (lf 1876069) (lf 1876069)) (lf 141304224751809))) (node (node (node (lf 92919001325703) (lf 3277149) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786663461) (lf 7895981168451274506268) (lf 26940786663461) (lf 26940786663461)) (node (lf 1925325) (lf 8559982881516640485388) (lf 1925325) (lf 1925325)) (lf 1941613)) (node (node (lf 7822230218758660702340) (lf 774704902311346204) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11142328850567662002214) (lf 9298167914032467279916) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8120967255) (lf 8117261028144852451348) (lf 8120967255) (lf 8120967255)) (lf 2056403)) (node (node (lf 6241394717) (lf 1117019164512288870) (lf 6241394717) (lf 6241394717)) (node (lf 1564851) (lf 16577052686) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424395685918) (lf 8191147090228696973344) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 139104664527069)) (node (node (lf 123705863954585) (lf 136351925076026) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523358271) (lf 1112516666074136668) (lf 8523358271) (lf 8523358271)) (node (lf 1099005867797004452) (lf 127558113624156) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3260681)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 139654620758136) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268019740704) (lf 8559982879317617229832) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1908841) (lf 1153042459476590672) (lf 1908841) (lf 1908841))) (node (node (lf 112161730035853) (lf 3359091) (lf 112161730035853) (lf 112161730035853)) (node (lf 128105521225897) (lf 7896071240443822080028) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449731087) (lf 122055186694156) (lf 7449731087) (lf 7449731087)) (lf 8523735143)) (node (node (lf 88520954929289) (lf 1026927928967725100) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737416622125) (lf 9150548947436481200212) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967087323) (lf 999880487445594132) (lf 14967087323) (lf 14967087323)) (lf 16443547829)) (node (node (lf 990879889489035404) (lf 136349911810076) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12416622761) (lf 1112510064977739808) (lf 12416622761) (lf 12416622761)) (node (lf 6510338081) (lf 122056797306916) (lf 6510338081) (lf 6510338081)) (lf 9445881521099734106334))) (node (node (node (lf 1409392645) (lf 3359023) (lf 1409392645) (lf 1409392645)) (node (lf 95119098552453) (lf 8265105198911463276568) (lf 95119098552453) (lf 95119098552453)) (node (lf 1728707) (lf 130851011411976) (lf 1728707) (lf 1728707)) (lf 991337)) (node (node (lf 5570256915) (lf 3539327) (lf 5570256915) (lf 5570256915)) (node (lf 128654538801314) (lf 7895981169550786134046) (lf 128654538801314) (lf 128654538801314)) (node (lf 6241820755) (lf 8707863078881247084556) (lf 6241820755) (lf 6241820755)) (lf 7449944113)) (node (node (lf 85232590957988797898440714) (lf 878307492936286266) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 105564995961004) (lf 1112516660436992008) (lf 105564995961004) (lf 105564995961004)) (node (lf 12839366271999406669852) (lf 8560081968405024210970) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1153058410315284664)) (node (node (lf 105014166282383) (lf 105564391079976) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362559541) (lf 13288529990) (lf 4362559541) (lf 4362559541)) (node (lf 141302345474209) (lf 129754184122416) (lf 141302345474209) (lf 141302345474209)) (lf 8658067521))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 6912598055) (lf 7084306414808068325404) (lf 6912598055) (lf 6912598055)) (node (lf 860241) (lf 81373255860236) (lf 860241) (lf 860241)) (lf 8255283307)) (node (node (lf 117108257235091) (lf 15436636262) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906250925) (lf 7822230229749414133804) (lf 15906250925) (lf 15906250925)) (node (lf 118211661586583) (lf 122055320911886) (lf 118211661586583) (lf 118211661586583)) (lf 958563)) (node (node (lf 51129505521691) (lf 1117009268907638868) (lf 51129505521691) (lf 51129505521691)) (node (lf 828761849185206420) (lf 135799081926668) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9298167940976811344028) (lf 1062934181703188506) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2072701)) (node (node (lf 1318945) (lf 105564793733166) (lf 1318945) (lf 1318945)) (node (lf 3557138461) (lf 15973376110) (lf 3557138461) (lf 3557138461)) (node (lf 107598678076773038304280612) (lf 122059079008326) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 1157564759124410560))) (node (node (node (lf 92368171745412) (lf 3277151) (lf 92368171745412) (lf 92368171745412)) (node (lf 57727649128457) (lf 9150359765465805717532) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794243) (lf 720652911562194956) (lf 1794243) (lf 1794243)) (lf 8389500973)) (node (node (lf 10671562903) (lf 1008913529384468508) (lf 10671562903) (lf 10671562903)) (node (lf 16040468655) (lf 9150620983040286703660) (lf 16040468655) (lf 16040468655)) (node (lf 8120885273) (lf 738671708118220820) (lf 8120885273) (lf 8120885273)) (lf 1728691)) (node (node (lf 6241361933) (lf 85772107743256) (lf 6241361933) (lf 6241361933)) (node (lf 1564823) (lf 1112516660839645198) (lf 1564823) (lf 1564823)) (node (lf 140202699612375) (lf 120957017227296) (lf 140202699612375) (lf 140202699612375)) (lf 1153060609606910172)) (node (node (lf 123708011454621) (lf 125357211287616) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575599) (lf 1071978769118249054) (lf 12953575599) (lf 12953575599)) (node (lf 61029942616135) (lf 127558247841886) (lf 61029942616135) (lf 61029942616135)) (lf 3244301)))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 7822122132363240767512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115288670369) (lf 7305649318299359805448) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273498665) (lf 1062977062656868432) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9961593097067773902854) (lf 3408249) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8560118009301034123428) (lf 9298113862040845713436) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16040845519) (lf 140746884644876) (lf 16040845519) (lf 16040845519)) (lf 1144045712696983758)) (node (node (lf 101715631349897) (lf 878307492130979886) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362477615) (lf 9150621013826612281444) (lf 4362477615) (lf 4362477615)) (node (lf 14967070931) (lf 1153002877057892372) (lf 14967070931) (lf 14967070931)) (lf 974951)) (node (node (lf 18144022421519) (lf 98966650126366) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953526425) (lf 12013830180) (lf 12953526425) (lf 12953526425)) (node (lf 6510321745) (lf 140748495257636) (lf 6510321745) (lf 6510321745)) (lf 9408965512754617893054))) (node (node (node (lf 10000343173) (lf 3391797) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 6346391615862070296604) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 8560181037701221892104) (lf 127008023044231) (lf 127008023044231)) (lf 136904835916005)) (node (node (lf 10403111059) (lf 13087522846) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 8265096195010743402526) (lf 1417261) (lf 1417261)) (node (lf 121510330785941) (lf 84671925010446) (lf 121510330785941) (lf 121510330785941)) (lf 8657936489)) (node (node (lf 120409073885339) (lf 1135014320964337722) (lf 120409073885339) (lf 120409073885339)) (node (lf 483379) (lf 1112467182681440268) (lf 483379) (lf 483379)) (node (lf 139103053766869) (lf 120956614574106) (lf 139103053766869) (lf 139103053766869)) (lf 8523849851)) (node (node (lf 122606218076311) (lf 138549740404776) (lf 122606218076311) (lf 122606218076311)) (node (lf 3959857197) (lf 974928) (lf 3959857197) (lf 3959857197)) (node (lf 140752589652128) (lf 990888681219424304) (lf 140752589652128) (lf 140752589652128)) (lf 8657838145))) (node (node (node (lf 10134610055) (lf 3162439) (lf 10134610055) (lf 10134610055)) (node (lf 15503532199) (lf 8412471988117571960860) (lf 15503532199) (lf 15503532199)) (node (lf 1477237857751449608) (lf 8707529812508821061644) (lf 1477237857751449608) (lf 1477237857751449608)) (lf 15906726115)) (node (node (lf 117108525703317) (lf 878287699444989976) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318390243469) (lf 9297996777246626889772) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108003719927611542) (lf 140747018862606) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056437)) (node (node (lf 1946378253) (lf 1117010368419266646) (lf 1946378253) (lf 1946378253)) (node (lf 1098977826827436180) (lf 1112511163147206668) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826911) (lf 8560289133987883630618) (lf 1826911) (lf 1826911)) (lf 8658067549)) (node (node (lf 53330676293657) (lf 105565196386356) (lf 53330676293657) (lf 53330676293657)) (node (lf 11658630516849915559964) (lf 999907980940656710) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 128108474425509) (lf 140750776959046) (lf 128108474425509) (lf 128108474425509)) (lf 1157563659344150720))) (node (node (node (lf 106507) (lf 3391845) (lf 106507) (lf 106507)) (node (lf 92919941079177) (lf 7084333436405832597532) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906611405) (lf 90169349013516) (lf 15906611405) (lf 15906611405)) (lf 139104127590605)) (node (node (lf 14429642899) (lf 878296495940796446) (lf 14429642899) (lf 14429642899)) (node (lf 131404458762415) (lf 9297996781644673400884) (lf 131404458762415) (lf 131404458762415)) (node (lf 991317) (lf 8560081965106489327636) (lf 991317) (lf 991317)) (lf 8121131109)) (node (node (lf 86322065875085) (lf 86871887822876) (lf 86322065875085) (lf 86322065875085)) (node (lf 2023575) (lf 891811142442729492) (lf 2023575) (lf 2023575)) (node (lf 8265145767599913156766) (lf 130852622024736) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023726687)) (node (node (lf 8265006124671624773784) (lf 123159530176596) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819325087) (lf 76974940848136) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777123) (lf 129757942218856) (lf 131407277777123) (lf 131407277777123)) (lf 3162383))))) (node (node (node (node (node (lf 548869) (lf 3178773) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 125359358771296) (lf 2617548835) (lf 2617548835)) (node (lf 1581121) (lf 639585919246123016) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 140753461313646) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1206988890263601156) (lf 3424615) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 101716705222821) (lf 7822230220953321111580) (lf 101716705222821) (lf 101716705222821)) (node (lf 7449747535) (lf 792710505600253964) (lf 7449747535) (lf 7449747535)) (lf 1067481769849749676)) (node (node (lf 1253401) (lf 878307491728326696) (lf 1253401) (lf 1253401)) (node (lf 16040583343) (lf 9298185932829023305780) (lf 16040583343) (lf 16040583343)) (node (lf 8120967193) (lf 122055723565076) (lf 8120967193) (lf 8120967193)) (lf 16712114405)) (node (node (lf 121506840682637) (lf 102265050841116) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120639541) (lf 1112510064575086618) (lf 8120639541) (lf 8120639541)) (node (lf 1843297) (lf 8781641058972081029152) (lf 1843297) (lf 1843297)) (lf 141304358985951))) (node (node (node (lf 1597587) (lf 3195173) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 8264916047727113371672) (lf 95119098552483) (lf 95119098552483)) (node (lf 1153027620231119024) (lf 8560081958509419560968) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274537) (lf 8707908159957497610334) (lf 7047274537) (lf 7047274537))) (node (node (lf 113261375774854) (lf 3219847) (lf 113261375774854) (lf 113261375774854)) (node (lf 11745468579) (lf 9298167905236374257692) (lf 11745468579) (lf 11745468579)) (node (lf 14430150867) (lf 1062926485121794060) (lf 14430150867) (lf 14430150867)) (lf 9372022478413690945710)) (node (node (lf 828750302635278472) (lf 878304193998700596) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11215908654132681343016) (lf 9127223304) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9224371956933029675162) (lf 8117288053041151606810) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2039929)) (node (node (lf 52228882882575) (lf 123155906297886) (lf 52228882882575) (lf 52228882882575)) (node (lf 1531963) (lf 11811577904) (lf 1531963) (lf 1531963)) (node (lf 70925010313249) (lf 1153011673150914596) (lf 70925010313249) (lf 70925010313249)) (lf 70927023808577))) (node (node (node (lf 738671712145571973) (lf 3424567) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 8412526040113757855906) (lf 8264852999531353325596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466157489704943750) (lf 78074720927756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1117020816129425576)) (node (node (lf 46732801187861) (lf 13087752250) (lf 46732801187861) (lf 46732801187861)) (node (lf 59926672416781) (lf 8265096200508301541416) (lf 59926672416781) (lf 59926672416781)) (node (lf 134154714497172) (lf 96766553096206) (lf 134154714497172) (lf 134154714497172)) (lf 7315529777)) (node (node (lf 981886983952629915) (lf 1026927930309902400) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1466515) (lf 1112477078286237708) (lf 1466515) (lf 1466515)) (node (lf 123709890928797) (lf 140747824168986) (lf 123709890928797) (lf 123709890928797)) (lf 16980599003)) (node (node (lf 122608365592719) (lf 116559775957036) (lf 122608365592719) (lf 122608365592719)) (node (lf 8389091357) (lf 16577708126) (lf 8389091357) (lf 8389091357)) (node (lf 15369789603) (lf 8707854091473201627184) (lf 15369789603) (lf 15369789603)) (lf 141304358969537))) (node (node (node (lf 7305658333200028598407) (lf 3178845) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503515783) (lf 6641602571436743295004) (lf 15503515783) (lf 15503515783)) (node (lf 1695949) (lf 693631313797922828) (lf 1695949) (lf 1695949)) (lf 1958123)) (node (node (lf 6641530511650192507012) (lf 1008913529116033048) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1433647) (lf 8265105209906579554348) (lf 1433647) (lf 1433647)) (node (lf 8120885333) (lf 9445777878926756741134) (lf 8120885333) (lf 8120885333)) (lf 2023651)) (node (node (lf 51129505521685) (lf 1035953271707844708) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515687) (lf 806234502782550030) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664186958) (lf 96767761055776) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224719085)) (node (node (lf 88521357631641) (lf 116560715481146) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592315) (lf 135805256138832) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079461) (lf 15972810832) (lf 134706081079461) (lf 134706081079461)) (lf 3178761)))) (node (node (node (node (lf 286739) (lf 3326229) (lf 286739) (lf 286739)) (node (lf 1368227) (lf 126459138850916) (lf 1368227) (lf 1368227)) (node (lf 8657575985) (lf 84671522357256) (lf 8657575985) (lf 8657575985)) (node (lf 9076843046387410583718) (lf 8191345269503022563398) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 94568470126724) (lf 3441009) (lf 94568470126724) (lf 94568470126724)) (node (lf 128105521160357) (lf 8264979100320919928860) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302181903) (lf 108861046964236) (lf 5302181903) (lf 5302181903)) (lf 1957999)) (node (node (lf 2214797321) (lf 878300894926897196) (lf 2214797321) (lf 2214797321)) (node (lf 8781505959783715618958) (lf 9298167925027583557696) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6241869851) (lf 140747421515796) (lf 6241869851) (lf 6241869851)) (lf 16980549845)) (node (node (lf 990879889489084564) (lf 123155772080156) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8120639529) (lf 12013797408) (lf 8120639529) (lf 8120639529)) (node (lf 53332690051105) (lf 108862657576996) (lf 53332690051105) (lf 53332690051105)) (lf 140204578824415))) (node (node (node (lf 872488965) (lf 3375401) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 7896161310237346398232) (lf 125905692565667) (lf 125905692565667)) (node (lf 1153027619828400288) (lf 122054918258696) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 8121032805)) (node (node (lf 1812111379) (lf 3408255) (lf 1812111379) (lf 1812111379)) (node (lf 15772115117) (lf 9150620974244193681436) (lf 15772115117) (lf 15772115117)) (node (lf 14430134419) (lf 8560280119092047478796) (lf 14430134419) (lf 14430134419)) (lf 7449976881)) (node (node (lf 85231410240267290920763402) (lf 1116999922052169780) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106114751766697) (lf 891811141637423112) (lf 106114751766697) (lf 106114751766697)) (node (lf 68725987057693) (lf 792718202181648410) (lf 68725987057693) (lf 68725987057693)) (lf 141303956185273)) (node (node (lf 122606352326811) (lf 94569274638376) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325083) (lf 1112519961656279088) (lf 12819325083) (lf 12819325083)) (node (lf 141302345490653) (lf 120958090969136) (lf 141302345490653) (lf 141302345490653)) (lf 8658067577))) (node (node (node (lf 1543626759) (lf 3277117) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113757855876) (lf 6346436651858344083484) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 860231) (lf 5682263784414951669772) (lf 860231) (lf 860231)) (lf 136355080077480)) (node (node (lf 83418980840616371454885892) (lf 15033172035) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7315234829) (lf 8264925065921484406828) (lf 7315234829) (lf 7315234829)) (node (lf 6376054855) (lf 108861181181966) (lf 6376054855) (lf 6376054855)) (lf 8657707057)) (node (node (lf 18143888236565) (lf 1144021520621748288) (lf 18143888236565) (lf 18143888236565)) (node (lf 93091568007182266614972436) (lf 891811141905858572) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103053717661) (lf 990876586591518746) (lf 139103053717661) (lf 139103053717661)) (lf 17114816699)) (node (node (lf 8191210140627843104910) (lf 138550008840236) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362444829) (lf 16577790056) (lf 4362444829) (lf 4362444829)) (node (lf 59930162520101) (lf 8781650074967428808752) (lf 59930162520101) (lf 59930162520101)) (lf 141304224555201))) (node (node (node (lf 92919001325701) (lf 3342685) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339370061861) (lf 8264916049926136627228) (lf 31339370061861) (lf 31339370061861)) (node (lf 1695939) (lf 8707556834106585333772) (lf 1695939) (lf 1695939)) (lf 7315742765)) (node (node (lf 7822230220957683957892) (lf 878300893853155356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 9371954890327439704108) (lf 11879702695) (lf 11879702695)) (node (lf 6510272537) (lf 87970862596116) (lf 6510272537) (lf 6510272537)) (lf 2056371)) (node (node (lf 1946329101) (lf 1135043458626453624) (lf 1946329101) (lf 1946329101)) (node (lf 1466535) (lf 98415820800014) (lf 1466535) (lf 1466535)) (node (lf 140202833862871) (lf 8560081971703559094304) (lf 140202833862871) (lf 140202833862871)) (lf 9445872513900345131228)) (node (node (lf 123708011454623) (lf 138550948364346) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341883) (lf 1044957171353976926) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820260004) (lf 129757136912476) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293449)))) (node (node (node (node (lf 1106053) (lf 3277083) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 139654889193596) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691323553) (lf 87970057289736) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047274597) (lf 1044957166320730192) (lf 7047274597) (lf 7047274597))) (node (node (lf 918828892453707908) (lf 3391859) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128104984289417) (lf 9150449837458353291292) (lf 128104984289417) (lf 128104984289417)) (node (lf 14966972615) (lf 127552744914956) (lf 14966972615) (lf 14966972615)) (lf 7449927727)) (node (node (lf 88520954912905) (lf 1116999921515298860) (lf 88520954912905) (lf 88520954912905)) (node (lf 3288719405) (lf 9150593983432754987092) (lf 3288719405) (lf 3288719405)) (node (lf 14832853203) (lf 1044916484390387732) (lf 14832853203) (lf 14832853203)) (lf 16443416757)) (node (node (lf 1302559) (lf 138548935098396) (lf 1302559) (lf 1302559)) (node (lf 12416622745) (lf 1112511164489383968) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329681) (lf 127554355527716) (lf 70925010329681) (lf 70925010329681)) (lf 9445881521099734106302))) (node (node (node (lf 2483134469) (lf 3440943) (lf 2483134469) (lf 2483134469)) (node (lf 125905692598437) (lf 9150548914451132366872) (lf 125905692598437) (lf 125905692598437)) (node (lf 1859779) (lf 140746616209416) (lf 1859779) (lf 1859779)) (lf 8121032745)) (node (node (lf 10134659219) (lf 13087473688) (lf 10134659219) (lf 10134659219)) (node (lf 128655344124076) (lf 8264916051025648255006) (lf 128655344124076) (lf 128655344124076)) (node (lf 7852499029) (lf 9445777877827245113356) (lf 7852499029) (lf 7852499029)) (lf 8657952849)) (node (node (lf 102815008792731) (lf 954870335869190202) (lf 102815008792731) (lf 102815008792731)) (node (lf 105564995961000) (lf 1062947927477813256) (lf 105564995961000) (lf 105564995961000)) (node (lf 12839492374438441861148) (lf 8707655920994969059354) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1121531563521933496)) (node (node (lf 122606352326799) (lf 123156577386536) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362559533) (lf 16577511494) (lf 4362559533) (lf 4362559533)) (node (lf 140752589668572) (lf 130853695766576) (lf 140752589668572) (lf 140752589668572)) (lf 8658034785))) (node (node (node (lf 10134560903) (lf 3375425) (lf 10134560903) (lf 10134560903)) (node (lf 11342766243) (lf 7822176177757792567324) (lf 11342766243) (lf 11342766243)) (node (lf 663561) (lf 666609716033650700) (lf 663561) (lf 663561)) (lf 7449960547)) (node (node (lf 99516339626131) (lf 16644595832) (lf 99516339626131) (lf 99516339626131)) (node (lf 11611185293) (lf 8264952087519248678956) (lf 11611185293) (lf 11611185293)) (node (lf 122609976533143) (lf 127552879132686) (lf 122609976533143) (lf 122609976533143)) (lf 1007715)) (node (node (lf 15944730714125) (lf 1135023667417153620) (lf 15944730714125) (lf 15944730714125)) (node (lf 1098979476296319140) (lf 990890333708189708) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298167940976811278492) (lf 1153006175592775706) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8389615709)) (node (node (lf 35736342749213) (lf 116559910174766) (lf 35736342749213) (lf 35736342749213)) (node (lf 8389042221) (lf 16577839214) (lf 8389042221) (lf 8389042221)) (node (lf 13134568226422340206628) (lf 127556637229126) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 9482770506747171569856))) (node (node (node (lf 756688309476966532) (lf 3318163) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 89464347826477860678582308) (lf 9297933718055750565916) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1925315) (lf 8117288045344570212364) (lf 1925315) (lf 1925315)) (lf 68726792429613)) (node (node (lf 10268893319) (lf 1026927927893983260) (lf 10268893319) (lf 10268893319)) (node (lf 97318524477583) (lf 8265006131814288850990) (lf 97318524477583) (lf 97318524477583)) (node (lf 794709) (lf 96766955749396) (lf 794709) (lf 794709)) (lf 9224480056518695862450)) (node (node (lf 88521223397525) (lf 94568200896536) (lf 88521223397525) (lf 88521223397525)) (node (lf 2023615) (lf 1062947927880466446) (lf 2023615) (lf 2023615)) (node (lf 122610245099679) (lf 122056528871456) (lf 122610245099679) (lf 122610245099679)) (lf 1139548161054703836)) (node (node (lf 123708011454617) (lf 136352327729216) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575583) (lf 1112518865902731368) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118798918) (lf 129757271130206) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260685)))) (node (node (node (node (lf 1204359) (lf 3244321) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044227608610) (lf 8264843990133075312664) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197695665) (lf 738665111048454152) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121032807) (lf 1153049056546455632) (lf 8121032807) (lf 8121032807))) (node (node (lf 9961593105863866925062) (lf 3424633) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8560081976655523119240) (lf 9371900838335818137628) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14966972559) (lf 891789697402585100) (lf 14966972559) (lf 14966972559)) (lf 1144045712696983726)) (node (node (lf 6789122479188201341064) (lf 954870335063883822) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737416605737) (lf 1112466082901360648) (lf 35737416605737) (lf 35737416605737)) (node (lf 16846151899) (lf 8560280123490093989908) (lf 16846151899) (lf 16846151899)) (lf 2040055)) (node (node (lf 52229017165839) (lf 102265185058846) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711688377) (lf 16577232932) (lf 16711688377) (lf 16711688377)) (node (lf 8657838173) (lf 8191246171619522560036) (lf 8657838173) (lf 8657838173)) (lf 2105473))) (node (node (node (lf 11074084997) (lf 3473717) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 6641539521041959993372) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575865442498) (lf 990866690986868744) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 128108608659625)) (node (node (lf 14161240211) (lf 13087604776) (lf 14161240211) (lf 14161240211)) (node (lf 3288703013) (lf 6641602578033813061672) (lf 3288703013) (lf 3288703013)) (node (lf 134705007206549) (lf 8559982882616152113166) (lf 134705007206549) (lf 134705007206549)) (lf 7315726417)) (node (node (lf 102815008776339) (lf 1144021520219095098) (lf 102815008776339) (lf 102815008776339)) (node (lf 417811) (lf 806225706555179020) (lf 417811) (lf 417811)) (node (lf 121510733455517) (lf 122056126218266) (lf 121510733455517) (lf 121510733455517)) (lf 8389615675)) (node (node (lf 105014032031887) (lf 95669054717996) (lf 105014032031887) (lf 105014032031887)) (node (lf 3959857181) (lf 2023504) (lf 3959857181) (lf 3959857181)) (node (lf 1859683) (lf 999895880608383024) (lf 1859683) (lf 1859683)) (lf 141304359002361))) (node (node (node (lf 11208351879) (lf 3408201) (lf 11208351879) (lf 11208351879)) (node (lf 11745419427) (lf 8486258964412544385052) (lf 11745419427) (lf 11745419427)) (node (lf 745551) (lf 9445399575458545303564) (lf 745551) (lf 745551)) (lf 16846266603)) (node (node (lf 99516071190661) (lf 878297595049787416) (lf 99516071190661) (lf 99516071190661)) (node (lf 130304007577765) (lf 8265006130714777223212) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568553853078) (lf 891790796914212878) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2007267)) (node (node (lf 51129237069837) (lf 1135024766928781398) (lf 51129237069837) (lf 51129237069837)) (node (lf 516135) (lf 1112516660705427468) (lf 516135) (lf 516135)) (node (lf 69825498701911) (lf 8707908122574102265882) (lf 69825498701911) (lf 69825498701911)) (lf 8389501021)) (node (node (lf 10625612834976808796184) (lf 123157382692916) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 11658900736126495326236) (lf 1112516664597741638) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 130307497681061) (lf 14764703824) (lf 130307497681061) (lf 130307497681061)) (lf 3162371))) (node (node (node (lf 122891) (lf 3424613) (lf 122891) (lf 122891)) (node (lf 128104447402149) (lf 7822203199355556839452) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832738445) (lf 738667310071709708) (lf 14832738445) (lf 14832738445)) (lf 139104127590573)) (node (node (lf 10671546503) (lf 878307491057238046) (lf 10671546503) (lf 10671546503)) (node (lf 131403519221903) (lf 8265006135112823734324) (lf 131403519221903) (lf 131403519221903)) (node (lf 696345) (lf 8707655917696434176020) (lf 696345) (lf 696345)) (lf 8121131093)) (node (node (lf 121506572230805) (lf 92369446043676) (lf 121506572230805) (lf 121506572230805)) (node (lf 9076653869361316282518) (lf 1044933529773604884) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161194654) (lf 140748226822176) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 115457138711704186634747966)) (node (node (lf 1008911880453079196) (lf 138552693194836) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114325179) (lf 630578719991365640) (lf 17114325179) (lf 17114325179)) (node (lf 128108608643271) (lf 130857453863016) (lf 128108608643271) (lf 128108608643271)) (lf 3211535))))))
set_option maxRecDepth 524288 in
private def p28894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e2c18686a29f4b0fdc7d281d098d30e747c2811e87670d0c1fe83b298c331840b4815302da31a2693c3091c7d3186693817502c23182693cc7702ba349a7d6c5a70a6d3eae1a183b29f530c247d3c66705693e961b4842489bb1c9426e4fa38dee3dbc21b847a9f4320840ef48119022032c45288069f3f103c1ef4f9d85ae3e6e10582b8910f22844434f998cce0ada229c45319493e5e25386f6912f225c36c4f958f123cf27c9c02104913dae18486671ed53e462288c409f1f3dec37b4f8d8b5a078a77dc0f51df53e2e2ca810f03c13e26085803101953cae0e08f2a9f0f1fa4404c8a710113e161ba84249d2f03d474b4f83874e0f727c0c7f71042079276cc7251db13dfe08580ca901722644054f7d8416092a7bdc4370cd211ea7bcc66b0cd21bda7bbc1df1eeb2044452881a9ee70e941bf4f7186123cf2775c5151dd5209642a88249daf1c9476b4f6f8cca198c37b4f6d881a078a7b5c2bb004202aa7b4c3a705753d9e01e80769ecb0d441bf4f63815e03227b0c21305753c3e2d98f0e9ebf1e4c2c04f5d8f121a8a7a1c0431e853d6e21b86f69eb300ec0484f578cce0b5c5144f5584160aca7a9c595021e07927a8c20b04893b7e0bc8edf01212136453884c9e9f0e742124f4d8b1a14da7a5c11b06fd3b7e235814488c3118422f8ede9e9311e415d4f478a42052a427c88b109d1fee42a87fa9e8b01540534f4385ae025a410c88b10413d063338f1585763c5415b4f3f914e21a279ec6670d453cee333847a9e6f14543c48f369e73145479bc5af0b013cd6184866714513cce38787709e6302e43bc4f2f8cce0aea796c05501493cae05c8f298a420512793c47f030e0242792c02f010d3c8e39287210b093c8639287210af53c7e2368301041e0ad278ec20b00553c6e1b786f30c193c6614680769e2f0bfc05348179116205a78ac20b05c93c4e10582ba9e2316ac6ba4f0f8f121602786c05b08853c2e23684670c021a72784c20b04913c1e20d842106fd3c162348f03868e0d140154d858b3a16ac6c24f018c02110a711c309014d20ee43b883a9c373c0470d85910b3a388a70dcf011c2a162470d4f018b2616a42cf8e109dff0a6408d80769ceb11f473a4efd80fa00d40b180849df701d403983a102453be60d881b506fd222643b88888b070e84093457f8b0611c42bf4ef788e611e42be4ef581fa136a759c72107fe3aca3ccc7210f313bce3a487709de30e8c1514eef8e7a1c6c3d086990efd1ff61a080db072e0d623f3c7fd114a1f9a776c36906ca074a775c5b10aad3b161fc84268fd722643f548ab9d8a22aa732c71f1cc93ba61d28e649dcf0da41b281c89dcb22b44554ee38a2606940984ee183ea10aa76fc0af02613b760988edb9c961fc276cc1011daf129c26e4849915a212276ac25d0c1d3b4e2ed86f69d631c7c1d18eb09da31c7c32187329c431b3c36286b91c413b3e38f8eb09d9b100c3504ecb81c6154a420c17318d11f8e3f188409d931c843a187949d8f0d041c9871106b13b16456889a9067224c419485990b2227e450889e9d871c343b9435d86820d72760c7430ee1073e1a0839306b1072e0e58375039d3afe0f08ebd8fe63aee453881c9d731c443b9485b8fc6216a75bc5c30bd1225638f870b07321cca3f2c7e5112a1b6275ac5c30c1d20f6454883c9d671d3c3cc48438fca210c1b04831914220c2442c8ad11093ac638287329123224c4484eaf8dde0dfa756c3430e421d3c37b435786820d5a1adc34106b53aae6da87591b5d3aa63308a289d4f06141014a2984160ad2512ca2909f22892752c0f902493a8e1048268901b222c4064e85894e131a3bcc51b02890d561a083548eeb1de436e87749cbb1c9407c84a709b5215e38f87071d0517c61f4841506c2397442b45eb8e3e3a12217c72304c2172430641298bd61b7c2f8412182520da4090442b885e0d942154ea1835e3a7e05c81449d3b0e841514e9b83063a6602080909d2f0e740f581269d2b107c20c837e9d270b8c240804301253a461cd82a31d1f0dcc2134e8d88fe01040c480908e730e7c39c44438866110a745c71f07461ce2265c39b07420802261c4c30dc2132a744c6dd0dda1302152c2dd01250a7e14f836705493a0e1d1873694673a0c5198a3709c628e2743c3a50e713a161d287369d0728bc51a84e7146128be27684f9145d3a0613285c30c1939fe38387309cfb0294053807500e6040420083a11c8539ee17a86a09cf31fdc436c88b10d939de130825f0d4139d6330847a9ce7196c23d4e7184261bda737c2db0d0d39b608b80e6905b21dc4164e6b8a3a1bda734c2e9013d399e290847a9c8f00dc723808780fa021a732c7050e69027e03f809e9cc70bcc0534e618042006c14b80749cbf22a444b485d914a217272ec8ad1085396e14480749cb300a401086010885395e08481e09cab014c04f4e53852201d2722c4050e863912728c7f11c9f22943fe4e4d822a0dfa725c8a51021392640988a70ffd391e11088298fea22644144e458e4215cc3e087989c871c8c12e837e9c830ffc3a783b29c7f12840554e3d845608ec01541db87d6076c20a4e3b8e421a6c71cc2650c2538de30b862d159938d612e860c8bab185c2e085d49c6703e426d4e31852a0a0c1bf4e2f80c6111a716c5c10bf1089e11382350055) (ReplayFast.packedGroup 6 0x1a2285dcfc90dee197c23d50b986120aea85bc84710e542d62499002a1670b5434350b18cb640323f3d03d0fce01aa84fc493213d42be2f1847d05be0a2c346864f048e1db43b590ad87321cd2855c0bb09613f7e32d8ff081e33f7c1ac40eb81e2006407550a985b20922853c66105aa0ad2852c5230ded428e23e86831f7b1db43b28fc91f7a1bda850c1ab2071414e0ab9052a13f069404e509d890200ec84dc2db012542662508f2ca12f0b5414b8332a12b1fcc045509380aa079c0da81b1212339f4038508f8ece1bda846c47d21171dac34150898ffe1fcc0445087872a1c5c1ac508587fe1d3c3ce4ed38bc23b4a841c5c30c19420623384730d0d41fe25384daa0fb3eac3a48688a07b125481e507b8cb61a1a83cc0ad026941de1798ea8a0eb143c09a50738a1a14d2726c11d1c9941c626b8104a08f1434823506f8ff60212836c5e30d0d41ae1738ea8a0d30fec7d55067827a148c2928e71057106ce21185b3066a0ce41788e7d022a06cc81d50658e1e1dca785c7891e15418e02182dd011d418614880708af71e242bd505f815e056c098505d8ea20eca82dc37f20b303ec07f802aa0af393c04e5055902e200404e5053815e04c2828c4c70ab1413e169904b0036023a826c01f00e5412e1698fd2a093180421f4e67893a399a823c5890a69411602d802a9ed308147b4504180864102821c83700e1410616b808ea07f0b4c047503d809639a22eec20d0bb940ee21182009fb73f6c1a7503982ee3a7a81bc297206b045c03c50338dda1372818c297066d40be02a8feca05b1a9c2bf85f3099a0d3a815c209005540a62118336a04f05c401a808a88c7118c29b502582ee3d7a811c01b056940862908898a03f1e243ec4ff5808a3fd280ec05b00e9405e725850f202e04c21b0c3611161406e25c8534a033392c2878135202f004442250158a1e404e0578134a02300fc14480709fc3105c7f0500f805e02127b3c1171ecd403624c86010d41402e28988a4a013012c04e5007858e3c92802c11102320dfa2eec5dd0bfa172a17fc2ff094202a2801c04b013d400623982b49f6f126c0308e229ee3126c03080aa9ebf02e40744f378932110278dc60304d13c3e1748e549e0306943c18eff80120272771c06110f939f6140829306fd38b624d80610149356602587f11c9e027a517c05b08663c72456c3a7115312847b548a780aa39f2452c0351db90c36250830c914300f477f4899893a3c3a44bc49d1ebd1e0e0408ee28e57141c517471d8e3a38b22fdc71d0bf517de38e85f68bf31c742fc43ad867a0eb238cc7190e551e0638d87808eff1c6c3c1443b8e361dfa1a7c431087504be040812e826b020409a4133810204ca098c0810261028603f80a086770cec1a7409b80fe026a04ec07f0139021603e8084811301f4044408b80fa022a449c1771f6d22062508f7090ff127c6ac487d89323c0243bc49d1e6d0d86450836090ab228443f485390aa214a40cc8551031203e42a880e900b21544024847914e211a413c8a7104d21c6449888090cb22a444b4863915221f2425c8a9109520d6456883490a321dc428401591320052422c8a510891f7e45287de90c32294438446590ca1192423c86308c92116430846486c3211c1b047e1908a0d8200ac7e100291f7e3ef80149cab123c03f8e549dd31c7c7744eef87e23bba76ac7231da93bd62578ef49da30e8c7684eb58e463ad2743c71f1d0d39fe38f8e7e8e731c7c39c4e838e3e3a0a740c7231d01111e2198446887f10cc21f4e2f886638ba3cac7210f291e76390879c8f2f1c843cb44b1886a12c239bc71f0e6d1cce38f87328e631c7c398479b8e421e6a060c34701811cd638f873486b30d041ac460f8e46183a71cc7231c71184e39186128c171c8c3054e358e4638d2306c7230c1918463918610888b10cc2224441886611022e5c4370b95396624c8e589c671c9471944d98e4a1362270c72509c1136e39284da89bf1c9426f430b89420c2a374c6e91e353aa616c8ea890af190c42b488b80c2126c7314875911621d276ec07d02ae02bc76e808a9fff18241344ffd804a0ab40a44ffb80b63fe601f8e5a9fef0b445144ff586fe04641a880e69fe70b441244ff1893211ea7e4c5191f913c7601f8f1c9fdf0a4c14081ad03520dfa7f6c1171fd700f40394fe987621bda7f1c1171f5e0a4c1408ef91fc607e27f3c46708e2154a7f2c2f706fd3c5e2508f169fc73be420b832d06fe01740514fe1883a20da7efc04504913f763a482b8906f015c41b4fdb8be619227ecc47f030e0b4c04a483780b20dfa176c361108e228441b82ec9faf11fc0c38f589fab05ec3bc407b852e01e603c801700f53f4e33382f505693f463af85369cbf043c2d081e48db30d8436c8e5f1089093e147837e848f093c00d82468617017c18580a69f9f1c343bb4fcd872a039a7e5c1bb06fd3f2628b86f69c8339047b84fc78b2a3db27e2c19113013f0e14c837e9027229c4094f3585ae3cd27e0c02501d93d861cd84249d7719a47b048699d7621a27dfc72d0fb9356629081c11ab11fce45387f29f7b10d423d4fbb868639027dcc4fb0a7135660a2801f014931ae6ac8cad02c231aa6acc15d02ea35627dbc1ab1e613ed63a687989f670d9409242ab855611ea7d8c30506fd3ebe02a8f66861b)) (q (ReplayFast.packedGroup 6 0x344667b8d2d015e3732665cd2d199602bc67b470188f211ac34143878e020e1a566c89f111d188631086350c722b32629cc63188a314c0578d3699bf350466b8c971bea22946844c4b98b631b46258d351965327e6a48c9f1a22382c4528cdea3cb11e42388be78e461c8434e4bdb97ce113c22a8bda97cf2f7c2248be6971305740444b7f80c6110a5b9cb8916e62fbc8eb8b7ea3c701140734dcb9b96350a6e6ccf702ae332a69bcc8b1a6a314a67fcd3719fe373469a8ccca3a711d41b880671e05372e6858df71a6a3362665cdb10f06331a58acccb162a474c69a91d89997476c3638ccb1b9634d467e4c39889e115422d8c38a3c311e423887c70d39477e2248bb2a3bb2e145c1c449170534660578782947f06940ac8a3e99c717f439b4a418a3614545208d5f1a6e1b346aa4a41a3ba29040578d1902b21e0c66686cd19c534666e686cd1c31290667f86cd1a3128fe5258a3f078229028eecd231c4e475c672444b8a3614542258b1723b61b1c6d951db99c2345c70b91d7815e34d60ac8782962f34d43638d528897146c8eb8b1719a2112c66751d98d7e1b0466451d78d7e1b046974b178a2a2c5c8e951d5834a341a8e9c6bf0d8233e258bc0af02b21e0c58ac6bf0d8236fa3c1d0d91c921e0a589cf2f1d760d147e44a338d361f4a395ca330e562c4c27784e9162d2c4e58a84fb16311cae280872b09ea2c4a5bece5516fa2f748618b82a2cf011407580e90682459a8e8c6350c7218ac56542ff8a32146c235847508e20c2417f91cf20ba3d04797801b1e4d473e0fe91a31ed5472e25c91caa0af012c82b87f0a39b3bfc09851cb82e246d4423ce790a6920d602d8440905f143424288468ab720d441745558aaa11ac2ad51c982a20b1c0444797875e0ec43cb51c781fe03d403951c580761a328e1c77d0ad5470641b8074a1233934848505f8a1e417a8dfc2db237b198415c51bb8972411a429c85310dd46e608b803d082e10748638837016e42428dbc4811d31200e3fc8803010e000404e51b5806a05c404250ff8212053c05780cb100e393c72590fea29b01cc03a80f51cf91a36240914c8d0b1a14236868ca3670994306425f80563c0c12f837e8e8f1d143a3847aa3630e9409351af87e210ea8d6c017004209328d5c05b10f946a623f81870aa5469e3ed87d90e0a3a0a8d2c6671fed468e1f98faaa343018424d80a6a33f1c443a48fab06ca0fec7548356a33b04dc1d9519b8cb61a228ccc7430f313d362868f4ca32f145424e847aa32b00dc166808685ff0bcc33384a11e2e0bfc23d802103564174797519385a2082c23c851b0a3228a415c82f11f55464616e8096a31f060404a42a580860a928a7d14f1d3d463628d8552a31711e42a951898b5e15ea8c3c0410312025a8c2c521230705f474f5181805e45fe0b58084a2fb146c0a4457b893a15ea299c15f0a1e14d2232c46510da14ca750c1771d4145ee38f8646a2ef05ec8bb51798ed616d42ab84790d0545de0d781fea2eb00d404348399c9e20e28b9c4330b8e170c01584450886125c77a51718c0a0dfa8b7c497088545b67279160a2d714840e851698cb61a8a8afc71522bd42e633390b8a2cf02dc1bf509b8902426a8b2c2d322c93f967f281c5838a02928b2c2f30126029c23680210569451628f9144a2c7082c863516180a6123c04e515f847e0d5a886c10f221945762b484cd0881456e17480a0a2b30a4412548a78936016c22188a7088144fe01d913e9cd31254734515788fe06040484387870e1c628aac5570aa61c3c3a286f6a2a702bc89043ff8e9e0ffc3cb5151880e0cda8a7c3fd029145361708092a297065c0f05149833e163c8855147a0e643ec402886ea28b19ac23d50ff809643fa77dcefb00e5450e0cc9008a21b012c886514185a6025a89fc2d3012544de02a8fe51cfa44da89ec5cd1c8d44ee0dd81bf1cfa44e61bf913782363eba731c0551cc53f0e1428fc2a26b0bcc84b51338a2a39d2898c49110893f960528fe5014d44be1cb8358901f203c43750a9841642a27d8c3011f6144b627481e0a25707140e3837e9fcb10047f24e5b807e015472d5129895e1372839c58f20e5449e0bf912581720522891c231005544860cd911f8a2604c288ec40706613f2e0df8fcaa237143c0cc813122333dd40f050558a1e066482a8130a22f046c41b5115841e0dfa889c021049509e6421882f04f13dfe25c8f7ea22313dc887c4ff03c13f7e2198fdea21b067c2ca910ba1f644260f09107904220027afc17f1ebd441601f8072a207044c1bf510180ca0dfa87dc49321f543fe0cc8461013943f605780caa1f7067c04e50f980a6123c87bc19902a243d604e8e5101093fce1058ff2a1e711f43b684bf0ab143c632d8e66a1df0e5c09350ed8cce399a875c58d0a65439e24090e6a1d312041718043012d439e16d8096a1cb12041708094a1c720343fb50e18c0a111286fc2c1010d437610985caa15b1c2c85648a5834a2292830c03f20c1436e17782b4a1b3124c0d280a0a1af02e4073822900554356073871701d1434e3a483b2a1a306dc24f8f2c861712841858ef91e59433e02a8e238942388a866c5b50aad432e107802aa19311f434350c781ce03a438b8356a18b1c541ae50c3815e055c3c150c1842617b285fc2450492179c1ac50bd8ed6) (ReplayFast.packedGroup 6 0x19be22a8db28b7f09b4238851b0a320ab40c2818705fe15040a68515069a0ea47a082e7199502d6136802d08e2146c28c82ad030a061c17f8541029a1454383834d07523d041738c53016a33246df8d2f1b820b3c5b740b58a2a146c2388519055a06140c382ff0a8200b4383834d04da0ea47a082e718a601f429f814d0a1633dc01a80850fe2393c2df8489013e00240068cff108a1afc33780b48b7f1c1c1a683a91e820b9c6298ccd23b20b3c05acb150bca0b9405a43a99f76468c3eb434d88461f72136c02d08e211ac28d82ad030a061c17f85410a2a142c380919b0b9a1c5438385e10bce0af416a87dd03d20d3467b85bf188a322c631826d075116fe01a8d2d1dba0e166d881a5198d0d360c38185029a146c28a850b069a16fc1c286d90e56345467581a50c6a26a2395c03501161fe43f8882d1c961cac6d190c31a551cae139834b04491b6670b8d17114a354a1c2c187030a146c28a850b070916fe5be83858d9a337a1a6cc47070a1b3463f8ca318ce0d3462b43a9834a26721c2cc8118da316c659834d834a0d2c4ce433fa33a468c100426d869631ea05ac7150e0e02d456b8ad509f6288a05ac0b5018a2b942838ae2816b2894513402d88e211e428d82ad05fe14fc51c8c4305ea1cac720802d05720b6415e85410a7e06140c3814d0e021cac1738b73188e02ce28d8c650a2a146c62985cd192a142c86c81a50f061ffc0078003067e02bc05a80b31026209c59f8b4118a204cc7e4822304420ea41d585bf070a0d3413686d896e70b9c5b9851b0a2a34425b9c70116e62ddc2ed8b6b1f912dde2e68b7716fb33146708cbb006e09cc1a5808b105208925bbc6cd19ad2dce38085cd0a362ddc5b98d2b170a33ac01b8fc90696022c2ed87f91aa620b4139822496e71c045bb8be509260b9c04487f11c9e392c04f80490d9a2dcc28d851516fa32fc608c5db1f912dce28d851508e2110c43e860716e63f225f2c51b0a2a34fa5bbc2e716de2ddc01a870105ce2dbc5bb85cd0a2a022c3fc87f1105a393c6088da317ca0d2c7e482250bb609cc8ed4c1185ce39542449003013e002c3668c1118430d2c1114c11984236a48d58d9e96ef14546834b6fa1b21e0c3ff800321291cae392871f0e552da66e58d0b015e350a5adcc4d18ba32d468c8c6e9633113c64742418a36145423c85dd1f9247745ad82359a9a00d45bd402d88e211e428d82ad030e0bfc51c8e410572310c17a82e5005a090462582370606080411a85dd1f9201e48e9860119c508d623884790a360ab40c382ff1472390415c8c4305ea0b9401682411896080418185170a2a11d423885e90de6170c78391e1046a018c2238a4181fa00aa11ac4d90a0500b651c8c4305ea0ab40c384791c820ae417282bd0a8206146af82e708e2146c17f814d1a4608d41258017005a2da42ee90dd0c0e146c28a8b6f1632314c3608a4096df146c28a850b01161fc47278b6f1caa327c2449003014230440d28c3a96df146c28a8d1114821b043638ce096d30b9c0c381850a82053428d85151f923bb45198e8301161fc47278e4b239e2ddc5b786c716d1473e28a851b1d060dc428b847116fa136c2234eed86c6145c28d85150e6e0dc426d91cf0c023bb28e7c471088e3bb66a68e8396862d6e59f8b5b1a322cea6a6c08b0fe2393c7258b7d16d508d617a83030a2e145423c8471046a35347e4837106c6474c151860109b610fa6a6c2f50606177486e8ef11465348e51c8c4305ea0ab40c384791c820ae41728541030a357c6918d4d1c4d39061a282131f91389e105803f0495357e0e7835907321f72691c03f0a2e146c23a847100b628bc78180c101fa348c7e44d4d852211c423c851b055a0bfc01f8a3904160ae4625853f188615046af90dd1d0628ca65fccbf1caa35326afc5170a2a3f2476a837109c208048f0872a9887357c5894a398a36146415685411f76468c3ec42ff8612029c0108f2f06863902156c5190a3611c415683091abe0bfc8e7876b0e02417451c8b12987b310c2248c3c9c1730e46e6cdd70892378a40bc8170fee022a6c6cc0108ae32926afc47908e2352639187210d4d28d651a8c83859e28de16182c91b1928d662982c50a7b0afc64142ad83f6146c28a8475146a28dc29e83fd055a41640e9453d946e28d40fd8c4b0ed214f42aa4c4b8a36145423a8d3703a60df407f80fb16260a9c015453d83f628d451b853d1896146c28a87090fae1e2c0e981010a05312e28d851508d611d420d84230122074c1be80ff01f600ac10582a705ca2c4c51c8700946f07ec28d851508f2417415c82b7068a084c18381d306fa04046a44a35989628dc0fd85150a36006c51a81d302020df41b8847920ba3cbc34d90dd1a933f243b485550e12140a671d1e10c99312e28a81fb0a36006c51a81d306fa0dc451c8fc90b86040410191e10a0528e63b487130aa928de0fd85150a36006c51a81d302020df41b88a370a7a28e258ccc6d189602bc62d4a3984061f343954a3788f211c434e85150a363bb42aa87d30e12338c7e44a3588020ff4797450394722c6451a8503146d2c662848505163128e627584f109e628e269bc37708022c4a2f8c31904a617c269ac4890141348e3038e2e99cb11546814b179bc206946684a3f9a46357c7138a3f19c92c5658b80af1629))) (q (q (ReplayFast.packedGroup 6 0x240984ccb817a06a40a24cc9872a0d52662c16d1ed932fe13e8209048932ee05b811301d932ce73c8088993f0a2419c4c8d8bce177c37b4c81893e029263fc487090a37e263dc2d91f3531be32d847d232e3ed423d4c5d8bc61204171907a98a70bcc6298093002e006c80080a698a70bcc233846d20464592628c2d309021984049801b056a0ae4178907c989b143c0aa8130989705b42c7850d1fa131160b4808a988714344308e4f0b1e43ec0cf804922b930f61638086947f104c51f4c3b8202136a5f2c5e30d092e1629b8b7da0de21ba5bbc52109a202fc2584847908e022a262c70f09892dce7d582ba96d306dc7164b5b9db602125a0c84701112c8e03290e09643018c8804b198302463258ac3a1023d2c4e3c187f0960f225c3094b0186960afc5334afb82ba1e0a56ec025003603b256dc0451f820932568c20b049928fe2d681e4947330cc22b8de4946f10cc7f84a3580c2126c2204a3389324122512c39d0851288e07c84dc902f0dd41b281268433086410d83e28faf26544c584e713191cb600b91128e57265427c898e8db325d44c280c5131518f60d290088b7f0b5c049444b8592022a1d4c47f030e02521a6c4050f350bfe6618cd90ba2335a156c4dd22de136a150c20908ea00fc02c802a826b02bc01a881702690a7e51b8c8c846b1da47df40f781ee2b8456c83b515b903de07b8adb07822b4a07bc3bb079a2b42059c45700cf11446e8402d88f2019c07b8769016600b42ee82fe805b00b407b8769046a150414f81fe846b146c28a905d1a6e310c1848234853f03dc3b48067005a11e423887c323ca1a743518fc90c0e1b6470540b381ee1da415080b30ed6146428d847905ca0a7c8f28e408543146c23c847105ea310c7dd86a2853f0ab415a40b39d1a3f5c01685190a3602cc7d583751f6502ce23580f70a823d0c8278fd70ed2019c05982a10e463f242fe85c30c0e0a7c8e8830c8543145428d802d01ee1da46218309060e08d42a0847908e21a743e181fe846b03d40e940f78a2e11ac11a80f71d36131c23580f7046a14fc0168091002e145472e84710166146c28c85bf1e860ea400d8f2f1466111c1a68fd706060a6c3898c390c9e0c3207bc5bf046a02cc033802d0a32146c23583a90fba106c225919b05b20a848f287131626390418186d904da03dc8028046889700b4059834d0a3614641d487dd08e207ac7b5841b0a2a08d472e853f00ce145c7a082e7060628cc31e91e50db23c1c8028e2f098e1c4c3228e9d23a2112c51f463d81c61c5c6af45bf805a02cc1ce87dc861b30f42288dd681ef11d4079c0f701e600aa17fd1e51f910ab617a830705ca3eac15c424185ca0ae211ac0b3005a15540f887dc81ab20dc015406780ce02d622b8bba80cf1b8c1a2847906860ae4379806704820af4621830905ce00b428d8515016a03547eb91ab16962dec0b7823481ab2cc45908b2523ae2c8a05ac1171651019e371834318860c2417a834508f20ae41b7836306e20d041a380b3005a11d415080d5016a3a7414d822700ce180432240b58b7e02d2070c489013d03561b18371068200b406a8e271efa011409240d585421b8c1a18c4305ea0d1423c82b9016602d45dd864f1796116459440b59fae0b92059c02d0a2e146c28a847508e21c7c1d280b51c8202cc0c2811702221cdc71982ad0aaa038406a802b05fe0c348248066861b11e4184830d16260d0c1bf42ff88f211c430183030d410ab623c84710f9a1efc44086a3060e074c0ff426d86060c1c1bf42418bd20b642f640b3816a00b41d287370e3e02cc0c38fd7024a0dc407a8fc90bfa47840ff40b3874a1cdc28b85151c661c7c720851b08f211c4136863d0d4210fc34e82f51f760ae4120830901663f22120c5dd0bb60b92059c2bd08f211c431e869d0f7e1a84173871f0a2e02cc1728241098e05342aa40b38a2e146c28a85e3098e15540a6823501662cea136c3591c8211e41368fc9068e0d0c1b88c430572049417a85bf05ca0a863b5870084db17f486e40b5805a0e9428b85190a36145423887690e121cb438587070aaa1c040a68185030e0bfc1508e330a1611e4238872b055a045406085bf016a09b41638a36816b02d464c46d986060c1c72645bf8b7e01b471342ad824a0dd407b8fab08823d0417382ad0db20af413680b516b50ab651a826d16323632150c02d0ed21c242aa81f10e5a1b8c1d2871f08f211c417a919320521f64350825d0f163934150426d8fae115466f402d855a0534511802d04da11c428d82ff0a2a0b1c36387d6867f271c4bb8501139909b628d8471055a061417f826d067e0b9c28a8b68867f00b4188826d0a3614641568187067d288e016831104da11c428d8519055a06140c382ff029a14545118b5b05ce0cfe19f8f40944700b41568187016916fe23a8f1c816b1b1c648402d84da00b423884790a360ab40c2818705fe150428a850b016a16fc396870b0e56108c17a87d91f760adc15e8a231932289462b86bf18b528968c981870a8231f4512834b15f62c041dd8b06944b174464b4a23829a146c28a87d708aa061c0c2851b0a2a142c66f482788aa335a3ebccd101121fc469d8de10f07392c72784931e011cae3378c87199233e46df8d2f1b8200d40d282cf1db91b661058a29049a091c181803f0545) (ReplayFast.packedGroup 6 0x4241a58f62a4f7103c6c152598ebe49627bbc19b1eee44c293cc653091a2112456c1971159492e085924a8f370fe43cd4f65808a3d926d1c7630ed2368a93bc609088d487e25083091102487c055527582a60792784c04305ae3c22892c17d224949ce28691daa16f020428990b7248d49c605e802aa4df16946e245bf807616fa936c233199149ae40580c88b7f11fc2df5269807a044c05b80e895830a3413e837e863f133c9234315863e0c54560526781ea0dfa932c02b016e3ec209fc113016e041207dc0a708de11cc24f802b0576028c07d813ea4c7066c92e52619f963cc2715c6bb0d9a38aa8b8c8a122e2110a924c03f051a492292fc025048949760a98f6c9ecb05fc79880b901de06ec0df8f64a46b126c91a525b8f122202928c50f24a149660f288690a75495e23f81891e85495600780cea4a711fc0c08f42a4a3055429a524f81ea02f43bc4e8388fe3a0a926c4130b36078a127c27f049d492e0b281e49d47180c751524986a20912408c1092262053c0578810a48f066c2898568a48b146c0a352278102489a907c521241d04fe1fe813f0399490e0b6858f189621a47b651f988fe47e2920c16903c5449e28d9126a47f169c91ec41103c548ee0b4816f19e1448e02a803f1e05090e12191229423091c7638338941f283c30f8a109b0305a40ba8d80838b01740e252398a1e057c29b523788d611e434452358e461c9403084469b0f05d46c3523385f606d405146e98dd201e2918d1a105f60bdc5b4849b00c21ba4221844100f21c8c71986f51c993ebe08b8faea1671984859522f8dd2468417d82f71c5a126c2198055007a480c7d78f03023644dc904922d8e46111a374d1a105f638b424d8f1700aa0a5c149844308821ba40808e42914f10cc02a8f03114d42ee23e90baa45705ac83951fd88ce47f2914c485244f144c4224fe5893e01547f241338a26066c09952258cc20bcc15b5223868e0d0c0a452218cc21a0a90fc1970ef615aa90ec49f0382029290dc08b109e0f7290cc5252149485e15c9069056948560d6902b1fe9484e00e80290489484624f80aaa41f02e40a5520d8e2a0d5a905c6dd0dd617b2904c72502020dfa8bdc72322f5481e74a8330a183198415c8c7b2181481638685eca407044c7d751d781ea048a68bc0fd1a2d34660bb8d188be30e242f851738dce45ca82ac15520a9419e23c9066a1af011486b511b82aa446a80cc0812031405e0409016914b144c452413582ae04d28bcc47d22f13ba616f8ee89ddb16cc77650578f5e415a622c02f188943fe01890fe97130b3c5c4402d8b6a00b2838c06320e141b616f906ca3630b648eb46a587ee1a9238ec6170e3932ee01e8cba997f00fc65f474187de1d028c3c0f9236140860d79020a02b056c80a50dd88fe461a63dc66118f519a633490dca4031c443fe51ff81f23b5a2eec6630bb93bd63928ef49da31c1c76851fd88e61a228fdca1513f61ec450b40f181e2091a8fcc51b146d3ba614b803f0bc60924342876b004201dc774864ea3ef125c2199132a3eb146c0bd8556a3e707b47ea51f187ea0c3a8f7c6610d1147b62868568a3d71a642b550258966409268bc0f909aa345a8f4c7150bd1409601e811720493b36766869c9f7f00fc7df51e7835a105c0ff51e18b8618fc71a51dd8b62154a798c17f1e61476e2ca84cf091615a28ecc11720213be62008ef8a3af00fc148820b0bc609228e9c3a50e69473e2d58d4ca34b125c23d518d807640fa8b7c14508e202928b2c0d30055432633090c89ecb40ac7b2515d809643ea8a9c50d0a6d3d6e21a8f5aa263053c8a950fd8212053c87e4e7b8cce39ea889c4310a1a122c4224ea18a423a8282ec6610569310e2498c42963311fc58c414182824172670c19f0926163c2868ce0a217124c04e51018a1a44c278bc0551e2d4386160808aa1bf067c88546a583d6289234fc6a508e61a7a86ac0b9028540ae2198065205541f607c8122a0f70bd48d250798e2e038c897471d84aa1a5c38e506f871e1c627d5c3ef1f55415e37d86370e3141261c990238e220d5a7f8c7cd073e39927e0c0db03153efe14482489f6b100c3cd473d8e7a1e027d9c48920ae403a414c82904451d063a0878086b70e5438a823906b53eae3a085630f013e4e3858f929f370e641ac4f9387321cda7bec3990e160d5a427c84f0fed3dbe41882769ed710cc21a8a229e3b23440154ec5873e1f1c7624f01835605e476f8091003e119c0524ef980ea471c7e14eed8f1a06e42c04ce199c215a2402c80510f13b760cc815101421ffc3f98813010a000c0974ebb85863262741c181012d34de69b8de49cbf0b0c72ec1750111395e1a589de9c5f00dc86f4e278c0a3a8a6e5cfbb0afd3706030802a9b5305f474c463d892618f26d1c6f71ede10dc8cb4d9f874e41e26c6c40d1cbd357e0b38e568263103c0984355872e0d526a9c7f31026021400191209a9b042c0f04d3788923762691c3af0565314e1698c52833b013c0ce809c9a3302e481c85230ef2345e86a84c101d1345600b8f929a230084217844299ff00fc7f946118c1618443758ebb1ef60dcc2908faa99c7170c3054ce190f2201404e4cdf88aa37f2666c0370592021a22fc05505260a0477c80a282631d741ef409b8332078c40e881b1026393c050809b08be)) (q (ReplayFast.packedGroup 6 0x5cc6b8c75f0a7521e625c897888171c441ae436188a230aa058ce5b01610716205836081633c5c0588bd701622efc0e286b3179d071614b92f2816307140588f171116376a22fc87922610bde0b89027052739e48dd41c59e2e02c42248de6816302c40e2888b176507162248bba8163314c058829308be07149178dd501620a4c22f922f05ee323a69bc2d524490bde058829308be0bda42fc15d08950bde17b80b1052648bc6b88d8f1a7200dc2ca8dd10dcf144c0cd815100fa12445ad808500221fc443092290d2215aa149c1c5007a48bc02a92331f5e3f8c73e829321264aaa0e2c49f038a3f941b29136889700dc22542f78162015405c803d05ee029c051846f219644ea22fc0b100aa0bcc051803d01f6083c89d8e63093e11cc37383fd056e0b54224848d1bc23794329845e8dcf015417b80a3007a453222fc4311ae634ec2ca90b685ef00f402a82f705f644e43738e7c8163217c05882f308be4a2a42fcc5310bd21e69238819903221e242fc85f057a015417980a31df63aba539d01710cd217e42f80b114e61acc64b4a7390be02c417986b300aa028c0cb80a7093e34246bc8df502c63bf42cc900b0fee350441081bf0376078c73e915090bf222c6488d731a0602c442f8de51ba20bcc02a80a7093e37840518163032e378c2fa8f17201634ec16a9225266a04dc2178a72968b11cc23390bc90bf02c435686a91bc502c662980b08dd300e40b2834b0191173e07c84de816302c469b93370a231ab425dc6ab1bd102c669b80b10cda2d1464886e908bb112464740b19a6e4cec89a8d911a0635cc08582cd02c6022c3fa880b0fe2217402a8bb9177a01f414b806906960324068800f0012004405780b1097620a469d85cd0b9e48746f084910a22219442f861509ca3f6c22e51358d5a34da374c29700f2126c71692ad0dd203d426d83a50dc24aca69bd33f246244d469b533fa26a342c6f28d7b1932058c77e87f71042042c2d581e1032e11247168dd8a67b11246b8533ba672315401c8c7ca67300dc01a8cf28dd338b48eb86e8905305bc1a5882901154cde17992e0968b127c7314b43968a2d0c1bf533585e6429a902c43708d211dc34492050d0d4cce01f92f0a663204c439856aa16f133c85b4efb80363bea997c35500f131e60a98c78a407108c2da820299db05740ba8ceca273480c89c532d944a01c2800c5ed0e2a1c4c56e4eaf9cc60bcc80046e7822601ca2b8c57109b5192e38f87230db61b9c32546e58dca3aba995ca6f147a15845365329873a048a993c4bd017603a27c6c4111f194c9620883dea42b061490a4effa2d6052213dc28704f60dfa691c2f11a4531360cc8eff18994c8e28785388fbf08143ef532186f20d9c0914a1185be284298fc25f04c60dfa508c28b0bc628445f2531d8ade111a95dd2bb00f54c6e0af8782a6333f7490b53178e0a1dca98ac0b902ee0522989c2d50d11477628a818523b94c463ae8f4ca61f108c16a8338a61b11e42ac52d1822e4b448dc530b841e0aea984c42306614c1e3ae853aa5df0a2c9775305817205dc07353038226410a977c5e31fe5470e72792ee8b8b125428981a5238503561688289007e4bc459a820b048a492438a85e90dce10dc37585c5242e0ad405c82f101a94c0601e8075222e01e297fc2d105e20cca97ec3f90d454bee1fe81d0a5f31d8c3ec52f796ce39545d052ed85f24bb297ac41f06614bce391871f0c994bc61a0834504894bbe17380a0a5db0bf41bf52eb85ea0cca964c2f325914ba673287350e12156294ec34125394b9e17a8f2ea5cb1e2479ec2f51e7938fe7e980211c7d3af675e8084a5c70bcc7b8528b80aa028c0d58f4508e646849198f1700ea006c15d83b30dca1bac945860b04d14a2e96f928aa5c3108c81852df86860d1415d4d4f82ea05746a752dd85160ce2963c177258d192e2f7864aa5b71c5489752d985164b5e01f901ca5ab016c2224cff8bfe19a259ac28919fd2cce59a8b3306fd4b4e59084d7088d4b467f090109a3f05d468f52cf8e421a7a966c025003603ba965ce4d00f534860b781751a414b261688332a58f02e47fa52c585a20ae2961c3511641485628d8ccb030a011428d903901724852960c71f0e421f6a95fc20301ea07fa95ec3cd13814aee1778e4ca57348640a552b788ce15f2753c1171d4d4ad62f28711048d4ace327864d0b8617ba958c2e705a20cc2957c4990c0239ea956c06108813eb63ac8fac82af055c04248a99f7622a2955c13f09b21b84253835719750c7e2ca831ea25b138c89652a982a207828a9c58f22a54a9e02a811d06153cae0bf8f2aa48b05ec92252a5830a15525adc15116b64a9232cc437041a00aa288c6590a222112952c15122414a8e3488566a54322ac21d529f8cd60ad294ec39306fd47961a183451e5d394e01f8e529e0347947914017802e3c0294dc491244d4a66086815b01954a5e05d84c0912f16c428a8896a52b127c0db80aaa5271a6c32348ada0be22b480a5291832e38b28b7c4cd032e47b200bc017003206ac0bc916ea51f0d4407541b58e4a1c842bf41b18936110c7168605036a06c4946cfc32517393403c52898ebe058429b52879f763d02942c2e505694a0e0d58fd4a50341e41ac87110aa949fe77a8446823b00fc08e8f18a4fb0fd42134f6382a6) (ReplayFast.packedGroup 6 0x2e9623e876b23352e860af8084973b0574161808a971f010c8c84b8d8096442a5c1c7090e6926d64da831d13612dae04e8bba96cf11b423583f907e61d4a5a5c0cf09f6032237ac0610936110a379cbd122da0d0c63d8b2f13422e745a5919d1c5e1fc472782e70d9a2f2c188836f06da1bcc5b5830f1caa46ac5d946f38de61aec5ea46e38dc61bd41a08347098203ba5abc03d1cd92d3e24e8f5c868b0d141a0804504952d262408e9a967f0d141a384331b812cee0bd91389663196c23e9196964b0d141a085e322b127761a18c7a9343198496f483985ce479204ec09d17051bce1a28343217115063ce87d2827301bc036802a813b2e3c5c6836f06da0d8c1b88343013a05a40b2815302da2cfc5a1912716ad027604e8b8f081a0c441b68363084a2cc42a08139013a2e3c20683450cc20d0c15d82e7178231ec188836d06c610945ee86f306de1d5433f88390612184c4d080890ff220ec19386bb0d9a09ac3248bf893432e345a54839971a02741a089dd13ea26840448b491676086c72a8839064d26863fc87f110762144727832704324bda2a0c139013a2e3c20683450cc20d0c15d82e7178231ec188836d06c610945ee8b8d06822d3c5d0816901121fe441d832704d62cc4592867f13e904e604e8b8f081a2f04330831106da0d8c2128b8d1342126c219834306822cc44ee89e51c5a1a041df847b2276150409c8190934310cc5e083450cc20d0c15d8c7b06da0d8c212836f06820c3c59889dd13ca126433f8681077e3cec4fa913b0a8206540c8914d1cce04e414d89a1164a2d9c0cf8ba497bb0af45e0c345068646f25c6cb2f170702743638bd0970310344644b7b84e22e7259cc09308da3e7259bc14f239d2cce1b7836d068a0d0c15982b90cce0c3a598c343068227744f283c113f12cbe1a28343237d2c964da821b13b9267616d82b8813b2ea490e8b8f22da2dac244899d164a06640a8809d233a0af49128b9d057a0d141a18037010a1fc48e182b2813b267459281510112467424481990fe2393c04e804901121fdc41085ab08aa07840838b7b179600f414b8076964b11245c08b2517022674244914b029a2e343f88e4f166e2e0c5978b3100920dbc1b6836306e21ab435f8b3910fa2cca598c343068e2cc25c1c48906860d1c0258fb3200643ec0cb82e708b2052c23c852117ba2fbc356900d17e92cde59b804b1f6643ec0cb8b82971b05348078089059e2cda5bdd1cf16f52e0e1a18347171a3d1c5f84b81a3be2f4435f86ad179646ac5ea499d933a2d2c5c08bc1007641145c1805317652e0e2448e4f013a065c5c18343068e052c235913e97832e042448bc11abe012c5944d5f9c9e0d141a18347013a027c0cb82e71e92052a5e0c99d16492e068a88b4b133a206c9408b8122962c925c0cbc1164a05f45bd85a51702357c5945281a2a22d2c4ce86ef0dc62e0c8a5814d02fa1ddc5e08b7b17a21694433881b06822e040f0875f037603144f14c21807230825c1c03b208a2e0a8a8cb4b133a45449198b2588ae2c92919c47f227d267e01d9044933b0db41b8812b03922d2c0cc83430682267c4ce83bd05a6266a918c34506864b9a8b6d229175145ae7278e4b1899452e1b6837106860d1c0a1916b24452f168b687f097030d0c1a381970332067c5c08f4717892cc687d809d22962cc2917c19903c148a61a2834305aa46f2912c289266548765d480b1233b115c594518788fa3f7a822c345068e10cc8225151830244e28a6c433068a0d1c01e9044a297065c7a3513b86860d044c38985076a262289cc51b244542ee074839701dd3d962f090ba9ec702cc6144d7188ae156a023c6ad008d06fe26b84d10bfe18140df40479fca374402380b11855293e40d81e0808f011c64841bb82da35c2023c0470376377c087918102d6293a0ddc1bb05d508d63ee87d90e5e1e341bf41bb8376018424d9235255a110c26b84d10c0a17fc11a42fba522078211ac6ab177637a40dfce950b5e08d437b878725f106ee01781bb1a76054404287f10ca637847b18d3a8377018424d84330d1e02c405c817f1e6206ec0df92ad0886344426d802b0dc21bc425e80450c1a0d9c093835701d506fe3368f310376449c1a181bf246a38c40bf8061093602c4956844309b6181437084bd05f63d949599187073203aa7b1ce4b253600448908d3a980311546004a4f8b421fdc4108a4f03c1389e0f091ed10c2206a527c19725c5156e22a8c30808f1ab402344bb82ce324a023c0b11856011c175c45b1bc5011e7f28dd1016230ac64880b105d6011c017843300c23c0c24d923524760b3c04287f90fea20b44058d031b2212ec0848f6306961ba469d80ad001e00ac414821d088609842e6826b05e6193c7b8872f1f950bae0588c2b05d60b3c64842eb8516156c347831105e6082c7fb82d1056619ac0598f7107660d0c10a8615013248d40308f711c4e46740e08fcb210a0e04175455ba476059462b42eb949e299453c825307e20bac2ad827685f73f2c1bf82fb015530462f08c10a26f11c42ac51359c623a5419c50cb872e4a02533c34b05aa299a85bc19b2262144c9985093893e44ca373c5990dcd409e1d3814a889b306c2268d909fcb02c47f1c4511fb711246154f178a4207040a24efb8382483a757c5872295398e1c782769cb7)))) (q (q (q (ReplayFast.packedGroup 6 0x40ac82080b317f91d461bd835306823a7c23a87510a462ecc8b286f7047e099c3344a17a0f207dc0f582a1254a045c06980df03e2082c0418a17154640ac6098bc302ea05746358e9f08ea2ecc550916498273a8460990332345304e7508dca97870a8408b8a17074e101c1a48bc3243600bc6174bc3a0f207dc0f581f105424a9450b8aa304160af45d98e9f23464a7c13188bb22c92ece23a847922ca098c5144aa387e64a74392871f036a2fac0ba87d6942f41e40fb81eb05424a941a9811703e20fcc105855d149a0abc5228175142e2f0c94e4a17948a05740ba835301a6037c8158aa304c64d145508ab507b6282c4d58563142d2a861a98341047e2a82551d16508ea3a7c6a584cf11992a861bd826715421d4474f8c1308a2352a550d1a31d3e19a485242af87e60d043908fbb0e9e3e9c94e8f5b05520abc5d99164949b0a840f881eb07e61c948f2929c948b29145268aa10aca2aa2526c5630ac22a8a522ca47148a157c52653458e923aa43bb52a59e624a949a1c749234527662ce89b7063627629a0c0d301be41e48b28f1d11963dac27188cca67f14ac4c5533b8ebe14b64cb89ff0a5a282a99bd2991b6e1ab46d652998d8e47063578de69767007c133814508e21484350908485430e5c1ac86db06820fcc150823d0466470409242a187e60e5c1ac86dd0db6468c38a820b06820a840138bb302493aee1628eba854307ac0f8839706b20fcc36d929d0dba468c0a282a10249479606f80d32056138437684ad1d3e468a7dfc39706b2047c38a8fbe9f4f0fcc1c983410e42421494e820f04da3e9a8b2c0df22c90d6e12d835aa29300c425c929882af144c0ab504d822e45227e6c079209a3f348f24a4f829e06643c18a4ea3d7067c28684890b4a1ffc43991eb01414cce02d844109ae070c8b84fb98a1e3ee491c53318302439a97dc66105b231ec10586870d12179c2ef93190e923d6c37b852308f539fe3988e7f0e0a1a0a97cd18102d63e0297bc01b20954b9e01d8092a5cb067c83f52b39d661a7a3efc7df05752fc617a8f98972708cc57340e3932a038c96289909157265427e898a86b7095c01540e3932a0d6c4bf8b9317e218dc4cb89850e321bfc4c580e30c6a0e5c45546358e220d621adc99506b6261431a838686b70d6c31a92b2a58b1bf43148718a5671c6437f898b01c7038c455c50912e91dfe34c87a307e21c64455877e96730b5c59c474b8e961e52956c259061d39ce2508e72a55716d43b58554a31711b48c55291873e4ba2112c661056d087e019806a800b0894002821ea42f1d4490b528b8ba237b2861d0c31af11bae37886eb0a4d4a068d383369597188c5654d5d833e06646ae4ac98c6e187c3148ac8a18735ec2e88d629c93190476a4ba18d1e38e2459cef5005610f408184de912322444594af986e60d9414d4aef9e62449c0bf80bd25f52ba68618e490c792b860cf8d4c895702bc0ac80ca895312ac254814895b32e840af8b1287a70f4c56c83db07aa2c0a56cc3d315c20f6456943d3879e0f4c1e58ad895cf0e548114ab986820e541bf4ab787ae0f1457c4ab5956a2b9c55b856515dd2ad65748ab50abe2ae2574c5610ac62ba257ec3b707a20f2457e511980b601da866c19b22313a8e23e90cc9c7f0c2471f4e2b8d8e38aa13fc27f1d4520460188810a35316c48d4420d8bbe08328a7c0b9229d2c9601f8b24a253082c96248978372225a780c49d1e0104fe02b813ea0af0b7c5f24b93871e415a07ec0fd2251027604e8b9297d31bcc5f4502d893a40b28aac47922a949e63ff87f31c5d451e0849146a4cb16845a05225898606544c5501b8b3a406a8d4c515235148760bc918ca423060c020903e9ca339448c051fb892601fc7278845001a43ea8f2c079209a431c11980e6a23344c42cc814f021244628b8c05b22e141562189278a02f057c24a8199202e1fc48bf8001000641520e1c1c3075e483a8f0c3090382357a7bfc1671efd394e02d8e529ecb176c7b2465d85b61a2a106c20d0c0e19728efc18320c5470e25091c2a39f0e9c63d51c39c46199c1848021004611ec05481411e5d456e1059318a0ff12548ad4fa19f42200205ec063017a1104080877896ff10fc5bf907ea37f07ec0ff839d0249413600c904ca37b05c46f651a582ea112a8ceccf7097236ba1c2c3851a59464600c801f00e92c46010801b00e92bce8fd87a30f561e845884af195e218945795149807a34626a6c5951a99451e0b39148a0bf069482f8e4922c10a4e8da817105250d362cd877d134e0d3450650538a3605fc2a94edba45605ac8a3886f00021fec8bf4157806a414c76d8156966f066c59b8f7522613afe0b18ebf1df943363b590cca2db067c2c5850d0a6a219c4378e4f104a028418e81e2a2b305e47ac5151893a1a8289fc5210866469289dc521035e05e40a2801921cd44e692e881d1036204c7278c4ca217016c22191e100e9407e0d78fd4a01f12749724f5d8126006c90b4f478b66407a76cc5bd1d3710ac4f94e6d8fee2084733c59524c53706017808a9abf015490845c984c217243074bf983324582231c0890ff21fdc444886d08c619e25fac20b24c92fc631b838697df1f4439a4bdd85860b246c44bcba3fa1a8a32ec65d0b9515ee28a857b1db221da5d9c03f04920e54560883724e1) (ReplayFast.packedGroup 6 0x193c1978e310d0a023c1fc841913fb1b944fe4a4d847a0d5406d80df207e08f41308d9703ee161c20381071bda325c6bc81751f02112a50bce7d260108f629786db0e2a0d4c1a08397142e105c13d823d2322049211ec341072e098429786db0e161c541a98a63142e105c94e827b149a0bbc7fc8333047a2a82526c39700be14bc36d871506a6285c20b929d04c62982297c39706ae017c63d839706ae14bc1ac8423215a298c02f87fd03d64354831841701a6037c1308a4d0eea2aac195832d155e4a745f68b8b16be057c5514aaf8412098c12486590bd12aae1cb835700be2982550d02b061929361cb83570a5e017c3fe81f720f22932531c28b0c9e193411f8aa0940728345018565134d14be1cb852f024d29861688f54949b462c894452f949a0e5c1ac852f0ffa0d5c83c80d5072e298c1448a610c9a2a86420833294c71cd47f887d10aa9298614492f3068208fc980864f08321cd2526c05f1499297e52f8c7918d9297e0ae81691a51294e6a0815d192d29361cb8c7b06ad292e38f87210fa5283e2f1864e93fb1dd44fe8a0f14531d743ad8dee941f2ac43d18ab293fb1dd46f98e05154232724ddc9bb0f661e8455449bb95621edc553452f8a5e0e5c4dd8a2525fe0d5a4ddca2507ea017c1cb8357065e3d52297c39706ae14bc14481268a5f10641cb835901a61ff41ab826100be041c4dd87250e464bcc5f68b99024e02c483192d50a5e2dd45af8bdf0b422e2c87c8003223526ee1cb834108320d6498090ee84c318547c982608c4f182432d84990c221a8a312c6270c4a18ec52f477f89621d4c37b46118e420fe494e42618c220984420877f0ea121061fa872304ca4a723bfc2610c2218541cb83410c421c8c9768e808dcb0fdc20b90d518c1098602f82610dca3d52313ca610c4e2aba372c61104c208fc8e846a583e2036c08f461184c20a248778261047218441cb8341082e390c507461184c2017c308832d065e08a415940f18b9a18a4078461d872e048a30dc61b0c3a313c0b08c588c3b0564420461b82de33b2308c6330c5e26ea140c3590dc20302130c39706ae1b7c36d835501b641247be920d0c2a017c130929d07f2186c15e82810c222fc430646118c22187458583c3155518763128aca85030e5c1ab86df1efa483430a82810c56283a30dc3f9072e0d5c36f8f7d241a185430e832f05022bc430d862f15e90a0671a82810c1d18761fc839706ae1b7c7be920d0c2a1d44307860d0503126479e4261872e0d5406980df1efa483402f828106b609843a846118c220f141ed8a530c622a42308c6110786298c3188ab08c232c3430e8ac28a5f3bfc0a1426184c214ba140c02908ee0a0419682ba85031d44132847700520aea078c90b0c5a25a202fc39707e603c41aa83571efa037c06d86db0dba4a748d1820f0a620a0430a86e505de1dfc237802308d211d423b8e9f056a1a940f5832f00be09a40e88b4f0c211dfe10780d301be45941ad82670c411d465648e3715962c72372c355072e0d5c36d8531084a045c61c428187e603c41aa839706ae1b6c94e86dd041e14c48d180db01a6037c824920d050210940f58edf1d3e11d4235847922ca098c15a868305c914c61cb834108662c848b2428187e60e5c07883570db64a7436e91a306aa3df490683410a623a840938281260114c694e820f01b6034c06f83410a6207ac8dc8e9f08ea45941ad82670c8e0c32298c0db072e0d040938837016245940e884751d3d14be133916480bf083c02f80fa855f14c429789fc85430e3c3bf40f1872e0fcc150842504160b4407886e505de4a7a078c39707e60a84212820b05a23efc1a98a290ea203c411c82af25920742157c3f3054228945268a4b072e41e42128a290b5e418c1578ab58e3e1c943eb4aa397da2d7c5508bf6949b0e5c1f982a1084a082c1688fbf06a628a43a883411eb6459441b8e9694970fcc1508397084a28a43a887210e3e082c1688fbf06a603c48d18a2514964cd433085e30fa6074433e913f17b5292e83c83f305420e5c2128a290ea2050452587210e3e082c1688fbf06a628943bb87d294973f9c8c58f211fee0bcc0e840f1884a0b440788b350b0528a61cb87fd01b61c5450bcb35023d1d4650b839707e60a84212820b05a20bbc7df929f0ea2468a50bc39707e60a842128a250416041c94e86e50db6468c1ac87fd1e623a7c16880df08ea11ac23c8521145245945c782f3065a01247f985cd055e285c2c387cf246e29345518b4716b22cf45b0819f0ebe292a551caa3172a437c5b84aa39546437c5508b9a95472de4550c2cf0ebe29da526c2af16ba2fac5f98463859e1d7c2314a17971e0abc3908725148a2f1a157c2af168e05b45ac42af82ea05a45ca42a187e6082c0fb81eb03e20a8406f80d306a6285c5518a4d055e2a845228ab5253a41045ae4ab5a0f207dc0f592a503e21d448d18749208232b455a933f0a592ad647a8aa722ca1d7c1318ea919692a8e1f981b5182640ac94e4aa1942e41e40fb81eb05424a941a9811701a6037c0f8839707e6082c52682af15424a7437291a31d3e3b7c238847916b22d742c48aa31c5a2ad49a28ea926762d8255ac3f305522ad41ed8b1b17ce0c3a58dc42305ea2d943b98b630efa2c6a551cb1f08a22d42550ca170542045c06980df03e2)) (q (ReplayFast.packedGroup 6 0x6841508aa50dca1d440d082a120f208b619e898a823f047c30883e5047a0e3c11681170fa610aa116c75103420a8483c83e50dca1b6c1cb822d02450e3e3a881a1054241e437286db072e049c116c41b0c65047e1f28397071e457c3a881a105420a0437286db07ee0ddc2978611047a41e41a0870b1efa08b411987351e0e3e4c093811f0cee173c522861c8cef0fdc2bf8a230de212b458386488c3b155430e8e0f0892384230ecdb113b2378208fc43300b6047a1f2c75103420a84372823d03ee10ac3e8907911550e3e3a881a105421b942978611047a017c1f285cd071e1a9430e81f708561a143cf867714ee19cc38d46778df219dc38dcf55053d1be653c86991dde19c444886d28c3b41e452f855514ba1be4295871b09f2187453a471b8cee08946e346f989f2187455846a580be14bc372875103420a841c783170dca1d440d082a113010f963a881a105421b94297805f07c918767aa8f7c87cb0e5c5318990871f29ec54283c514c90a860f88fc08343068423f82a10ffa036c352871506aa00fc50242a183420a840fb8e8d21950a860d08e8d0c39068637286db07ee0f94297861100be41e41cb81a10e224804811821521d21dd43bb879f0f9e1f3439d871b0df22a841508a4314fe2a7c54d8a571f56094c1c7831b0c6e3dbc45846f995522a0454c8aa514b61bfc34c92a10df11c6e1cb9023008648045c9808e8df318dc83742a1834248041cb902321d21dd43e687cf0db61b941fb852f0c220e5c81192010086023c8af8b93132a1bfc4c18999140225fc4c8862905410686372823d20f2068421581f703e218ce4c590ad0e550cf627c899483431d4437286db07ee0ddc1a08f071566068483c8a4309fa13dc52487d1148d06863a883410db60ddc7838ab30a5e41e437281a114fe13f427b8a830fa22a020d0c6110dca1d441a086db06ee3c1c5598ab50c66017c1f28a8d01be41e404781a104663df445541a1867a2acc3cf839705ae0d5c7be86f9132e25fc4cc89950e7e094c38d838f20de226c4248ee510860eb40d0873c951b41e454680df011e0b5c7be84fd15210ace1148233056529765478aab154d18ee31c8a5c8c6718541cb875106821b6c1bb8f0715661b9411e8f930c76483414e86328c77185455a8f930ea20d0436d83771e0e2acc1cb86e51586457c119863392fe18ec3198aac95871d4455980df011d2ad61a086db06ee3c1c30e4ab381b6063a3a8c6db07ee017c1cb875108f2051c0f880db024528165028f08902f009415d47518a5e017c40b80db0ea12a762c7858b1ad1281611980929403263c4be85631331205e297805f0db60fdc86a87519e260d52372c6db07ee14bc02f814d0dca43540a3835508f23c4a372c39720f2017c11e852f0dca07dc21587cf0ea21b6c501814d08fe3d6440b4751829a31841308f15211a457c23e86888e8b119c89b46e5829a1b6c1fb852f00be41e41cb8751140243543a28c610aaa462c372474580be1b6c1fb814d140243543a890790e8a1554501477f8b22361232cc35301a6037c1a091650cb211d423b8f6b0efd280e5018d7502a634f23a2ca01072e408c92b814d072e408c874871100be1ddc3a28f9c940705b40b08d24940318743a8c14d0db60fdc297805f0ea228040a18147004a3d22500c14d21960d5430d804316710abe0a682af0a5926b60b9816119d5269667d816f191123ce0ae8c88908305d40b08c628ea3017c308852f0db60fdc20d8751215a41e4420857f1ed6268c47989a5135a3ae43768747092e13724d6c9ff135313e450949a5878e279c27c89ec91e715fc4f489a50b02147c75c88f2934b0e5c239849714461b8478983569347119c23585809083053486a884118d646dc3ba8e1b134521062b08e330dc21bb43b98841134727a4479c3c7141521064208563142a13e45004841934613e44d44561940615844d6855f13491d460a6907923160e5c2aa86e59e26408a2b0c5610ac6281236dc52f047a017c83c8397084a4a740fb81eb03e21b6c1ab835901be43541058b3905762ad48c586e48a5f08f402f9079072e0fd4212929d03ee07ac0f886db06b2037c297802107ea4a7436d835921aa0d5c38f884116722ad4372855523164c648af82330c8e1d44529452f872e08f41fa8425253a1b6c1ac805f03d607c486a80df06ae07dc83c8b39153a14bc37288f2823f0e5c8b2802b06aa00fc08f4aaf87ea098c94e4281872e034c1404aab878a29ba551c065093249da550ca8d152213e454748f391e23dac47984e709c623e45f788f4953b082c8b246a5872e1a92531cf55241928960b4815d1a491b96372817502ba2e1a372c37b06ee2d640b08b428a5f11a423a855284c311b4986423d84c2017c83c83970a5e1c443858715047a0d5406d86e5224e3a3451288aa94c326044c383c5132d297e5358a8d078a2a72526c4fd132928962aa81f714be193c14b8126942f285c4f783c3139d285e1ed83c713851b962978715047a0d5406d870b0db609841a086e5082e46e44dd89fd9ae2378a4ddce310c9d1b96526823d06aa036c06f852f0e2a1c2c38886db04c2017c1cb83410dca106450b81268dcb28944fe832f0c9e0b4c51283f90dca26ec70049fd87f21a1404789fc949b14bc38a823d06aa037c06d870b0e221b6c02f8341149a) (ReplayFast.packedGroup 6 0x253c3d1894a960f2c1c4a687af12952c1e3dc87b512dd2bd63dc896095e3235c3d788d895972b2c3d787b511f207d44a54acb91f625bc0fa87b912992a8623b8469005210d45504ac9a40a1d0c6464ac3833e43d2511c4350866235c28384ed116e288c4664ab5889237a2559c61f0c46242a484c63712112ac612e8612955f235434a88da82670e9c0994aad92520f0449a4aab8a8e03742614aa9876e0ed44874aa7918a2a961da88c695431a1c3448fdd1da52a7e007821c94bb11d436e8a5c953737a421984491bb92a6622a8e00952310cc705495192a62554470c4350866141c27688e114462542547c4e70a02238a546c03d02fa023a542c11320e12a0e73e9206950312747ca4a7f82de112a53dc51b230d056e287815b203529962d88ea694c7178c64b4a5f876231ea2d1c5a3260d297623e86ed0eca41421a3c0eb252e039a05fc347017e323252dc36706b232fa52bc4db227e1372524c6c91b71291e1328eb50d3929162f18a451bc6178c01f8d70948b00fc2f18d7108b630aa521c2c31b7129064d7831b137d12c626184b086e70dcc3078ecc902f205c0a44a0f860e199c9424a059b0605e46554a018e861c143df877093ff153c832435f864a09dc1af841493e3101c19289b493df1d243bb49ed86ca0d9c1b1836b06d242424f4c05724e11936196864c8ae304042b841398cfe3f3a092c3a101e604e409249e7826e434a4edc03d1f990cbe1cd832f084d27660f88f4e93a70e4c2124859871a105442c92c493672c8422349ab804a3cba39ac39f0e6904461c9842680bf044402f42658d3a099435149a99e7a10ba417d1451f1d1a462e4860f086e00aa13cc50d091201fc2d291eb105e1a4c34880a1100a15aa129c3e904a60e2413c49a58cb61a724ccc5a7260d1b5625e84bf1f4517666f7928b1b25175e2eb86d50bb1263e4558e7291ef23dc7514983941628243d889f291ef30448bc443f8e4a1c8c21f48f386d20d940e8467b8cf619f423d48ab8a2e11c47b2489187260e6c12548498ec21d9c7ad47598a1a1d648754843841e0c0482e484195f23d823fec2db0cc21284184905d056e008401480ab028219623e8c7471e651d461b983650545025e23f80968aef15dc61d473f84a60c6c731473d81b60d52395c3f703a11196286849108c901be144806f162201e412287150ff91c6e14b86f985a64baa378c17f0a363cc48a781d08dcb0b9c3bd86a28db70b545a28e748aeb12b42ba85268d4b4c64344467782fa46da32cc661090211ea326c39b04b20a6a319c103027d18be26884468c4f019430484428c3b03cc0914611859a3c92306c65b0b722d3c2de45c392fe0c944c44561808a2fd2298c7bf233114be1cf87328a5b0e7c3e88b828977100482d44a78802499a1f2c70923a50f1e3858f9a8207040c520433d8e123a12156c4a705590c363a58ec90d110ace01d82af852e4072150c2a100b2015c94642a180e601d41428e4c85031514260426784ce2eec35686f284cf2ea49188bd484c714342c58b8484b702bc8a442579ab23c9211ec58f23d908b65bd8b2884530d041a38b5683d735b454e8d6a83431d4c7ad41478cb62f2a0a1c11f18e612ec62a412d8076023a08fc1751a0a058c6ba406d806a01b2037c28900dd037e2248dd680df00fc68a807480db05c48da90e301a1017e02f823d072e01b41b9842503ee01bc12c80df05660d5206fc25704b64d02037c397047a01b41b9842503e207ac0fb842700be41e41a0806f023e1c448118ec70f86082406f80d321aa04b40a181470ac206847b580650055051e699816102ba37147468c8a828743544d18e9923ba21044798142825b0dcc212811703d607c410484270f9a1f0c0fb837b025a051c0158b2104ce1a7c0d082290afe268c26e91dd0dda1ddc5078621061908a686a8229236e19343108e2b1c2d08a6635918b057506862ae85cf0ac1051e461831b117d04b61b9837b04c63c7412f88cb09f2235a08fc06f072e08f4036805f20f2047c3858f7d1d8a0d640968147034208241bd82630cb106861e389b30636274a0a3c397047a01b41b98425041207c40fb90790aaa0dec02f83c70cb22abc133869f055e27c44e986991b9104b61cb823d00da0dcc212805f03d607c40fb90790aaa01bc4f781470a5a04b20a3c39700da047c38583591efa08240a389bc825b050c09689aa828f034c06f806d06f62364015831b155e276a08fc11f028e017c4f68397047a01b41b9842503ee017c27c89e8828f01bc1e38397047a01b41b9842503ee282c4d4811e828734c486a8143028e269400c846b0121047e83c89ff00de017c83c83c713cd01be037823d00da0e5c1b9842503e207dc83c822d131d01be1cb823d00da0dcc213842503e20dec02f90790e163df476287cd06b2082406f81171f2601bc298864922be178c04780b318463aec4c0406f84120dec133865880db047c30a8f93023e1d440d082a105021b9411e833d0c2a0e5c14e8e9d00de01b411c822907ca18bc47c802a87cb23dc015433d823e1d440d082a10dca14bc1cb83e50e2a0cf490643e5a3a2047a19ec6150472189475a85c30c1a189c75b411f872e047c388833d0f9a1cd21c7c699235d0cf611e811f071e0cf43a881a105421b9483c898f09f2262a1c7c1f70f9e10aa19ec6e50ea2))) (q (q (ReplayFast.packedGroup 6 0x17c0f781f5004e11d40a281f107f211a400e809103ee037c54d822d084e0e4c07380c50c3616c48cc422d8852017c0fa802708ea07bc0a281f11f7611dc01482bb0852017c0fa802708ea07bc0a281f11f7611dc014832b057107c6214805f03ea11a406f847503e21dd4948896d153507c6214805f03ea009c23a81ef028a11a400e809103ee037c54d81f1145223ec4b9861b0f4603a4296896e83e307d423484750e69017e02f822d01be2a6c141842c80bf10a402f81f101be2a6c58887750a9e0be44b088e70a02254a17cc7b711ad08b606f8a01073e11a454d84751706154451488d880bf10a406f8a9b003a009c116842d0e520be41c9805f218e41ec21342f99536037c216822d0852007401380e701de13141ce870f0ee21d0c39482f9084d08b606f847508d210d411687750aa61af638784c685f311bc79e428388de1ca41cf8f3d084d08b6214822d01be2a6c23a8469005200740118b110e3e0e7c04886bd085a488c665872906fe109c14182f91e35031623a84690d7a07dc06287358ab214b457840c58d7a186c47d88f911de2374755852d0d8a23c40628d0a8d7b11d423485570c3623ec3d988f4898b2a6c00e802701ce03bc0fb83e5162110a606f8a9b085a1ca4262839f0851131654d80df085a1ca4237847717ce2dac262842b045a10a41b486bd06561a8c3a187710e1a26ea262ca9b098a2bc2394c47708de18a61fa92fc898b10ac06f8a9b073e10b431484c48d7b2a6c06f84c5085918a623b846f08520cac97e44c5885600a47e9442d885a1b0c3558de6885b379435b8e0280eb00740118074870315cc75942818c3622ea116ca9b01be03c607886bd0d86378a078cdfd0d92379206fc0df120611dc23480f10d06178439a847708d203c434185e10bc6240c48c8a9b086a2c44262822d05023b4c1bb842685032a6c588842b06ae07dc1c0422d92060a041358919003a008c1b6822d085a07dc03844c5920624641b58363073a0e4c7ad838195362c4423a8469003a009c2158ee103de0514073809114ba186c56540f181e20a044838321118103c6481891908ee00a4078839f0c5103c648c89030bea0a04135867f22f603c43368a9b08ee11a421b8029003a11bc21986470e52184c8b483f524fa04441b1838111223ef448684c512d61e8c4b444c5886a086c38185d71b26220c3f1833b018612e426288de921b24bc3d1893291bf25543d189588e530a04135867f22f6240c483891908ee11a421b846f08660fe43a18e3b0222109c3948363073a3ef4832831b003a009c07689211236237c48f821b1679240e48188c8921711246d649079232241a481c9191206241e6d68433120b11246d54903881e2a6a3cbc4e712b508b61168ba88e5300a400e85e304950a0648587290502399485683630746240c3cb83b512091ca639480df086e10cc483890d1c761912486ca9b16362c2a483cb1b15362c2c485867f01be178423b8437005210d475682b885032c6c483890b15360a044868b0a85032c6c48589070e522a6c20191990502252c486c3a31cc90a0621a87b7128a15bc4a184e712821c3c140490b9636037c54d890b16522c1a485cb1b15362434483472996361ca44838a9b08ee00a496f82bb123a1e5c3dc890a923b2a6c486c7b512191e5e38f847708d210dc23787491f7a4c5a394c0df08ee10dc014846f25be0aec394871f0c862ca48518749262d1ca623b802905762c6c06f8a9b086e10d448e894b16163eec7598ead0f2e2b2438787b7128225142b78728923b037c58d891d15362c2c23b802905763aa448c8a9b1f761e5c5648ae708ea1ee43de831d125e25846c48e45163a0d2c81c8cf6923b11dc01482bb153611bc48e87ab124a3eec3cb86a10f7219044914b2988ee11a43218682963b103c2088d669637246423b8029117e0e6c3144ac988ee11a423786a10c7e1a0a4b6c8d70f46236a4b3c6f31775251e63d89098e923ae2394c4e7128518a693e8629084d037e0788de30866037a314c3f3057517d61b38e8e86e715bc26c40f18c2a11dc2348e7f12322a6c3658ba90c2a2c742fa843708660dcc5838b0b1636188c76a80f10e52251a311c96d0c52259a1b9c61512322a6c36586b11b6e0dcc2fa84370866188c1b3839b0c1e24244b6437388ee10dc237843306e5188e48c84268beb2a6c5648623156617cc48c847708de1b2c30f85f512963b341cd8426963b11dc2378be71651188e30a8b1d168a0e7c31189069593185423b84691cfe185c394c40712322a6c3948ac8968b0e8c58e4ac98c2a10d458389690d962c2c33f8ba9175a2b22394c72915352d0e39087431eb52cf60628cf296732f7464282bf18f917d62198db70bea36aa523c7070bd92466188826708d22a6c48c8a4705aa4814594846f25f52ca65e786b117ad2c7e7688244948f2464523847708d239fa58ec47708d23b3c39987070d05291e21989190622099c237847717ce2c7458f8b1b148d2c7e23490b2963b2bc454d4b1b88ee11a421b846f1f7a1d0c7614b11962225843d7896291f323ec3d788f896231ecc3db896e954302cc7ed8c28925724ac3d6893292332a6c48c92291541246600e868d08ee11a4836871f0e422d345cf82c905aa24643d1891696172c2c3d587b912e12a8616a8aa0961b1eac3da89729617) (ReplayFast.packedGroup 6 0x52475182808a7b19341fa801d004614f435e80728a7b0b94278c8c1053f320c29e829e846723641198237047223041eb88c48467236427882328a571c7c39087d4846723241e688c504660f4446044f188ee11a4341832909e236d470186bb1bc913c60638259086e10cc29584f10c1d14ae02f847700520074011846f004e1a743e387c90c4d13c614885c687232324154861283ef19c446941d78c46185c30f8968818f11bc23b81d70d46095419488d911b6230c46a805f0f423bbc4588887113e1c7446984f10faa1f4c46b86fb0c3e1c641c38391118a22dc1a0871503ee031c4e944f18c8615da0ebc05f03ae1f243e3863684ab10dc2198ab083af236402f832908ee00a400e802308de009c46488c3063a13c40eb852b04aa1f1435088d51e3a1a5c6e185991b9d14ae461831d00be1e7c23b843708de10cc46b86fb071a1c2c350825d0c1e185431f8719159a17ba0ebc32911920c745d4805f0e4210dc00e843500461e243c386f70a561f142b9856f11ae22f446685c703ae01cc45d8aab09ce232a278c3291186232418e8ba911b2017c3908437086a13c43c487870dee14ac2d98d668a57232418e805f065211d42348029003a008c01387dd1e3a095438488d50aa2232c34b852b1b9113c6464805f08de11dc27887dd04aa1a84385d0850c2513c602f843508661f1426c88d709e2233227dc36906f20a8a277c95109de140427d896089df239c2a988e889db13b4277895b0a0e2572276c8e711d213b447144f5886a10cc08084e089df13d427789608ddf0fec63d46bd88d200744ec80908c8b09648f841dd80520074011802711923c740ee88b68c6f00a400e8023004e189e5118f1c8c270eec46345e9889e37422bbc47708d210dc2bb8707046e1a242f4432980ea0ca414b85c68bdf185402f879f086e10cc46986450ce2184c34786d286532a44219843700ea3b5446a82890652187c30b88d70aee234a194c075086610dc76a88d908ee11a42f7832911821a2433a8dfc8bdf235423b846f11861a8434b8dfe80eb01d42e3c433154115ee1e683bb124d15de21b8a46884f00e4213422984524b421f2c37107c9031e1fc80c6818b1c1c062455389f223822a5c0b71509151631b873e8a5b0f4455b431f89160c7a1d2c3a51d4913762568576898b126431344c18036426a11ad2c1046910a62c78e26884f0b2441443e586d24b4a1dfc46d22a90ece2d7857a808f0754023439d8b8e40021c9cb3b24290dce0a78f76850705b491f4255886e10cc72441f189e2252a0d0c1a51a49044612a88c281bf0fcc08840c788ee11d41bb83f30341017e54d805f018e2c341b940c78506031c38280df0e3e07c40a6847508d2007401392e901220d8c7ad874902920be617c816f02b2319217ccce902ba315206fc2f9018e07c40a6801d004e037a02fc2f9018e07c40a6801d004e017c06fc0ef07ca039a02fc05f073a0e4c4a680c703e2053406f8a9b076628a21cec0c703e2053406f847508d21c143a18b430ede0d8c9744393873a0e4a1d9c47508d210d42ac8709098d0e4e0f882f9079624c217cd0ad018f2a6c063805f160d031e17c80c701be08b40f8805f153623241a0871116861e9c1dc893e818f07c40a6805f153600740138433018e03bc07391ff072615143dc894309da25121c9c1f1029a007401380ef06571c3c21a84c0818f017c1958929018e130c1c940c79536037c02f81f108520534234801d084e253c3d289450a8a250406383d5077e244c49a82a90e920ecc2628cef02d2024462a44c5804e11d40a28435086607b466584dd151d0ece011846f19d20ecc0a988ff015633bc65c85b123a910a65e886c504cd109e3a18721029a11d423480271eb61c3c2a98e45028a0efc7dd893486572a6c21a87a70d7a0a0c0f8814d153611d42348553065610441e583b919de24cc49385b11d650cae0a68475004e0cac72281451f760ee449380c7126d0cae4ac80c712650be60f8805f12960be41e5892e85f307c402f894b01be08b41dc893a845b1c4477941f186e62a6c3dc81f106e60be445d8a9b045a152c3de8960845b08b40f8892f06e60f344b7422d86e60cac0f8c37305f222ec06f8a9b03e2152c50087bd0f5625920f8c22d06e622ec54d81f115360dcc586822d05f222ec23b8437086a1c2c1e38ead030a44a458e41f1884e1ed40f844278052007458f824c845b08b47be822d06e60cae17c88bb01be2a6c46b87b111b22a6c2a587111d820caa116c05f153608b4583822d06e60be445d8a9b0a961ef457a432b865625943d3896086571eec3d68970845b08b438288bb05f2152c1b980df15360cac377877086571c1438f8f5b14021d2449583b512721eb449f422d884e0dcc17c88bb153610a42a38957161a0cac116442995361ef44b1442786e60e763da8a9a872713f44a0437380be232217cca9b01be28a417c432b886a10cc1b942f991b20a0e06f877484971c542f7422d89ca257a0f8ca9b086e10d40f8823f0e0e24c45868ead076a24f20f8c029003a42b412583a303e2258c5c18957045a13fc475422d953607cc743828b163907c63de8a9a818b10dc2f485ef0c86484a02fca9b08ea11a4214805f03ea07c41fc80c5045a16c4948919911f108b6062842900be07d406f8a9b0eea28a447d40c58852)) (q (ReplayFast.packedGroup 6 0x276267809c814b067c13c409d80a6338203ac7871da5017e12c86a080530da47c24027875e0522011c6f31745007602f801d050201d423b8437086a11bc3cf87cb0f8213c401185f30d3a009c1c6809d06821c4401480a511b62abc1f680c510921bdc39d87490876231c45883b7113e230426c81da818b0dac5d78bfb20460a2c96e823f0c8d02962f984370c2a2acc0eb82390bd900a604e84f100ea0a04014409d803a01d43e088db004e008c3cf809d118a0294458889f0c3e0e1a052c4f107da009c01185f3003a01d43e0879f155e231c30f843b070e1b5c44d83c9110a23042fc82a90221027627784f0804f007403a87cb11ad008e00e80750f96235c01188d50e46009c04e84f100ea1e7c21b8435118a22fc1c388a307922a9c41988c106861d2415486f711861c341198544813b009c278801d00ea1f0423b846f04aa1a8c04e88c50792230204ec4f105522a9a014c0a517260c8a013c01d00ea1f0427887230e2210dc21a83410dee1d241c8873b0f3e10cc013889b1dca236c1c7843b1742230a013c0750e461c4421b843506821bdc3b184f1071a1e7c38c86ff1d12232a011c01d00ea1f0430a80c711a9007614088c90052007401180271e3a132404e80750272153c4658437086a2a6c3b48763018a23141da88c706861bdc392871f0496233209cc8bb06522a6c06283cb1189031603a809d0ec61da421b843506821bdc392836b0e3e18d4276847508d24804765409d813a03140148027003a008c78e8281119211a4049809100ea1ef454d92c1027223149008b9300e2171a09cc281119201d40ee8a230e0a04e20eec01d08d2024c1da83ac82730a044648075086e10d45d486f7076a1d2446340c58502232403a801d08d20274152868d0c6e3df438288c513de2a9204ec28100ea10dc21a809d0622232431b871f0e0a0ca454d82670dee21243a488c7076a23141cc835702720ce406281db83e2234a09cc28b05122a42062c43500ea18dc382832915361c7c21b831104ce1efc46d828111921bdc39d83ed0e92231c1da88c507320d5c10a8029004e00740118f1d03ee1e0445a885b116220c445f8337071218b40ed841504ee22f40ee8251094d027614088c900ea0cac062828106522a6c960809d03aa0a7c1af8849075a01d4463874913ce27bc09c88bd0e0a234c1f5885911ad0eb646382a9063a230a1afc343118d0a7e140832915364b0403a83b508060a7c424834111890a7e03a87770e860ca403a832b018a0b9410a83b5013a0754014801d0046009c78e88db03ee23143a09201172607c445888b5116e22fc469883110b60e2c316835e818b0a041948a9b258201d41918ba91092031438889ef07dd0316191828106522a6c96080751752212404e81d5065600a400e8aa9075a1c1406289ef049a0a7c48843ad86460a0454d92c100ea2ea45548849005200743ed8b430e1a09341d6829f122a0f9c1f58858853f0f2414f867312590f9e48889e711f90eb649783c9122d0e461f683e7127d027604e83298992234204ec32909c601d421b8435013a0d0c3a483910ded027604e83ad07de13c2191c32311810fbe46083b7118d02761408ba9170202721d6c28115364b0419584e311a20644095807508ee10dc014843516861bdc39d82bb050210dc21984e7129e24d41f783ad109622bc21d868f0d2a38e44a444e7918e0f9c1d6884b115e139c277c3b51189139e140807524022e4c0ee88db014a35ac54e87808653138c14080750e4e139c54d8329013a2d0c3ed44e78e4e1edc273432980ea0cac14081dd0652154c46844e380ea1c44382870f06560074013819501da25447b584ef12c2138c4ae44ef89f21e5a201c0750e222312195c0750656100c387870509dd100e27a828106560774101809d00ea11d42378b4311a222ec46d840303ee3c845cb4403886e10d420186f689eb23442648a9a89e30a0446444e785022bd44a244d98dfa186438c44c985021ef4464432b80ea00a400e8023004e3c747b5832b119a138c465440388ea009c3a48763029231821c8c71f11ad0ca606e870f086a153c26440c7886e10cc063860a8497139c46b41f7849607da140c07500520074011802700be1f3c3e68626849715742af84f5119907c611f81f0846722fc462821b11a507de2b188bc818f11dc00e802308de009c21982650d221a72052c8bf064a232203ac07511b2029406381f7014a08cc46c41f7846e07da063c8d9018e11a400e824b0c9a0a041c880928503236419480a50cda0a02125c0a50cda2364194824b05030b94119424b91b2031c1948469003a008c04982a900e614f41fa86bc846719d446041f1886e092a052c0c708d211dc052868905522364140853c814b08cc0638259065207c4052829c83e30a0411988d9018e0ca4234801d072a07c41548093053e244c1e6890e814b2fa4140823311b2031c1948469003a13c41728091055215bc0528f7d03e315ec55640a588de008c05280c704b20ca411988d900be0a0429587d508060dfc9568789004e10d4011843309b2041439e857b03e2250a2b7c329018e0964119829b17d2017c140852b003a008c77c44f188d2007404984f08a7b184c4644281818e0ca4119839b0c9a017c23b84690a7a1a241fa801d004601cc35e8475004e10944ec8fed0552) (ReplayFast.packedGroup 6 0x4c023fec05308921f8e6b990fb1bc11e9e7279161032e39541738053091e217401e849d205a1a843c9860300e622848814741817205dc863429982620a64224865b09422f9c01e8055086e113632f8d9085331ef4098803d00aa10dc32d84a117ce0a6409a84491c5e1fc43fb8861104235cc0b583092132065c939882f1bc21bfc6f441358892377a098c4491bbe11246d684490e82113441891b50fe2393c72a817105ce1fe4428803500a6020c03e865b08623aa46c882c1026a34ec3d387e30892148481085f91bd20e9c09847a7832a0d2c4c0831b0f4d1d063a08fe28fc70a4c6f047d18bc636423a0c44d106246d43f88e4b089233443a088ad1a751d0622487411ae601548da87f110c247846f0848b0a1a163c90f444d8892377c3fe84491066097422687c788a23092226c7d1089211343e38de120be34ea3e3c4810f7a196c224849d0aa62f9c1f5851d0fc511363de87d1090231740298449099211343e3817905b6158c2f0835d02e62c02424c01b21cd20ce84e882890631124681482f8826169c0f147fd889220bc41887e98ffa1fa2418c25d105f11248678cd09053112464847e988a2301a3f1cbbb0fbf3b4c2b1425d889209723e8c44908a230323e6cb171a751a3687281790d191f1e6818c2b1ae6451c6f0459f8b3e48e23e2c2b50d0e081489e47bd88921bae2278de28dc305ac93245ed912a3d42293d20b0dd6149c37085ec8f771d0c3e087728f6706443d8c0b900551eb63e091988f4f06544bf926d13091e962248cd08f43184c93d8d688f330d8c1b782a325e11e5e83d8c348a8b11e42a247818eb63e7a3bbc1751bd9128e80f84a307dd1dc614490348edf0e9c3ae93248ec746f468f47538172082c015413f827e0dfa30fc47d0c3d1d3e29290a08cbf00fc1c6c2d90719147e287928888e7197c28f41e78b6a4234352847303ce3cb2386c4b7096a219215bc2d50cc2429c15b8025041e0ebc0a28a83027e06522e4c47d0cb60bd416a90b320ba466c5d2870d0b92084c39f47479df60ac46af47418356426239fc2f517e215dc959469f85ea0b547e98bf1066a172420b84231cf61a7c24e874f0f311cf60578159019d1cee738931881470b54051473585ea425a114c18504522992394c1e5020e410a393c4671e79029e27a81d0814734dc99a82f30042029c05191fd0356434a31bc63721911c761a5816f00051c6645488808e271d843ea471188ae2ff2385c19720711c260ba93108dff196c5a741358a1e04d405783a70fbd15160298e4f10ba027c2a291608cd34bdc8a045fd8bfa19a237ec17920c51bee0bc90408dbf1e2461b46db800200247bf468d8d1a006c170834c8daf0e9c11246bd84160d32311c5b10c451a963b58a4b11ed130616d866109821a9234ac2f517e23eec34f469185a62a3233dc183231916160e1837e861740149479166837311ac23387930372161214cc30b05323eba33acccb258d147e28f83ea86270c4c57b46738b7a10ac30989f28ce3120c21d46598b56185a326c16d1b19190e6f886bb1b5d0dde1be837703923c8a31fc4a108d10a7e250865b17ce0a7a31bcc1107dd18ce28d83ee8c4f146c23445c78b8e30ca311c49d0a2a3c8423f84330cca062436a918a8c3f196c845461d88fe186633384328c2f10349254613881a10446dc460f88fe145424f83ea8c171fa4404800287830f0410e45f9a2c239540cb82e71356052a2f7c0ad1efd17a636186ad1c02403c6ff45cb998602c46c445c799b202c46da45618cce127420a85608b47003c610457b881a49d22bbc49d086a15822b7c34b097215ba2b9c34b000515be08580028ac712043308e6e8ac312745f38e6b07d5157e020909a8abb0afc1a5875d07c5154e24e84148a9f21b42d14545832e0b9c816401d803a27a229ec01d0cf514ae00e882e824b007409244f9803a1f4227ac01d20b112ee00e84ba89e3007498f4103803a040a277c01d0c3913b600e865886b700741ad40f3803a03ca273c01d22c9138e00e8e7289b3007445944c9803a43c2253c01d212511ee00e8560848700741214477803a448a23ac01d226511be00e8c6e88d3007479d443b803a43b221bc01d1e0510d600e8746886700748cb425f803a097a20ac01d2289100e00e90d687df007473a43ed803a38f21f5c01d08f5089e00e82268057007401543e78f221d4a1ecc7890b71050600e865b00aa128473983091a4e050479785c90d410f5600e805504160b6475492490ac10f2e664932e853f007432d847d1ce60a7c45586df0bfa39042e543ad803a2cc21cccc611f890e460048e68871f1474769438d803a3aa41059249060609b425d86328713485c15c43878a1a162c29b42ab803a11fc973849f0a2a0aac7a2436b90d60d7e4058002869b198435243438e464b3a195c04103124502194c51523110c8e0ba8fd0853f007432d84a108fa263c85142818ec2423a13cc49d1e7909de0bb90d484bb11445ff425984ba18fc75a4255803a1b6a128c80b24a9092e34f89a90932172211fc7131f2d08ce0c490dd0a36034600e80b9008205148a781d11ffa4162066c55d033e0d32001c0d1000603320fbc3d907aa273a0f8c395047248320eec6211d0247420edc15121122fe20ebc31b1ca904e60588daa82230b6434540c782d62b0a062c4550bd1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f6206924083a744b411e4077a13a0d0c14a8077235612640e9869f0aed074e1a181d3052b01dc6688077068646ac1b082950aef378c6d686cb1bd10a5618882670932196c5f382f505aa2fc479e8e7b0be6429c19982951f7618240d780251cfa39348384361868646ac03b83611922126432d8be71b22378c6d68ddf17762ce4717827302ea1fe43f887f7107621b42fe8d3b0f0637842d986ff0f120b9c4d28265064e181c20383071e8e469c72687550ece15dc7dc8681144117f68108de10526411c8128d02853f0b9c37f407780ee17241a1415b9ac205740ad4077868601dc14f8a7b235617f234fc02d07dd17f62ac83ad08aa365c6d98d4114a637d45898e2e853f0d0c03b81d3875a29ec8d584990be6187c2da876b0846074c3ee83690e0e1cda0e9c61f0b6a1dac211829f0fba074c38385eb207517268d5882689830b9c36b40778686172426080772356330c66b85fd0d9a331a2feccbd19a6217c3fb886d0b3a48e43ae836119b9056e6b087831c5101de2fe8b392356016c34a815b007a045c22a8d970eee36cc6a08037010a1b3c287859d0fe238045c287830eaa37d426280771e8e108414e415ba672021c3fb886d08aa35040ad8d088bfb46ac02d85fc8c073fb468445fd9fda180a2fcc6cd149113062e4834309822ce48d586950bf2408475085fc8d2b11546f645f99cba46ac02d87f710da3fb422a85f8898346ac02d84c10c070d842fed33908aa153e6f687771a12380404284b90a9e1fda2fccded0eee34248dd8df48be70b545f88eb31e7917261a1855da356156622a8c9686c3108c1b044c1807a045c4f6874086c30bd416a83348687008c6e8848b06c2008c1a18c8f199e363c6d58e2f0fe20eb46ea8bb70cda1bcc3678ddd11ee05340bd87831a71122e0118dd10046119e22a8dd686c3008c6e8802306860d846474259869605bc12c4361999e363c6e98dab0d9e0b047178ddd0fe21fdc43681750b3a0d8469c850f02b61e0c5a08d011baa13fc08b85b312f50d868108dd50526411c8128d0086871cd434f42fd88aa365a14fc2fd0f161064940429585fa105c19a4251869629fc21382510fe9057e287815f108d096654f80ce828f00f4981413f89020b6c09f8179012904fe24084c0826305cc207875d1e9a214c2ae40238262008c8e28fe28263008c83d8829089204fc3de813100460c441338cd1028e070416a8e3e828f0bd416a90a706862fc4010820f1102349c7598fcb052a4bd209fc259089204c40a38d8100a6123c3de80230622099c6c880370592112c87a829f0fe2065c1b082f5214e0d0c01280211e5204fc0ca429f88920d743f88e4f0ff9051e3de84490916119c0a38ea10fe20a7c042448b82ea377a233c4491b22008c16a8bf107620bd43de84490592122c2338f3d1d664b841b0448b85aa0bd432d90b323361f142f0826b26121dca12cc44904b2324221cc59b24790966011831104ce10e42e4813104b211f428d84e30f490966245844904b205a46b94259889209641648d9084b304c422480230622099c1ae87f90fe221447278e5505ce146c23e84390cb60b5486482550bf2466c2f085db074e1d5439f83df04b24472245c0230622099c21c85c90262008c18882670872146c0bd8ea3199611f432d82f505aa43248538817233617842ed820f075e1cfc391825906fe10741984131804610e409844538fe20d720a3ce4f0046196c24e8be70622099c2248e5505ce1a848b486030f264b2c1b0413185ea0b5434a8bf11f763cf40a3813121010d7604580371b210a7e01b803519e904c69a182590661008e098802318ba1ef214cc20b05b24c64342414182c2319a098c1410262157c011c0231051097623e835d0e2e1db42ac4141804609740a0829908921fa214cc44918922ffc5a9829f08a5050612e8023213a112421c8c4916a60a7c23e814084bb008c224825d190e0a642f987c68533112412e8023190e11f4260425d804609747f185f31051097623e80230892196c2fe825d08660a647c884490cb611f42198099039606848b082db10022e944cd882109150a6601185fd04ba061c14c45fd804620ca2f9c03b2661122e15f8d2b1aca369c0a9924c853311f416d90e700360d320d0c19f0341008e7f1802312160a6437585f30f7a112421c8de119a2122c26780530cda259c6f08bbf05861e3c681803d022e061499388f71bd2164c3d38d3b0a36449c87983b10dee3b4c2fe47a799a2378458b8513213e20142b4478f8f1e34ec28d817b1996137c0b7898c8f1f378458b900a85331ef4375890b1fc6008c224829919a2014c1d692790fc51bae2248fe300461bac3368967053d17ce7f183ad0045113642783e2853311f432d866d0d1e18543e88683211a1e8421589f50bae10cc43185bb111a27cc36887b70f5227dc4fd8e6506ca46620dac4fb1629015e08184de804711246d687bd00ae008c0988449177e1132011c66d164a008a02bc299026200f43de865b1c5e1fc472787a51caa45841738839032e015c08b8d19036a1274780813f22d200843c9878f16e506d622487cc827f393c8b081971caa0b9c029848f10ba196c24e86a122d217cc3018793069e2284266813e80af393c3de87a522c2065c72a82e700a6123c42e81310cb618343fe81b5205a1e9c3c980571f86) (ReplayFast.packedGroup 6 0x3b0c264ce1b0991149e34289ff15b5149690c814489d308fc22044358cfa10d476143bd82c231c21a1cd2118be05cc65840f7868603dc2968b03077a2c2222cc459186d138e27183d115262a542748a1a89c7286453684e914d5132626484e3160a0f2458744e387ae0f4457f44c995ae2bb41e68ade875b2b7465d8f4a8687101c57e80f6840f4b0c12141d3a0f601de01181d31ba2081c03b865b075901de1038077165e0d0a03bc07703a630ac03b845b13f9074e03b81d3004630a405981d38cb6081c0e983ad89023f7c8fc851909020b6c7ae4343875a0d0a0e9c1d300ee081c24084e309920d0c6b844e3840e1494271834389023f7c24c865b0c020d0c4d280211f762672271c52509c6081a292c2070cda1bcc1d680771ae1138e2408fdf0a4e158a1d6c4811fbe148c29284990cb62f9c3ef4343893218044d284470e9a15d2111cded02e6342210dc9df136e086c50342078446364411183430446324411183ad0c0242c430a8077004619b42718dad040e09c461543b5a4323f7a103cccd0ff220ec16482e70d1e0c0c193840f0da2223c44382071372272c14d8395055227841da89ea840f17ec2fb82070b82391a271d2af075911be3ae859e85d70bac61543ad844601dc615822305d50a563ae82830822065c81383de844701dc01183ad0446115c60e42238932088c33686f30cb611bc1d6807718360a541d6c0770046115c1d68c2888a7067c0b48438875b088c33686f30cb61264237807708ae300424c82230cda1bcc32d846f0446115c03b83ad08a600dc53d82c908aa138a229c22308fa114a1d6c0770446115c1d68c2e89c7021c3f88c0915f6305226ecc0515f6303a237c601134a3b3432d8be708fa0fac2378c110c3d114e51a84e300c21374693422380ee115c1118c1a852b11646cb422380ee088c22b8c2c8447115422b822303a6126403b84530a9e162c2868c310c02308c4d2877b0529153e24c8c310c0230bc61189a50d9e1b7a229c45703a601dc214d2af18610a562428e2f0fe2218414a429f8f5e282214ac56704e71334519422388ae01dc5fe41d380ee008c22b8c2880ef433c84e81d300ee0eb4111407780ee0a540e98a7b085234ec0a88c90844710a46c8842919a20a540e98a7b085234ec6488de105921e0c22941d380ee10a414a91ab0932196c0e98481238a28dc6d68de31b2233446ef850b04e6088c69d81552356378c206854f1bc21684365809b053e37a22a7c1550332124c2c7854f24c5088e8e28dad0902196c2648de102da0afc206819f0926163c0f18823103620ec43083270dca15aa0e9c429052a46ac6f180770852074c6488cd11a7636446ef819902d600dc8bf87f7104221b42d0910f24a1074e2148d91085232446ef8cd100ee00dc8bf87f91076074c6f082231b5a0b0413986cb1bd21bfc1738561881a0c9a111c4290cb60a5424c8ddf00ee3244668803722fe074c6f087f710da1fe4416816b177e2eec02d82c90446161468185791cee158410283490c5a08722c2c34b0972042c03642238852196c14a849919220b246ef807719a200dc8bf81d31bc21fdc43687f9105a05ac5df8bbb00b609446818579040a39dc11183490ac315842598999201e37a22b0cadd1976046c2c24251806e12e412841d38fee21b441087f110c205ac0cf849303a648aa03bc42900ee35ca2a7c81d1036204c72791cc88eb184c21585bb157510a614a85c9052a11d48e291ab00ee10a453d83ad0a9e11546d98d411bea35740a985990f06206c92e454f9af21b346b34429891211d48e28295235601dc21484551bda36cc2d2854f1a82066489c454f8b4a46ac8e28db3090212642648df5033e05b47b68c43103513062428599248e133479b447589820a548d58cd7052a12642a784750ac2130414a854f14f601dc6608cc3197a3354666803716b60b243fc800f105a18ac31c82208983153c1d685610982122414a854f14f646ac22a8d971aba00dc6fa8d4116b6054400490f48a9f153c2e482948af300f43d84577a2fe310c3f8454f852a46ac34a82950aee13048d5805b0ac2176c22a816b091212646cb8037059233343fc87f110a2393c7258f37189a3504264857913461e242a78e010ede483a2bcc1970af234d417391688bb70a5403b860d05ce12248d5805b08aa365c01b8ccd0fe21fd47278e4b10163cdc07084d10ae200247bf8d09007a176c6268d408be700f42edc7b10562483a2bbc577052a46ac34a4577852a46ac17e84c1052a46ac24c856102d600dc04287f1188611546fa45618aba0a52260c077052a10a68d5836188aa35e214ac2950687008c6e842958046333c03b8295090219b4379848b00460b6c2b1919b0bc2176c2b08d8f0eaa00ec99e91c5004636ac873814d05b637542d5819f057e10347b6881d1036213472783df098234d214ac023199e008c03b848b1b1e0d0c14a8037267a008c164808702d21fc43fb8e4f104210a41d68dd30b4a19cc37f82e701c201246d58361081a34040f281071fd510a60b485ab1b5637540cf8f6c86c319646d5429585aa2fc414b82f506620fcc853801b00424cf40118361052a403c996436185aa2fc414b82f506620fcc853801b0042196c23e90bd26590a566e9816905290d0e0118c8e852b12246478dd51db6067c27284ff0851)) (q (ReplayFast.packedGroup 6 0x17c1b180e501ae036c03b83510932196c5f380d30bce08348cd923704862c8476684050b3e10f40c881b9215608046468f930f221f542db405f8676074c03b80450f32126432d8be701a60d8c19d81d300ee01143cc80f901a6126432d80f707a204140bb8fbb1d523d441fd805f07461f542e08a4314c617e46554105867603dc91b81d300ee01143cc80f90932196c5f380d30bce08340c880b9026e04142cf83b11ea2017c1d080ed047e16f42be8526820b01dc0228799041a126432d80b90b3e3aa47a8805f07460e843ea80ed0f121a6c5bf40f98932196c5f3807701a6184c1b18077067603e406985e7020a073c0fbc20303ee278c1ed89c0840726144c083d7132d06d600c925e820b01dc30984990cb62f9c069836301f2034c08292db00ee08e41e3833b044e0a8c0a1860d040607e419f81b51d510cfe1a183810b8106d63ea869b0c41041603b86130676126432d8be701a60d8c0da40f98676126432d8be701a6074c03b80450f320cfc1a880f90c522c841218ea9016e09b207cc07701a60cfc19d81d3008a1e6407c8105233e0e6c1db83cf078627921dbc9c3077227121cdc98713020edc4c4410581a601dc19f823106a20cec0e980450f3203e424c865b17ce0e6c7dd8ea904ca0fec13684bb164202dc0798d1702090e6e50b898713120eec4cb433f8676074c03b80450f32126432d8be701a6083419f8395048a00849668e8909d10e563a8839b00bd0cfe03b80d30676074c02287990932196c5f3833f06c719f497d433f867606d61e983d113120f244c240f9808a126432d8be70bce083490c85250172453c815867504163aa427a826d06a2478c2c18f5081c704ec63d40d381c6016c03b80d301f206d431a85c8836b00fc146839700e103e62ed80e3836a196c24c81d300ee034c309875100be0e542ea80f91d163a44071819503260d8c26582d91d5246b427d833f0b8317043dc87ab14290cfe0e981b50ea2175432d849900ee034c309805f01c6065407c819305b231ec1d8906503aa0e84745833f1486281422b8c0289f712643d6869b2639038e0da865b0932074c03b80d30c261d4402f83950742175407c8e91042a19b4113874920ca038c30685f90a590f464e292bd139d0a8e4c4899707a22602113cc7b00ed06d62ea80f900ee0b644a3824681f3034c24c80770cb62f9c15181b5007e016c27d83a104fa3cdc07c907d044e41147834227836a0a8c0698077007e13ec1d0805b1e6e41f42fe86851e8e3bd411344fb80ee17dc0da436f80524ca20f6d19d131506d615181d30932196c0da8e9d07421d441b7805e836b01dc06981b50d2a17520dac07701a60a8c24c865b17ce08340da81930c2617243b392012432091c3408a36836b01dc06982a3036a1d9c8978672836b1a3c3368077042a074c069879f054606d424c865b17ce1c047a3896709f607b400f8ef51e6d13ee3ee92bf0c3e0e9455141ed83da051430d862a836b050c0ca899118d206d44bf85c30c5a1b4c44788550bad0a8e06980770baa0a8c01f805b0c0e01c2151c5d50932196c06981d30c72196415184fb0326408434fcd711bc2324468182931bbd0a8e3e1842104ca0a8a27dc1d30cb21d4427d86390baa126432d8be701a601dc10a866d04061f041328ab90986038c6b8852c81c71b6407146598c72175406980770cb21a7c34a80d3032601dc1b182008d3f1f2c8e889fc8cb318e42ea80d300ee196410186959d8e19ce16c82468cb3175406987cb0c564744306463981a6074c24c80770cb6050c0ca861312ea18e43a8805f072a0e6c4c28989079218ea31cc99112fe18b431c83210c770b644c04639984e35bc0848cfc8c5727f4315863a8c3f1f643ee878b1ee5184e33689668c1b1d8c62d8173195d181e14685fd8c6a07ea2fdd219146d17de01f90a88bb701dc01f81fa8bab01dc2e4c2d90d090c96192831d06362952192ca51064a29f222cc4591c0115d6392922c8a4b02e4292454f8e26423c3ea40d381a601dc24c865b17ce153c1a0c3410cbd076659f92a681a7034c24c865b03a601dc10681d90aea153c1a980d70b3e0a622e0c9f70f4627ea2cfc40517ce0ebc95c457580ee074c0ec84990cb62f9c2a7835116420a64022875286c704dc63d41d986de07621a2c7dd0f0a423a0fdc20b05b209320ecc36305460d12069c4990cb62f9c03b854f0682197c069415b870e1b3c4338cb702b6339a069c59f0cb6126420280770a9e0d441a9834117ce074c10681d90aea02ec06986f703f207ec5b386828aeb01dc106854f0682126432d8be70b3e10141a985250cb60a6403b41fb83f607e43e787bb0ae907660e9859f0ea2196c24c840500ee153c1a9834117ce08342e080b90176034c63086f712ea26444bf897d0f2218b435183f51312170c0ec8d6e8b830d0429282988b3f01dc2a783510682126432d8be70b3e02dc262837e8b3f153c1a0807706a2126432d8be716420114015820b00ed017e27d805f054515d693e86a2880b101420086a28a9f01dc022833b15a10ef65f3832f08423c1c02fce4300bd0e0e1c183bd19610e0e0ba815d1ab50cee16c807681c726144c889890e060e0c19d883f107a21c444e85d51326182477889950f72038a296c52d194205cc62b452d82ea05bc68941419a9e050465045278a4e) (ReplayFast.packedGroup 6 0x99c02f8ddf01f23642081c0230206047635b8c9a82071e7c188826700be008c08181058d6e37e2081c6b71be2366c07ccccd1cf21c2207bc8050b8901de03b879f0622099c02f80230d6e37e46f88c351936366c3ae81750066098a03bcddf192204746f0875d0a1a03740f5405f80be008c03b820b18f60b64754874907f64ab4187837906f60d9c07b90c9047e291405f84f081ef31ec3a480f91d8603da07ccc7b0e920b647618635048d03de02281e880bf017c857805f051601dc16f92b518f61d243b940dd805e30aa02fc2df01ba432403b80dd00be11f416f8023148a3aa412180f702f6464c66582f11c0207745ec827a80bf01dc06e847d05be008c764820b1d5243241218a4501ee170420e8201217e017c0f78f3081ef3ac42f640dd80ee037463d87491d862cd408240dd85be008c03b8ec918f63aa43a480dd04023ae4761824681bb31ec3a487730e0a170206dcde30d62379a069c6c90d6e37fa03bc19b00ed03064da89f103d901de03b847d0cc20b64344407780ee03042fa802323e23aa2060c02300ee1e6c16f86850bce14bc09d85b700bd01de06082d900ee074c01180d301b33aa406bc6ef2559034e01186850bce034c84290c081a701dc0e98e0b007e034c011868519c6179c5798db901b608c463d8ea907f60c3c1bc837b06ce016452d84f10af2045c0d080d701b20e0c31284e31c3e38a40ad8e2481b703e470540d383a6008c34285e70e660d941b381028183120417191ee80ef0b6403b803f004647f4885868480ef0b648fe843f0d0a177c8fe80dd00460304748841700ed030601180dd0e721e6c07b85f523e2034c6dc80c101b6037c0fb40f78d0a177c8fe802301ba107420b8b21088646cc19940dd81ba1c7c3908af317b1037616c802323fa1a142ef85e701ba03dc09281f1037104963988e1b0b6e260c6dc812503b22b7c18e8ace824b016c8d9927f145d03de34285e7020a1cc409240dd8d0a177c8fe802301ba08ac0f8807701ee0fec85340dd80461a141988fb5193e179c06e40c183ea03020e9cc9f1c15040e1878ea881bb1cc4579810480ef08ac1438e3504f608ec08189b280bf037450687a31411008e0e980770046017c8d88f6284a70b143c0424f8cc20a62121c2d90d7908fe23e834c83bb18540ee423988ee0f5211bc1691b0d068600c81a0845f11f485e42278e4a08fa106c4790711081e02a9060840711dc9534201865a19120fcc31904a501be01f806e83e707cc03c41ed863627520f5c175170907a663d890903f5076618a83131589074e02f848a839f119c6e841a1895e06820dcc5b70991068608184e080bf01dc02f81a113ba126430089a50e86196c7668be70bc608340dc83e50f12093c32390ad0e0a1cb431786f68373126432d86011d9a26945f385e3216208348cc87ad0a621f0c9498345051e093c26a89b28343017c03b819b85b22f92088c4d50ded017e03b80e3007e411424c80e300b615d403b805f08fa083432d8fbd146e146428b8c8d0221050e0a18cd51aee066469f4143834233040cd8cbc82772a646f44125824a1ed43dc8a12824b27dc3d789f8823b377c2c68de0820b11646f440d381a62902072c1eb0b3249ba060c0dd0181038e6b882ea81bb1edc3d48a1481a70c8418b89b081830a7c505405f80ee3a4c24c80d300ee179c02f803f01c6037402d857503a6196c060862901ca041408a92d7046e2f04560410580ee016c01f84990aea01c411b822b17822b0400e81930c36130c08187d68183034c02f80dd0182050a071c5eb00b6215c03840c181c6045403b803f00b604141158f37024a12bc0dc80c0820b01dc2f3805b023a0d6401f810481c701dc02d811d007e12642ba85e7041a196c038827d046e08ac5e081cf0326038c00e921907da19f41bf80bf02760f9a0e7c03f03f2101427a8ac08287037403b805f007e034c0e98143032a073c0ec828d045613ba0ecc4c30b8607b20e7c05b220a01da0dcc49900b615d452f80be820b0b647a840f9807e3d4206ec05f01ba01dc06981d30932016c2ba803f0cb618a407281d91ece08dc599865e81cb00fc2128f4f1e31037606e805f00ee016c24c85750681037603b805f00b6039432d820d01a6179c0828cbf01ba06447b3822b2632017c02d80e500ee034c08284990aea03e206ec49900b615d401f857901724114115859f00e203741d64105807e08dc1178f670f65039603b80d300be126402d857501ca0b6421a807701f300fc8cd8f050719039603b805f007e034c2f3820d068e17ac08b80f90cfe039207cc7dd07b21f52072c67d0d7a038e24c805b0aea41141da40db942e298202fc07701a6179c0e9820d0932196c5f380f90676017c06d8613032a064c0e7839503d207d490c81b525720ec4646869f09a215f206dc07701f20cec32d849903a6017c0228799072a036c06bc0d70369036e19d81d300ee01143cc805f0cb612643148be701a6081c03b81d30cb6126402f833b008a1e641ca8f5080bf03e403b805f0326038c03b80d301b6017c12185e704720f1c24c820d0cb62f9c30980f90326486411383b1191a12c421e862113f9036e069805f093201dc106865b17ce184c2f380f90326486429e833b01ee0ec4646869f09862dda02fc33b01f2126432d8be700ee034c0e980450f32))) (q (q (ReplayFast.packedGroup 6 0x312c0e288670ca647ea0e2c19f0a1a312c0b6886710de393c43091fb104a43ec0ce80a10ad619540f18051235e0fc40e241a1802e06846d681d788ae308a0e6c723088906866d68057889236ac016c4551b6600a68d59336802f005c0ee401981ba28e200bc6c703b2005c02b802d034235cc615801908fe10340eb8d3b02a608c468181891e864cdc250871911020c243338405039a3eec985836900520a6c19241d78a3611fc31f929880333a343638d730486340c3ff80191026075a0d0c6c7002e00b402b8de9185611fc3578de7034202ca04ac169267900b6363805703b2005c6f4802d1ae630ac64882c71e4a1fdc410840d02d23d4a016c02d012a00b40d59283003e349c94c4095a5320c249438880805b30ac64882c71e4a1fc47278bbb177e334412184930d5e402431e90b50b6a379c0cb8d3b05ce199c0168fd502f6332c00f802503fe0ad478382e5012a09fc70541f7a46a2eda053c2c722e90256333849917ce106c2108f07077a09b47ff40578d8e015c66890cf2531015e00b81d900ae07dc04a8dd10d8208cc99b40959ae6067c04c91610ffe20043f9882110ea029c6b9809919223bf48e48d031a76082c04a8f3083ef0a0c0fb4233a356378a0fbcd911ae6067c04c8dd122c21ffc40087f3104221d48ca80a71921075e8988d3a814f35cc2ca8617063e340c1198d3a80af07646f48017014e091c14c8291041600fc6e88057099e4cdc2ee802d1fae32441638bbb177e030469d817b03ee340c8ba816f0fe2296472781d681832bec3f88b88814f076400b8fd7192237a42da8d911c5e1fc472786af1bce091c8d58dd100a6458484f81971a763f540bd8f311a060b04172816f1dea4caa00cd2530031025628d804502fe453c053401988fe455c0c08019012a45f43bc88f301820de414d8fa5053d03060e8872b15f20302151c2912231030620080c0828f0df40a3429f85520302101c37909b62a8a0fbc17b007e045c9939315260a0d4c7f44017802e077651c8de501bb11246ec84551bfa46ac35d8e02813f11240e740178d8e005a04ec1dd2356336a033ce4f25c9005e03380171856091c2288dd11dc64a62033c1d9002e091c6688c2b1bbe012c3578de70cce124c28680670c021264806869d05ce1dec04f880110ea28cc26685890acd005e06e81d91bbe143400b809d1ae607dc6688c4b10ce218436093371bc646ac84c829f1ba107de6ef81f71ae502765df809d19a2080c8e0409d8d824cdc6f191ab1ba20a3c681905f0df634ea00bc017048e027414c8dd0813b377c6b9809d19a21434625886710c21abc6f39099053f065c8ed409d813a35ca00bc283002d0a668d59298802f377c6e88589002e33446c88ddf051e340c26184b920be0d2c0b98d3b02f20f2c543428f822e060c4ed812c802f005c69d8081051e219c28f428d8fba0fe43e940dd851a03740ec845d058e11246e982018b161434100428d83b20a346ef428f8a1a41548678de6851b3244163850d0b1208020a4c4ad095e0522033c0671855037636380dd0507091c8d591c084fb21b4625427b8526340a123c6c11bc503760ec8c911bbe037461e850d0fee21b42c48322848730ac668915d1ae508ee1b3830e846f28d48b78f70846304241b9422b8c2e00d484a881c840305d4659832283ef067c92141f58a1a1b820f8c1651a9907be47991d683db37d42e88d9483d7066492e41e98b461ba20eec03b114d07666d88df70d8e37820e9c11d0a3d06e6067880f0a71068624c802d08d1047627b8538820b0d2c226407780ee378403b80230209040e16d80db830211f404a407780ee040c01181b880ef074c23e81a10b36040c0118de70efa124403b82e121ba340c85b918f1a7501de3cf80770b76040c0d0879f0b36074c0118de70efa11f406d81d91fca374424d811d14190766648816919a2114c0ec881d18561fcc7748d9105920d720e9c1a10206008c6ef81b902da074c8e28c2b03b2314c66841d9833e4574883843883a7377c0b68c91262221bc3fd88250896114c6c8907719a106e66d686b91bcd068608180771ae5066e91a8be0823b1d2c3ca874d07d5040e367811d020601dc01186b708fa326c6be8db7238a0b8461a90dd1a1a43348c78d44823b01dc0818023023a1adc64d8c531b6d047635b848519b6326c6f88d7d1b6e067c8e28c3520122004410828282071adc081811c82b718cc6a2411d8d6e1b2408e8077004635f466d8db71bfe067c2298169103a3ecc3f98c3508963ba46cd411d8d6e0474081c0231b6e02c4081411d80ee008c11b8d7d19b637c422988692621028e0b582630aee1d548fe4077823a1ae40ad8077014636b20adc6b7023b008c6f386cf00ee008c0518db680ef056c35c811d00ee36b20adc11d0277008c6f3411d804601dc35b86cf1b6d01de09f8077192201dc011811c81f3438c38e40d385aa18da03bc79f0622099c02f807708fa034c0118d91059237846f3877d05aa0c344e840d38046041401180d30f3e0c44133805f0b2e04ec07c86b7052e01ec81b83551a1a0d2c0b789df03e6261209dc6b70207115c61a40d38046034a07cc6b71b3501de188826700ee040c07c8b550276049614b82d5024904ee07c8103004632a43588ca481f3040c07c8de0824b425c19c83f5257503e6081879f0622) (ReplayFast.packedGroup 6 0x16bc74a8234853f06bc92241cd8e4a0732148c76b0521091e12381d6828b3bd426d852302890a6e36181a0851b393c1464299838217bc794428d833e0a3413742918cc24c4a146c6931a690a163b38684846f162c24287f110c208da141c4850b1647b213fc16706d606ea123c24704fe115c141828502560a346288c32851b1ab413f4285981e05e487282808507314c60b85a5090e301416982830a1e05543568c330902198434487550a6e45ac433428385a616945938b2b181e05b41418c2f0a1a47ac35b8f3f038a14dc6198755090247ba141c4491852148424b84ed05031ab4619427f88ae30d40118c33089230a435f842884df14348fd426382f2413a123c711048e14a41338457165a306c0ba844b059200dc3f88e4f050230d43568c3304de301422486b7185230dc16a8263182e26042d280a30d660e640ca89c9185e30c40e18283066a26fc3e4827e8507125c17382ef01c2012422084d72269098e1408c350d5a30cc13786b7186e0b541648263185e16cc2ce89c884c700dc3568c3302ea112c16a84870fee21b43f888610b16143426e82630a6a1d5434292370b9a09442728c0b0e1647b2140c17508961fdc436802318661d7c1c38c2f0d86403c61b427f8d322742112c2d5044909be224888b1851091e1238457008a41ec61a86ad186611549778c30848f091c22b855b0d5a2844619426d88464ac2123c4570f2d090e3cf81a0840f01540e087470af1079e24b9332817f082c63d803f0762007405f8ac12151078e8568502836b00fc5608070834b05640d280af0b8a206488f41a380b63c3496a82ad1fcd055e1a5816f019104ee03c919123e503de224855d191d015e07b90d88003055c02b80010276008c35b8db682af36b409dc0010d9e000402b86b902750506272834e80af05046da80570d8600020a0c0570d9e000202bcdad1bca1b14000c00100ae05040118db90d76381a0a0c1a30002015c33686f302ae24140a0866e8347068c02b8023000206d40ab414180b6125c2ba85b3028106d602d84970aea16cc33686f31e1a110426b84d1036a06b20d8c4551bfd068e00080570892008c1034057834636d40d180570001068e00080dd0d8e00066d68001027e37a40ab80011fae377c2d9803b0362267c02d84970aea068c80e82a11e1a1e3420d86410fb506c614785b3007643440d889ad034637946688bbf177634ec6e8807f091e1abc0e98de70ca22d3c18382a0836305e48ac8521035e090c79441a3848e3792000c0011b59050641a826d1e19000664881b102ae00040a681410a2a3a8c13f4141800205040ab40018362055c0008de921a211f43b585b123ea1454751818523ee34ec6818035173a008c0f1400182ae06c40d190d103ce0004668426d89ae13440dac5ff04dd00060118de7058602243f887f51c9e202c73480010012377c0ab802321a209b468180cf06920d2c6c882d91d5228bc06b81b484df18147838281046909b625c8d0283cf0b0c0118d0303c645d20d1c15703623a8408b803d058601f401190d103ce377c6688de7177234ec5de850f05d2125404487f90fe21fdc41d8e4f1c9621b4734907f00120034028804f034641d442283a70756195c63d8d9104de1f84386853904da0a0a137c40904dd0a0e1748e69064e00241dd907484df09bc19341e78586079a0d8c1b11b59074e3af84310a1e211443381d2836306c4648414182823a84296427f82ba05bc6ab8ea11a3906c66f48de50362470213dc03d022e4462136c26b223107fe2d981af203e05ec13680fd03fe1f0c2bf426d8a2a06bc80f91f5048703f495b41e7a1a202240f1c7f11c9e379c0f18dd0836337940ab81e721a2334416390211ba234ec0ae81b083cf46ac12341b18f1216cc24781dd0112065c3f885451131055e0d0813f02ad06a601b90e082af055c64281570342008c0d486bb193506a66488157834219b40f386f302ae06a40d889050342008c33681e70de6055c0d481b10892081e35d8dda8363015491a81b08353079c0d082070cdd055e0d0866d03ce1bcc0d4847d048636e42da876b23ea19bc35281851b620e14696815719ed090e0d481e7034219b4379802304861aec23e8e0717ae16d43b588f723ea061416182328487079c10381a08353079c121826d1b6236bc6638bad08920a4c6d58cf7007a045c88c82a3050a362401b81a915b234b20d4c117007a06a2136c2430cde079a121c1e70342008c12186bb1bf1090e0f381a10046081c12186bb1a1a0a4c6f842438d76045c01e844917ae336c6ed8df1054644646cd82851c5e1fc498d81a91a89081e01181ad8d761b346ff41a9a09a4c140d681a91571079e6d681a104da090c13d902f0cda259c6f48bbf11ee16d43b5814d02f634ec0f38d03015e0b0c01a8bbf0cda259c23e8d9124420d2c60885510966033c40687f706b9079e2f181e7040d09ee6f0826d1bbe40bc13d424384860682136c1a11bd236b4121826d19a204ec6f082e90b6a11f43b591f5149619b44b38d3b11ee05341618b6e84db04ec66891b11bc2377c6c882931c5e340c3f88e4f263641fc69d81972099090e0118de70d6a378a119ccdb1bf234344528d4481b303648544231851a15020f1cdad1e1e33420eecbc5011107669238d5310e506860d080171b690716249858f0a1a)) (q (ReplayFast.packedGroup 6 0x11f435986b7052238020d9c2e3003104e600c847d03ae0a4400040bd803202f40118d7d027202f40eb8019238a051635d8d66827302f463940f18032075c00082d50cda1bcc0d940bd83ae006400091c50046326c35986b7192e327414b930e812b47142ac4029a3ee0066014801903ae00a46da80950892376422a92d91bf9025601480bd1af6025464c81d700d2171c2248dd909122f4c3798d99006e03c46f7917f08aa1fc41a18dfd1c9e392c6fb8c4d1a86079c2c28d0a81e300a404a8c99017a35ec2d581d700d2171c2248dd900b612246da8bd30de605a466687f10fee03c422a8e4f10c220847028dfd2356380c06e8df7033e34d40f0869909e615b206ec497088606fc22040bd805236d40eb84491bb2016c7fc802903ae025464c84491bb2016c06e8def027237dc14980bc827300a406e8def0b3a00a46cc81d70892376402d80f11c0a3fb41e585b31cae342a06ec0291b32037409c8df681e3075c07891ab085904e601480951932075c03485c7089237646da8bd30de633343f8845515f637f408a8d4281bb00a40eb8db517a608a468585b1012a32646cc803714fe0d2c3fa880b01ba0f2c4ef40dd8052075c5e982291a1616a419f8e051a86108c1a340bd9fda342a04ac02903ae03740eb803b005236d42248dd9055e337a014c6c7005101466d186d50aa100b626b8304805300a40eb8449012a0144058802c80a3075c0288826812b075c09c8cce80a346ac3568cda80531b1c014809503ad00a60eb802900a24b640eb8029051200fc028805b05a22cd48b982ac8053075c0148095805a0142014c1d700a2099c0148269012a02f414b864b040205148ca87f71042075c8d582970d5a37e40cf85ab03ae46ac0b481f103c23434083803d223108060eb91ab052e02643568df91afa09ec1008233022a37c20a2c449054102f61348051005202f414d91950fee20843f8886103aa075c02d809908aa0a3c6fa84990982067c1a181691a8235346f68aef1a1102f6014826700a209a404a812906c2075c02d829b0d8611545e78df51c02164410080c1051e37b46a084991e6e05ec2da8fed079602f40a28fef04350bb63c58e7c85371afc6cb426980a2099c014809504d20df4224829b006e0a8635681ec853716ac0eb805b092e110c302883509ae46ac14b85750892021c36187f90fea1fdc356882d101620840f68e0702d20a6c686803d03ce44646a28107245d0a6e0b485ab03ae0a5c2b781e902163afc6f885cd032e0a8432787bf1e710a3e35681b084d30144133837d03ae46ac13486ad1af909a60eb805b092e110c302857504474b2c20b82f120610256167802880a32414028844920f60e0a028c4491b56088c04f802903ae11242448d8f1baa2ec45da91950d861fc43fb8ddd1c9e20843568ddb05ea4b8499e819f0b32067487d80a100a2025492081e107d20e2c176422388921b0c6ee900f070504ee1cb84ee81ab11fc09d40298052035414d41ed83ae363c8d58d9a8277146c1b340d582760e1406a41c58c0a0bbc13441a3a06e0d3a09dc35901a9045603d8115052e05ec09d81a323ce181496540f782f60d3490140d58d8e00a404f85590cde03dc0eb80d500de16e40eb877f016204a450385d921860bfc0f686bf0d862f245e681c481ab03dc06a84551bda1d7c6f68d9703ae0a3c1e584c31a12088c25c834b06d605e454342dd8b3a16446f540f7853648cc0eb402985ba03dc36381d7089200a46d542dd81ee1b1c33741e9821607a2037d06305ba01ba07bc0f706fa0e160eb803b055e0a5c22486f907071ab46ed437d88aa17a21b9c4b91cb50dae0b98d971a8200e41a5850f015e06e21acc1d70892323c8d5835881ab075c02d92d901aa0da207bc1d70d5a03dc64d4369869a40421b3c1810aad0d8e35d8c8486bb1d5415043598d5a326a1a7c07b069b0a2401f8b3505a24b6c7a843478b6245da1a2c16b081a3e0472f43438fee20843f8886102d6067c76d912d05050a7e0cc92a884ff12e41a5810b04fd07fe3b585b50aa103f60ff901f035e0a7c1ff80fd0afd0d0628d84a2867f02bc0ac8b4a86771b6c73443398d7636aa199c4070832107c394432d885e436c8414305a2e2071e0e383051ee10c862ce85ab18ed075e19086c703ad0c962b883be8643115c61981d700461aec61a423b847642fa18fc58b0b4a35da175c49d05d50c6e28d817f017201148a7902b21763d7c927837e862f3aa418b82808633198432e43178bc63a0437a41fb85b231ec75490a903f6210c1fd8ab8861b218418b41d18a2a12741bb85af065221dc3c484d709a207246d1830c81eb010405c817d228211ac8c1914f11e6074407a916309e90c5e28692a32201017e82b876b00bd0c56330847d0a2a06148ee90f31dd612f43b2873a86271294537430d87ee1f62068c04102fa36a4047846b01a10bae3c4869c8503011475481fb06a211ea0c3c47f030e3bac8d485b10a2a127479084f905020eca171c47d05210b8624b8247890211cc2b1838f09d9075e12381d6850311fc21986630932061c8d485b11dd60efc27c84d10651091e22b8247089230a2123cd7108ae091c61692af186a0a048fb82d50cc201dc1178c3685bf0b3c8ba42b5833244248a142ad9fe647a47a842a38b6a23dc21192c081f33c9408480f88543) (ReplayFast.packedGroup 6 0x403e8487001a006433686f32362172c01b917f0fe21fdc43680a5005a22846d885b920e60c3411b84ff1f62044c47240a58142075c03a80b11b5e027c036858519ed028e22480a48143027c050807500da11240fb8027003219b437981d70cc246c405180370dce029424d86b707de146c608908d1a8d02960eb807501620ce2051c00d03ae1aec2e540a180ea006425381d700ea02c435d8db0813f075c03a80b1012b00040a2407580ea025400c81d7004e01b40068b6d19a6112435b8ccf0d76337402d8cc7052e0b540928139037e0a4c65c40758892009c0068b6d19aa333c35b8cdd0d7601d46634095803211f400686b719ba1aec1488cc680db075c00c909d00da075c0588362805b009c0eb849b106a006433686f3005901b635d806c804f00640118027036101b6006801903ae331c8e28c46804f1aec01340598572367c0154027804e19ba014c20b09ce3d42013c1d70162209c006c027001a006416c802903ae003401f8099003219b437980231d52082c06b86ef048a0c3c1bc837b00b2139c0da4029804e00a2027c1d50b4a3c42014c1d7001a00fc04c801900463aa410580d70dde08ea013c1d7001a00648d88029004e11545e784491bae003424480190cda1bcc0eb8c7b1d520bc451783a705ce02fc76e8d408053006400681d723620252013c1d7001a00648d883610032075c000800d23623fec04f400d809e01b405e8449001a013c0508143004e00640118d9b0c8638bc2d587f10fee393c41080291bf2067c69a831d24810286013800d01e1013e00680190046326c0068019004602846f880bd004e36dc0d6804f1bf2067c2cc8489198a05b440d916d10c2139414140a1817a0064011800d0132009c6db81ad01b6013e00c80230892376c5eb866d0de60b82013c027009e01b605e800d0892122400c866d0de6008c0eb8ddb1b362f5c01b917f0fe20d0c0d88e4f1c9637e46268d4503ce1614686404f801a00640118df108fa013c03b81f0809f0064011800d089247dc6ed402783ae00648e2800d0046326a006c00d017a075402786bb004e03942dc88cf1b5e02946d84027804e02f4036816b009e122435d86b3001a36cc0ea80830892006433686f303ae36245d68339006e45fc3f88e4f1c96313469681e7233a4892036c04f0d7600346d740278d7600343598449003219b43798bad067236cc1708c84801b009c006804f01c206cc0eb80bd006e028402d81cd052e006416a813900da06fc178822507e60cc2036c0bd006e02840ea85b905ba0064261811f010a1fdc41081c50146341c08584b900da2b1c10b8ae2838b37ac5708d04814311246ea80a11ba506ce013800d009e02f46c98d95014a0d0c003917e81c3009c006804f0d6602f417e8ded1bea00dc050c34322fd009e0068027006e02f402781d70032122435b86b3089219b437981b3014237746f98bd922fe1fc47278e4b189a351c0f385851a1d028605e86b3009e003401381b303ae0a5c050805b092e15d403a40a180320b5401b80bd0892122433686f303ae374c5db85a502d645fc3f887f71c9e392c4108c4d1a721614680803d06660cc417380a101c2065c02485f2836700dc22484890032008c0eb8dd71bda016c24b917f0fe2393c7258d11189a35042bc85851a11009e35b86b30892365c6c78d9d173e01d2006c1d70032471405e81d5009e0c8435b809919262d3464e855908ba0a5c0d985b9192a067c052828d000e00340088901100e219c6708f7f039613342728c55106a2c8c83980b9037e11c40a680268367075c00c91c5169a01d2027c0190d761adc1008db90ed606cc0e2847d0d6602f424481d700d236246d88bab174e16ac01b819f17ba4884043880302d217343f887f7105a43d472788210016013c69a924103f20882100c0bd038a06cc00c847d0d6e075424482d5052242cc6ce85bb1bf6173401b819f0dce05a416490f51a8e0c4c005817f084e343a0d9c1b3038a1aec05e809901b632120d9c1d70032471435b81b2838b080422481c50031080600c91f70a2a1adc224801904aa37720e2d1f7067106ce0d98c9c828700640118dda81e300640118db681b716ac00c81d50cc20b6c06d822f0286072c23a407583ae0a5c02d813900320b540928074812b075c04a8018817b03c405e81458032008c0a28d7c817b02f407881d7267a016c00c80231afa2e4435986b71af235fc14b866105aa04e411781251aea01d46bb850d037e0c7c8e58cee837f075c02d80190cda1bcc01e88a12206446203ac1d7052e016c00c866d0de6125c41a844309ae13442ff8e9506fe1cbc32780750a9d04e610781c4824b1064178833081e3075c00080bd01e20a5c00c8449004606fc09c81251bb637c413d8ccd02ea01ec68687f5020e12e41a5835e824b075c00080190cda1bcc35b820117b20492100c1d700020a5c9878018827300dc0eb8001052e006422480830cda1bcc01181391bb62f5c08a827b199a0be46a2807b1a1a1fd40578107069649aa09cc1d70002112400c866d0de61adc09c8ddd17b20b541578115003608fa0dfc1d7000203c414b80190046366c35b930f1b3903c600c8023036206fc0eb84490d661adc6eb8bcf1bda380402d80f11bea0a4c30141bf803211f40eb8001004606fc6ff86c903e30a4470341bf8032)))) (q (q (q (ReplayFast.packedGroup 6 0x16603a80bd009e0164000828f1c5e1fc4727903d00d9016605e804f00f20c44133829100b201ec0508221013e00dc24a8175234a1fc4727806d0096400c87a81f705ce065c85382250036083c05183af200a3462051c3a703361a4c80c40a18442027c036823b0ca6091412a804b006e12540ba82c9234a1fe43f887f50fee22244288e4f0fd621b480190f50ebe1aac08e82510cf2066c10c85f11d42069c119409f807a0aba03dc0591b9a40dc5504059818a0d1430a868f02ea46943f887f703ee392c436845b00da198416a803d022e016c4f687410336143c237805904520094109839d085e108c342833521021d9c3b082f104be0444223407980ea01e4027807b0002028404f81c503da49e481e40a180024ce40508171097246d43f887f51c9e202c0518119069604340678391017d028e052903d01450286050828d022a038203dc07b042d0946025806b09fe141429d411d8ebe147c287811c80f7013c99c825900f202f4148807b04d212e40b8825105920d2c2e682d509862b54205868484d312e40b881cf05920d2c3fc87f505ee214440581190e7a033c0868c0f015a30cc13485210ebe06bc81383e080f712e40e787f5101601ec08c429180f2009a03dc10700f5096612c8001069a0d6212cc079009e02f41a3822119ca009c25c817109864ce40e7825105920d2c3fc87f5105a202c12c82d50c622b547be8ae4839f00342254119801a15ca03cc075039e01e40c28119051e1abc11d896703ee088e47b81fd8d7208a208cc1cf00f20c4c24a831104ce0a4405e81f7044608ec30887f10166393c80481971e62066c1778511092e16c428a818508463bb406e81fd02322c82111c1850546088c18ac07704510a4681b806c847f01a4071422383ee0b547508314839f01d40e7807883e7000403641cf81c606967f6805b01fb1ef40e7407981fa01e405e821700da04341a1828e822b04341a140fd80f2085c1898075017a4ce407e847d05aa42cc86282c90696270207ec49500da08ec30887f10fea393c4059009032e03f405680af1faa066a07ec16f0696055c27f80ce80f3097410b831104ce069403c8075052e1a3c9798e61232203f408a834081fb0b5411f4079817a0c4413381a5062601d407e8079046d03f614b805b039a04e41114079852e05bc1a580fd0b6201e41e581f30b9e2a24267823281fb0d2c0b7868f052205ec07e851b1996137c1e58a8b09d62a22148c29700f2041c0cd823b015e0b7c8718156834b0a440d2834f06b3365c6848c31021a0d0c6d9434f852206941a6c45b0d6a02fa0abc03702ad0a460d2825d800201d20d2c1a5017a0c4c1a380750a3605ec12e82c9069a33940bd82c905210d36684829182de299a0d2c347044211f40cd8217018a0a448fb8229034a08ca1a3c221068b1aa411d433f881a0afc1934321826a013c190833e868700cc02582710fcd0ce6087833921fd0cfe19f8e8d03020754090833312ea059410b433f892a3a34199821700da066c87f814f067313dc15a4333821e042c0f64321a46600ec1908152831321447c1415384760a3c87381810312066c10b810b02a50c869198304863f067c0a24153881a06640a98fa120fd06d60cf92e5220e3532093cf9310ae3d42079c0f3024d035e1d79126816f016c01f8a2f18f63aa416c80b707f6035c01481b4826b0c4c013411f826a047a189c31300e90c761388d628627013c18982db07510c4e7eb8a391fb20c16357828e834b164c0d2400d801a14b217fc00d0f410bf6006923a85f300346c042ef801a2c5a170c00d17c50b760068ca88573003465342ad801a31d2150c00d1c390a6e0068e18851f00346d6428d801a36f2141c00d1c2909ee0068ca284d300346204255801a2ee2122c00d177908ee0068de4846f00346e84233801a3782114c00d1bd108860068de2843700346684217801a340a100c00d177507de0068bbe83e3003468d41ed801a30320ecc00d18ad075e0068cf0838b003467c41bf801a379a0d9c00d1c2506c60068dbe835b00346b4419b801a34ea0adc00d1aa905160068d5082870034697411f801a3822078c00d1b7503960068e0c81c3003461f40db801a306205fc00d184902f60068d90814b00346c540a3801a307a050c00d1b41027e0068cf4813b00346d240958b6214540bd8ccb035e46fa02bc59300ad01d60068d7280db0034615404f801a3242016c05b23b1009e0068dde803300347eb8c2a801b075c01380190046013c006806d0892376c03a86f5013a343401e8a35005a13640588001012a16e46fc8055114237c46db819b0b5619b437991b103da0b0471781f5046e13fc7d882a70226289a016c0750032008c02784491bb602740168d0c813b0064011804f001a01b40eb8075012a37c40588db70b56042c1a2402d833600b204ac07503ae009c00c8023009e00342248ddb146a133437a860503360154036866d0de616ac04a8c7f1bf2027468688a124c235140a881d8813b01d400c8023009e11246ed80951bf201b424d8b3702b5025600c84a700e901b603681d706220252006c449009e009c00680190046075c64d809d1bb501d602780190046003466d406d809e003400c802303ae336c0588db6809f1aec036809f0142075c03a80b11b5e05ac0278027014628d42668055039a) (ReplayFast.packedGroup 6 0x4b6411b865301e601640b486ab04522cd401f828905a23d4438a85cd041607dc1888267007e0b3c04481dd03b61fe40cb819f033622247988233003a19e452d835c805300fc14482d11ea2082c01680651b9a016c88280290275019659a82d1007e049c144868f0d5208ec330832d0c41017e03680950622099c064805901e600b424a8297017a00dc02f806f007a009c0b585a122fe1fc43fb8e4f1c96208462680a500b6073403291191142041c08981e103ca0dfc0cf840705e2031c0ad81e70535031e16a8330814b00dc8bf87f11c9e392c62687f710421fe44288083033602e411b8053018e0b2411981c30a420294290831104ce07dc11d82370452198416a8e5522c2033407082e7032e08948538a8301960ec410984d30ded017e0648059012a02f4188826701e6125432991950fe21fdc727885d10da035c06e85a1202e09bc0cd81f70466079c11b805300be395206ec0c9004d035e02c80f3232a1fdc436802701a6085a02fc05f0375025604a822081a716841b940c9812a0164079822103ee02f401b80c9047611f433082d505c6034c3438689045217343aa8077092e05a41648411046e022c3fc87f10fea20b44288e4f10160f7c5fc81e9074e066c8938216819301b4110829703ee0c4413380f300b200b424a91950fe21fdc41080c5046e016c03280c9042e00f44509119020e044c1bf80dd01ae066a06ec1f70622099c0a881990f06078411985ad01ba08a2064c05901e6042c8ca87f510161fc472781f70622099c35581570452002406e90fb046503168ca87f11c9e06743fb88210fea202c3fc882d059a00dc122825521f2458472a819b032e3cc417e82170696042c0648003001e13dc10e81f92495028e27b85af12f502560518059068a0314079802d00da009c037805b00b203cc05e803722fe1fc472784951c9631340cd857904261854347842f040a02e43fb886d10421fe4428816b03ee0b5433080e124520b2404a80f50b9a0e747238113023609ac092837e81eb07dc8408685088e1d543b3876122a61bdc2688232812b03cc11480950a420292037c0bd004e05ac04184c3042e042c25c806e81470d1406291f705c6025601685bb01e608cc051822880b3013c02c802d092a03cc087813900ae168404a819b013203d40b69185032e045209cc05901e6043c034802d0242015c29484c310f2085a079c02d00e901fe0908045041601fc14380f2822b4424804409582aa0ad203fc04505a2082c7a887b11a464b0a037c195069628741aa8a8680b3015c02c806d005a125403f804f00ea471411d865302da04e4159823703a61a440cd405f8d2e050202cc05900da01bc027405980ae01b4016804f042e01d405e91c50b4209fc11d40578642009a016c1d50132017c041805900ae00b424a906b028e00bc04a40a196fa411a04ad0030ffe1fcc0d7405f805a01e4050805f009e00b45a48095051d028602f81f280f33a4c027405f805a013c240868c80af02840ea8099026a020c02c802d00f2009c11981f7040201b48358451046e017c147845b0442045410b8185072623dc0cd805704510456016845b044201e4119820103ee2ba40cd817b0445017e0ea8099010601e401680590402017c07140a183aa026409a8083014100b601680f7860a08ea019ce21002d00b607b802d006601b207bc09903aa00b4041813500f2125400082330476194c07b80bd20c61bf48ef814d0336085c8dd82ef14e503de00081d5010604d43af865300f208cc03f80f70cf6085a07bc5890a1a12e40b980390696119400881b8805b01ec147802d00da075404c804f005e012c11d8255048a01e41198059092a0b3c0608f2504ae066c3f887f505ce393c3f586ab171a0b447fb8229032e069c23c84232072085c149810d02de009c035817b0be229a2016c1d5013208ec329804f00f208cc02c807f01ee009c2c4850d059e0c8c17b8867042e444c016823681ef075404c8059009e01e4119877104760b3c10b88a50d56066c07b8228812b085c08a80bc80f301e404a8b4902e2051c03c81d5012a020c09a81ed207a1ffc40481a2828f051c0364171812a01e40b881eda276066a0b8c12b18a20a3a03cc07900f71abc11d4079828e01b41478095006701ec11d80bd24220b2c019865303aa020c09a8529092a01fc10b84c3097205cc08680790a1e066c0bc82d314d501ee0ea8083026a125403f86fd23be066c11d82170a1e194c25c803100f50256027814702e201b481e802f0ffe1fcc04a8027035f05d4042409580da00bc5ce819b035e3cc404a417183aa026402c814701c60a3c0b885e314223a84127417183aa0264027814700da016414581708347096c10b41718476125434782cf085a095c1368228828f02640ea80a1010604d401d849500fe00048e2823b0ca6051c157921d046e066c0b081d2828f075404c80a1000204e68e2834681970b8c06540a38f3e028a014c0450051034e91480d28233008c121411786e2051a088c5b50d4903f623e81fe80cb019409c40178622005a070c20f21b5033e2408318819b178414240cb93420ada052c16d0529028e34780cc8143016405081a30001028602c80010146028407e40a38ee20002050c05b06d1027e1249087049901ee08680798ebe05cc29c886710d6211440580110195)) (q (ReplayFast.packedGroup 6 0x1274033407185522d3a033c17d007a0244236812d229e44947fe82a913b615e46a4911680b3005c0288670802f01442dc8053062201640148017235603142098e9a802f005c36286cb05410166043805280a301c4550806700fe00fc0388e8d00a208a42d680950572056c02c8c32812b014c01f807f00ce029c028c0990a2a12741bb85af065221dc26b805080cf01c4550803f02fe02648a5912700fe1274029831100e23a340338229082616b4333843b08563aec4e289f305520b942a18d490635019e28a849d0b5e3c840338f0b01c501fe052803f013201c479886f101fe040479b8aa080e300fc746823b00a601c403f804f058e066c0ed823680ff01c403f8053013200fc01e817f01723cc48a581bd0476026c2c385ad012a03a407383b31dae078a04acf3102fe14548a780b9012a031204dd1271e6202e40bf803d0622026c07480e7076642b406f822d016e031655a80e4816f2bcc1c0898281373cc40bf8515229e02e405380958236145424e803d0b5e0ecc1948f210aaa03bc90488370ed2139c104835680e301fc029803f047601c424e805b0aea026c2d682290652135c0624071893a016c2ba803d012a02dc03840c58b0e0264194887700a313440e4836d08022d3c28a849d08da1994028409b80b6026c7f540b78a2a05fc05c8f31229e039c1ad81bd1571026e08980950136029e3628228813702642d7887703920fdc20689f2812b046c089849d00b615d428a803d02fe02e4798914f0af245341bf825f0c122a8c108915109a20c9203fc03f013608ec0298099014e01fc04a859504f605146ea82c702a20772053c03d1e62471c378409b80a60c4404c803f00b646ac04d80a5812a028e2ca8232813705fc79891270de223cc1fe83790226045c201829c812b02640e5807f00a6269c2dd80878f3e005a01fc217047600fc0858053004e16840b384b9013500fe01f847f0c32021c01fc23b007e028c0294087810e014c1888233046e165424984cf08be04640cd85bb0129021e0858499046616540438a4f0335028e085804f02c6029c3fb8821147e08a443b8197081a077a01fc233007e013a04dc40d24b102560c080d516321c3c77984a9098d021e23f862680a70a3c029806e80cf12740334053810e014c23f832b010e014c919808700a611fc04a81810cd102560368217033606640a7833921fe44447ba8460810f0a3c013823b0b42021c00e809900a602540df8233033e026c068819b1406147c43382d317e2392c099409b8b72168410b84c3021612e451881ef157902562d0801d037e1c6c83d8221017a04a42e882cb05a6403c2de8aea80a7014c027408780de015c071406f803a06fa033c5530a361b54829405982a2043c0178ebd053d014e11d801d00ce014c10b8efd0fea202c3fc882d017a0b3402c806f004e021c11085d103d1021e00e81bf00d218548d58237091e0312037cefd0fee21b4069405384760074033805300b2099c00e8099037e07dc05e812904420b348ca85d10fe21fdc727882100de009c043819b02a206645fc8783046e08cc24c8f8d0452074419488770f1211b426b8ee7080a09941bf4087807a05fc798851b032e458411b805b0f623ff40b48a7080df08842e885a102d6118a029c23b003a014c033c1bf00bf41ec147405380b2007404181bf017a46ac01b9195046e43e43f880530336393c8b090fb032e08cc798867080b3038c147801d037e015e0368451255e08da016c4b9138d0076016807500b20074036809500be00ec02b8153004d015e02b8217003a0a3c2d08617103a206c4048e4f0675017e04a823b00ae085c085801d051e0ba402c806d005a1a3c04c804f02c6017c01380670442113c11b81b500dd019e0b18035051e019c11b8f0f0ffe1fcc8d88bdd0115019e72980bd058247dc045823300ce1fc202fc5290972130c4eb897926420c3c1ba83650245015e051808300ae017c04380a3081a0ba42d0816d013619dc0cd40a3810e017c02c801d0d1e0264036820103ee013c05191b10442113c05b8236814700f405e82c1006e0ba4206816901161fe43f8883b1c9e0c9c787826b203a08da04ac6af00bd021e03d805e80ff066418f405f803a0a3a02cc02d00ea043c034801d00b21a3c147804f068602f47499337147101660168075021e0164034801d01321a3c14780b301c601ec1a180bd00be085c0b1910d00df47dc119405f8bc6011406c4059803a00b424a8059035a0ba4161825680b3007414780271ca240f201fc1631dfa067c3fb88211a99007600e806d08b6088402f803f215e0164017804b01e6125411d806f21ee066a037c02d00b2007402f80f3021e02cc0fb831104ce0b4403f82cf12ed00fe02c803f01e5019608785a125f1017e02c805f00ca03cc0168495144a00bc02590f50332066a032c05900be0194079810f003a00b403780bd047605a416482d512ee26040bf812080df016402f806501e6043c017801d005a125416780870fe21fd4727880b22ba40240cb8f31024202f411982170d561c74051822880cb03cc02f8059007f1254087802f0096009c2d0918125f21fc43fa84071c9e1fac801806b05ce09ac19b40298b5a1684141401d80d2017c014801d236208ea00ec05901e600742d0816b166a1734231401d805246c496c823b023e) (ReplayFast.packedGroup 6 0x3da400a404b809607dc11c80bc8097000401b8b9d0fee208403a8e670465001610d8005008b02c44458aa0800b0014013404185863112008cb5b00224a6a002c005051e0144147804500ea0104025909d081a05b40ca81d90972042c2618a1d06de2a4a025c04100ea05b4199804b024210342d0805b066610340b685a103ca207c3f58e93009a01b202dc2db165e126c91a84ed00b614842dc8a1f145a289c833813d08561d9c51583c51475016e16d818f10920832020c0450082426c027404d817a08dc138804d043d015e74980bc808b01140094051a53208ea022c083008a065402881ad038a00d42d08efd0526472c3fa81b10a1e202c14c814280a30be416180890fee208402280750b42185c10b4045851e011402b82f900ea168416180890fe201f40df82370862123402d819b040e08cc028830c80b70b0c04487f71042168420681e510da13fc299404585f20114036405785f20b0c04487f71042011402b914d246a018417c82c301121fdc4108239037e01d42d086b9047a08a40cb805b1ee215e405c8213054e0ac40a592b90ece48da02dc07505f20b0c04487f71042168411e8197081a48d443680830322066c2bd853324c6041c2598501046603ac6af854b038e3df4180929d152d015e06d85a11c5a065c11e4045805e02143fb8821008a06b42d08451021e0bec0784045805e02143fb88210c9a01d2020c041009d00b622882e7234208da002c005002703dc0df4005800a01e4013801309860a3c16c82c3005a085a009c013008a2cfc91a8061062d00160df8005027e013a002c005002700045504005817a020c00281cf0fea202c01381f3042e043425c871c800b0b2403e8005004e07cc0cd8f2502ea06ac8d0874f1d4209dc0bb83af0fe21e7411982a914f212442c488ed147a159418640058002038c42f87f710da1fe441d82c90cc248d424d80610cda185412a824504020a3c01381f304e211bc1148005046606dc94a85b305ce0c04193840700ad001642f87f710da1fe441687f102ba00dc16484910b12028491c84b5096e1d5c002929b2032004c1e04005905a20ec32b805b0fca0f3443d85d30009016e349832680b30114140805d03f5015e02c841507d6147476980570d05016623589a30afa1e1c26884d71da608d402bccff211d012e0ca840d131231a44ba40298212104c97c401f804608ea00ec40d0ebe0f7a00dc775085601644fc40199cf21d6200bc01d037e008c11d802900d2006400f80170036012c750818300b6015c18882c501c6009c3af80bd033609c40b08667016618041758775045229dc4de840f15f20cbc4fc4057802e007c025818300ad016e05a86228097006c014804b0032007c00b805b016a02f410b818704e204341a58027043e05cc25c860a80b7016c3af80bd042e0a3c0868173069612e400182631016066c435932280b7099c0c3802680af413c147401b8032007c00b804300be016c7508183058a3c9c00d875f00ae066a00dc0170306010c3718ea105c2199c7ab8f9d060e0c0c00d906880b700a402f8019003e005c05a8187004e130c162821709720b5c4e34029802e00a418881f280af058433382d722b629da014c017003e0064014904f05ea0b4c0bc8f991f7609e2029c6c50341006e744830a8033015c029801f0032006c08c80990466066c17782290926144c31e85931002114443a823704e615a202bc01f0036046402b85b71c361dd450580598eb61d7c1414057803e006433391f90165006e02b904b05a62fc400d80931f761c9a02bc263002d014e11f8019803e006403680170e36000200cc01901c6005c000801f20960bd41698f991f76092a00cc01f002e00645508179209e0002028c233099e08da00cc017003e0064036849902f200048ac899f0076016c235846d0aea27b466592ed00a216dc8f3837f0c122a8c10186a71d660522028d02905da1a8a00cc01f0032005a014c001017d007e01480690096013c0178051047607dc100828f058e30f43fa87eb003e02f422d8271044201ac5508509098a21f472c8063141e0dfc17289af0746273200fc029009e08ec028828f0cce00bc61e87f710da1fd440587eb00d2012c00b80e31542131443e8a33003e018c02980570906009c51b8175023a12b452b819a80af08040fb818507263fd40cd8897018208ca029c1f7040201a40718aa10c0217745198667005e085c086806b04d619242f28e8502de014c02b84830bf6064a02bc217154212640718a33040207dc7e4846902f615240cd84ab09ee13f44bd83a51411014e4ba898b074a2932028c02900d2116c02b8220807f05740cd4029802e07cc0278017062201b4133802903ee0bd401f8221052e40c47f08f66807f005c0148615034900a600b8029044208ec10b907b017a0b3417a92e1206208a4203875b05be05bc0824029802e08ec10b907b017a174417a8667059a109c16f816f069608143fc82bb105a21441d3800507c209ac3ad90290451005e03a806f004600740df805100a6005c014802714721684036819b0c9a21a428f402980a60c4404c801700a200fc2068059008205f40688da9011e1484236912500e200a476c405980a61034013804f00ca01b200bc01700a2014c11d80270b42066c28f886903d5005e01f8099002e01640be914b0a42))) (q (q (ReplayFast.packedGroup 6 0x103411d8047051d006e03e8c7b029608ec0cb804703be1034147400f842e000c05e80750106001c0df807d001e004e147804720ee08ea007c075001601b40038003017a0b0c02087f910760144336804b0069002e03e80b1051e000c05e8007037e00ac03e80b10026001e03f806d003e000c05e807d1e6a41ec184804f000e08a454081188007002c001802700fa0a3c058806d00f200b2005c07d00060a3c058806d000212cc03a81f70402002c02782c902d231143fb8821001e085c25e84bf08a208dc9718f7905e6065c7c68f8b045208cc5a782e3037e011c11d400f859203e2005c07d008a000e00182170016003c7468026801f14a4034800b0476003c357803f037d003e03a8529081a0c4411d801b0d5e04640df400b8006085c15f8001096601d403e804f006e05a404587f90fee2144436800b004e41cc119800f03363bec1d3801d00d208ea007c075004e0afc01b8001096616840af400b857e013c0b4803701161fdc410840d0622085403e84bd097e002c0cd8e670466003c01981e5021e01b42539099002500ce28a807d093e0c440fb82010b0e16b42c082291f761e1c37b84a71ef2084c120400f809e399c119851500fa127c0b4840d062207dc10081971eda077c28384a70a560b942a68f1f14d229d41cf912a801701f47988f2b032e3f1c119400380ea0004259810b000500260278001096601d403e852903ea065478b823280070024036834b02ca00e4001880d10161fdc40f807d00aa0afc206808b03be013c0cb90991902427401940098696059401c82bf04e204240048003043a203400587ed00d5000603a8001000a01b4027803d042e00c40848053051e015c02c80bd04e20d2c004821d0016003c0358f870dd10026084882b105a20343f786e90012087a02cc005009e0a3c03e8f351d26014202bc28f058a0afc02b823a807b00f40298059004a0a3a02cc005009e157c11d405380fa0014629804e807b01f4002804f007a0112026c005009d0116629828e807b001401e804e807f007c0118075081a0c4403e861d06122a0400d403d862201f424f81f7040200f40df93370d6a08ec1238220807b00f4114925b00f900f636286b9003e06fa002c03d00ca00f40df8005046600ec147807d094e01ea01ec005046601f401e925b045100f601d828f0d8a007a003c28f200e1fe4428866d01063d041d38253000e00fa012c66d00a5001601d828f004a001411d4007809a001a012c023008a066c032802500ea05ec01e404d80fa05d40b780271126085a022c0230a260114032404b83ee080403e827104ea02f402c8220808b00ec012807502ba0a3c000806d005e2e743f887f51c96202c01e8185042e02bc80983a718f602f40868156807b00ec147802500ea008c0df92ab03f9009601d828f02d2009201dc04500f900b603e8071004d0096161800100da01f46e087f9107600140128035017a00b402f40358ac241ac11d4025800a08ec000806d04e202f413a8221081a178c6e087f910a217243aa91cf07bd0016188933700fa00040368fb7016500060008004802f005c66d4001807601f402780b10002001e0b48074800b01f40029099032e0c2401d8023009e02c4147823b058e000403a80890fee20843f88e4b0ff22144206823d1e82077c2c383a7020e00741ef83dd004e1d541a48555026e062c0cd803d01da02b40974005802e001401d804f00fa02c40098025029a01cc00882c3000e01f425380a30455004603e80b104b9001e0128073007601f40588001006a001c00882ad03ae05fc692807d0162012a008c0250022085c0bf819a802301f401d80b100020094095818b00e600d4003814d03ee013c1198239017a39b40d44007829a01f4058800104763aec03a81bf009e085c119865302fe1244044819b0fe2489c0038010806b01f405884a70025009601d804f00e606fc01280bd00a200ae8d886b50441009600b8025042e0d2c002807300fa02c40008075081a0b0c01282fd042e00d404587f910a20f8c3aa87f7104215542c38616804b01f40588001010a066c03981bf03ee00ac05d80ad004a015401e843724d2018c02680eb02363ec407d404d80fa02c40008075081a00ec02782c302a207dc02a803d086e0d2404380bd04720d4c1a8804d1ef211ec3fc81891e25021e03e80b1000201d4206803b009e0b0c0a8821503521fe43f888511c960f8c1ee91210eaa0e9c1198261094e0902015c017007a03a400280ef020e42ec03e80550056021421b926900e600ec058800100ea07dc027819b1f62082c0a880bd03521fdc81188210e8a155475780aa810b005c03e8055007a10dc9348579017242ec002851b229e07dc88a407380fa02c4147403b810a00ec03e80b10002015403a80bd010e3a348ab8217033602bc1558233226220544058073020e1ba2043c07f00c9021603e90cf002e16fc002407fa19e01f600b821a80f314a4034407180ea08ec1478c5300e2013c2418047230206fc3fb863f10da142c7d68229201e09f4119407198a605d40b682ac80b3178c02c406f804242e2034c01700460012033c06d0466085c408819a80cb005c0024063802e1a3c002405b80b62afa030d0c50816033a02fc271067d0176874848105b61984580805b88164314345404d971208ea00ac0af202a) (ReplayFast.packedGroup 4 0x6140884011800208ec00580248007000c00880e2800b00c4119804f047600140138229200e12cc00c402580760092020c06f00f900fe01d81f2807b00ec0d04039a38601f201bce2300f900d6440807c8067128403e403180760a3a016c30900f900ae01d842a803f02a403e401d838201f200dcfa900f9005e51a807c8027129c03e400f8016063403e800b032a21fa005c07d16d2434455040098abe001e749800305b6008c00383a900c9001e030800718a60b6c330909d001212040d68d2503ae036c6b18159001601741a582bf031e016c420822f05fe2b4a005c31d035900260818068800f001c0118016800f1a3c003852900c9001e00180830269000e0ea8001800e019400180bd0012013c16b80750012013c00180bd00fa11fc152828f081a010c00084b30402437404b8e8325ce085c0a685470a7e066c033806d021200c487e849f0c1e202c7bd866b0416207c04f81df044e065c77b4009801201d40418007037e000c05e82c30025002603a800f02c6030c005806d005e020c00084b31b821fd44058f8921fa02b40cd801b0012009a00dc00b00da00bc03a800f02c637043fa8109000212cc4058f8921fa066c05687f71042020c00381bf000602f403e851b003600747168aa08027004c03e401d80fa065c09b81df0c76)) (q (ReplayFast.packedGroup 3 0x1fdc43680230026000c018879f081e1c244c4802b00161ae46fc400380060014003803100461ae40d94003800a008c0018009001e00c416c86b9003237e4098809c804b00c435c82dc802f010401b4005800e000c004800f0f3e001401f40098012023401c842c8027001c013400f801e001e00080070476002c01240078026000c003804d007e0cf400b80b28027000c01180430ed6004c00085b504621bb436e8519098e03f2021c013062900560408014801b000c0064025804a00c201fc03f000100ee0018d0a803b000c10b4019800607c2008c00b003a3492001c03100020044001800b00ee008c100822900ca) (q (ReplayFast.packedGroup 2 0x1c00180650036008401b40038062004c00182d70002007405e800b026208ca001c2bd007e00340278dc10fe2392c3fa8003117200bc002801300621e7c21686c5006600dc0168667002e00d401d8049003e3acc004801500210036003800c800b001c006800500460092004c5a70051001615e803f1b82) (ReplayFast.packedGroup 0 0x2001c03480030079000600580008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28894 : (runProg 6 (evenMask 217) (s28894,get4 s28894 0) p28894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h30 h34 h36 h38 h44 h56 h72 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s28894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3386,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z828 u72 72),(R (R Z4875 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1596 91),Z6727,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2626,(R (R Z7765 u34 34) u98 98),Z2626,Z2626⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3780,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1021,Z5108,Z1021,Z1021⟩,⟨(R u101 Z1941 101),Z6955,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2799⟩,⟨⟨(R u91 Z557 91),Z4227,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1186 85),Z5602,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2239 44),(R (R Z7248 u34 34) u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2950 57)⟩,⟨⟨Z706,(R (R Z4753 u8 8) u72 72),Z706,Z706⟩,⟨Z1394,(R (R Z6254 u34 34) u98 98),Z1394,Z1394⟩,⟨Z2432,(R Z7462 u104 104),Z2432,Z2432⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3472,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z906,Z4937,Z906,Z906⟩,⟨Z1651,Z6801,Z1651,Z1651⟩,⟨(R u56 (R u36 Z2653 36) 56),(R Z7815 u104 104),(R u56 (R u36 Z2653 36) 56),(R u56 (R u36 Z2653 36) 56)⟩⟩,⟨⟨(R Z324 u8 8),Z3861,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1039,Z5165,Z1039,Z1039⟩,⟨(R u101 Z2000 101),(R Z7010 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R Z2855 u120 120)⟩,⟨⟨(R Z613 u108 108),Z4400,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u56 Z1214 56),Z5958,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u101 Z2317 101),Z7282,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z737,(R (R Z4773 u8 8) u72 72),Z737,Z737⟩,⟨(R u91 Z1428 91),Z6366,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2448 44),(R Z7540 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R u56 Z3266 56)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3570,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z928,Z5061,Z928,Z928⟩,⟨(R Z1813 u100 100),(R Z6858 u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2682⟩,⟨⟨Z455,(R (R Z3992 u8 8) u72 72),Z455,Z455⟩,⟨Z1107,Z5333,Z1107,Z1107⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7072 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u56 Z2872 56)⟩,⟨⟨Z660,Z4520,Z660,Z660⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6035,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2365,(R (R Z7358 u34 34) u98 98),Z2365,Z2365⟩,(R u57 Z3118 57)⟩,⟨⟨Z765,(R (R Z4800 u8 8) u72 72),Z765,Z765⟩,⟨(R u30 Z1507 30),(R (R Z6546 u34 34) u98 98),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u57 Z2490 57),(R Z7664 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z977 91),Z5085,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1881 37),Z6917,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z500,Z4088,Z500,Z500⟩,⟨Z1137,Z5462,Z1137,Z1137⟩,⟨Z2222,(R Z7148 u104 104),Z2222,Z2222⟩,(R u121 Z2933 121)⟩,⟨⟨(R u30 Z681 30),Z4664,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1377 27),Z6092,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2389,Z7394,Z2389,Z2389⟩,Z3186⟩,⟨⟨(R Z799 u8 8),(R (R Z4833 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u30 Z1525 30),Z6596,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2578,(R (R (R Z7743 u34 34) u98 98) u104 104),Z2578,Z2578⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z859 65),(R (R Z4886 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u30 Z1617 30),Z6744,(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨Z2639,(R Z7770 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3816,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1027,Z5119,Z1027,Z1027⟩,⟨(R u37 Z1962 37),Z6976,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z2803 u120 120)⟩,⟨⟨Z576,Z4296,Z576,Z576⟩,⟨(R u85 Z1190 85),Z5661,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z7253 u34 34) u98 98),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R u121 Z2975 121)⟩,⟨⟨Z715,(R (R Z4757 u8 8) u72 72),Z715,Z715⟩,⟨(R u27 Z1399 27),Z6278,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2436 44),(R (R Z7502 u34 34) u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3245⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z911,Z4963,Z911,Z911⟩,⟨(R Z1655 u94 94),(R (R Z6839 u34 34) u98 98),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u56 Z2658 56),Z7845,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3875,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1070 85),Z5177,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u121 Z2096 121),(R Z7014 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u56 Z2860 56)⟩,⟨⟨(R Z617 u108 108),Z4428,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1228,(R (R Z5990 u34 34) u98 98),Z1228,Z1228⟩,⟨Z2329,Z7303,Z2329,Z2329⟩,(R u44 Z3069 44)⟩,⟨⟨Z751,(R (R Z4781 u8 8) u72 72),Z751,Z751⟩,⟨(R u30 Z1450 30),(R (R Z6454 u34 34) u98 98),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u44 Z2452 44),Z7557,(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R u56 Z3272 56)⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨Z932,Z5070,Z932,Z932⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6893 u104 104),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z480,(R (R Z4008 u8 8) u72 72),Z480,Z480⟩,⟨(R u30 Z1112 30),Z5403,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z2168 u98 98),(R Z7110 u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u56 Z2876 56)⟩,⟨⟨(R Z669 u69 69),Z4536,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1307,Z6046,Z1307,Z1307⟩,⟨Z2370,(R Z7362 u104 104),Z2370,Z2370⟩,(R u121 Z3138 121)⟩,⟨⟨Z771,(R (R Z4806 u8 8) u72 72),Z771,Z771⟩,⟨(R u30 Z1511 30),(R (R Z6553 u34 34) u98 98),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u121 Z2529 121),Z7676,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3300⟩⟩,⟨⟨⟨Z141,Z3743,Z141,Z141⟩,⟨Z985,Z5091,Z985,Z985⟩,⟨(R u101 Z1890 101),Z6926,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z507,Z4112,Z507,Z507⟩,⟨Z1158,Z5487,Z1158,Z1158⟩,⟨(R u44 Z2227 44),(R (R Z7178 u34 34) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u30 Z685 30),Z4684,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1381 91),Z6122,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2404,(R Z7426 u104 104),Z2404,Z2404⟩,Z3196⟩,⟨⟨Z806,(R (R Z4842 u8 8) u72 72),Z806,Z806⟩,⟨(R u27 Z1558 27),(R Z6618 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2588 u98 98),(R (R (R Z7747 u34 34) u98 98) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3441,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z872 65),(R (R Z4891 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u30 Z1622 30),Z6770,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2645,(R Z7803 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3829,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1031,Z5135,Z1031,Z1031⟩,⟨(R u37 Z1972 37),(R (R (R Z6993 u34 34) u98 98) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u56 Z2808 56)⟩,⟨⟨Z592,Z4324,Z592,Z592⟩,⟨Z1201,Z5750,Z1201,Z1201⟩,⟨(R u37 Z2290 37),(R Z7257 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z721 u94 94),(R (R Z4762 u8 8) u72 72),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1404 27),(R (R Z6312 u34 34) u98 98),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2440 44),(R (R (R Z7523 u34 34) u98 98) u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3510,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z918,Z5022,Z918,Z918⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6844 u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2662⟩,⟨⟨(R u1 Z415 1),Z3883,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 Z1079 85),Z5190,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z2112,Z7026,Z2112,Z2112⟩,(R u56 Z2864 56)⟩,⟨⟨Z640,Z4464,Z640,Z640⟩,⟨(R Z1249 u120 120),Z6010,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2348,Z7337,Z2348,Z2348⟩,(R Z3099 u108 108)⟩,⟨⟨Z755,(R (R Z4785 u8 8) u72 72),Z755,Z755⟩,⟨(R u85 Z1493 85),(R (R Z6533 u34 34) u98 98),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2465,(R (R Z7647 u34 34) u98 98),Z2465,Z2465⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3603,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z936,Z5074,Z936,Z936⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6903,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,Z2700⟩,⟨⟨Z485,(R (R Z4024 u8 8) u72 72),Z485,Z485⟩,⟨(R u85 Z1122 85),Z5431,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2207,(R (R (R Z7129 u34 34) u98 98) u104 104),Z2207,Z2207⟩,(R u56 Z2880 56)⟩,⟨⟨Z673,Z4592,Z673,Z673⟩,⟨Z1347,Z6068,Z1347,Z1347⟩,⟨Z2376,(R Z7372 u104 104),Z2376,Z2376⟩,(R u121 Z3150 121)⟩,⟨⟨Z775,(R (R Z4812 u8 8) u72 72),Z775,Z775⟩,⟨(R u30 Z1515 30),(R (R Z6558 u34 34) u98 98),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2554,(R (R (R Z7733 u34 34) u98 98) u104 104),Z2554,Z2554⟩,Z3309⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3750,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1001,Z5096,Z1001,Z1001⟩,⟨(R u101 Z1895 101),Z6931,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u56 Z2764 56)⟩,⟨⟨Z511,Z4156,Z511,Z511⟩,⟨(R u85 Z1176 85),Z5494,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z7194 u104 104),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,(R u121 Z2942 121)⟩,⟨⟨Z689,Z4728,Z689,Z689⟩,⟨(R u91 Z1385 91),Z6148,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2415,(R (R Z7444 u34 34) u98 98),Z2415,Z2415⟩,(R Z3206 u94 94)⟩,⟨⟨Z815,(R (R Z4848 u8 8) u72 72),Z815,Z815⟩,⟨(R u27 Z1571 27),Z6678,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2593 u98 98),(R (R Z7757 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3449,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z896,Z4906,Z896,Z896⟩,⟨Z1641,(R Z6785 u104 104),Z1641,Z1641⟩,⟨Z2649,(R Z7809 u104 104),Z2649,Z2649⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1035,Z5158,Z1035,Z1035⟩,⟨(R u101 Z1996 101),(R (R Z6998 u34 34) u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u56 Z2815 56)⟩,⟨⟨Z603,Z4368,Z603,Z603⟩,⟨Z1206,Z5820,Z1206,Z1206⟩,⟨(R u101 Z2310 101),(R Z7269 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z726,(R (R Z4767 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1424 91),Z6336,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2444,(R (R Z7528 u34 34) u98 98),Z2444,Z2444⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z924,Z5039,Z924,Z924⟩,⟨Z1765,(R Z6848 u104 104),Z1765,Z1765⟩,(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨(R u65 Z437 65),(R (R Z3979 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5221,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u44 Z2130 44),(R (R Z7043 u34 34) u98 98),(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u56 Z2868 56)⟩,⟨⟨Z648,Z4488,Z648,Z648⟩,⟨(R (R Z1253 u72 72) u120 120),Z6022,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2354 u38 38),(R (R Z7353 u34 34) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3103 u108 108)⟩,⟨⟨Z760,(R (R Z4794 u8 8) u72 72),Z760,Z760⟩,⟨(R u30 Z1503 30),(R (R (R Z6537 u34 34) u98 98) u104 104),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7651 u34 34) u98 98),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z967 91),Z5080,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u36 Z1837 36),Z6911,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u37 Z2714 37)⟩,⟨⟨Z495,(R (R Z4044 u8 8) u72 72),Z495,Z495⟩,⟨(R u85 Z1128 85),Z5441,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z2217 u108 108),(R (R Z7134 u34 34) u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u30 Z677 30),Z4620,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R Z1356 u94 94),Z6080,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2380,Z7383,Z2380,Z2380⟩,Z3172⟩,⟨⟨Z783,(R (R Z4819 u8 8) u72 72),Z783,Z783⟩,⟨(R u30 Z1519 30),(R (R Z6568 u34 34) u98 98),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2567 u34 34),(R (R Z7738 u34 34) u98 98),(R Z2567 u34 34),(R Z2567 u34 34)⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3757,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1014,Z5101,Z1014,Z1014⟩,⟨(R u101 Z1901 101),Z6942,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2778 u38 38)⟩,⟨⟨(R u91 Z548 91),Z4180,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1181,Z5587,Z1181,Z1181⟩,⟨(R u44 Z2235 44),(R Z7230 u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z2946⟩,⟨⟨Z699,(R (R Z4742 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1390 91),Z6160,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2427,(R (R Z7449 u34 34) u98 98),Z2427,Z2427⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z824 u72 72),(R (R Z4857 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1586 91),Z6694,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2616,(R (R Z7761 u34 34) u98 98),Z2616,Z2616⟩,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3388,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z829 u72 72),(R (R Z4876 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1597 91),Z6730,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2627,(R (R Z7766 u34 34) u98 98),Z2627,Z2627⟩⟩,⟨⟨Z247,Z3783,Z247,Z247⟩,⟨Z1022,Z5112,Z1022,Z1022⟩,⟨(R (R Z1957 u98 98) u104 104),Z6956,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,(R Z2800 u120 120)⟩,⟨⟨(R u91 Z558 91),Z4264,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1187 85),Z5606,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R (R Z7249 u34 34) u98 98) u104 104),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,(R u57 Z2955 57)⟩,⟨⟨Z708,(R (R Z4754 u8 8) u72 72),Z708,Z708⟩,⟨(R u27 Z1395 27),Z6258,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2433,(R Z7467 u104 104),Z2433,Z2433⟩,Z3236⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3473,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,Z4953,Z908,Z908⟩,⟨Z1652,(R (R Z6819 u34 34) u98 98),Z1652,Z1652⟩,⟨(R u56 Z2654 56),Z7836,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3862,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1040,Z5171,Z1040,Z1040⟩,⟨(R Z2009 u104 104),(R Z7011 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R Z2856 u120 120)⟩,⟨⟨(R Z614 u108 108),Z4412,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u56 Z1216 56),Z5962,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u101 Z2320 101),Z7287,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z738,(R (R Z4775 u8 8) u72 72),Z738,Z738⟩,⟨(R u91 Z1429 91),(R Z6370 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2449,(R Z7541 u104 104),Z2449,Z2449⟩,(R u56 Z3269 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z929,Z5064,Z929,Z929⟩,⟨(R Z1814 u100 100),(R Z6859 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2688⟩,⟨⟨Z459,(R (R Z3996 u8 8) u72 72),Z459,Z459⟩,⟨(R u30 Z1109 30),Z5361,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z7085 u34 34) u98 98),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u56 Z2873 56)⟩,⟨⟨(R Z665 u69 69),Z4524,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6038,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2366,(R (R Z7359 u34 34) u98 98),Z2366,Z2366⟩,(R u121 Z3132 121)⟩,⟨⟨Z766,(R (R Z4801 u8 8) u72 72),Z766,Z766⟩,⟨(R u30 Z1508 30),(R (R Z6548 u34 34) u98 98),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u121 Z2516 121),(R Z7665 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z979 91),Z5086,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),Z6920,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u101 Z2738 101)⟩,⟨⟨Z501,Z4092,Z501,Z501⟩,⟨Z1140,Z5474,Z1140,Z1140⟩,⟨(R u44 Z2224 44),(R Z7149 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2934 121)⟩,⟨⟨Z682,Z4668,Z682,Z682⟩,⟨(R u91 Z1378 91),Z6096,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2392,(R (R Z7401 u34 34) u98 98),Z2392,Z2392⟩,Z3187⟩,⟨⟨(R Z801 u8 8),(R (R Z4836 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u30 Z1526 30),(R Z6608 u104 104),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2580,(R (R (R Z7744 u34 34) u98 98) u104 104),Z2580,Z2580⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3415,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z4887 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u30 Z1618 30),(R (R Z6754 u34 34) u98 98),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨Z2641,(R Z7771 u104 104),Z2641,Z2641⟩⟩,⟨⟨(R Z272 u38 38),Z3823,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1028,Z5120,Z1028,Z1028⟩,⟨(R u37 Z1969 37),Z6977,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2804⟩,⟨⟨(R u44 Z578 44),Z4304,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1193,Z5693,Z1193,Z1193⟩,⟨Z2276,(R (R Z7254 u34 34) u98 98),Z2276,Z2276⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z718 u94 94),(R (R Z4759 u8 8) u72 72),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u27 Z1400 27),Z6280,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2437,(R Z7504 u104 104),Z2437,Z2437⟩,Z3246⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3493,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z913,Z4995,Z913,Z913⟩,⟨(R Z1656 u94 94),(R (R (R Z6840 u34 34) u98 98) u104 104),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u56 (R u36 Z2659 36) 56),Z7849,(R u56 (R u36 Z2659 36) 56),(R u56 (R u36 Z2659 36) 56)⟩⟩,⟨⟨(R Z352 u69 69),Z3880,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1072 85),Z5178,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u121 Z2100 121),(R Z7015 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u56 Z2861 56)⟩,⟨⟨Z618,Z4444,Z618,Z618⟩,⟨Z1229,(R (R Z5991 u34 34) u98 98),Z1229,Z1229⟩,⟨Z2341,(R Z7312 u104 104),Z2341,Z2341⟩,Z3074⟩,⟨⟨Z752,(R (R Z4782 u8 8) u72 72),Z752,Z752⟩,⟨(R u30 Z1457 30),(R (R Z6455 u34 34) u98 98),(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨(R u44 Z2453 44),(R (R Z7643 u34 34) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z933,Z5071,Z933,Z933⟩,⟨(R u36 Z1824 36),Z6897,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R Z2697 u100 100)⟩,⟨⟨Z481,(R (R Z4016 u8 8) u72 72),Z481,Z481⟩,⟨(R u30 Z1113 30),Z5405,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R (R Z2169 u98 98) u108 108),Z7114,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u56 Z2877 56)⟩,⟨⟨(R Z670 u69 69),Z4544,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u30 Z1324 30),(R (R Z6062 u34 34) u98 98),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2371,Z7364,Z2371,Z2371⟩,(R u121 Z3142 121)⟩,⟨⟨Z772,(R (R Z4808 u8 8) u72 72),Z772,Z772⟩,⟨(R u30 Z1512 30),(R (R Z6554 u34 34) u98 98),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2537,Z7678,Z2537,Z2537⟩,Z3302⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3745,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z989,Z5093,Z989,Z989⟩,⟨(R u101 Z1891 101),Z6927,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z508,Z4116,Z508,Z508⟩,⟨(R Z1169 u21 21),Z5488,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z7180 u104 104),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,(R u121 Z2939 121)⟩,⟨⟨Z686,Z4692,Z686,Z686⟩,⟨(R u91 Z1382 91),(R (R Z6130 u34 34) u98 98),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2406,Z7428,Z2406,Z2406⟩,Z3198⟩,⟨⟨Z809,(R (R Z4844 u8 8) u72 72),Z809,Z809⟩,⟨(R u27 Z1559 27),Z6656,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2590 u98 98),(R (R Z7754 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3443,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z4901 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1626,Z6773,Z1626,Z1626⟩,⟨Z2646,(R Z7806 u104 104),Z2646,Z2646⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3830,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1032,Z5139,Z1032,Z1032⟩,⟨(R u37 Z1973 37),(R (R Z6995 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u56 Z2810 56)⟩,⟨⟨Z593,Z4328,Z593,Z593⟩,⟨Z1202,Z5789,Z1202,Z1202⟩,⟨(R u37 Z2291 37),(R Z7266 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z722 u94 94),(R (R Z4763 u8 8) u72 72),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u91 Z1421 91),(R Z6318 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2441 44),(R (R Z7525 u34 34) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3257⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3512,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,Z5026,Z920,Z920⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6845 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u36 Z2663 36)⟩,⟨⟨(R u1 Z417 1),Z3884,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5192,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z2117,Z7027,Z2117,Z2117⟩,(R u56 Z2865 56)⟩,⟨⟨Z642,Z4468,Z642,Z642⟩,⟨(R (R Z1250 u72 72) u120 120),Z6014,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2350 u38 38),Z7338,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3100⟩,⟨⟨Z757,(R (R Z4787 u8 8) u72 72),Z757,Z757⟩,⟨(R Z1496 u94 94),(R (R Z6534 u34 34) u98 98),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2471,(R (R Z7648 u34 34) u98 98),Z2471,Z2471⟩,(R u56 Z3278 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3604,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z941 27),Z5076,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u36 Z1828 36),Z6905,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u37 Z2703 37)⟩,⟨⟨Z488,(R (R Z4028 u8 8) u72 72),Z488,Z488⟩,⟨(R u85 Z1124 85),Z5432,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2209,(R (R Z7131 u34 34) u98 98),Z2209,Z2209⟩,(R u56 Z2881 56)⟩,⟨⟨(R u30 Z674 30),Z4596,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨Z1353,(R Z6070 u104 104),Z1353,Z1353⟩,⟨Z2377,(R Z7373 u104 104),Z2377,Z2377⟩,Z3155⟩,⟨⟨Z776,(R (R Z4814 u8 8) u72 72),Z776,Z776⟩,⟨(R u30 Z1516 30),(R (R Z6560 u34 34) u98 98),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2562 u34 34),(R (R Z7735 u34 34) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3752,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1002,Z5097,Z1002,Z1002⟩,⟨(R u101 Z1896 101),(R (R Z6936 u34 34) u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u56 Z2766 56)⟩,⟨⟨(R u91 Z541 91),Z4160,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1177 85),Z5496,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z7205 u34 34) u98 98),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u30 Z690 30),Z4732,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1387 91),Z6154,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,(R (R (R Z7445 u34 34) u98 98) u104 104),Z2418,Z2418⟩,(R Z3207 u94 94)⟩,⟨⟨Z816,(R (R Z4852 u8 8) u72 72),Z816,Z816⟩,⟨(R u91 Z1580 91),Z6680,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,(R (R Z7758 u34 34) u98 98),Z2594,Z2594⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z4910,Z898,Z898⟩,⟨Z1642,(R (R Z6796 u34 34) u98 98),Z1642,Z1642⟩,⟨(R u36 Z2650 36),(R Z7811 u104 104),(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R Z321 u8 8),Z3858,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1036,Z5162,Z1036,Z1036⟩,⟨(R u101 Z1997 101),(R (R Z6999 u34 34) u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2850⟩,⟨⟨Z605,Z4372,Z605,Z605⟩,⟨(R u56 Z1208 56),Z5852,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z2311 101),(R Z7270 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z728,(R (R Z4769 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1425 91),Z6340,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2445,(R (R Z7529 u34 34) u98 98),Z2445,Z2445⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z925,Z5040,Z925,Z925⟩,⟨Z1791,Z6851,Z1791,Z1791⟩,(R u36 Z2667 36)⟩,⟨⟨(R u65 Z441 65),(R (R Z3980 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5261,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u44 Z2133 44),(R Z7045 u104 104),(R u44 Z2133 44),(R u44 Z2133 44)⟩,(R u56 Z2869 56)⟩,⟨⟨Z650,Z4504,Z650,Z650⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6030,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2355 u38 38),(R (R (R Z7354 u34 34) u98 98) u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3105⟩,⟨⟨Z761,(R (R Z4796 u8 8) u72 72),Z761,Z761⟩,⟨(R u30 Z1504 30),(R (R (R Z6538 u34 34) u98 98) u104 104),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7652 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z970 91),Z5081,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6913,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,(R u101 Z2729 101)⟩,⟨⟨Z497,(R (R Z4048 u8 8) u72 72),Z497,Z497⟩,⟨(R u85 Z1131 85),Z5443,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2219 u108 108),(R (R Z7135 u34 34) u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2930 121)⟩,⟨⟨Z678,Z4624,Z678,Z678⟩,⟨Z1357,Z6082,Z1357,Z1357⟩,⟨Z2381,Z7387,Z2381,Z2381⟩,(R u30 Z3173 30)⟩,⟨⟨Z787,(R (R Z4824 u8 8) u72 72),Z787,Z787⟩,⟨(R u30 Z1520 30),(R Z6572 u104 104),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2568,(R (R Z7739 u34 34) u98 98),Z2568,Z2568⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3775,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1016,Z5103,Z1016,Z1016⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6947,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2784⟩,⟨⟨(R u91 Z550 91),Z4184,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1182,Z5592,Z1182,Z1182⟩,⟨(R u44 Z2236 44),Z7232,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z2947 57)⟩,⟨⟨Z701,(R (R Z4744 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1391 91),(R (R Z6194 u34 34) u98 98),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2429,(R (R Z7450 u34 34) u98 98),Z2429,Z2429⟩,Z3211⟩,⟨⟨(R Z825 u72 72),(R (R Z4858 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1590 91),Z6696,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2619,(R (R Z7762 u34 34) u98 98),Z2619,Z2619⟩,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3390,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z830,(R (R Z4882 u8 8) u72 72),Z830,Z830⟩,⟨(R u91 Z1598 91),(R (R Z6738 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2630,(R (R Z7767 u34 34) u98 98),Z2630,Z2630⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3784,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1025,Z5113,Z1025,Z1025⟩,⟨(R u37 Z1960 37),(R (R Z6972 u34 34) u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2801 u120 120)⟩,⟨⟨Z560,Z4268,Z560,Z560⟩,⟨(R u85 Z1188 85),Z5636,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R (R Z7251 u34 34) u98 98),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,(R u121 Z2973 121)⟩,⟨⟨Z710,(R (R Z4755 u8 8) u72 72),Z710,Z710⟩,⟨(R u27 Z1396 27),(R Z6262 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2434,Z7474,Z2434,Z2434⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3475,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,Z4957,Z909,Z909⟩,⟨(R Z1653 u94 94),(R Z6821 u104 104),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u36 Z2655 36),Z7839,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3866,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1041,Z5175,Z1041,Z1041⟩,⟨(R u56 (R u36 Z2028 36) 56),(R Z7012 u104 104),(R u56 (R u36 Z2028 36) 56),(R u56 (R u36 Z2028 36) 56)⟩,(R Z2857 u120 120)⟩,⟨⟨(R Z615 u108 108),Z4420,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u56 Z1219 56),Z5966,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z2322 101),(R (R Z7297 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z739,(R (R Z4776 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1430 91),Z6382,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2450,(R Z7544 u104 104),Z2450,Z2450⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z930,Z5065,Z930,Z930⟩,⟨(R Z1815 u100 100),Z6889,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z475,(R (R Z4000 u8 8) u72 72),Z475,Z475⟩,⟨(R u30 Z1110 30),Z5366,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R Z2166 u108 108),(R Z7087 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u56 Z2874 56)⟩,⟨⟨(R Z666 u69 69),Z4528,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6040,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2367,(R (R Z7360 u34 34) u98 98),Z2367,Z2367⟩,(R u121 Z3136 121)⟩,⟨⟨Z768,(R (R Z4802 u8 8) u72 72),Z768,Z768⟩,⟨(R u30 Z1509 30),(R (R Z6550 u34 34) u98 98),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u121 Z2519 121),Z7673,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3296⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z980 91),Z5088,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6922 u34 34) u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u101 Z2740 101)⟩,⟨⟨Z504,Z4095,Z504,Z504⟩,⟨(R Z1147 u94 94),Z5478,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u44 (R u36 Z2225 36) 44),Z7167,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u30 Z683 30),Z4672,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1379 91),Z6100,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2401,(R Z7403 u104 104),Z2401,Z2401⟩,Z3192⟩,⟨⟨(R Z803 u8 8),(R (R Z4838 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1553,(R Z6610 u104 104),Z1553,Z1553⟩,⟨Z2582,(R (R (R Z7745 u34 34) u98 98) u104 104),Z2582,Z2582⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3417,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z866 65),(R (R Z4888 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u30 Z1620 30),(R Z6756 u104 104),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2642,(R Z7775 u104 104),Z2642,Z2642⟩⟩,⟨⟨Z293,Z3827,Z293,Z293⟩,⟨Z1029,Z5129,Z1029,Z1029⟩,⟨(R u37 Z1970 37),Z6979,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2805 u120 120)⟩,⟨⟨(R u44 Z580 44),Z4308,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1194,Z5700,Z1194,Z1194⟩,⟨(R u37 Z2278 37),(R (R Z7255 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z719,(R (R Z4760 u8 8) u72 72),Z719,Z719⟩,⟨(R u27 Z1401 27),Z6282,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2438,Z7509,Z2438,Z2438⟩,Z3247⟩⟩,⟨⟨⟨Z35,Z3495,Z35,Z35⟩,⟨Z914,Z5005,Z914,Z914⟩,⟨Z1657,(R (R Z6842 u34 34) u98 98),Z1657,Z1657⟩,(R u56 Z2660 56)⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨(R u85 Z1073 85),Z5180,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u121 Z2102 121),Z7022,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u56 Z2862 56)⟩,⟨⟨Z621,Z4448,Z621,Z621⟩,⟨Z1232,(R (R Z5992 u34 34) u98 98),Z1232,Z1232⟩,⟨Z2342,(R (R Z7333 u34 34) u98 98),Z2342,Z2342⟩,Z3089⟩,⟨⟨Z753,(R (R Z4783 u8 8) u72 72),Z753,Z753⟩,⟨(R Z1473 u21 21),(R (R Z6456 u34 34) u98 98),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u44 Z2454 44),(R (R (R Z7644 u34 34) u98 98) u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3599,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z934,Z5072,Z934,Z934⟩,⟨(R u36 Z1825 36),Z6898,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z482,(R (R Z4020 u8 8) u72 72),Z482,Z482⟩,⟨Z1114,Z5409,Z1114,Z1114⟩,⟨Z2170,Z7115,Z2170,Z2170⟩,(R u56 Z2878 56)⟩,⟨⟨Z671,Z4548,Z671,Z671⟩,⟨(R u30 Z1325 30),(R (R Z6064 u34 34) u98 98),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2373,Z7366,Z2373,Z2373⟩,(R u121 Z3143 121)⟩,⟨⟨Z773,(R (R Z4810 u8 8) u72 72),Z773,Z773⟩,⟨(R u30 Z1513 30),(R (R Z6555 u34 34) u98 98),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2541,Z7679,Z2541,Z2541⟩,Z3303⟩⟩,⟨⟨⟨Z175,Z3746,Z175,Z175⟩,⟨Z990,Z5094,Z990,Z990⟩,⟨(R u101 Z1892 101),Z6928,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2753⟩,⟨⟨Z509,Z4131,Z509,Z509⟩,⟨(R Z1170 u21 21),Z5492,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2229 44),Z7182,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u30 Z687 30),Z4700,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1383 91),(R (R Z6132 u34 34) u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2407,Z7429,Z2407,Z2407⟩,Z3201⟩,⟨⟨Z810,(R (R Z4846 u8 8) u72 72),Z810,Z810⟩,⟨(R u27 Z1560 27),Z6660,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2591 u98 98),(R (R Z7755 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3445,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,(R (R Z4902 u8 8) u72 72),Z883,Z883⟩,⟨Z1631,Z6775,Z1631,Z1631⟩,⟨Z2647,(R Z7807 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3833,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1033,Z5140,Z1033,Z1033⟩,⟨(R u37 Z1974 37),(R (R Z6996 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u56 Z2811 56)⟩,⟨⟨Z596,Z4348,Z596,Z596⟩,⟨Z1203,Z5793,Z1203,Z1203⟩,⟨(R u101 Z2304 101),(R Z7267 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z723 u94 94),(R (R Z4765 u8 8) u72 72),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1422 91),Z6328,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2442 44),(R (R Z7526 u34 34) u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z921,Z5029,Z921,Z921⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6846 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u56 (R u36 Z2664 36) 56)⟩,⟨⟨(R u1 Z424 1),Z3886,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5214,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u44 Z2118 44),Z7028,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u56 Z2866 56)⟩,⟨⟨Z643,Z4472,Z643,Z643⟩,⟨(R (R Z1251 u72 72) u120 120),Z6016,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2351 u38 38),Z7339,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3101 u108 108)⟩,⟨⟨Z758,(R (R Z4788 u8 8) u72 72),Z758,Z758⟩,⟨(R u30 Z1501 30),(R (R Z6535 u34 34) u98 98),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2477,(R (R Z7649 u34 34) u98 98),Z2477,Z2477⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z954 27),Z5077,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R (R Z6907 u34 34) u98 98),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,(R u37 Z2708 37)⟩,⟨⟨Z489,(R (R Z4032 u8 8) u72 72),Z489,Z489⟩,⟨(R u85 Z1125 85),Z5434,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2211,(R (R Z7132 u34 34) u98 98),Z2211,Z2211⟩,(R u57 Z2916 57)⟩,⟨⟨Z675,Z4612,Z675,Z675⟩,⟨(R Z1354 u94 94),(R Z6072 u104 104),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2378,(R Z7374 u104 104),Z2378,Z2378⟩,Z3158⟩,⟨⟨Z777,(R (R Z4815 u8 8) u72 72),Z777,Z777⟩,⟨(R u30 Z1517 30),(R (R Z6562 u34 34) u98 98),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2563,(R (R Z7736 u34 34) u98 98),Z2563,Z2563⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3754,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1008,Z5099,Z1008,Z1008⟩,⟨(R u101 Z1898 101),(R Z6938 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u56 Z2768 56)⟩,⟨⟨(R u91 Z544 91),Z4164,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1178 85),Z5500,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 Z2233 44),(R Z7207 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u30 Z691 30),(R (R Z4733 u8 8) u72 72),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1388 91),Z6156,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2420,(R (R Z7447 u34 34) u98 98),Z2420,Z2420⟩,(R Z3208 u94 94)⟩,⟨⟨Z819,(R (R Z4853 u8 8) u72 72),Z819,Z819⟩,⟨(R u91 Z1584 91),Z6682,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2600,(R (R Z7759 u34 34) u98 98),Z2600,Z2600⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z904,Z4912,Z904,Z904⟩,⟨Z1649,Z6797,Z1649,Z1649⟩,⟨Z2651,(R Z7812 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R Z322 u8 8),Z3859,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1037,Z5163,Z1037,Z1037⟩,⟨(R u101 Z1998 101),(R (R Z7000 u34 34) u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z2853 u120 120)⟩,⟨⟨Z608,Z4380,Z608,Z608⟩,⟨(R u56 Z1210 56),Z5854,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z2313 101),(R Z7271 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z729,(R (R Z4771 u8 8) u72 72),Z729,Z729⟩,⟨(R u91 Z1426 91),(R (R Z6362 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2446 44),(R (R Z7530 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,Z5058,Z926,Z926⟩,⟨Z1811,Z6852,Z1811,Z1811⟩,Z2675⟩,⟨⟨(R u65 Z443 65),(R (R Z3984 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1095,Z5278,Z1095,Z1095⟩,⟨Z2150,(R (R Z7058 u34 34) u98 98),Z2150,Z2150⟩,(R u56 Z2870 56)⟩,⟨⟨Z654,Z4508,Z654,Z654⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6032,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2361,(R (R Z7356 u34 34) u98 98),Z2361,Z2361⟩,(R u57 Z3106 57)⟩,⟨⟨Z763,(R (R Z4797 u8 8) u72 72),Z763,Z763⟩,⟨(R u30 Z1505 30),(R (R (R Z6539 u34 34) u98 98) u104 104),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7661 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z971 91),Z5082,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u36 (R Z1841 u34 34) 36),Z6914,(R u36 (R Z1841 u34 34) 36),(R u36 (R Z1841 u34 34) 36)⟩,(R u101 Z2732 101)⟩,⟨⟨Z498,Z4052,Z498,Z498⟩,⟨Z1133,Z5452,Z1133,Z1133⟩,⟨(R Z2220 u108 108),(R (R Z7136 u34 34) u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u30 Z679 30),Z4640,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R Z1358 u94 94),Z6084,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2382,Z7388,Z2382,Z2382⟩,(R u30 Z3174 30)⟩,⟨⟨Z796,(R (R Z4827 u8 8) u72 72),Z796,Z796⟩,⟨(R u30 Z1521 30),Z6582,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2571,(R (R Z7740 u34 34) u98 98),Z2571,Z2571⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3776,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1018,Z5104,Z1018,Z1018⟩,⟨(R u101 Z1939 101),(R (R Z6949 u34 34) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2796⟩,⟨⟨(R u91 Z554 91),Z4196,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1183,Z5596,Z1183,Z1183⟩,⟨(R u44 (R u36 Z2237 36) 44),Z7234,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,(R u57 Z2948 57)⟩,⟨⟨Z702,(R (R Z4751 u8 8) u72 72),Z702,Z702⟩,⟨(R u91 Z1392 91),Z6198,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2430,(R (R Z7451 u34 34) u98 98),Z2430,Z2430⟩,Z3219⟩,⟨⟨Z826,(R (R Z4869 u8 8) u72 72),Z826,Z826⟩,⟨(R u91 Z1591 91),(R (R Z6721 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2621,(R (R Z7763 u34 34) u98 98),Z2621,Z2621⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3412,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z833 1),(R (R Z4883 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1606,(R Z6740 u104 104),Z1606,Z1606⟩,⟨Z2632,(R (R Z7768 u34 34) u98 98),Z2632,Z2632⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3787,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1026,Z5118,Z1026,Z1026⟩,⟨(R u37 Z1961 37),(R Z6974 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2802 u120 120)⟩,⟨⟨Z565,Z4272,Z565,Z565⟩,⟨(R u85 Z1189 85),Z5641,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 Z2242 44),(R (R Z7252 u34 34) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2974 121)⟩,⟨⟨Z712,(R (R Z4756 u8 8) u72 72),Z712,Z712⟩,⟨(R u27 Z1398 27),Z6272,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2435,Z7477,Z2435,Z2435⟩,Z3240⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z910,Z4959,Z910,Z910⟩,⟨(R Z1654 u94 94),Z6825,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u36 Z2657 36),Z7843,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3868,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1069 85),Z5176,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u121 Z2093 121),(R Z7013 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2858⟩,⟨⟨(R Z616 u108 108),Z4424,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1222 u8 8),(R (R Z5989 u34 34) u98 98),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2325,Z7301,Z2325,Z2325⟩,Z3052⟩,⟨⟨Z742,(R (R Z4777 u8 8) u72 72),Z742,Z742⟩,⟨Z1447,(R (R Z6453 u34 34) u98 98),Z1447,Z1447⟩,⟨Z2451,(R Z7545 u104 104),Z2451,Z2451⟩,Z3271⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3575,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z931,Z5066,Z931,Z931⟩,⟨Z1817,(R (R Z6891 u34 34) u98 98),Z1817,Z1817⟩,(R Z2695 u120 120)⟩,⟨⟨Z478,(R (R Z4004 u8 8) u72 72),Z478,Z478⟩,⟨Z1111,Z5383,Z1111,Z1111⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z7108 u34 34) u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u56 Z2875 56)⟩,⟨⟨(R Z668 u69 69),Z4532,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6044,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2368,(R (R Z7361 u34 34) u98 98),Z2368,Z2368⟩,(R u121 Z3137 121)⟩,⟨⟨Z770,(R (R Z4804 u8 8) u72 72),Z770,Z770⟩,⟨(R u30 Z1510 30),(R (R Z6552 u34 34) u98 98),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u121 Z2523 121),Z7675,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3297⟩⟩,⟨⟨⟨Z139,Z3742,Z139,Z139⟩,⟨(R u91 Z982 91),Z5089,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),(R Z6924 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z506,Z4096,Z506,Z506⟩,⟨Z1148,Z5481,Z1148,Z1148⟩,⟨(R u44 Z2226 44),Z7169,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2936 121)⟩,⟨⟨Z684,Z4676,Z684,Z684⟩,⟨(R u91 Z1380 91),Z6114,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2403,(R (R Z7424 u34 34) u98 98),Z2403,Z2403⟩,Z3195⟩,⟨⟨Z804,(R (R Z4840 u8 8) u72 72),Z804,Z804⟩,⟨(R u27 Z1554 27),(R Z6616 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2585,(R (R (R Z7746 u34 34) u98 98) u104 104),Z2585,Z2585⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3420,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z4889 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u30 Z1621 30),(R (R Z6769 u34 34) u98 98),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2644,Z7782,Z2644,Z2644⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3828,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1030,Z5131,Z1030,Z1030⟩,⟨(R u37 Z1971 37),(R (R Z6992 u34 34) u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2806⟩,⟨⟨(R u44 Z583 44),Z4320,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1199,Z5736,Z1199,Z1199⟩,⟨(R u37 Z2285 37),(R (R Z7256 u34 34) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z720 u94 94),(R (R Z4761 u8 8) u72 72),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u27 Z1403 27),(R (R Z6310 u34 34) u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2439,(R (R Z7522 u34 34) u98 98),Z2439,Z2439⟩,Z3251⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3508,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z916,Z5021,Z916,Z916⟩,⟨(R Z1658 u94 94),(R (R Z6843 u34 34) u98 98),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u36 Z2661 36)⟩,⟨⟨(R u1 Z411 1),Z3882,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1077 85),Z5184,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u121 Z2106 121),Z7023,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u56 Z2863 56)⟩,⟨⟨Z639,Z4460,Z639,Z639⟩,⟨Z1238,Z5994,Z1238,Z1238⟩,⟨Z2345,(R Z7335 u104 104),Z2345,Z2345⟩,Z3096⟩,⟨⟨Z754,(R (R Z4784 u8 8) u72 72),Z754,Z754⟩,⟨(R u85 Z1487 85),Z6488,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2464,(R (R Z7646 u34 34) u98 98),Z2464,Z2464⟩,(R u56 Z3275 56)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3602,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z935,Z5073,Z935,Z935⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6901,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R (R Z2699 u100 100) u120 120)⟩,⟨⟨Z484,(R (R Z4023 u8 8) u72 72),Z484,Z484⟩,⟨(R u30 Z1115 30),Z5424,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u44 Z2175 44),(R (R Z7128 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u56 Z2879 56)⟩,⟨⟨Z672,Z4552,Z672,Z672⟩,⟨Z1331,Z6066,Z1331,Z1331⟩,⟨Z2374,(R Z7371 u104 104),Z2374,Z2374⟩,(R u121 Z3144 121)⟩,⟨⟨Z774,(R (R Z4811 u8 8) u72 72),Z774,Z774⟩,⟨(R u30 Z1514 30),(R (R Z6556 u34 34) u98 98),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2548,Z7680,Z2548,Z2548⟩,Z3306⟩⟩,⟨⟨⟨Z181,Z3749,Z181,Z181⟩,⟨Z1000,Z5095,Z1000,Z1000⟩,⟨(R u101 Z1894 101),Z6929,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u56 Z2757 56)⟩,⟨⟨Z510,Z4140,Z510,Z510⟩,⟨(R u85 Z1175 85),Z5493,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2230 44),(R (R Z7192 u34 34) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u30 Z688 30),Z4724,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1384 91),(R Z6138 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2414,Z7430,Z2414,Z2414⟩,Z3205⟩,⟨⟨Z813,(R (R Z4847 u8 8) u72 72),Z813,Z813⟩,⟨(R u27 Z1566 27),Z6674,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2592 u98 98),(R (R Z7756 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3446,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z894,(R (R Z4903 u8 8) u72 72),Z894,Z894⟩,⟨Z1640,(R (R Z6783 u34 34) u98 98),Z1640,Z1640⟩,⟨(R u56 Z2648 56),(R Z7808 u104 104),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R Z298 u69 69),Z3835,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1034,Z5145,Z1034,Z1034⟩,⟨(R u101 Z1995 101),(R (R Z6997 u34 34) u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u56 Z2813 56)⟩,⟨⟨Z602,Z4360,Z602,Z602⟩,⟨(R u56 Z1205 56),Z5799,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z2307 101),(R Z7268 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z724,(R (R Z4766 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1423 91),Z6332,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2443,(R (R Z7527 u34 34) u98 98),Z2443,Z2443⟩,Z3259⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3539,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z922,Z5033,Z922,Z922⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6847 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u56 Z2665 56)⟩,⟨⟨(R u65 Z434 65),(R (R Z3976 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5215,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u44 Z2129 44),Z7033,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u56 Z2867 56)⟩,⟨⟨Z647,Z4480,Z647,Z647⟩,⟨(R (R Z1252 u72 72) u120 120),Z6018,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2353 u38 38),Z7340,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3102 u108 108)⟩,⟨⟨Z759,(R (R Z4792 u8 8) u72 72),Z759,Z759⟩,⟨(R u30 Z1502 30),(R (R Z6536 u34 34) u98 98),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7650 u34 34) u98 98),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,(R u56 Z3281 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z964 91),Z5079,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6909 u104 104),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,(R u37 Z2712 37)⟩,⟨⟨Z491,(R (R Z4040 u8 8) u72 72),Z491,Z491⟩,⟨(R u85 Z1127 85),Z5436,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2214,(R (R Z7133 u34 34) u98 98),Z2214,Z2214⟩,(R u57 Z2923 57)⟩,⟨⟨Z676,Z4616,Z676,Z676⟩,⟨(R Z1355 u94 94),Z6078,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2379,(R Z7376 u104 104),Z2379,Z2379⟩,(R u30 Z3168 30)⟩,⟨⟨Z780,(R (R Z4817 u8 8) u72 72),Z780,Z780⟩,⟨(R u30 Z1518 30),(R (R Z6564 u34 34) u98 98),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R Z2564 u34 34),(R (R Z7737 u34 34) u98 98),(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3313⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3756,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1011,Z5100,Z1011,Z1011⟩,⟨(R u101 Z1899 101),Z6940,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2771⟩,⟨⟨(R u91 Z546 91),Z4168,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1180,Z5535,Z1180,Z1180⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z7228 u34 34) u98 98),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,(R u121 Z2945 121)⟩,⟨⟨Z698,(R (R Z4736 u8 8) u72 72),Z698,Z698⟩,⟨(R u91 Z1389 91),Z6158,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2421,(R (R Z7448 u34 34) u98 98),Z2421,Z2421⟩,(R Z3209 u94 94)⟩,⟨⟨Z822,(R (R Z4856 u8 8) u72 72),Z822,Z822⟩,⟨(R u91 Z1585 91),Z6692,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2615,(R (R Z7760 u34 34) u98 98),Z2615,Z2615⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3471,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z4914,Z905,Z905⟩,⟨Z1650,(R Z6798 u104 104),Z1650,Z1650⟩,⟨(R u56 Z2652 56),(R Z7814 u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3860,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1038,Z5164,Z1038,Z1038⟩,⟨(R u101 Z1999 101),(R Z7001 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R Z2854 u120 120)⟩,⟨⟨Z612,Z4388,Z612,Z612⟩,⟨Z1212,Z5956,Z1212,Z1212⟩,⟨(R u101 Z2316 101),Z7279,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z733,(R (R Z4772 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1427 91),(R (R Z6364 u34 34) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2447 44),Z7534,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3568,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z927,Z5060,Z927,Z927⟩,⟨(R Z1812 u100 100),(R Z6857 u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2677⟩,⟨⟨(R u65 Z450 65),(R (R Z3988 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1106 30),Z5314,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2162,Z7064,Z2162,Z2162⟩,(R u56 Z2871 56)⟩,⟨⟨Z656,Z4512,Z656,Z656⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6034,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2362,(R (R Z7357 u34 34) u98 98),Z2362,Z2362⟩,(R u57 Z3112 57)⟩,⟨⟨Z764,(R (R Z4799 u8 8) u72 72),Z764,Z764⟩,⟨(R u30 Z1506 30),(R (R (R Z6540 u34 34) u98 98) u104 104),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2488,(R Z7662 u104 104),Z2488,Z2488⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3653,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z973 91),Z5083,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1879 37),Z6916,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u101 Z2734 101)⟩,⟨⟨Z499,Z4068,Z499,Z499⟩,⟨Z1134,Z5457,Z1134,Z1134⟩,⟨(R Z2221 u108 108),(R Z7137 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2932 121)⟩,⟨⟨Z680,Z4644,Z680,Z680⟩,⟨(R u27 Z1371 27),Z6088,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2388,Z7392,Z2388,Z2388⟩,(R u30 Z3178 30)⟩,⟨⟨(R Z798 u8 8),(R (R Z4831 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u30 Z1524 30),Z6588,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2574,(R (R (R Z7742 u34 34) u98 98) u104 104),Z2574,Z2574⟩,Z3317⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3778,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1019,Z5106,Z1019,Z1019⟩,⟨(R u101 Z1940 101),(R Z6951 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2797⟩,⟨⟨(R u91 Z555 91),Z4212,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1184,Z5601,Z1184,Z1184⟩,⟨(R u44 (R u36 Z2238 36) 44),Z7235,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,(R u57 Z2949 57)⟩,⟨⟨Z704,(R (R Z4752 u8 8) u72 72),Z704,Z704⟩,⟨(R u91 Z1393 91),Z6218,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2431,(R (R Z7452 u34 34) u98 98),Z2431,Z2431⟩,Z3233⟩,⟨⟨(R Z827 u72 72),(R (R Z4874 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1592 91),(R Z6723 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2623,(R (R Z7764 u34 34) u98 98),Z2623,Z2623⟩,Z3384⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28894 ok28894)
