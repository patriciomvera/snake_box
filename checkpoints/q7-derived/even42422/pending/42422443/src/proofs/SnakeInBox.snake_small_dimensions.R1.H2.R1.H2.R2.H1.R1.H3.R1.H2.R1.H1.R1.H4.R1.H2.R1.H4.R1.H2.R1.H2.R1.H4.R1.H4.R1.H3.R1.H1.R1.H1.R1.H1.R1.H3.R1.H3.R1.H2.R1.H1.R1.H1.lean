import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s24519 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107421726) (lf 57349) (lf 57349)) (node (lf 59927477755949) (lf 122055320911886) (lf 59927477755949) (lf 59927477755949)) (lf 1761367) (lf 140754200461496)) (node (node (lf 1206988890263601156) (lf 1117024659453181980) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4362543157) (lf 9445795899922336022554) (lf 4362543157) (lf 4362543157)) (lf 105785658228184424395685918) (lf 70926620958785)) (node (node (lf 87421711769747) (lf 122054918258696) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575583) (lf 140752253354076) (lf 12953575583) (lf 12953575583)) (lf 1099005867797004484) (lf 3359031)) (node (node (lf 122606218043535) (lf 96766418878476) (lf 122606218043535) (lf 122606218043535)) (node (lf 127556839309448) (lf 8781695136252470034526) (lf 127556839309448) (lf 127556839309448)) (lf 9298240007368015970476) (lf 3441023))) (node (node (node (lf 1204363) (lf 16107552814) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 8707854072781503954958) (lf 61026049777679) (lf 61026049777679)) (lf 1549304248956272664) (lf 9372081034554964132026)) (node (node (lf 927837191354310794) (lf 1080989267377553466) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11585104751533025091610) (lf 129753110380576) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 53332690051105) (lf 141303419248833)) (node (node (lf 33537319477261) (lf 8191201120230085984264) (lf 33537319477261) (lf 33537319477261)) (node (lf 96718788228420168508112928) (lf 140749300564016) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 1621353597059760168) (lf 3342661)) (node (node (lf 53330676293661) (lf 8117414146134136815628) (lf 53330676293661) (lf 53330676293661)) (lf 14832738501) (lf 8855513644349823500462) (lf 14362001475))) (node (node (node (lf 2617319431) (lf 15436677222) (lf 2617319431) (lf 2617319431)) (node (lf 1450033) (lf 1261594) (lf 1450033) (lf 1450033)) (lf 16846119067) (lf 141304224522429)) (node (node (lf 14295441541) (lf 1135039062526099552) (lf 14295441541) (lf 14295441541)) (node (lf 68723570860061) (lf 8707863089876363362336) (lf 68723570860061) (lf 68723570860061)) (lf 141302345490593) (lf 3195149)) (node (node (lf 12684894365) (lf 5903651734897633214476) (lf 12684894365) (lf 12684894365)) (node (lf 9445602264933595480224) (lf 130856648556636) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 9150666052578913616040) (lf 3162463)) (node (node (lf 15235080355) (lf 9445795892225754628108) (lf 15235080355) (lf 15235080355)) (lf 1695887) (lf 1153054011731837104) (lf 1008911878976176192))) (node (node (node (lf 1188972293469052932) (lf 16913399932) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1080969475564880040) (lf 130852219371546) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 139103322218701) (lf 141304358756543)) (node (node (lf 10671546503) (lf 8190993954647226564616) (lf 10671546503) (lf 10671546503)) (node (lf 139100905971885) (lf 122057602613296) (lf 139100905971885) (lf 139100905971885)) (lf 57731139264581) (lf 3326241)) (node (node (lf 52228882915343) (lf 7231844329804901122060) (lf 52228882915343) (lf 52228882915343)) (node (lf 1026932878649892996) (lf 8707863098672456384560) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 68726792429613) (lf 3285391)) (node (node (lf 57727649128457) (lf 8781370833098833657870) (lf 57727649128457) (lf 57727649128457)) (lf 14698569875) (lf 16980582645) (lf 131956428505155)))) (node (node (node (node (lf 90119) (lf 123156577386536) (lf 90119) (lf 90119)) (node (lf 103915728511117) (lf 140747018862606) (lf 103915728511117) (lf 103915728511117)) (lf 122060220809366) (lf 8523849851)) (node (node (lf 918820095354028164) (lf 1080987067146305576) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3825541145) (lf 107762877497376) (lf 3825541145) (lf 3825541145)) (lf 123710025162911) (lf 14167680481138641207360)) (node (node (lf 6862900449933387776138) (lf 96766150443016) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325179) (lf 140752387571806) (lf 17114325179) (lf 17114325179)) (lf 1612345848116297766) (lf 3391803)) (node (node (lf 8191210140627843104918) (lf 122055186694156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12175328519692063621130) (lf 9445804952201567518828) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 69826438324271) (lf 13422911555))) (node (node (node (lf 872488965) (lf 16107601972) (lf 872488965) (lf 872488965)) (node (lf 91277957943850287122137102) (lf 8781650056275731136526) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6241869851) (lf 70926889361469)) (node (node (lf 1237139) (lf 1117024661869101120) (lf 1237139) (lf 1237139)) (node (lf 137451705696443) (lf 8707655924293503942688) (lf 137451705696443) (lf 137451705696443)) (lf 6510338081) (lf 9482770504547611443392)) (node (node (lf 10478164998020239958042) (lf 8781532959386884407304) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 141300197744801) (lf 127555966140476) (lf 141300197744801) (lf 141300197744801)) (lf 136904835916005) (lf 3178833)) (node (node (lf 10625756967207516225560) (lf 8781532961585907662860) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 14832738445) (lf 132507192107241) (lf 1966219))) (node (node (node (lf 10134560903) (lf 16107880534) (lf 10134560903) (lf 10134560903)) (node (lf 1369129474381430828) (lf 120956614574106) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 51133398294557) (lf 9445872513900345131196)) (node (node (lf 954848893111255172) (lf 1144052859924365436) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 33538661785629) (lf 9445804910420125663264) (lf 33538661785629) (lf 33538661785629)) (lf 1153045214564941984) (lf 3326221)) (node (node (lf 121508719763613) (lf 6936669403027247153164) (lf 121508719763613) (lf 121508719763613)) (node (lf 680003) (lf 130856782774366) (lf 680003) (lf 680003)) (lf 8255283307) (lf 3391845)) (node (node (lf 11342766243) (lf 6493947546356924235790) (lf 11342766243) (lf 11342766243)) (lf 22549364814) (lf 2056437) (lf 1135012668542779456))) (node (node (node (lf 900812293645844612) (lf 8265096191712208519192) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12685090997) (lf 8707655920994969059354) (lf 12685090997) (lf 12685090997)) (lf 8265136760400524181660) (lf 1153061709118423230)) (node (node (lf 10805780631) (lf 84671522357256) (lf 10805780631) (lf 10805780631)) (node (lf 9298023808194401632412) (lf 120958896275516) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 64328745918533) (lf 3375405)) (node (node (lf 88521357615247) (lf 8707583855704349605900) (lf 88521357615247) (lf 88521357615247)) (node (lf 15503909065) (lf 8707854098070271393852) (lf 15503909065) (lf 15503909065)) (lf 1639378441399468076) (lf 3424627)) (node (node (lf 128104984289447) (lf 103363622961166) (lf 128104984289447) (lf 128104984289447)) (lf 5704933445) (lf 16980549861) (lf 1135043454868357240)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136350717116456) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103365905588364) (lf 8781442890692871716878) (lf 103365905588364) (lf 103365905588364)) (lf 8120967255) (lf 17114833147)) (node (node (lf 1171471) (lf 1144024268058640428) (lf 1171471) (lf 1171471)) (node (lf 12416622745) (lf 130852622024736) (lf 12416622745) (lf 12416622745)) (lf 122610245099679) (lf 141304359002305)) (node (node (lf 8043618172539877081226) (lf 122054918258696) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 130857722298476) (lf 1581121) (lf 1581121)) (lf 15638257831) (lf 3408193)) (node (node (lf 1318945) (lf 140746884644876) (lf 1318945) (lf 1318945)) (lf 1679499) (lf 13503584176538449985582) (lf 11275427880))) (node (node (node (lf 1122437) (lf 16107651130) (lf 1122437) (lf 1122437)) (node (lf 131403519221903) (lf 9445804900524521013262) (lf 131403519221903) (lf 131403519221903)) (lf 14967087323) (lf 141304224768237)) (node (node (lf 10537345171) (lf 139654084493438) (lf 10537345171) (lf 10537345171)) (node (lf 35738222026805) (lf 8117450185926272122912) (lf 35738222026805) (lf 35738222026805)) (lf 6510321697) (lf 3318163)) (node (node (lf 121506840682651) (lf 6493893502061884063756) (lf 121506840682651) (lf 121506840682651)) (node (lf 141300197728433) (lf 120959433146436) (lf 141300197728433) (lf 141300197728433)) (lf 132506789388489) (lf 3293521)) (node (node (lf 123708011454621) (lf 8707854071681992327180) (lf 123708011454621) (lf 123708011454621)) (lf 778319) (lf 132507192074417) (lf 17046790270))) (node (node (node (lf 11208351879) (lf 136354475212896) (lf 11208351879) (lf 11208351879)) (node (lf 132503030849709) (lf 140747824168986) (lf 132503030849709) (lf 132503030849709)) (lf 12839492374438441861204) (lf 9445872510601273245884)) (node (node (lf 954862087519273092) (lf 6493884492663606050824) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 103916399665325) (lf 1802332) (lf 103916399665325) (lf 103916399665325)) (lf 15504023779) (lf 3391763)) (node (node (lf 121508719730829) (lf 8559982881516640485388) (lf 121508719730829) (lf 121508719730829)) (node (lf 1459212463387459588) (lf 140753461313646) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 15906726115) (lf 3457383)) (node (node (lf 11745419427) (lf 87970459942926) (lf 11745419427) (lf 11745419427)) (lf 22549364814) (lf 2056403) (lf 123158724870155))) (node (node (node (lf 106507) (lf 9150593950447406153752) (lf 106507) (lf 106507)) (node (lf 1564857) (lf 8117450182627737239578) (lf 1564857) (lf 1564857)) (lf 9298167940976408625308) (lf 70927023841401)) (node (node (lf 12416458905) (lf 87970057289736) (lf 12416458905) (lf 12416458905)) (node (lf 4362592303) (lf 122058944790596) (lf 4362592303) (lf 4362592303)) (lf 128108474425541) (lf 3440943)) (node (node (lf 122606352326807) (lf 103363488743436) (lf 122606352326807) (lf 122606352326807)) (node (lf 117661570236550) (lf 8191345268403510935620) (lf 117661570236550) (lf 117661570236550)) (lf 139104127639725) (lf 3449251)) (node (node (lf 128104984289417) (lf 127552879132686) (lf 128104984289417) (lf 128104984289417)) (lf 121510330785989) (lf 16443547829) (lf 86871887822876)))) (node (node (node (node (lf 1335429) (lf 13423181868) (lf 1335429) (lf 1335429)) (node (lf 129754989961356) (lf 8117450176030667472910) (lf 129754989961356) (lf 129754989961356)) (lf 6510256153) (lf 17114816747)) (node (node (lf 9961593105864873598986) (lf 1080987067548958766) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416524441) (lf 107762877497376) (lf 12416524441) (lf 12416524441)) (lf 9371954918371161129118) (lf 141304224686305)) (node (node (lf 51129505521691) (lf 8117360100739585015816) (lf 51129505521691) (lf 51129505521691)) (node (lf 70922862469153) (lf 120958090969136) (lf 70922862469153) (lf 70922862469153)) (lf 1908841) (lf 3178821)) (node (node (lf 35736342749209) (lf 8560081960708442816524) (lf 35736342749209) (lf 35736342749209)) (lf 1925339) (lf 140203907735727) (lf 1638539))) (node (node (node (lf 1613957) (lf 136352327729216) (lf 1613957) (lf 1613957)) (node (lf 1071961176731410598) (lf 7231844337501482516506) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14967070931) (lf 141304224719085)) (node (node (lf 14295670931) (lf 9150593983432754987092) (lf 14295670931) (lf 14295670931)) (node (lf 33539064504365) (lf 8560280130087163756576) (lf 33539064504365) (lf 33539064504365)) (lf 8657838113) (lf 3211529)) (node (node (lf 103914386186381) (lf 8559928838321111941132) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197695649) (lf 130855037943876) (lf 141300197695649) (lf 141300197695649)) (lf 136904835670185) (lf 3195229)) (node (node (lf 1008911880453079196) (lf 8707863078881247084556) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 6375989263) (lf 141303419347121) (lf 109961632899100))) (node (node (node (lf 1122313) (lf 138553766936676) (lf 1122313) (lf 1122313)) (node (lf 864788446912544936) (lf 120956614574106) (lf 864788446912544936) (lf 864788446912544936)) (lf 139103322218715) (lf 141304358985967)) (node (node (lf 10268893319) (lf 8781280757807751200776) (lf 10268893319) (lf 10268893319)) (node (lf 106115557138605) (lf 1949806) (lf 106115557138605) (lf 106115557138605)) (lf 15504007331) (lf 3391773)) (node (node (lf 18144022454287) (lf 87970325725196) (lf 18144022454287) (lf 18144022454287)) (node (lf 125908377215173) (lf 8781532981377116962864) (lf 125908377215173) (lf 125908377215173)) (lf 1126030764565946594) (lf 3244397)) (node (node (lf 1384489) (lf 7231844330904412749838) (lf 1384489) (lf 1384489)) (lf 14698586323) (lf 8121131093) (lf 126457259802691))) (node (node (node (lf 1171595) (lf 1080966175619760156) (lf 1171595) (lf 1171595)) (node (lf 1564823) (lf 8560280126788628873242) (lf 1564823) (lf 1564823)) (lf 69825364418591) (lf 70927023611969)) (node (node (lf 50029859676187) (lf 1114120) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341871) (lf 122060555403356) (lf 8523341871) (lf 8523341871)) (lf 134705812644037) (lf 3309873)) (node (node (lf 87421577519247) (lf 127552744914956) (lf 87421577519247) (lf 87421577519247)) (node (lf 15638012101) (lf 8781650099156684619868) (lf 15638012101) (lf 15638012101)) (lf 139104127590573) (lf 3539325)) (node (node (lf 1044936279962468488) (lf 96766553096206) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 14832804037) (lf 141303956283625) (lf 123155772080156))))) (node (node (node (node (node (lf 90117) (lf 94569274638376) (lf 90117) (lf 90117)) (node (lf 59926672416781) (lf 127552879132686) (lf 59926672416781) (lf 59926672416781)) (lf 14967038163) (lf 136905574121656)) (node (node (lf 1206988891270258698) (lf 8265006123018195828766) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 4362543145) (lf 1310752) (lf 4362543145) (lf 4362543145)) (lf 123710025195735) (lf 14167680482238421467232)) (node (node (lf 102815008792731) (lf 129751499767816) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114341567) (lf 127558247841886) (lf 17114341567) (lf 17114341567)) (lf 1099008067021611204) (lf 3408183)) (node (node (lf 122608365592719) (lf 103363488743436) (lf 122608365592719) (lf 122608365592719)) (node (lf 745551) (lf 8781713150650979549278) (lf 745551) (lf 745551)) (lf 9298226494919463764140) (lf 3539327))) (node (node (node (lf 1335435) (lf 102266661453876) (lf 1335435) (lf 1335435)) (node (lf 61027123585039) (lf 8781641049076476379150) (lf 61027123585039) (lf 61027123585039)) (lf 1549304248956256280) (lf 2072701)) (node (node (lf 7600842271574514024582) (lf 1144024269400817728) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105016045559963) (lf 130852622024736) (lf 105016045559963) (lf 105016045559963)) (lf 794719) (lf 9482770506747171700960)) (node (node (lf 51129505521677) (lf 8707709954294892953608) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691421873) (lf 107764756545596) (lf 106115691421873) (lf 106115691421873)) (lf 1621361843598311464) (lf 3162443)) (node (node (lf 53330676293657) (lf 8781496932788888633356) (lf 53330676293657) (lf 53330676293657)) (lf 15906480325) (lf 9372026984762365821102) (lf 15033524320))) (node (node (node (lf 1543626759) (lf 1966280) (lf 1543626759) (lf 1543626759)) (node (lf 26941189365801) (lf 96767358402586) (lf 26941189365801) (lf 26941189365801)) (lf 9224371956933029675162) (lf 139104664527069)) (node (node (lf 14295670937) (lf 1144046261780856928) (lf 14295670937) (lf 14295670937)) (node (lf 35738221977645) (lf 8781650066171335786528) (lf 35738221977645) (lf 35738221977645)) (lf 141302345474209) (lf 3244301)) (node (node (lf 14832378013) (lf 84671790792716) (lf 14832378013) (lf 14832378013)) (node (lf 9445602264933327044768) (lf 140752253354076) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1925227) (lf 3318163)) (node (node (lf 15167963299) (lf 9445804899425009385484) (lf 15167963299) (lf 15167963299)) (lf 16040845519) (lf 1153054011731804336) (lf 1026926274868174912))) (node (node (node (lf 110512261111941) (lf 17047617662) (lf 110512261111941) (lf 110512261111941)) (node (lf 1080969475564863656) (lf 7231916395095520575514) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 139103322218653) (lf 140204578824415)) (node (node (lf 14429708439) (lf 8707502788712033533960) (lf 14429708439) (lf 14429708439)) (node (lf 139100905971869) (lf 129754184122416) (lf 139100905971869) (lf 139100905971869)) (lf 59930162520133) (lf 3457315)) (node (node (lf 52228882882575) (lf 8117288045344570212364) (lf 52228882882575) (lf 52228882882575)) (node (lf 1026937276696404100) (lf 8781650074967428808752) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1639378441399517284) (lf 3309935)) (node (node (lf 57728185999369) (lf 9445453619753585475598) (lf 57728185999369) (lf 57728185999369)) (lf 981902380739747986) (lf 16712114405) (lf 1117015862219309152)))) (node (node (node (node (lf 155655) (lf 125355600674856) (lf 155655) (lf 155655)) (node (lf 130304812916909) (lf 7231916388498450808846) (lf 130304812916909) (lf 130304812916909)) (lf 6510272597) (lf 8389615675)) (node (node (lf 918828891447050372) (lf 9298167911833444024360) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8120639529) (lf 120957017227296) (lf 8120639529) (lf 8120639529)) (lf 123710025097375) (lf 141304359002361)) (node (node (lf 8043492070650799079562) (lf 103363220307976) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819226783) (lf 129757942218856) (lf 12819226783) (lf 12819226783)) (lf 131407277777123) (lf 3522875)) (node (node (lf 8191210140627843104910) (lf 127552744914956) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1695949) (lf 69826438291503) (lf 10201686040))) (node (node (node (lf 4630585349) (lf 138550545711156) (lf 4630585349) (lf 4630585349)) (node (lf 97318524477583) (lf 8707908115977032499214) (lf 97318524477583) (lf 97318524477583)) (lf 8255168603) (lf 68727329366109)) (node (node (lf 1269907) (lf 1135039060378615872) (lf 1269907) (lf 1269907)) (node (lf 137451571470490) (lf 8117414157129253093408) (lf 137451571470490) (lf 137451571470490)) (lf 794717) (lf 9482761497348356702400)) (node (node (lf 10805813403) (lf 9445723832432693313544) (lf 10805813403) (lf 10805813403)) (node (lf 106115557171377) (lf 129754989428796) (lf 106115557171377) (lf 106115557171377)) (lf 128108608659657) (lf 3211601)) (node (node (lf 10625756967207516209176) (lf 9445615748240659480588) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 15906480269) (lf 141303419363565) (lf 1966147))) (node (node (node (lf 11208302727) (lf 125359358771296) (lf 11208302727) (lf 11208302727)) (node (lf 1369129474381430824) (lf 122056126218266) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 68725987057749) (lf 9445872513900345000124)) (node (node (lf 954862087519273106) (lf 5682227753418909384712) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 68723570810925) (lf 1441840) (lf 68723570810925) (lf 68723570810925)) (lf 140752589668512) (lf 3162383)) (node (node (lf 12684861581) (lf 7231817308207136849932) (lf 12684861581) (lf 12684861581)) (node (lf 811075) (lf 129757942218856) (lf 811075) (lf 811075)) (lf 7449960547) (lf 3457381)) (node (node (lf 11745435815) (lf 6936669404126758780942) (lf 11745435815) (lf 11745435815)) (lf 22549364814) (lf 2007267) (lf 1144019867797536832))) (node (node (node (lf 7379454317793297612932) (lf 9150539907251877609496) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 134153036562613) (lf 8117414153830718210074) (lf 134153036562613) (lf 134153036562613)) (lf 9298167940976811344028) (lf 1153061708313116862)) (node (node (lf 10268893321) (lf 6936669400828223897608) (lf 10268893321) (lf 10268893321)) (node (lf 9298023808193998979228) (lf 129754989428796) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 13134604257418583777378) (lf 3440941)) (node (node (lf 105014166282395) (lf 8781370831999322030092) (lf 105014166282395) (lf 105014166282395)) (node (lf 14430052487) (lf 8781641074365243818044) (lf 14430052487) (lf 14430052487)) (lf 139104396091627) (lf 3473779)) (node (node (lf 128104447402121) (lf 107761669537806) (lf 128104447402121) (lf 128104447402121)) (lf 51132995625029) (lf 16980549845) (lf 1144050654123114616)))) (node (node (node (node (lf 1106053) (lf 98967589650476) (lf 1106053) (lf 1106053)) (node (lf 129754989985965) (lf 8117414147233648443406) (lf 129754989985965) (lf 129754989985965)) (lf 6510272537) (lf 16980599019)) (node (node (lf 9961448981879698046982) (lf 1080989266438029356) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16711622837) (lf 140748226822176) (lf 16711622837) (lf 16711622837)) (lf 140202699579551) (lf 141304358904033)) (node (node (lf 1286173) (lf 127552476479496) (lf 1286173) (lf 1286173)) (node (lf 35738221944865) (lf 140753327095916) (lf 35738221944865) (lf 35738221944865)) (lf 16040911075) (lf 3440961)) (node (node (lf 18144022470681) (lf 7231916387398939181068) (lf 18144022470681) (lf 18144022470681)) (lf 1794255) (lf 13503584176538181550126) (lf 12080734260))) (node (node (node (lf 13221568645) (lf 138550948364346) (lf 13221568645) (lf 13221568645)) (node (lf 131403384938639) (lf 87971265249306) (lf 131403384938639) (lf 131403384938639)) (lf 14832853203) (lf 139105067180253)) (node (node (lf 14295441555) (lf 1144050658216755320) (lf 14295441555) (lf 14295441555)) (node (lf 35738222026797) (lf 8191237162221244547104) (lf 35738222026797) (lf 35738222026797)) (lf 70925010313249) (lf 3547567)) (node (node (lf 10537361549) (lf 7231763265011608305676) (lf 10537361549) (lf 10537361549)) (node (lf 141300197728417) (lf 122058944790596) (lf 141300197728417) (lf 141300197728417)) (lf 128108474212521) (lf 3342673)) (node (node (lf 864779649745649816) (lf 8781641047976964751372) (lf 864779649745649816) (lf 864779649745649816)) (lf 909391) (lf 141303419363505) (lf 1008889885857349643))) (node (node (node (lf 1171591) (lf 138553498501216) (lf 1171591) (lf 1171591)) (node (lf 132503030849705) (lf 96767358402586) (lf 132503030849705) (lf 132503030849705)) (lf 12839366271999406669852) (lf 2089087)) (node (node (lf 2080579607) (lf 6936606350433440595976) (lf 2080579607) (lf 2080579607)) (node (lf 139100906021045) (lf 1818718) (lf 139100906021045) (lf 139100906021045)) (lf 15772459235) (lf 3162395)) (node (node (lf 8117414157133615939724) (lf 8707556834106585333772) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459221259480481796) (lf 8117450194722365145136) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16846266603) (lf 3309929)) (node (node (lf 15503515811) (lf 87970459942926) (lf 15503515811) (lf 15503515811)) (lf 2752608) (lf 1859795) (lf 123158725222496))) (node (node (node (lf 122891) (lf 1117024659184746520) (lf 122891) (lf 122891)) (node (lf 1515687) (lf 8191237158922709663770) (lf 1515687) (lf 1515687)) (lf 1826911) (lf 70927023841345)) (node (node (lf 12416393353) (lf 6493974564656153624584) (lf 12416393353) (lf 12416393353)) (node (lf 4362592287) (lf 129755526299716) (lf 4362592287) (lf 4362592287)) (lf 130307497681093) (lf 3506479)) (node (node (lf 105014166282383) (lf 107761535320076) (lf 105014166282383) (lf 105014166282383)) (node (lf 126457663258758) (lf 8781641078763290329156) (lf 126457663258758) (lf 126457663258758)) (lf 139104396091621) (lf 3187075)) (node (node (lf 128105521160329) (lf 129751902421006) (lf 128105521160329) (lf 128105521160329)) (lf 14832804051) (lf 16443416757) (lf 94568469331996)))) (node (node (node (node (lf 1138823) (lf 123156845821996) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 8191237152325639897102) (lf 1433647) (lf 1433647)) (lf 8120868889) (lf 17114816731)) (node (node (lf 783713206178758790) (lf 1080966177230372916) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16711622825) (lf 120957017227296) (lf 16711622825) (lf 16711622825)) (lf 1843297) (lf 141304224555201)) (node (node (lf 33537051025421) (lf 8707655911099364409352) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788228421268288241712) (lf 122057602613296) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 66527500755045) (lf 3195205)) (node (node (lf 53330676293663) (lf 8707655913298387664908) (lf 53330676293663) (lf 53330676293663)) (lf 1794187) (lf 131407411994799) (lf 14228217940))) (node (node (node (lf 1105927) (lf 138551351017536) (lf 1105927) (lf 1105927)) (node (lf 1071953480082833550) (lf 8117288053041151606810) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 16846151899) (lf 141304224719069)) (node (node (lf 10537345157) (lf 9150593984532266614870) (lf 10537345157) (lf 10537345157)) (node (lf 33539064504349) (lf 8707854082677108604960) (lf 33539064504349) (lf 33539064504349)) (lf 8657838113) (lf 3227913)) (node (node (lf 121506572230797) (lf 8707502790911056789516) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197630113) (lf 122060555403356) (lf 141300197630113) (lf 141300197630113)) (lf 9150666052579048063144) (lf 3244381)) (node (node (lf 1008911880453079192) (lf 8781650055176219508748) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 7449731087) (lf 141303419314353) (lf 131952938418187))) (node (node (node (lf 1188963496369373188) (lf 16108011622) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8855301943827497320616) (lf 122056126218266) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 139103053766813) (lf 141304358985951)) (node (node (lf 14429659287) (lf 78074452492296) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472885) (lf 2097280) (lf 139101174472885) (lf 139101174472885)) (lf 15772442787) (lf 3490079)) (node (node (lf 34636831121435) (lf 87970325725196) (lf 34636831121435) (lf 34636831121435)) (node (lf 125908377182341) (lf 8191345257408394657840) (lf 125908377182341) (lf 125908377182341)) (lf 1941613) (lf 3309933)) (node (node (lf 26940786663433) (lf 8117288046444081840142) (lf 26940786663433) (lf 26940786663433)) (lf 14295916691) (lf 8389566517) (lf 16107765827))) (node (node (node (lf 1269899) (lf 1144024266984898588) (lf 1269899) (lf 1269899)) (node (lf 1368215) (lf 8707854079378573721626) (lf 1368215) (lf 1368215)) (lf 105785658228184424664186958) (lf 70926889590881)) (node (node (lf 85232590831888008332066826) (lf 96766150443016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8523341855) (lf 127558113624156) (lf 8523341855) (lf 8523341855)) (lf 134706081079493) (lf 3326257)) (node (node (lf 105014032031887) (lf 129751768203276) (lf 105014032031887) (lf 105014032031887)) (node (lf 13490495625) (lf 9445732885811436437596) (lf 13490495625) (lf 13490495625)) (lf 9298240007368016167116) (lf 3359103)) (node (node (lf 1044936280432255112) (lf 103363622961166) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 16443482325) (lf 141303956185273) (lf 16107405340))))) (node (node (node (node (node (lf 155653) (lf 95668786282536) (lf 155653) (lf 155653)) (node (lf 59927477723149) (lf 129751902421006) (lf 59927477723149) (lf 59927477723149)) (lf 14430134423) (lf 140754200363192)) (node (node (lf 9887652997285959254020) (lf 1080987066475216926) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362543129) (lf 96767761055776) (lf 4362543129) (lf 4362543129)) (lf 123710025195679) (lf 14167680482238421270592)) (node (node (lf 120407194837147) (lf 130851011411976) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 129757271130206) (lf 12819325103) (lf 12819325103)) (lf 1892455) (lf 3424567)) (node (node (lf 7010483411371519295630) (lf 107761535320076) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 876623) (lf 9445795937305731367006) (lf 876623) (lf 876623)) (lf 9298240007367613317292) (lf 3277185))) (node (node (node (lf 1335443) (lf 105565196386356) (lf 1335443) (lf 1335443)) (node (lf 11142112670088899641358) (lf 9445723835731228196878) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 1794139) (lf 68727732019293)) (node (node (lf 1204243) (lf 1080987068756918336) (lf 1204243) (lf 1204243)) (node (lf 138001394393243) (lf 140748226822176) (lf 138001394393243) (lf 138001394393243)) (lf 6510338081) (lf 9482770506747171700928)) (node (node (lf 51131384602653) (lf 8781496930589865377800) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115691323553) (lf 120958896275516) (lf 106115691323553) (lf 106115691323553)) (lf 1621361843598295080) (lf 3195211)) (node (node (lf 10625756950164884652056) (lf 8117450174931155845132) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 13758931085) (lf 9372026984762097385646) (lf 15033172035))) (node (node (node (lf 2617368583) (lf 16644636792) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622121) (lf 103364428267546) (lf 35737416622121) (lf 35737416622121)) (lf 1810525) (lf 139104664395965)) (node (node (lf 14295670941) (lf 1135043461646352504) (lf 14295670941) (lf 14295670941)) (node (lf 68723839311925) (lf 9445732852826087604256) (lf 68723839311925) (lf 68723839311925)) (lf 140752589668572) (lf 3260685)) (node (node (lf 103914654638221) (lf 84671790792716) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602263833815416992) (lf 127558247841886) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7449976939) (lf 3342687)) (node (node (lf 3154452519) (lf 84671925010446) (lf 3154452519) (lf 3154452519)) (lf 14966972559) (lf 1153054011597586608) (lf 1116998270033264704))) (node (node (node (lf 756688309476966532) (lf 139654620758136) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1387172460931514421) (lf 8117360110635189665818) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 139103053717661) (lf 1153061709118554334)) (node (node (lf 1253401) (lf 5903651732698609958920) (lf 1253401) (lf 1253401)) (node (lf 7084401006900703232156) (lf 130853695766576) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 59930430971973) (lf 3375401)) (node (node (lf 86441664369572614550798358) (lf 8191075021639542636556) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1026937276964839556) (lf 8781695110963702595632) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1639370194860933164) (lf 3482023)) (node (node (lf 10920940896786848227366) (lf 1163278) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 1744981) (lf 16712114389) (lf 1135030260728823904)))) (node (node (node (node (lf 548871) (lf 126455112319016) (lf 548871) (lf 548871)) (node (lf 130304007577741) (lf 8191147080333092323342) (lf 130304007577741) (lf 130304007577741)) (lf 8120885333) (lf 8523833435)) (node (node (lf 918828892453707914) (lf 1080962878158569516) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12953526453) (lf 122056528871456) (lf 12953526453) (lf 12953526453)) (lf 140202833862815) (lf 141304359002353)) (node (node (lf 8043618172539944263818) (lf 107761266884616) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325167) (lf 130857453863016) (lf 17114325167) (lf 17114325167)) (lf 15638257891) (lf 3350935)) (node (node (lf 8191210140627843072142) (lf 129751768203276) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1794253) (lf 13503584176538450182222) (lf 10470121500))) (node (node (node (lf 4630618117) (lf 105565599039546) (lf 4630618117) (lf 4630618117)) (node (lf 105015240155279) (lf 8781713106670514438158) (lf 105015240155279) (lf 105015240155279)) (lf 6376087579) (lf 68726792364093)) (node (node (lf 1728659) (lf 1144046259633373248) (lf 1728659) (lf 1728659)) (node (lf 137451705688218) (lf 8707709967489032486944) (lf 137451705688218) (lf 137451705688218)) (lf 6510321697) (lf 3195139)) (node (node (lf 88521223397517) (lf 78074720927756) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557171361) (lf 130854501072956) (lf 106115557171361) (lf 106115557171361)) (lf 128108608659625) (lf 3244369)) (node (node (lf 123705863954589) (lf 8191345237617185357836) (lf 123705863954589) (lf 123705863954589)) (lf 1062970472097415308) (lf 132507192107185) (lf 16644137080))) (node (node (node (lf 1122439) (lf 126458870415456) (lf 1122439) (lf 1122439)) (node (lf 1369129474381414440) (lf 129752707727386) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 53332555767837) (lf 9445872513899808129212)) (node (node (lf 954862087250788484) (lf 76974940848136) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 68723570745373) (lf 1540156) (lf 68723570745373) (lf 68723570745373)) (lf 140752589652128) (lf 3211535)) (node (node (lf 14832345229) (lf 8117261023746805940236) (lf 14832345229) (lf 14832345229)) (node (lf 1613893) (lf 130857453863016) (lf 1613893) (lf 1613893)) (lf 8255299691) (lf 3359079)) (node (node (lf 11342766215) (lf 7231817309306648477710) (lf 11342766215) (lf 11342766215)) (lf 2752590) (lf 2007251) (lf 116561655005251))) (node (node (node (lf 900812294652502150) (lf 8265105198911463276568) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 516153) (lf 8707709964190497603610) (lf 516153) (lf 516153)) (lf 9298167940976811278492) (lf 1148555359906676926)) (node (node (lf 88520954929289) (lf 8117261021547782684680) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564735) (lf 130854501072956) (lf 1564735) (lf 1564735)) (lf 13134604255219359170628) (lf 3359023)) (node (node (lf 122606352326811) (lf 1146892) (lf 122606352326811) (lf 122606352326811)) (node (lf 15503908999) (lf 8707863105269526151228) (lf 15503908999) (lf 15503908999)) (lf 132507057873069) (lf 3539315)) (node (node (lf 101716705222793) (lf 120955809267726) (lf 101716705222793) (lf 101716705222793)) (lf 6241820741) (lf 16980549813) (lf 13423018008)))) (node (node (node (node (lf 1138821) (lf 102266124582956) (lf 1138821) (lf 1138821)) (node (lf 129754184654988) (lf 8707709957593427836942) (lf 129754184654988) (lf 129754184654988)) (lf 8120885273) (lf 16980599003)) (node (node (lf 9961593097067773902854) (lf 1080990365949673516) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12953526425) (lf 96767761055776) (lf 12953526425) (lf 12953526425)) (lf 9371954918371161194702) (lf 141304224751841)) (node (node (lf 18143888236557) (lf 129751499767816) (lf 18143888236557) (lf 18143888236557)) (node (lf 70922862567473) (lf 103365904662576) (lf 70922862567473) (lf 70922862567473)) (lf 16040911015) (lf 3522881)) (node (node (lf 35736342749213) (lf 8117360102938608271372) (lf 35736342749213) (lf 35736342749213)) (lf 1925327) (lf 132507192090799) (lf 12483387450))) (node (node (node (lf 1155205) (lf 123158187999296) (lf 1155205) (lf 1155205)) (node (lf 131404458745999) (lf 87971265249306) (lf 131404458745999) (lf 131404458745999)) (lf 16846135515) (lf 139105067180221)) (node (node (lf 12147990675) (lf 8265105231896812109908) (lf 12147990675) (lf 12147990675)) (node (lf 35738222026781) (lf 8781532972581023940640) (lf 35738222026781) (lf 35738222026781)) (lf 1056865) (lf 3383707)) (node (node (lf 12684861595) (lf 8117206980551277395980) (lf 12684861595) (lf 12684861595)) (node (lf 106115288670369) (lf 127556503011396) (lf 106115288670369) (lf 106115288670369)) (lf 136905372803273) (lf 3227993)) (node (node (lf 1008894837821505688) (lf 9445723834631716569100) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 647183) (lf 141303419347177) (lf 1008889885857701912))) (node (node (node (lf 1237127) (lf 139653010145376) (lf 1237127) (lf 1237127)) (node (lf 106114751766697) (lf 103364428267546) (lf 106114751766697) (lf 106114751766697)) (lf 12839492374438441861148) (lf 70927023726687)) (node (node (lf 10268893331) (lf 8117197971152999383048) (lf 10268893331) (lf 10268893331)) (node (lf 103916399599773) (lf 1900648) (lf 103916399599773) (lf 103916399599773)) (lf 15369789603) (lf 3195163)) (node (node (lf 1302559) (lf 8781343810401557757964) (lf 1302559) (lf 1302559)) (node (lf 11953940565910645915652) (lf 8191237171017337569328) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16040943843) (lf 3178861)) (node (node (lf 11745419399) (lf 6493974567954688507918) (lf 11745419399) (lf 11745419399)) (lf 6107603027) (lf 137455329886418) (lf 123158724870211))) (node (node (node (lf 221195) (lf 1080958479038251036) (lf 221195) (lf 221195)) (node (lf 1515671) (lf 8781532969282489057306) (lf 1515671) (lf 1515671)) (lf 69825364451415) (lf 70927023808609)) (node (node (lf 101715631349897) (lf 8117288043145546956808) (lf 101715631349897) (lf 101715631349897)) (node (lf 8523358271) (lf 130855037943876) (lf 8523358271) (lf 8523358271)) (lf 134706081112293) (lf 3178801)) (node (node (lf 122606352326799) (lf 120955675049996) (lf 122606352326799) (lf 122606352326799)) (node (lf 126458200129670) (lf 8781650085962545086532) (lf 126458200129670) (lf 126458200129670)) (lf 132507057823917) (lf 3219847)) (node (node (lf 1044936280432255142) (lf 130851414065166) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 14295916741) (lf 2039929) (lf 102265050841116)))) (node (node (node (node (lf 1204359) (lf 16107536428) (lf 1204359) (lf 1204359)) (node (lf 34637904994319) (lf 8560172033800502018062) (lf 34637904994319) (lf 34637904994319)) (lf 8120967193) (lf 17114816699)) (node (node (lf 927828394254614662) (lf 1144024268595511348) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16711622809) (lf 122056528871456) (lf 16711622809) (lf 16711622809)) (lf 6510338141) (lf 141303956250849)) (node (node (lf 51129237069837) (lf 7231970428395444469768) (lf 51129237069837) (lf 51129237069837)) (node (lf 96718788228421268288176160) (lf 129754184122416) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 57731273498665) (lf 3227973)) (node (node (lf 35736342732825) (lf 8781442889593360089100) (lf 35736342732825) (lf 35736342732825)) (lf 1925259) (lf 9372026984762366017742) (lf 14227767363))) (node (node (node (lf 1006706695) (lf 139650862661696) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176731410574) (lf 8560009910810986151962) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14967070875) (lf 141304224653533)) (node (node (lf 12147990681) (lf 1117024663345496150) (lf 12147990681) (lf 12147990681)) (node (lf 68723570860085) (lf 8781641058972081029152) (lf 68723570860085) (lf 68723570860085)) (lf 141302345490653) (lf 3326217)) (node (node (lf 121508719730843) (lf 8781289767206029213708) (lf 121508719730843) (lf 121508719730843)) (node (lf 9445602264933595545776) (lf 127558113624156) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8855486620552901755048) (lf 3277149)) (node (node (lf 1008911880453062808) (lf 9445732841830971326476) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1827023) (lf 1153054011731837160) (lf 131952938606636))) (node (node (node (lf 1188972292462395396) (lf 136354877866086) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1080961229026328744) (lf 127553684439066) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 139103322218709) (lf 141304358887647)) (node (node (lf 10671546515) (lf 6493893499862860808200) (lf 10671546515) (lf 10671546515)) (node (lf 106115557073053) (lf 107763951239216) (lf 106115557073053) (lf 106115557073053)) (lf 1053968771944571042) (lf 3211553)) (node (node (lf 52229017165851) (lf 6493974566855176880140) (lf 52229017165851) (lf 52229017165851)) (node (lf 1026937276964864197) (lf 8707854091473201627184) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 68726792478821) (lf 3342701)) (node (node (lf 57727112241161) (lf 8191075022739054264334) (lf 57727112241161) (lf 57727112241161)) (lf 14698602707) (lf 7852564565) (lf 138551887888451))) (node (node (node (lf 1155085) (lf 1080987066340999196) (lf 1155085) (lf 1155085)) (node (lf 104465954029718) (lf 8707863086577828479002) (lf 104465954029718) (lf 104465954029718)) (lf 105784551419033653416149022) (lf 70926889590849)) (node (node (lf 85232590957988797898440714) (lf 107761266884616) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953575611) (lf 129757136912476) (lf 12953575611) (lf 12953575611)) (lf 1099008067021611234) (lf 3391797)) (node (node (lf 122606218076303) (lf 130851279847436) (lf 122606218076303) (lf 122606218076303)) (node (lf 15638012041) (lf 8707908158857985982556) (lf 15638012041) (lf 15638012041)) (lf 9298240007368016167084) (lf 3383707)) (node (node (lf 1417261) (lf 107761669537806) (lf 1417261) (lf 1417261)) (lf 16443416773) (lf 140754200461544) (lf 138548935098396))))) (node (node (node (node (node (lf 548869) (lf 13423149096) (lf 548869) (lf 548869)) (node (lf 1351139265865973805) (lf 130851414065166) (lf 1351139265865973805) (lf 1351139265865973805)) (lf 14967038103) (lf 2056315)) (node (node (lf 774704907278172292) (lf 1080958479843557416) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8120705081) (lf 103364830920736) (lf 8120705081) (lf 8120705081)) (lf 140202833862871) (lf 14167680482238152835136)) (node (node (lf 120407194820755) (lf 140746616209416) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325087) (lf 130856782774366) (lf 12819325087) (lf 12819325087)) (lf 13208364209916567371814) (lf 3473719)) (node (node (lf 8191075032088930599054) (lf 120955675049996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 876635) (lf 9445804944504986124382) (lf 876635) (lf 876635)) (lf 1957999) (lf 3309953))) (node (node (node (lf 729663413244969092) (lf 123157382692916) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 11142328850567662002214) (lf 8707863079980758712334) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 6376104027) (lf 70926889492573)) (node (node (lf 1234031379621265427) (lf 1080989267780206656) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 104466222637210) (lf 7231916398394055458848) (lf 104466222637210) (lf 104466222637210)) (lf 8657838175) (lf 9482770506746634698944)) (node (node (lf 51131384569869) (lf 8191237149027105013768) (lf 51131384569869) (lf 51131384569869)) (node (lf 141300197744817) (lf 122058407919676) (lf 141300197744817) (lf 141300197744817)) (lf 132506789404901) (lf 3244363)) (node (node (lf 10625756967207516225564) (lf 8191237151226128269324) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 15906611405) (lf 9372022478413690945710) (lf 1966091))) (node (node (node (lf 9597689991) (lf 16107864148) (lf 9597689991) (lf 9597689991)) (node (lf 1369121227842879528) (lf 107762474844186) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 68725718605909) (lf 139104127525053)) (node (node (lf 810733705035399300) (lf 1144050660901109880) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 35738221912093) (lf 8781713116566119088160) (lf 35738221912093) (lf 35738221912093)) (lf 123709958095008) (lf 3293453)) (node (node (lf 121506840682637) (lf 6493947545257412608012) (lf 121506840682637) (lf 121506840682637)) (node (lf 565315) (lf 129757271130206) (lf 565315) (lf 565315)) (lf 7315742819) (lf 3514795)) (node (node (lf 6912548903) (lf 84671925010446) (lf 6912548903) (lf 6912548903)) (lf 16040714383) (lf 1666398940121808978) (lf 1116998268757762112))) (node (node (node (lf 900803497552822404) (lf 7896161310237346398232) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1387172460931514421) (lf 8191147086930162090010) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 9298167940976811344076) (lf 1153061709118554302)) (node (node (lf 2214797321) (lf 84671522357256) (lf 2214797321) (lf 2214797321)) (node (lf 9298023808194401697948) (lf 107764756545596) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 64328477483077) (lf 3457321)) (node (node (lf 88521357615255) (lf 8560009903114404757516) (lf 88521357615255) (lf 88521357615255)) (node (lf 15503843529) (lf 8781532987974186729532) (lf 15503843529) (lf 15503843529)) (lf 1639378441399517228) (lf 3391859)) (node (node (lf 97318121824393) (lf 96766553096206) (lf 97318121824393) (lf 97318121824393)) (lf 6241820755) (lf 16712114357) (lf 1144037459983581280)))) (node (node (node (node (lf 548883) (lf 16107503656) (lf 548883) (lf 548883)) (node (lf 130304812884109) (lf 8707655914397899292686) (lf 130304812884109) (lf 130304812884109)) (lf 5839167513) (lf 8523833403)) (node (node (lf 7527046286980775231620) (lf 1080966176693501996) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416622761) (lf 129753110380576) (lf 12416622761) (lf 12416622761)) (lf 140202699612375) (lf 141304359002337)) (node (node (lf 8043618171440365453450) (lf 120955406614536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325151) (lf 140753058660456) (lf 17114325151) (lf 17114325151)) (lf 16040927463) (lf 3375425)) (node (node (lf 8191210140077751713934) (lf 130851279847436) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1925325) (lf 13503516619794991923246) (lf 10604339230))) (node (node (node (lf 9463472261) (lf 123157785346106) (lf 9463472261) (lf 9463472261)) (node (lf 131404458762415) (lf 9445795893325266255886) (lf 131404458762415) (lf 131404458762415)) (lf 8255135771) (lf 114852675792889672658419772)) (node (node (lf 10403111059) (lf 131956429357152) (lf 10403111059) (lf 10403111059)) (node (lf 1548349) (lf 8781496943784004911136) (lf 1548349) (lf 1548349)) (lf 8657838173) (lf 3252619)) (node (node (lf 103914654638235) (lf 78074720927756) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557105825) (lf 140750105870396) (lf 106115557105825) (lf 106115557105825)) (lf 132506789404841) (lf 3260753)) (node (node (lf 123705863954585) (lf 8560280119092047478796) (lf 123705863954585) (lf 123705863954585)) (lf 1695823) (lf 141303419363561) (lf 16912572540))) (node (node (node (lf 10134610055) (lf 16107962464) (lf 10134610055) (lf 10134610055)) (node (lf 106114751783085) (lf 130852219371546) (lf 106114751783085) (lf 106114751783085)) (lf 68725718556701) (lf 9335178535360133824700)) (node (node (lf 954862087519223940) (lf 76974940848136) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 139101174472891) (lf 1605700) (lf 139101174472891) (lf 139101174472891)) (lf 6913040483) (lf 3326223)) (node (node (lf 14832607389) (lf 8191048000041778364428) (lf 14832607389) (lf 14832607389)) (node (lf 1459221260487139394) (lf 130857722298476) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16040960235) (lf 3408231)) (node (node (lf 15503532199) (lf 8781343811501069385742) (lf 15503532199) (lf 15503532199)) (lf 22549364814) (lf 2056419) (lf 117661166649411))) (node (node (node (lf 900812294652502148) (lf 9150548914451132366872) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1396149973103722518) (lf 8781496940485470027802) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 9298154428528259072156) (lf 2105473)) (node (node (lf 10805780617) (lf 8191047997842755108872) (lf 10805780617) (lf 10805780617)) (node (lf 4362592315) (lf 120959433146436) (lf 4362592315) (lf 4362592315)) (lf 130307766132963) (lf 3408175)) (node (node (lf 88521357582479) (lf 96766418878476) (lf 88521357582479) (lf 88521357582479)) (node (lf 126458200178888) (lf 8781713131959281877052) (lf 126458200178888) (lf 126458200178888)) (lf 139104127639781) (lf 3252619)) (node (node (lf 128105521225897) (lf 122055320911886) (lf 128105521225897) (lf 128105521225897)) (lf 7852499029) (lf 16443547861) (lf 16107372568)))) (node (node (node (node (lf 1204357) (lf 105564659515436) (lf 1204357) (lf 1204357)) (node (lf 1062952877965025420) (lf 8781496933888400261134) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 8120967253) (lf 16980598971)) (node (node (lf 9961593105863866925062) (lf 1026930677881012270) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16711688377) (lf 103364830920736) (lf 16711688377) (lf 16711688377)) (lf 8265145767599913156766) (lf 141304224751809)) (node (node (lf 33537319477275) (lf 7231916385199915925512) (lf 33537319477275) (lf 33537319477275)) (node (lf 70922862567457) (lf 107763951239216) (lf 70922862567457) (lf 70922862567457)) (lf 1071984270166999206) (lf 3547567)) (node (node (lf 53328528793629) (lf 8191147079233580695564) (lf 53328528793629) (lf 53328528793629)) (lf 1695883) (lf 132507192058031) (lf 12886040640))) (node (node (node (lf 13221601413) (lf 16107700288) (lf 13221601413) (lf 13221601413)) (node (lf 855780697969049742) (lf 6936696432321592819738) (lf 855780697969049742) (lf 855780697969049742)) (lf 14832853147) (lf 139105067049149)) (node (node (lf 14295474323) (lf 9150548947436481200212) (lf 14295474323) (lf 14295474323)) (node (lf 68723839311931) (lf 8191345248612301635616) (lf 68723839311931) (lf 68723839311931)) (lf 794657) (lf 3178761)) (node (node (lf 14832345243) (lf 8190993956846249820172) (lf 14832345243) (lf 14832345243)) (node (lf 141300197695665) (lf 129755526299716) (lf 141300197695665) (lf 141300197695665)) (lf 132506789159081) (lf 3178845)) (node (node (lf 8265006124671624773784) (lf 8560289126291302236172) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 7449862223) (lf 132507057856689) (lf 711654512359882780))) (node (node (node (lf 1368199) (lf 16107995236) (lf 1368199) (lf 1368199)) (node (lf 132503030833321) (lf 107762474844186) (lf 132503030833321) (lf 132503030833321)) (lf 12839492374438441811996) (lf 14093889002893577273406)) (node (node (lf 10671562903) (lf 8190984947447971807240) (lf 10671562903) (lf 10671562903)) (node (lf 139100906021021) (lf 1933420) (lf 139100906021021) (lf 139100906021021)) (lf 15772475619) (lf 3375389)) (node (node (lf 18144022454295) (lf 9445426597056309575692) (lf 18144022454295) (lf 18144022454295)) (node (lf 117111747322053) (lf 8707746005082144538672) (lf 117111747322053) (lf 117111747322053)) (lf 16846282987) (lf 3195245)) (node (node (lf 15503581351) (lf 6936696425724523053070) (lf 15503581351) (lf 15503581351)) (lf 14430150867) (lf 8121131109) (lf 125357748158531))) (node (node (node (lf 1155211) (lf 1080962877084827676) (lf 1155211) (lf 1155211)) (node (lf 1564839) (lf 8191345245313766752282) (lf 1564839) (lf 1564839)) (lf 69825364451359) (lf 70927023808577)) (node (node (lf 828750302635278472) (lf 8707583853505326350344) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228243487) (lf 140750642741316) (lf 4228243487) (lf 4228243487)) (lf 130307766132933) (lf 3211569)) (node (node (lf 122608365609119) (lf 122055186694156) (lf 122608365609119) (lf 122608365609119)) (node (lf 126458200178822) (lf 8707863122861712195676) (lf 126458200178822) (lf 126458200178822)) (lf 139104396091565) (lf 3416479)) (node (node (lf 1044931881915957384) (lf 140747018862606) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 134705007206597) (lf 8658034793) (lf 105563585773596)))) (node (node (node (node (lf 1335431) (lf 13423198254) (lf 1335431) (lf 1335431)) (node (lf 61026184060943) (lf 8781532962685419290638) (lf 61026184060943) (lf 61026184060943)) (lf 1549291054145634328) (lf 16846250171)) (node (node (lf 927837190347636870) (lf 1080969476167958586) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1414197357364871227) (lf 127554087092256) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 70925010329693) (lf 141303956119745)) (node (node (lf 51131384569883) (lf 8117414143935113560072) (lf 51131384569883) (lf 51131384569883)) (node (lf 96718788228421268019740704) (lf 130853695766576) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 66527500738601) (lf 3260741)) (node (node (lf 53328528777241) (lf 7231970430594467725324) (lf 53328528777241) (lf 53328528777241)) (lf 1053962173398220938) (lf 9372026984762366017710) (lf 14362435670))) (node (node (node (lf 1543577607) (lf 15034024032) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664227982) (lf 8707583863400931000346) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14698569883) (lf 141304224653501)) (node (node (lf 14295474329) (lf 1117024664016584800) (lf 14295474329) (lf 14295474329)) (node (lf 33539064438813) (lf 9445723845626832846880) (lf 33539064438813) (lf 33539064438813)) (lf 123710025212065) (lf 3178765)) (node (node (lf 10805813389) (lf 9445372553860781031436) (lf 10805813389) (lf 10805813389)) (node (lf 9445602264933595545760) (lf 129757136912476) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 9150666052579047833768) (lf 3342685)) (node (node (lf 159435763007523) (lf 8781713105571002810380) (lf 159435763007523) (lf 159435763007523)) (lf 1958095) (lf 1085498367919587504) (lf 1008905281906409524))) (node (node (node (lf 1188972293469052934) (lf 16644964472) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1080969475564880044) (lf 129752707727386) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 123709890928797) (lf 141304358887615)) (node (node (lf 14429642899) (lf 8117206978352254140424) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472861) (lf 120958090969136) (lf 139101174472861) (lf 139101174472861)) (lf 1876069) (lf 3277089)) (node (node (lf 52229017165839) (lf 6936696424625011425292) (lf 52229017165839) (lf 52229017165839)) (node (lf 954875284611965060) (lf 8560289146082511536176) (lf 954875284611965060) (lf 954875284611965060)) (lf 68726792478765) (lf 3162479)) (node (node (lf 31339370061833) (lf 8707583856803861233678) (lf 31339370061833) (lf 31339370061833)) (lf 14430134419) (lf 7852433461) (lf 139651399532611))) (node (node (node (lf 1206980094170578948) (lf 1080989265364287516) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1515577) (lf 8781713113267584204826) (lf 1515577) (lf 1515577)) (lf 105785658228184424664121374) (lf 70926889394241)) (node (node (lf 85232590957989897410068490) (lf 120955406614536) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575599) (lf 130856648556636) (lf 12953575599) (lf 12953575599)) (lf 1062977070778040516) (lf 3522869)) (node (node (lf 122608365592731) (lf 140746884644876) (lf 122608365592731) (lf 122608365592731)) (node (lf 128106595131529) (lf 8781713149551467921500) (lf 128106595131529) (lf 128106595131529)) (lf 8855504637150434525356) (lf 3408255)) (node (node (lf 33538393350157) (lf 120955809267726) (lf 33538393350157) (lf 33538393350157)) (lf 1098999269653364932) (lf 1153058410180968632) (lf 123155906297886))))))
set_option maxRecDepth 524288 in
private def p24519 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x62c33f87e285bf09d4138818e85af12fc23642a1807a020436087750d72016a14ac347005a0f2c1a882878e361caa142c02d036302040d1c3cb03431b243868732833b0c1c15341998dae04a20cac76f0d7502f60ce87af033202f40c882df032a0d020ccc199017a06440d881a1032b068c05e81910d2206541a141b1852a068e0ce87af033202f40c8869b03430a143c74199817a06740c88015004228340cc878d032e1a843d787a3097a11741a082db019d066650680bd033a06640c881950f5e0b7c3488340833302f40ce81b10f5d06561cd839709320c0424a40bd833a02f43d740d58eea1d5a05ec0d5032202f415081950332064403d80790736061c1cb849501c6061418382ed08e61e8c3cb87b10f2a06840d1860f0f1a1e2c32b87830e2a2f720ccc66f173a19ea0cac19d0f5e065405e807b032201e40c38489054203540cc8b210d2a1eb4384878a833319bc5ce8bcc832b03543d880bd032201ec03c80d7030a0c1c3ca860f033a1ebc176818708e606545908657097a1dec350877d0f1a1c3c5ee41958cde0a745e640bd81aa02f43cb8b21033a1ec433b81990f5a0a743d740bd81aa0e6c1cb85df0f2e0664337819d032201ec03b83430f1e06543d784bd05e6054c16b8695017e02f415787950f5a1e6c3c982870bb22e2c133c6fd04cd03560ce819101aa29e43d7868f0322118c266429d853a2e722efc49906850c0603d80790602038c0c240d581aa1e5a1a1c19100f601e40c38a66852b0e6c1c8878d08da1a820cec19d096e1e8a0cec295033a1e5a14ac39b0d3e064414a834306062c8431183910bbe044c350846f07f618043d686710f61177e34f8191068213340a7878c852b1a7c5908297052a177c50687ad0f1619c43d884870e1310543cf45df8bbe1e3a34fc19d0d3e1e5a350c07b00ee2f944a3812314c91a7e35087a88bbf06740c8807b00f2061c24485df0f3e1e5c180869f030a1eb406b84150f15177e0c8819d050a1e5a150c07b00f209d41388184850b01ec03c8bda833b06440ce8b210ce60a1453c87b0850b177c3c7419d8cde177c434819100f601dc03c878f14f2061c23987b10c120a8417a86570f161dec0ce82850efa1e343878153055e0c6a150c7b10c1201ec0c88079030e11cc03b80d7030a0bb4183879517c6195c15b878d0efe1ddc38482a117cb045408c899497c701ec03c80d7030a0bb40c384730f622f7430486570e1e1df43bd45df90d20c440c8807b00ee05541798be30cde06640ca8153055e02f405f87930f360a042ef82670dfa0c6a5f1c86903221332434cbe317ca12f459081990cfa1ea43d688690a6a1e625f2cbe314cf1e3c506c07b00f22f94533815914192f9603d807902ba057c4e44be3832201ec03c8a79030e12f459086730f611f160c587c497c30a6c2ff4bdf885a058407d4bdd80f601e406b80bd030a1e4c18383010f2a2e2c3cb471b8eea1c6a5edc301068609d40c24bd98da61afa5ebc34717a700b45e9807e97ab0d1c0408bd386a22f46364870d0e41066e3a087730e5103560c8807b0046005400d839700f2066c0c38493061e061406a87a303461e2a0cdc78f03361e8a0ccc78f03321e2a231c463032b1e340ca878e91cb04744724bcd8f2e1eb433b87b0973313bc2ea47eb85362f3a3e5c30d0b4119ee33d87ea8dff07941378b990dc919ee33d87ca8d671acc37f4ab98c2219920cac1950f2d06c623181b100f601dc5e646e78eca1b9a53cc07b00f212340c347e792b6261c08c89448f971f2c34087e68f9317a4325467b8cea19dc3e0418b83161f9433e87c0831719ec34087c8830f061c13c818a8dbb069436087750db91c5635987148ea329e44d7811515711c463b287508dfb1c443bb86fc8e03187433446b58d6a1c04137474d8efa1d325e7c5e10bfd2f3616f81528fd318742ea460b840a2c5214fc60b053d19fe33f87e8847b1844333423b847609dc11e4651886e042a326c6510b921932155c61705552f2e06d8bc987ae1022327c5e90c9e173c27e4bc78bd6193a18fc2f1063e140e1378b990e1d13fe0e984d90a2d0d1627f85cb0a050d061a28271068107e6138827703f1231645488c50ce6231a5e2c14307f211a25e1c13f178301dc01a80888ea703dc0bb827c864f0cdc193827c8d631ac43a9471d8ede1c7219ec27706792efe1d48035029a02225dec2970c092e4e01b8b92845308a413786f10ee21c12438c077006e0e94045486f853618123f5c7eb0fc619e43e241fb81b603da0fbc1f704e607ea436c29b0c05035606b80d5092e21ae1cd8026881b1034435886f081621c2434c29d0c09219e14e8602881b1044436840d10d11046208841710cd2eee03c809e9773075c5dbc4d10a2d2ed62f185fc9767038c249830f176310242e88668975f091c37bc6c10eea1bda5d6c079013a027c034806701c60c2c14c81ce97570d1c272802b06a51abe04086c30d5e1c741a94ba98d8a2e9e3b0873c974b153c1cf4ba3887217525d0c21f012d2e7e21e839e810301c40404b9d8bc2180204bc073012d2e6e14c81f497331df43804b978d7e1d6e3b986ca81db03b413e46d38ee61b4a05dc75b0e861b1a058c0b10176009a0e7c1cf04f92e561e380a297270e941b04b91839e145a5c7c0db08112e360f781e904f92e2e14082b10635) (q (ReplayFast.packedGroup 6 0xeec63a4c8f89be15fa07ac42708a503b607a80ec991b2fd403f45eb874613ec2c185eb06c9322e2f5864a991300ac38e8c648e2b197438a4c7386f6013403347658b5e1d9432e8c72892b197424a4c8784fa321606e80e1004d320e3ad809499030e945e1436f8a1e0dba5cfc3c3173d31fe2f784fc98fb03242f8829104d52fc61e38bf098f701240324c79874a00dc0444c77827e021a63ac03d174131ce1cc859c98e313140da47498e921d3a637c6d706f2004c1b14c6d8256315a635c1f104c131a611682a898cf0f04029821b014531961f6835098c70fd42ea4c618ace0e1c22a4c5f82562e2a62ec033009a0dec0344c5b8da610a462d80fa81fb1b4c21480fd18b7003c3714c59807a016a62bc0ab021530f61928c3c98ab00a403f4a3b81de28ea629c3a100720fe41b24c5184622eea61cc02d06a130b61bc868e983b0efc607c50f0b412f9601e809497bf03a4078827c97af0efc1b84bd3807a025a5d6c3c101412e2e05580c881ff002c07f4a798102000404b49a18c3a0c24154476182c21d843c7c00b01291e1e2a2821f0b211e1628783728efb014c36b477783ce07b413e47758782014c04e4773805230e23a9c0d70ea51dc60238bac8edf01c45e9476d840230b23b5c071181d1da61a38c1c8ecf01c45eb469580621a523b2c3c30f1d1d8603a8bde882310742084351868e0d421aac34706a90d3e1a3834e86a70d1c1a940ff80ea03fa07ec07501f903ee03a80fa813301cc04c409380e6024a04ac07301290bbe1778b8a80ff01c403f408380e2020a042c07101091d7e0958a788e2f0f144d046d7877e1b5a386c3c317c91c2e38b870a8e0f1dc438346d18ee21b42367c70d0d9d1c0e3ba870280231dd400841bf8eca06fa3a5c7650e951d263bb8766814f1ddc05347438eee1d2236cc7770db11bb63be86ec8e831d0c3c347358ec21e12393c76f0e691b8e3b986e28e4b1dcc3af47238ee61d022e3c76d0b8d1c1e3b485c68e0b1dac2e343898e4e0e22381c72507111b8e391838884df1c1c13746d18e0a09ba356c70304dd06fe37181be814f1b4405340118d5a0042627c12d01120e34085460f80660d822efc0770c1d0f7e1ef85de8ca301ec328410d80f60432084c07b0211043e03d810e822301ec088409b80f2026a5cac0791729028e03c80a2821701ec085408d80ee0232047c077011d021e03b8086813b01e404e408b80ee022a044c0770111027e1e3809e989b0f942344c4b877e0e7a624c655118d30a621a8c28988f17dc42f4a7980f229e2622c38b072611a2621c22b04f91d8e3a1876289f313c427c85d4988319542c846a1878a10c425f86a0987f050c07781bc986f03bc61b4c3d866a012261dc0730d721b3402d8095009703940aa81b480930124025827c986f30dc06447c580ee0ea43e24c398f2a016c14486fe986f00740324c3580ee0ea40a3802f01111b26207805a8d7b1c3435e406f8d921c3439983cc80db01b4009806e8c9317a43244c338c5a1152618c0e7095a06aa04fc07900a208cc04f4c2f82f209f2614c4330ba91abe01686ae83e707cc13e46d58eea1b52535c5f90d55268603c843d02fa30a24a4ca3712be252408c89a0946f28dc08a812314d528de555811d146d30b610189829857078402f46c18eea1b0218cc319165d1cf639e87610e3d30a6085801d0139309e61389ad023e253a613c11b024e29da53cc16914f1309630d86688def1bdc1244c23808e28ee018806492831b043ba86b9107b039c02d48399072048408b8125129920e641c8127023e250241cc963023628ea41ac83d106a19d441c4c218966115237dc70d0df5307e1eb85d48ecf1d9c2e34747806a04cc05580ce8db71d1c36d4c1d805a13943574c1b895a114a60cc0e700bd305e0ae84a5182b039c0d24c1388a6304639c872a8eaf1d5c3ba872a90d31b2438687330cf5018601688690101017e030800100bd303e1f68bd6981b0fe42334c0b80720d92604c1cb04710b5e21882d6977f01dc5df4c078e661b8638686e0980b0e7c2aac5570aaa1752050c0790141300e18981a698030394064478f89821e3a5ffc65d0b452ff625f8bc587422f1230bc61705512fee07381aa893f127c22a4bf987f203225fbc0ef00cd2fd638686c897e7011c5dd46df8ec21b7a39cc7750e712fc603c87e3002602725f7c72b17db12dc1e94beb8eae1dd43cd4be9886212625f2c4310cba2f925f3c43117cb12f424c4be3895e0f4a5eec4bb07a5283603b8a0c97b7049422a4bcd80f629e6055865094cf01e45064a65896a0f4a506c047013921a6364870d0e660f4a3f1c3a900f21f160a380888f6300a404047af87a61e8e126879f8d761cc23cdc72b07a51c3e1c2870e8f2f0e3c1c5850f0b6216823cac02900b91e4e25b8ab08f1f197424c478b895624d23c1c03300d51dfe026837b06e51dee2f2886703791c561c7838b0b5e143c2ce470f8e020202384c329067209f2380c0bb0acd1bf625584b7156d1be625589ac8daf143c1bc83728d97188c2b346bb8e861be2350c175092d1a7e1e5838308a51a6e25a84a309562dea34ac1f301e601aa347c03907420fe41af467f82de05cc13e467b89620f4a307c3a5011d177e06f84088bb30c24380446385a209aa1a1c0ab004d0c0602d82ed8d961dcc35b418b8f8a) (ReplayFast.packedGroup 6 0x2f92709c3a9028e0232708c14f01951236246830f0cd527c64f589f109ca27ca6a4c3a902a2023a060cd49081102ce06080b3004d383e204840c9c1b20a441b82b11061382e1028ad69bf7128c1e5476d9bf61db2535c63b14d538260a482e89c0f0a1c1e54e058056016a701c02d010138061da809686030ed401e8301012d37fe0a48dfd8c8211aa6fdc2031bdd1d86369875b07721d826fcc4e506a537de2d58da29beb13bc6144cd5805a33526f9c50b0b4137c628983769bdf2b8c6f6c1ff15d51db63b6897a81bb03740134deb8c7617bc235431f807a024a122c245038a0c7a6f4c3b50131379e2518de587620f426f1c3b507992f5614383cc91770a1c1a7477983c2240a359c6b30ef122e60168bd4916f00f402e48b580aa0dca208c03d1b4910362068411116a104c20788b8916b22dc20c88ba8823106c2088415116937862a283b30dc512060aa84010901358e6b183ce9bbf1cac1e64ddd9a661caa6edc72b1ba9376621383b10e0511c636186c10e3a1cac1a883cb07ca126c235c46b071a11c26ebc30b0471375625583ca9ba7045410180829b7f1b043ad8dbf00fd038607080d700cd37460168d7e9a4300bc6904dcf8caa11fa380c7010109373621e816d092d372e019837b0ee137260768c9e9b8f0f1c533473d86a21cf42294dc581de00c4192832f066a32e402480a9193d370e1d58bc08ee700a401e8bd3012a1e5402d82f701a6090c0e287729b8303cc13480c69b7f000404a4dbd89560fb41e58dbb850e0d426dcc11d1b6f00b403f4d21875634822c2c3c717e514e629c886c8afb15f41c785849b6b165c6d9c1d70a2d36c621e810c9b5f009c0e8827c8c27184c30a839e9b5b08d40b980a09b570df402687849b530e841cf46af8752051c23446a98d521a9c2f0886c8d1b0d1c357459980a60f045dd423d8d1a0c342cc823c9b4f0f240cd847a9b4b0ed41e68d65012d368e2a785808c231844334449f884e127a6d0c43107860e7a6cfc00100fd36761d983cc9b37048c6aa8d5c9b330c3c3364d97895e0f22692cd2518ad36561cc857e9b2710dc2344d91873211a26c7c035029a023a6c6cd650795362e1fe8c629b1310f46c3c13318ad361625b8d7d1079360e6c081a11ab936060148d7f824601fa6becd59079535ee0a38ccc892b0f0c24a4c8399061ada6bcc12b02da315a65dc5850afe184c65d4d77878a05d404e4d758c7a130c23683990af535ce2e985589ae3119c6b7c5530aa20fdc1f885d49adb0cec1314d6b99061ca26b4c4b102b2359e1da8d610795359636787329ac71b8c3944d618e521d6c5f24d5f82b202526aec4b10795356e39483c89ab31af43994d578c7a119a6aac1a100fd354e6088456817702ec0404d518342020237ac75b0de9353e26a84d1004e0dd41b983bd07bd353625e846c9a97144413e4d49877a0dca6a3c43d031931960158c649a8b153c2d14d4387e2102263ec03718f935062f8826a9a7f03940664d3d87da345439e835084bb076412e4d3b988606060c0809c9a7313442ea4d37887610e468e4d358a2a169a699c7391a2931f60558c7d0e8d074e26881d30385332e1bf8cca9a6328341858bf29a5f0f140c18a0c9a5b11f420083709a57087c04c4d29821e33740854771878201341b9877106e12e861dd8ba09a4f09ec11c4d25860e043a691c3c502fa2832690c20d0115347e220843f1a3933de1d2807702fa10f404e80a1073e00741168cf70221347627984fb0ba9346e07a8ce70d9e1cfa68cc1550131345e0ac8be49a2b0fb460d44d983a613640e14d1386f61a3a686c04718861ddc6864d1182aa315a687c27d1a1b03cc6114d0b8a8a15920f9c1eb03e517a62f484fc9a1305e42044c43813a310c5dd4d07997e0212682c3050551340e1f98cbc9a03103c0d24cff8302060c13e4c438616310a07ac4a101e933f609b8cfb8156043a66cc0cf02f2336267cc39f021e33de30f82a899eb1ae43608c548e1702b420183e28b8f1c2c2e34cf382ba10b407d4cf1809e014413e4c2f82f630ba677c10f02f6185a676ccbd073d15562aa8b9e99d7055404a4b8b826e2e2a674c05704f9339e1dc815f0129339604a8b9700fd338e1d3864307f611ba670c54f173f01ec5cf4cdf88de043c66ec3070c2d336e1bd803907f2032406780d719b30a4407b4cd7805a139466accbf00fd1e161df878499a700bc0444cd187562f0a667c54f189533361d5820d011918062f3860099970e8c27b860e99930ee40b080988be7031c2f980c8998f05d41e28a66998b0f1c04f867f14cd330e261846c98a30f1c6284cc1810232fe5e88352997b154c65dc5510ba932be1d38cae989317dc6244cb9818e03242f9826a996f30a42ea8553073d32d627b8c529967137c1a94cb187460e7a657c57f0b0618f42e14cad8a2e32ae2e98408981f153c1df85a9181d328e1dc8ca28c030a4c30040d1815a0f8a065c0d1002e032a2b7c3a309e613ec1ac8c2908de15bc1cf4ca9887e1752275c74f0e8613aa653c3a70af632963218c29073d328e0b0809499430f1c5064c73806631ca64fc77700c932761d38c9b8c7a15ea64cc03301de31ca64bc20d10e1187635586a90c2219b2184c3090c3a19b25ccc4f517311d2e275874b0e093256388826e99270274027827c9923153c2d6857e98eb))) (q (ReplayFast.packedGroup 6 0x315a7a9cf0b1c3d3d461d88f4f885a1b8a766cecd08a92d0e25884bb16853d3625884a916753d2e5458a33823a28ca7a4c4a909762dea7a3c09d02f2310a7a2c3ed11713d0e1e2817d01393d061f2849b0529194609881690ca2007404e4e8b886e3a2a688c1351a2132a62208ca89e7f0e642364f3d82fa2f3279dc6c11e613ce61a88f37850e0f4a79ac3b11b793cce1c683990b053cc63958e629d1701e45e681371d153cbe1d98edc884717dc2114f2d9a0611ba795c1a300fd3ca61c0837281430f140ba80a0992717242e785008cff19fc6494f2797220dda792c1cf06ed3c8e071827c8a6714cc1314f21876600b4037807e9e3f0e9c323814905ad3c76392872898830edc62040dd808e01e43bb806301b93c6e0758c22870b1954431419b86a60a1c73140df870a066a06dc0df01b531b60958c6c8e03081438042458506091266dccdb0d1d03f603a80fc98b701d462d4eb595723ad253cc3b514f135d61d38d7498fb31f47174f198766365a3b2c3c30ec93c5e015883c99ef0f1467b4e9989823a62305c2030c1537060188dc09e2b08145664ded840637b2771c3ab1dc5396e28e8e5a9be30efc6f84dff898637fa6d6c3c71b59363e1d48d8e8bdb0b6c2f64e33806e38ca717c3a51c5d3c4e24d846c9e230ed4787cf0b07993a7e1d38e9e9e1b0cbc1314f0b850e0d4a1a1c07b0685346668c8c569e130ed425a82949e0f07f426f85829e0b10dc098846c9e071cac780c4b71c313bfe3238ee69dfb0d4c1438d9c9df7109c23e4e778c3e15620cdc427093a1624731819b08fd036e06d84051ced3be62f983fe9def00c40778c5e8f971f2c2ce4ef5864a06e2779c4d10a5a2e42778c4bf08d13bbe0168eed876a36f2626cc39189a36da2efc0370bbd2f3609b8bcc9dd70dec3074ee9886a3472773c437027a11ba772c12f054605ac0844ee3841e022a5fbc03117ed3a5e6ae81a11d2d3b863958edf876a375276ec02d1b7938861d98e209db7084c4384ed9877a0e7a76bc10b0726027261dc03d18753b5622c839e9da72e341314c8999121b0a70fc3b11c3d3b4601e8ce68ed7048c3b54d878c2e0aa42a9858099bf0ea40a680ab086e337c6c34ecf805636f234fce490e3e1c745d3872d0d3d3b361c183ca9d9704cc38b44158fde10544244ec98bca17f212ec21b04b935e621e8d789d8f0e8c6054ec588a60ec4702cba71c093b0e1da811d1d8331546edc6c11bb53afe019837b06bd35861da8d611ab9364e1d48d928d9f057c1dc84a1084e1b3a088c0ab02213af61da8d5c9d770ee404a45a5808e31422cfc5a5072a167a047c3ab011d3ae605581089d6f14041d184fc9d6b19ac2ec830305d13ace03d8077129320e44a4469781c6063a29cc5e50a7117b6146826b8bda09aa14bc697052e2e722f0c5e10bf93a8603d8ea09d630c343354305860a0ab20b8c17102ee327a757cd6519913ab6237835589be0f941aa4eab8c8211b25fcc01500422fe267ac029007a33d402e4ea989be33522f3c5e71d511b4602180450da13aa614986029d4f0a4c2f3826a85c30b842374ea58cd21672378c6d10de2089a751c5b90c7e1602750c305054d1ede08a81590f6d3a7e3238580989f05a40968c4f011200741c5809c9d3b17dc4284e9b8bca219a74cc66102ee1262367c6cf08f93a5e09180829d2b091c141824880cf019c29b80649d270ed401e81e11ce13a4604086c11d1f1cac6ce46458c8a1752746c133178138561dc8e148deb1bd41234e8b82f602ac67c4e898386009a732c0530e6239943b183870b193a1e02680689d0b10041bb4e83876612bc740c6291b2e304660884548a6314c41a24e7f84621662641cc8300b539f60fe82589cf700f401483cd0e561ca439686c10eb6065462a809500b6044c73cc15501ca06da636c0ab18da10fc3288e778be60ffc0644e75803e13fc1b94745809a0dca367c7450d9e0252739c3b5007a0f346ac805c9ce30f346ac879484530bc41144e6f828206f2736c1450412021a09dc3a90276334a057c0af02ce042a735c125180539a602987849ccf04d438b4ba99752020a732c3c10e621ca43b1872308fe11ec0aa840101460ddc10d85050b2506b60d687749cc712746f24e6186660cbc2e14e5f87660ec45ba4d95871a365272ec03306c51c0631685450e01396e0e38509899e142272cc3c700a6144c1b94e5787660f3a72ac4b701ce35f2729c5450a9a1d2a3c0c54f074e3684612839e8caf1e0432b4bd597aa37e2728c3ab041e0232727c31304993936214811901f5392e09284a1084e30ca724c02b06a10dfe1bf860e9a5b109c391875b0942339c0af803b1a59391e1d383990ad611ba722c6230ac5390e10180809c8330a42334c4d8226313271fc2030e1d38f607184089c7705a43ba4c8d88aa323439f4e29896e039c71483d29c7305d43ba473b8e761c741a74bd997b201fa71bc63f0af9355e21884bd1aad38d60148d7c99d301546744e33874a0d7a6c9c13b1b250f4625a83d09c63046c3b04e2f806e0d92716c6df1c0b1cbc1e542ed807a0ed45f282ed1c0938ae08a8db69c53356402f4e2780a60f041b8436f877e0dba712c27904e203da6bec03d076a35f402d4e2387420d92710c4b70795387e25483ca9c3b0acc4124e1b893638661da83ca9c2f10dc6364e1582c2) (q (ReplayFast.packedGroup 6 0x2c0e0aa81b694ff106470c48e98d821c6c626409382aa024a442cc6513fd220602983708ed3189c6104085805a119c23683e5022602123b2c437027a11b238ac9110fc623a2345c1371ed5112e1438e56882f068462a423d847a2b2a205c40b1a010b8608a81a4847b112c170802d0d1608f41018f9d1172169403083e5076638fc24d8aff0c46394a11ec68b05c2112c38a8519005a01c41a38f9d047a37bc5888afd0766367439586c10e3601fc1a98c390bba0f941f48dff0a961d7c2e08b130e06293425a842d01f22c140ba84bf110908f60168f9d11723e6c2d2806107ca0ecc24d84b5082e08f2345c2e108961c540168ad704063e7445c8f9b0b4a01841f28e3f093612d4311850f0d161d947298af88ecb05d43b2468b9ca62c0211ec3af17062dfc5c481751af2050c2358dff17ce2eb453f8b6f047a1a2c08d88808e2b0b84016871515ae080c3b485a507662c323bcc77916152bee1c088428e2b112c170802d15ae080c3b48f9d0b4a018457d83b1096a2c0c7dc8b0e88970b840168ad71c861b043958d9d07a612dc54882e1005a2b5c72186c10e560f4c25a84b70406169471f86231172112c24d83e5076237e45468a8b152610c438a84669f370ec4251828497df00b404086c117dd37e61708ad7005a390c361871d1bf21b043958bed153d37f60a78dfc9eff1b9c0f2410d8262043217ec0a91f350b3e17e82cf0c2d394e0a1846a97b304545ec8e528857153421586e29ca704546794baf975e390a34fc3b30d3d152e2a58e529d0b14bc2df4819842a2062627c3b117052db602983c106e629f62cc81d71bad215e13480ca802f005c62747e3876e3d3a34fc5450b1d0b86170896d10ae00d40158f9d14fa1a7c7bf87e294fb00ac7ce87e307620f34395871b1c920f9409f8087013e36b41e3867f17be3ef406547e39c721f8c59d469f806a1a7c1d88a7d16da1274731872900a61c8c7424b6d8fc62cfa53ec09f1b5a0f1c34f83b108e601641a684a307961cac38d8e4900a63e841f283df027e3eda34fc7e300561a7c7e08e3917060ecc6de469f8fc6313c02c834d078e36b404f8fc11c7229f425583ed0cfe1a7c089811f16da014c7d08bdf04d20f7c0634fc19c722dda7bfc3b1079a1ca41a38c4f0fc63dfc5a085451e9e296276bc1550ee904b63948e62802f004c00b8169025a3b5a742c3c10eea16646eb815503ae3a1477d4f7f9efe398a7dfc09d003a031c14681b29f7b09a4109485785c2215c4b64fbb89563e3c6adc3b31ab5215e56b88f910ae3e5461a8ad090af331c56940ed868a215a036c3c106e61dd4288817302de07cc076806c9f7305d43864fb797be03227dac4b5115d3ece316811f08a93e561f684ab068e379c395871b1f2a0d440018dd89f6308541754faf894626227d6c4a3109d3eae0e581f49f531d5c2b44fa79bce26e27d2c2ff04713e8e0aa8bcc941b0f5c5c780c68a5714ac1bb4303860619aa170ca0d05c225b2365c5450d953e861b883770a1e0e027cfc51506ed3e761f684ab1e710b861708a829f3702ac0c44f7f8e561c6c63245238836148a170c8f905c22fb4395871b18ca2b42170cbed11f22b5c1a380790e561ca406a871b1c922eac1f2805307823e6c56a8035029a0b840fd83770a1e2b4c56c8a4107623dfa0fdc3df019e032414881fa9f370ea4218839f0a861b2e6c78cfb03fa1b2a600c133015630027c7c0751f1d3e6625583d29a9b10c46a64f978a1e0dda630c5450acd0806100862d024a31827cac3870e361ce42aec34f0aba1142310c6630c4133ee1d4814d08dd141e0998cfa89d7133c27585069f2712242654f5180ea3d4269fc71b1c9102960528d3e9f23194c2d34005800a1b4c7264f8f88523782693c2791a4d105620a885e9f1b0fb45684f8b82a2084a7c4c14b010d3e1e01880eb015203227c2c0f304d238427c1cbcd12a53e0609a810e9eff15147a74f7d81ae09f27bdc17d12c928364b6802f0ee20df47bd8b1d07822fcc506802f0ee20df47bd8d31151e0554017804700f212dc5f6872b0e661b543708bbf15fa0fb47358f3915d600140a58e4d149a02ac0bc8dc11b5d3dee5418bed0e561c6c56a84e5069e0fb45df8ad09ef312a437e4f7787ca0d3a6a5c37d0d2a352c1b94c6782aa319a7bac11718053dce1ef802699bf10a47b9474784361662170c74702660ea421b8d8f05c2337a7b9c11908a5060e11a818317293dc603a84291aba3dbe6f087289edb357462d87289ed710dc2374f6982ba10b423e410d886e04327a7c0751e9d044621e81109baf1dd46eb859899fb04840d34a37886e33f241cc07d107228da0c0c11102a5013e02781809ecf0cbc1754f65871a0e642c04c4380a61dd40b78c429ec70e9c2be8e470b053d86557812715793d7e1eb83fe97a30ecc1e84085810a2f441a8409b845a05cc04d48ef8852109c4774f5d87660ec45bc4f5b865e0cec5974f3f866a07bc1314f2381de308a6a8c20b1a1b191c2be4ac5805a16966a883cc839f0e9c3238f3f1eb1037624e84af1589018e0318599045a0f0478d8d0c80c7166411687750782011c0f680dd00c60dcc1b880e3039d03760f681f10b3208b411587750782169402387711e460ddc27f80dc9eb3082c74f4cb7874e32da7abc12301e93d561d3857b0732119a677c0ab19de) (ReplayFast.packedGroup 6 0x65c48943d19406067e02e819f03fa00b44fd83b507a216dc2fa8cd500fe137c35f86c30d8215f43ad81950e5623d475e8e19123e12ec491c63d165d17d64858197876a00b40c9819707950f4611285f51245067e04981fd005a0ed40cf85b707a22e9c66a807f09be1b04686857d0e5618fc75e8e19097624aa5d3c1fd0226048c48785b70c8e0e9c0e78f651e8211ba1e8c1fd0b6e0ed401681931b060f4470c8353032e137c03f8d0d0d823e820cfc2250bea24520cbc197033e320a049c1fd044a28140498cd5174e137c68640938b6e07f408a812313fe271c6868647074e3d6427a8d031dcd017602e80931651241e31885d4812701740498a9687a31c64390875b0d7a23d2049c05d13f6241c48581fd0b6e0ed4016809306a61c64390871d0eb61af43968bd3116e086c0ec825b07a23d6a049c3b5005a024c089807f0d821ae2049c5b703fa137c6ca8d19007a0ed40168ae90d721b0438d807f1b720d44522844d0126315a68cc4df03fa16dc1da83a71aea32445978ad917ce2f42483c22515d5017602e8ad49207191c1d380af19ba0e641f28f131e710c7e1128b4a815f191c1d3858280bb017418f80ae91eb22dc12e8bd2863f00b478840af805a0d4c38e872d1fae33544e981fd015e0c7a478c71d0e5a378a18fc9ff023a398c4e38d79140102be2db81411a1a3d6432383a709ea0e64796405d83fa137c057805d11e216dc2be8d0d0c7e0c7a3fdc1410ff50c7e016807f0d821cac18f8a931d9a2a2a18fc141065e0c7a478c225005a0ed403f86c11205017605784df03fa3f642db857d1b2a343431f811300ba2a4c7a588f115160ed42578c57007a024e70c81551ad50176089832f04c6097c0ec821b00ba241c47f84af076a386408e872911ce1d6c68c405d805a00f4049805d093606543968e1891cb239447a40af89be07f411280af1fae34345d340af89be3f5c4e981fd1a1a16dc6ca8113065e098c4ff811d138e02ac0578ee51719240e35c89029fb3089456b4fd7844a281218fc02d00fe1b04395831f120e23fc766c4af1c310c7e016807f0d821cac36181950d7e1d6c62c831f01ca055470d81b6974f00b403f86c10e561b145d384df03fa28142db857d0c4618fc4ff8a09095e3b3218fc03d063e017410d81d904b53f563ad8bd29fa73e8c52f4fa18d7223fa6a5c0251a95373e1dd842d02c2373a6a5c019019134362db8d0c99bb191c7b14cd7877a352a5fbc6c11e051e5609a8c5685c30cc41314225844a018c17040eb81d631ea170c795005a0b825d9c71d0e5a3c023cac79515a92e260168941971201fa3cacdbb0449068675e81a11ba11a2e5e68a3719ba1a2a3a6c94100fd17d60168e54844b08943ca8bf7005a2b542728cd71ea6044c08a8ad305e31c5c52042e193ca0ed45ea42a18b761bb2112c8f9005a089404086c10e560bc470f82a100a60f0436286df0d861c9c748868d09be0d343a68bad05c216c42878fa10b3e1004071830f01ce12dc5c684210bea14ea170c155160e05f407384b705c2293a3a6c23115b10bc61508225005a3a4438782f1175a014c1e0834d154616c42878fa10b3e3e6c2498a9c85e300b4748870f04622a8a112c2a101221464387824105e208c45418ad90eea055411242f1840a2b341508053175a0f040fe834d05e216c42878fa10b3e038c1878bb3171a1bb6198825a85e3090428c82a101222eb40aa8bf715b208960168d9d0e561cc439687330e361d8c0ca86e106a620f402080e7183212dc0d4828303ca1b943a686ed0a121a7c178822497ef1c3c54142a191f200b44f283b517ee0a8445c841905092fde5fb89e483270ed439587290e5a1b043ad819518aa2f940c98c589f8f12dc14248358ca620d433b867910a11c3e3878e7f1f8d21b63f187288cdb1874354886d0b9219b27e8c443073d3f1e56c870f068e38e43ba816915a63f1c5204fcf8d3e3f363b187311b393f2e3958bd09f93129c1e44fc7885a3dba05dc0bb0ad12ec6287836f116a16743e58bb09f8b0ee43714fc38c4e31827e0c14905cd3ef60268374990700f4641470f8e1e1e527dccfb70d19114621384509f6f139456a4f6f80e23dae7b78d9c9e173c2c5324e87804a006406746b98d721b343b94c37806230da71fc3b51bc6359404c4c37828630da6fcc20513f51c3e3878dbb806233d60f88b0e8e1f1c3c4f288f917ef0ed428c8bf6984333044fb478584360962387c02d14fe1e1445c8c2107ca0fb43878cc1896a0182387c02d144a2b1472986230e1d308624d80609617137c66047858f0a1e564f2802d076a2f5456a4093961607f4131825f03b2086c04940bb805a02ea35bcc210379024e01e8cf50f2a044c35b81b90eb6024a680c9f10d19308606b81b897ef378c5f3c7290e5a1d6c0ca877297131b043958de28f0b1e1429fc37d009a2fda117c5bb077e143c29f88b5045e2e323c2c78511f114fe2dd853e8e9318343a44b6f9b760f32587c37d1d0d2c360168a7f876a1692380c1270e011e162dd833b13ca1e1402dc03d005a1ec445c86c30d8206543958a7f00b5221601680810d861c74442478583fa00b4208821b04b60764739453f877e143c3c2853f116a015c2fd827d045f08bc32f859e961700b404086bf0eb61b0c0ca803d00b6039402e81d9037609840aa821b063d)))) (q (q (ReplayFast.packedGroup 6 0x1ca439687330e3606543708e4906a6138c27484b701ce20f41f4805f008200fc004894301f20bca145c7b5187a1ed41454009801200346f0428b9b3a261425b872d0e4e065439887630e561c6c394851907661514120802b1c920d4c27184e9068e25dc0738f1707d2017c00480410515336610285a48f6b089456747b387f2314c1d0814f08621c2c6d4846f09a618da1c4c0ab026a009c27f8377080207ec1f28bcb083e1ed43d9872707111b9e01c8053078201e41fc8c53029e07ec1bb84ff0dcd003e36987e3001e33ca152c0ab054a3e02641c125190530563ba81551829319e0298f428e23003441e463b886212f4233863b1d4d1c161e08079087a05f40888e77073d198635586a70bf6198413e46e7976e2ee4013827705fa2eb226bc4d71b51174602983c106e61414440840107661cc439487630e461a7c633847c89af10242e88d7288eb395c39887330dc21d8c0d28c670d3d10be25884a9135910ae5e4846e8507135c28b40f981f210bc0d4870505063dfa145c6e308561c1438886e70a1207942c6828b08ea1082179c1ab034a0a0c17986fe971702ac5e6813719b22e2a78ac42519613c4e0148e909e23137c7bb4df589ea37d2722c5451b3a3dbc395842501aa39142374f0d8746053c323868f07f2314c2b78ef5872611ba39ac6890e6a1cba59ec03516793bc66ec8f309dd308244384d3b878a34ea6dcc5b91b713b9632388f49d9b18f47aa4765874e1d92754c4df1c893a9e30985d49c173c643ab8fc29b7710cc7744db98c7a15f26d7c5b90999361e27b835c9a8f3d942374d298756083468cc0350115343e0be811099af260c31689868ed310a408c8768995718b45974c838c5a115a61ec063119d2fde05b802697df04cc63c4bb3822a01fc5d3c6c10e56387a5cec4c7107d156627f81c319560dda27ec4d30ab2172427e4b89840a2b9a5b4c7571a152cf61048f88809f0f140274b0387660ec44dd4a33824628ca575c33b098606f2556cf1b1a1d29b608a812314b123d601686c10e3601fc1a98351022623d23b2c6470ec9191624484088c6f18dc3224a1589623d22489cf1512251ae635c89db0242284a476c3f3015a0322472c8e50246045447649418eb61ca41e644b9862e12e40d3492b9a8e043a211c4b508450a8e0b582a302191e3e0ac878f1c99248e4918121024e2aea491caad02462da2489ce0b15d5240e1a9835111eb137c1f28f6291c336bc0ea827c91bf18f42618f54847f096c139823e832f0e9c2be8f65032e11b2442c5dd07d6152a074c11d0ec1017602e8b0d01d10a761058cdc852f0a7414b81bc847f09c411f40e981d236ec501476f83e216dc1058f0c81d303a450147538862050c77846b98246049c4eb449f82820cbc0de43d18c52127a183c3a7146e2f341838d510552185c2a9857a81d303a402e8bee81d3274c02e83d101d222e41f6888511bd11ae1058e3681d33e6c01680810d861c741a984df032a22e41f285b7074e35440a1846b03de03a4065826b0af607a61cc846e81d307bc0f481d902860394074805f11c22e343a984bf1de911ae01680810d861c741a984df0b6e050c6ba8f9b11720f9435c80f108d612fc500446b874e11aa35cc1430b6e00b404086c30e3a0d4c26f8d511f3622e41f280cb1d4e14ec2a083690a1e103424d84bf050a122e1d98a2888d73d546228469173a0e6c1cc853b0a1a329a1e8cfd700ba2c3218fc5ed1605017656a8dbb00b90b8e1da88f480bb01747ec89e5005a0b8c03f86c111f20ed435c42e38b6e0abc0fe811b024e29045688a37179a0e9c1838d86850f281c5e88a08839f18a422b419782263aa2049c0ab0256031a02ec05d0126065c0e78b29063e00b424581fd050e068459e4287805a240c26f8f10839f089401681cf050e122c2db81fd005a0b8c2358191005a20e45d980ab06a6137c6ca8d290af90b8e2db81fd005a0d1c1d382e314aa04543b78cd500fe0f9426f86c11b2a1cac70d846885c70e9c2db81fd086e2f3451b830705c6137c1a9871d0e5a386424d84bb124611b2171c6170af90a1e0d0802d16d2122c016828707a229b2143c3b5032200c45e68a37060e12dc14a83e51f0e2e2c0c680f30092335a0e7c1f1006207f41a382870b6e073c089876f19aa0f9426f857d0c7e0b8c48980cd003a247e1be806a92270a741be8540839f00b4235802d03fa073c2db8031022a048c52c8bb301560d4c1a884df07ca36542be810f0beb0b4c0674287805a0a1c245c11308d72fdc03f4287844a00b4143846b00fe1b043958ebd167d11ae1128123167d0a1e016828707a304544a04287876a06447808031044a00b439587290e361d6c1a883e51f0e297c0558bcd146e033c0aa82a305a602540c6846b0916122401d826386fa0dc20cbc09300ba36ec0cb8b2884bf03bc018804d00c9065e18f8a9f076a07f4016814101de0cbc0cb81b3037a07b40aa849b1c321cac394871b0eb60d4c1a88099012a137c1f2821b0076240c7c3825f0b721314245817709123c920e7c5b71a1a073c26f849b06a60a1c70c419781de0cbc0d9825902aa086c71f4093832e280c04989fa832f01740cb8a02833f3cdc1a94197806207f411281f1032e275c50a80ef0b6e019461e8262832f08940fe81f1140a16dc78689d280bb067c02e83d11712) (q (ReplayFast.packedGroup 6 0xe540268ebf187a0f5c1b84181830236c26fec43d00f63b625fec43117f937de1078d489b7f324c2bd478f8daa1d6c3c74da19ade36a26c3c3bd1ae701341b98ef300d1052e0a58bc09aaf00a436089b49a7310e421d8399078619742d58df70afe167431c8d38840312c46ae872b0e7203541004d098c7e37da63fceeb18fe3afa679c11d18a9335e1d98dd4999b0e9c6ab45f5829e02ac2fa8a369977018c02e4c6995ba07fc57340d981ae036404e4c438aa2137261ecd1d1dd5301e5d08bd99aca0f4a5d5cbbb061602725c5c3a70c7a37da538c3c1188526d608e807e924300f475d490f8a9e2ce2486c05307820dca485c3b517a5240609f8ccc91d7078473948e7828a3942472cd9d1aca31d246ac54f074e3682032c1f500c9234e031823c8aeb15d440748cb874613dc1bc83609103301c0d3479f8f3e0f4a238c02d19aa02040898470907b0e8c27b857a87cf0f9c383483b87061cf2412c0351dc50af6412882d057a20ea3f6c0290b491f460ac81151e021ed63958dbf0e511b4e36987291d791d360ac83b517ca1d6c3948f008da71d6c369878e8e2b00a472a471182b20692373c02b1dd918ee01c80268ba30e8c1bc8d8688eb15f43118454882f0e9c66742ef80522f6408a800b0e99099e14082b104ce0bba1b1c20f011d0cfe0648291019d0a2e1d38cbb0c8615f2088c053078201e4440837307be144474440f989ea32da007c363187a0d8c007828b01f2044419f85d112e90cfe01c8943096e395c39687270e621d8c39580d500a60f042a2858700f202ac733817d004e2eb427f821b06ee1a7c66b898b0802039c210851b0ac5044603c80530516003c1b180f907820ecc2a2855b0b0e0fe462983a108621ecc38584df1b520f34269872b0c7603542de85631a16188c0fe846702220ddc7c9877482232ee47798bb704b609cc13b833e81f3156c2c380f9075a044425b8e570e561c6c20b85d1134a2eac4d740f980a60f041d9855b0b0e018c03c8f3d070222041b98e750a0a0f3439587310e361d8c34f821b175a122420b80f9096e039c23a88af0fda045c2de80b31bfa267a07ccbab01f1105e4a58bab12a10d8e007806306c6105c3738e210e561ca43608c6711ca01fc00387111f1e23fa388c06311cd1b9e20b83b31b060f3439586c118aa044c08a87171491105e03c83c10766151403183f918a60e8421887b309be0f3439586c101aa342c2b182050c4611bc0898c5512150d8e1b18063044a24321b1c3b30ab6161c6c1822506c60eb40888a7107130f3408a841686c708941d98f3d06c60f32007c28b076615142c380630e221c5425b883d0792235c39587290e72003c26388d51c96234c1c487b511950e26213803900a60f04031807901560e2409a802701ca13fc064837707ca1f4407a400f91ae161c01c83f90dce2e2c46988cb022e003a41ec58705161c4438a80390e0a12dc02983c10766018c03c8e570e561cc439487390ec61c8c41e84c711d625dc48083e507ea0d5c48783770a0a13fc34f8027043602a45d6818904ee145c14185cf1fa1243e20087d11ed203d44a64901807223ac48084b71cae1cc43b180530782161c031807906ee141427f869f004e086c0548bad031209dc1388e250a2e172c301840c920312dc72b87330dc21f4460a470580a60f0403c870491d7018c41e85870072014c1e080790156009c27f837711d604d40fd83f51a121dd2475c4b71cae1cac39c897712ea392c4b8483d896e395c39681950e5200e41fc8b8b128625dc1d98545085a20f47a7471580c623341d987148f6b0464007471592e600ac5ea89788e23151403187b50e22388439587290d8223ac48088e500fe001c38a49018b0e018c4758e210e561b04394803900e2014c1e080790156009c27f83770fa201fc0038de1121e109c48848eb8b0e388439580d50e5200e42a283f918a61b9c5c584df1a16081449088eb022a003a388c5870f6a00e402983c1076601e46c187111ef2395c39586c118aa04543e8837709fe009c0558a588fa3044c01c806303f60fd420480e30ee91c4601483b307f2314c1d084df079a1cac39686c1032a315408987111c891c164408e751ee510be5c7837686c71cac3608c55022a295a179c2051e250a2e031828b06f21a3c179836318ce10bc46a88cb0ba30ecc2a28ed70ba110be02984b707820dcc282888108020ecc2a28e570e621cb439987630e4e1b8434f858d04362eb40aa8489085e17440738421035222bc33b85bb1369174608c8f6c885f12dc72b87330dc21cb43938729129a039c0d287d5083e1f442248de086c70a2c17983790d1e10bc02983c106f20dcc28288810d1e00e472b87310ec61a7c10d8bad01c6131c20483f506c6149c45742f386f21a3c03182f318ce174471088e50e561ca4360807f000e23fc7c788e68ba30ecc6c18d9d0e561b0462a811514910bce1bc868f00c60bcc710890111fe12a421385d085e7014c1e0837906e61414440868f0072018c7bc8e570e561cc4360876318aa1a7c089821b03f62eb41fa8e3c85171ed41458c3d0766156c2c382f3075a12dc72b87290e5a06540888705134a252c2148f71107b0024003883c8e0b12dc72b872b0e3631944ba41119cce05f40888705175a173c63442f38a3225cc07ccf3d0766090401583cd0e56) (ReplayFast.packedGroup 6 0x1cac5324e4384061692711cbb51d92388a0d1c1a31c851b8e6fa8d7487271cac6f3400d8eb61514371800d17410d766dd8f32803f0e84219843509f20d741fb8393073230a428684dd003e0dca7fec72b1ff707f447a4e799cf202527fcc5ad1b453fde31f85b50af93fd613a827103193d6e3238fde8beb00e41d083f90be934de69b8f5a9fe700ac7874ff1870e158a7f7c1390412177a647c1fd191d2c2e01686471d3e15ec0fe8b0a9c7b124471e45938caa31042c983870a0a11ec2008fbc9d8b08340474d6b876a3bb46ea8d0b800235aa555c4bb095e2aaa3aec49d084e3b123aac2031a161d543ae875b17ea2e840008e42923f013448f4069806601a272cc3811cb1123e1ee848f08851cde3b0873681c303840c64fed8732338c6814feb91ea1caa3b3c4bd0ecd3fa65d5818880af015c28a83729f8b12ac7024f8b89be32727bec20d1b1d3ca62a785ad1eb130f61d18c3d07ea3afa1b2c3a300720d943858cec9dab0e047134e258a9e131c2668bff878616ac5ff4db180e63f12230c4611da9321e1858c8697d30c2c7be42658bb60b1413241038206067240fc3d7018120466c88ab90b0120360178cf48e9f0f94712420f90e23e2c63c4151841e05443238db08e870ed41d9893c8973055425c47258a0a1a7a37dc75b02591bd602983c11e511b461e284bf02ea2fa2250c4a11df5195e10f881e85eb087c1dd86f481330ecc3aa87250eba1bec3ad821f0f0e2e8404c82491d2a0bd400484770da2183432b460987661d6c10f8787174202641248e950c120bd400484770da2195a276c4cf0e9e1d0c276480b8762169228dc811101a146c4054145828a31e27f3c75b1c0120ce1da87ec9057051410946e590560ac441945578dae004c1bc836f071e155c1af836107ae13e20f2c02b007a0ed41e68da518b239cc39481c505121d6c0f280950dca1ad617b80d30d6933b627d8cec9fcb2144429867110a93f8e58b8fe184062612519c4d5004d1f9e51987e69fbf07a474f4eb78a023adc1af4fdd84062c6262cc3b518b13b5e11e8b569cef39dc4ba4a3d9dae2b2a4b3c391073611ba3a8c75112ce25440918a3c92cf1d4408c811d12cd3f6e0168f9c94ef2adc4d6811514ed0d961d1836480a3014404e4fd7875615ea77ac38b1de93f467e881170236256a7e8c945024228d251fcfd11656049408f8a3e8dfb128c37e4fd196562aec08b8a7a94732c8c5988125023e28e27e1c38b071a1262613cc27164d3eae59784a7164d3e7e02b83bf1f3d28760318939197628727d0c121023628e20f4c38f03d13ace75987b89257045452241cd925604220e4c1cd039139460b08d669b0f03bc72840699b0e01a20c9c02903253e4e2ab839e9f0300b47c04f8f9dda00046734f8989623e06091883a98030f946004b6996d2367267dcd1d18a5192621883a900ee053462983f91c4211a467d84bd0c261922732c1611cc93dfe17e8cda8d9f0ee436746118f96184265fc02b197e1ec27bcc15f1a553dde1bc890c839307240134d918c3219926a9c14f19b920ee1f6883b1b791d9e1d384310c7a333423683e50ecd13be2da84ee974b01e41e38ba4920f12c46a98d5c89eb0e3c6c844ef89de32f431c84f50af913be2bf858109ea13bc4834f7395be34b447f473b87fa38ba26ac4d50385172e2e985cf0885115e1f6873b08ad136e0e185d30b9e136c7e843ff8ba6172c1ff436d87be0db40134f6f854e0aa4055844119f133b669b8cec8da70ed43694f6d80023bb23b3c1130ecd3d6e2a783c319613d5e08985de982f046460b4f4f87463afa7a5c0391a3a0d82732c4a31acd232608a88c89bc300045ea4d5b805a2eca5cacde11ab523263b086bf1c5523161c9856e87b72da472b4321846a2e52087c3db07b2043a147c3ab1d1907960e2824303c909ae147826a863b0a3c13e426d864209b418e48ab9156231446488ac81ef09cc13d80f680d301341bd803318e601a45e58ef31f79392e0198e4a99cf339c6b28e1e987b0e8c61e4d9f80660dec026806a9a5b078456a48ab8ca622aa661c3a7198534361058d0c81bb12c406e4c7d826631f23c3c3bb0f0d1abe25f86ae9a4b02ac692470b88721c2a235c5b908d533e603d8cf8895b0edc732400582b212b41f684291a2a1cf400287368d9f34b436786bf1b3d1b7636e8c54835f10dc01c83f9179a2f140d78c5e8d5f10c43574f49815604cc21e815502153d061dc80730eb61b8c0068ce69dc31b047704e059c0a114a79bc133010d1e3e395878f0e513cc60f08e2881f313bc07c4f2d806e232a621c5131885356610f8da498b30f346ac8c589e4b0de41174f1b8dae004c4654ee78f9608da612c59d0f963092771c0391195302e5da8ec9181534ae1dd8d2a9db315cc2f448b5916a2f22655c3b517aa00046d246278c4e32aa76bc20315ad3aee077814103653a9e329847a9bdf182c6f74e7784062bf2455c8c51156232633b88c8915719c445548c98cfa23224bcce7712f13a261018adc9cef13944bd46f58dea025a129c2531f5539460188c6c9a37137c057459b8b36075c141473f9eae048c68d873f00022fd46bf42a588820a92725ceeb06f601346a78c7e9c8b02ac66d45f58bea3b9a661c63d1985389626f8e2e9c4338bc2ef857908dd36c67b2846c8f2b10f43ca43958aa6))) (q (ReplayFast.packedGroup 6 0x3640fa8c7a9a0f326c5c584df03fa341a228c72b0e72114264fc57b0c461142643c54f078634e41cf43ef81de00c42d68dc50366321c7f88c9e87cf0fbc1f3508b8436169a30ac3a7086e2e92135c26b019503ae01880ea8a5b16a42a7839f07c2185430d857b0a5a1672032cc3500c91bce0af86f2a11308445c5508782d23032842c0ab025632e25d1cf93174535fe4da8d7f1469324e6e281b286430e8c2a785eb0afe160c2d583209007057c73545cd83ee200a221cc930b990f8622184db07c2009a2e6c5cb088617342805081a1022332841c0ad0156110a773c5cb073d3ace0a98eb28cd33b9c2d0464b80f6347c1cf43218c26192a0bdcce10cd205ec190801d021134661d58d18a10334b44b7507f840a2c9283ec4c5036d41ee1d3854f17160f1c6128ba4921f243c74f50799c8624523fcc4c70ff141de0008dbc96d7048c0908b6aa0eb0d0441b507383fe2cb2838c1ff1649404e0ff90129dff0e9c77f4d0387f6340a826c54f0b56167264dc3a70b56326a720c5ab1c813ece27288bb87da22ea228c49d08a13a8e2148fb28aa7154c8264e41874e18f464d84c31c813a7625a8e9c9c8313ec27983591c81236646c80631279241648289f5198e2c1a6e3c1691b8d1b6e08d8b2682cb089c36d81649ae30e8c2dc8ea31ade3d6a6b6c3a30c7a130c7b28d710b0119661f88d1d0cb21a8c35383390c051aa63548d6ca0df28f42d2506d948e35e45784e378b5638da835c4c5109d41a60938ad08f2b2ba457c8795149123fe4f6806311fd01266e08048a0cf050c6e2900c9f5b130c7d65065937a418e0a186e2a0c336f44d948df8b6a237a82fcdbd15a13ea62a78fa8a0bb28f40d84ea788023a9a82dc0291c850f4609383d097ff153c5ff5059895e3aaa2aec3870ab93046213849d1822398a76dc23d162d3b5e76b8a0e8aeb15d44384145828a3b6a82bcdf31cc541563a789faa0a710941cf48db847a236a802c4e52009414608f8c1298e30554638455d89560fb42ae504f87ca31f27c9c3c31f25413621d839e9fe30c3c6a24c83805639ca5edc06313fd1d3e5ed874f19053d4e0158f5297b718b47f88bdaa09705548225049a03a2512823cbcd12a941165e68942a08720fc42185b50995410625d84a91379231603b88c48c9335243244c9b8a9e326a81fc23d1409271e03a89c6a07b0c645908317162940ee13988e09fdb15c47f65039897612a45c35037897612a458450359b122b82819c9eb00c62b72691cb331a4627f2818c1f3155940be4e288d3148d40b64f988d315e533e65268d8916092f6e3168bda98c702ac42bcd2519f11cee717873b18c503ce7c3827d01e6215a815c1ab034e106c0aa86870ca63f0a18cc31306312e8e1e18ba3073d40a626c80268c6b16b410586351b45409e2578f2aa04b037455f4d11887a3442811c71b1c7940161f6834e9f5308442bf4f8b8eb61ca476f4c138956304c76f4df38ec21ca2285c629095e304470c413b89ca3ea41e6406582760f1c6988047005e328404f807711aa062413a80d90a160192672cca107562e940828cd28e7b0fb4255873c8c2316d464e450b8a9e0eac5d285a9078e01dc46a8ce51bea142c7eb8c9d0c2240226a4c2091a91311623484f5188a37cc6144e2193ba129c4f140a399fe028a126c3150499231634783f9029a314c4628e209867049c6194ce58a9e0f1c03c83a7200a329a3d1cbe3062a1e8a31dc0ab0c7530360958eb888e3126c31e84f309f60e9c6148c0c832f18f41d3819703fa021423883991f150ee60b083b9023a3392810c55119620ffa60fc5ef183d118e0a68d8f086e042a22fc90d0a1a0442085c0ab006a141c0858d25031a3fd406b85f308c6031a22ec45f08ba0baa80fcdab15b13de66b28f78a03b0e9c77f868a9aab35545ee472580a616641e0821b0e4a0dda5afcd2d16be07845704265858a099280dc3330d550b7616e8210a033048410280828bb7401c34f42678bb6099a685c02b18b11ace1e68d0b16dd18be6738d5f14950d8e3a0868484cb176c13286b30c5d04e609c83629a0f00b468350179bde25ea2fcc5f90ba9257e4b1862d12bd353e0a48d4e9d47082c7514cf79fde33da71ec02d06a50f761ee8e3c80af0efc02b47b3877a1eca5d8c3bf17613efe0788fbe872b0e3c1ca4d39871a34e2002c119000938861d08e20801f064400746f382c228d236dc6db0de53f8e7f18b36a00f27f48038b16867b09cc19e501598d225ca809c12100dd404626f8f0e9f2710ec7c94ced874633b279bc0311e6d098e0268262a01f01ec21b8416a01b12fc61f41cf895e073a7e4cdfd081137261d88fc897d32cbc0ff8b20975f34dc1d1836085eb080c17a821f00022eba5e3c37906dd0a6614c8be881330264630464584e209cc13a8dc88503038c322426585020992232c465178d0b5616a810280df01bc0414cf199d20dda051ccf10145168e2ce81d70b453d2e1d18f4aa0170e8c1af50098a9e16a42ce44b38966073a602c3f307f63012803c21f167128f651e896c9d5f3abc73150059bea2e925f4c1cb17d13f7e3238fde9fdb3fb40f45003886a184c2374fdf9d3e3fb47ef500189be11aa755c3b50361353e2618eaa8dc7330c2da86e287ef128c0d1439b87423afc1f883f71dd601341bd8033073610d46a785d49fff) (q (ReplayFast.packedGroup 6 0x34842a783ab00ee312c21281e719c203ec1e687330dc21ca41df804d0962041c59381251cd604cc2508e8102aa3ae426c8b0913424132083c0f509621c8c3ad8057075633840f3854f00ee312c0178d21077e013401280ff898e041a07dcb1515be3af40928ddc81eb002c2a78057075601dc6258425004a03d451a8a8b07da304c412811f150d03d6005834d0a9e015c1d58077189600bc1df804d087e04cc25084d906ee036c7e4400b80ae002c1ec89ea8017153c02b83ab00ee312c01280f507362a642a783ab00ee312c1cd802f1bee403c1da8425148e05645f6872b0e521b543ad8d5f001603ec08b8b2281eb015c412802500ae03d41ec854f075601dc625842505ae28e41da8bed0e561ca436a875b148e056407f80fa85af015c1d58ce1004a03d41ec8d2108161ccc3708aef15e22b9c16b8adc88173af470f8b70820f0ed421280770a9e057c6f4847f0436194c6a285ab0b4e40f41a08883020e40a21ecc077005e102c1ec40f5904a01dc01780f51512102e1bd8bae81eb03d451a83d9156228e482b8ab287b3153c1d58077189634846d5804d1d7e0dec1ec8ff117ad03d62a783ab00ee312c54c8d1f1dd5015e0128057081603d4259900f13a212e64e281151c56341c360872b17ba27da259c92f0817015c807802512da0ed454187d1148105fe1d3854f02fd0b0601685a51e1e07f468d417f8c8e0b0207fc00b1abd03d602b8d13159d015e07a805701fe05fc3b589fe82ff03d449640ff81ea00944e9405781ea03fc02b89fc81ff03fc07a80250cbe27f207fc0f50c8a27aa07ac40b01ea12cc07f86ab12ea11cc15783b5077e01342a784b71e020a54395872907ca1b043ad8db71c56044c5248795094205fc07984d909723e7a355c4b11f021b4c8058d11128503fe6d58ad5081603d407f897509660ed46d58025098e3d3470c82850e5607f4360871b1b6e38ac71e811309be29240558e371b822c043028e9c896703d42058737096625d43558f02896712c47c08ebd0e521d6c39587391dda0fb44b88001024a3804259821b17fe25fa39bc0f5081603fc4ba86ab0e56387c57c46ab8d8236dc0908ae881ff03d420581a101fd1286018834281ff25dc0af900a81eb03d402b8b31081603d402b80ff0942048c1da8ebd0da61ed46888a46894303d402b898481ff2cc41df84a102460ed407f44a1876a01344d38edf02be1b4c394894b0e46128420080310686060626c837681eb009407a81810cbe2bba0c0c0f50816009432f81810d56048c2588edf092a1b4c39587310e66086c52387390e821b845ff8ae719c22bdc18b902b039d1aae0128e25043612561da8edf1b361ca40008fe68303009420580f50cbe0ed41df804d133e3b7c09287290e661e3c3ad86e1129610f435584950d1233842a7818109730554249908b1bd1060621e8fc31342060224ac495092e12e44d546ab876a102c76f878f12960efc0268025099a1974826868980621aaa32fc54f074600cc1bd8dfd1292054c3c68bae8c6b008c26d40f581ea191457740f588160ed407a81230c8a03fe5788edf02be1ed207ac40b004a131c25883b51dbe1cac39487330e721c8c3708635133e269c092815f01fe03d231ac37b0fa6197a205c02508161cdc545440b804a102c54c80579b5601341d18ebf1dd60dec2798bd700ae307c31a8c7317363172205c689077e00942a787610f3e2ac41d18eeb06f60fbc69b883908151e7e0128761077e153c5438a8907de049c1d18eeb06f6054c3dc8d368ec30efc2a7896107463bac1bd83ef1d6634da344c02515161a2401287379dde2562355c4d906851a263448025153236ac02683a31d7e3bac1bd84f317ae015c1eb8c1f0c6a3712344c025077e153c5458959151a2a1c24e81270d122a2479d8db68d13109c1d18ebf07de0f9451a873708a5197e1df804d0a9e0e8c0198ebf1dd60dec6588bd707b2347c1ef8b8f0812054c13a8cb88c8b01341d18ebf06f62f5c5e58c728817054c3dc43ef8746192c77542d78962200a13ec79f1c9d079e017813881ff102c250402599a236ac0268c9904fa03fc0128f1f03ce24b44f5802d13ee27bc25a83b11f360a540cf81fd07ca137c6a9402581fe09f464c82d7004a422484b8c2113d50b5e49680ff84fa0e9c64c854f01fe191c4b68acf058300b41da8b0d1e0e3c3a0f3c64702923c7c8078c9b0b56130c1998deb0d4e1aac28088670cbe37c434b81b681ff0efc13e80252112403c1d38dab1932153c56780ff005a0ed41d38b0d1e1e07f46f18b6f09be160c39583e50c861b042fe8db7022600c40778f87019223b401084610ea6383a07fc97113160ed41e6872b0e621ca436a87410eb625bc4a1897f062a17dc25a86890c46050c16b89770ec210b40b08ca3058203fa012c27d077e013401880ef028628ec32281e71972008401280a907dd09f664c896d04fa42664f68fdb13d509f64b690991dde2b42097c12f006203bc63680931dee02ac2f9816b02ce09a47af8f9f04f9426664c8acea12f27a40ff89e6a12b049c7955093a0e22b7a848c1611ad5423e1da908d823e10a41f68fc4a01725d46b5892c9c830ed44964659993616ac72084c30c7a13ec32c900a9fe3015c6e2cbcb1b3e07d413a84089a730dec6398c5d00ae2e6a63dc11d20ad03660238bab04ea) (ReplayFast.packedGroup 6 0x235421a843301f616ac0b481fd02fe191c1ae8ace82ff33ec80a416980521ec42d286c107621cac0b440fb874e2e94219843500f223542c3817f1a3a03ec0fe890f18d105fe1d3854f046503ee4058af08043002c032801b03ee2b54807854f004203ec2d5824d03fa0b04323817f11ea12e44fb872b13a2372478f89ee85830a6c0ff8aca849b00a441985a513ce0ec469689ef0f22235207dcad5074e2c2c14d80231486279c08d8833191e3352011cd2d101d008601483a70a9e01e40298ba511aa10cc01085ab0046191c07d81fd015e23d426f872b1e1e0ec40b4ca65161103ee01485a507622b4a011c8d500520efc1d3854f004607f45f480fb076237242538f0f16de1cac79584df07ca23d40898ca50a2613746f88b8f1a9503ee57081ff164d008e01487b10b4a1b1c1d886bb15c22d7c593824d1611008603c88d5077e0e9c2a78b0b02d2137c71e872117ea380c0fe858120f6144c652401b877e0e9c005854f0b5a008c07d81fd17163fe464886430c662b3c00d84f31a3a03d461483f10042005475b83e306d21f2c75240fb801639fc01487b10d7e1b043ad872b01f6006c53f900f138a27bc1778dc913a20b044fb40fb8046002c73f85ad201e27ac523890b1c2a086c07d8af0804739fc79485ad201e0efc1d3854f069a008c0fe8ff91922190c26f85011c7a335426887190b421d6c10d890b138a046c4f44023801639fc79485ad201e1ec441986c30d8227144f4871d0e56046c71e8d0709be27dc0118dc913dd03d61df83a70a9e333c65384fb1851006e79485ad0a9e2354218802301f6008400d84fb09e63a8407a424b8f961ea412540f581ea18cc31042c1993613ec27986591852005420b42478e621aec3a382468497153c1d3839f0f0237d464d42338af6191c0b4c3a71f5103ee01188d50036008421883bf0a9e0e9c6a285a10cc6144c07a864309f617bc1c08467090e2f5a011c8d50046006c010854f074e15ec3218633188603d621885d508062f5c1f183f10701019600588f915a225b400580f50582019407d83b1093a0cb456a8e631b061cac39486c10eb631540898127053605a474989e482d30ec401481b103fa11cc56e89e7150a0e8c71a89211a12039463840fb85ae2b540fb80f301f634b4749880f0b560c4a07dc2d715aa03cc2a78add13ce0e8c76f8b9f0e56355c52140f395c23a4c4f74065858203d41df80290a9e0b8c23983b1093a109c7318d83036203cc39587310e521cb40fe86c10d761ac4391819518aa33cc089812700ca166410d8235046603ec6968a830496017c520831101ca05a483e40fb95ba2a1452183a317be05a484384c50c9606dc167858280cb2b541d8805300f2019407d850509b2137c1788add0c76290a178cd2d0a410b8e56984ab07a61cac3608c5519e6044c17842c181ea0efc01485ad1cfe0b041d8849d1cc606c439587290e5a07f4360875b032a33cc171854f13d627141d1864b19210cb66078f1b043627ac37d890a858303d473f85ad00522b4c16084ab06260ed476f81b10e521cb40fe875b032a0b8a189c54f13d627dc1d18be3173e1cac6ab89c4858339fc5ff821b0582279216bcc0f1e36086c4f582c19f16242a14dc9e91d262c5207dc5ab1c6e15f46ca8cef148903d60148f9c81e70ec402983bf0a1e40241bb86530802369a06cc49306ed01961df904d1d4e0dda027c40108f5002e005804700c60f1c03c804f001601e42a7806501b20a6c30a88d501ea03cc54180fb149604547158d070d8240dc3cd40fb805a0ec42548f2b20260b0449540f381ea01e420b843311aa185402383c7128625dc1d889591c3e0574254872901f61c8c4b88f69029e10047cf8df1196e0fec5d580f28537002c06c896d05333f6c56840f580f218546d5804700c60f1c07a40d99b962b3a032c06300f225bc0328a431b962b7406c88d515c20a646ad8a848533018c6d58047078e01e407acdad14ce331407a8bba81b3018c56e802d1486079c56f406580c60f1c2a78dc70c2a0fbc5428adf0ed62b72027c3ab19ca00bc5e08ca10b0a34c45d282331786013c55680d907ba0a640fa829b042237c424281c3004e02dc206404f8b0a08cc0318065078e34c40178ce50756011c03c8aad2062013c29642119fd2027207ac417086a0f7415680f483cf10a408e873c81eb105c21983a70a9e37c41bb8cb7194a36d42bd8da30be208441968fc080af36ac69c402587fe070a005c02500ae01dc690802f01ea002c8078df711aa2744083c9e713de27144f483b10952079a005c02500ae002c07a89d10a9e0eac03b8c4b084a041c25b83d313da271439581191a65079e0ae80fa820f00bc69083ab03ce33844f389ef0952387c395873313d227b439c86e10626049460d8c01035503ee7168f7481eb03ec01280f5201e015c03b88d5030e00bc6fb83b5001634841e687290eb618bc0008f0f09be326c81e8341206e041c0ac815f1495041e265888281f7009454140f581ea0ed4005854f00ae0eac03b8c4b084a348407d8107079a1ccc37082d71492056425b8f75104a2ba216bc3b5079a1cac39c86d3104a34540928a44820f2b7c07fc6d3148503ee07a83b50a9e015c1d58077189600bc69083bf009a00940f38ce1079a1ca43ad872301f62be425480fe81f7002c07a83b500ae))))) (q (q (q (ReplayFast.packedGroup 6 0x756005832115a6075456c4321801619bc0b483a706422b4c0058ad90caa0e0445843219b22199455c8dbe857f2bd40eac65503a9098633786471eb20524105832f1ece364430088aa845f2b9c4f588fd00520f347958eab0e620b34163836283ab08bc431416982d2002c0ea822f12ee0e144be41d582d2002c0ea822f04c22c9c15f83b315e200b459d82f1895e425215fcb7516f23bbc5144261870a2bd457f823f805a3cd2117c66f0606199455c8eb118d6172407d8be104c107560b4866f0ede08ba0b4c1690a32002c567834703aa0ecc02e892d119a25dc4ba807300563bc45b788851e1d075602e897c82d319bc11781690622002c15f823f15aa0f4c39587310e5a1b0438d8741032a07544968971119a25f44bb8975005622dc77e86550c52147c34141d59c0636dc71e81fd09be15f4311868503aa049c57c865515fd0756593865515d905a6337800b03aa05a407d423f857e397c1e7872b0e722b9c5788aef07a225ca0eac00b0cde09c415f81d50cde17820eac66f03a908be117823f065e002c55c82f0847f0cbc105822f001608fa15fc4a7057712bc57c422f80160aec1818bbd045d0aee07d800b04e21a6c0eac4c503a90ae615c8875111a0aec44742b985720b2415f889a857321e415c887682d32ae40b4406580ca0c843408679118d0c8603288ad0cea22a2189c2c7057e227a17fc4af05fe32341c1902685ff00a4016891d11de3a0c494423f8fd608fc5e742f18d36131403242e38d3641aa16bc21f104109c6335866504e217242ff42cb96d63d8203dc07b0c750b161db8592801b01cc00642c3874e2c2a160c4450fcd079627281e4857b053c7ef42b38ab628f2158c3b31ee10aa60058cae803f0de400f406986b201a213ec4ab107509961bd8394849b1d7459340ff89462d5206ec0ff0f81005606e80148497092c50d8ab302b229ca125c6f313b205744e640dd897603742538ab6848f100436742338bce1a92117c85f10c619c443041d59186230433988a4838320dc41882b710c105ee0bd81c1058e0afc41641c1902a0ad440b417b8fea1fcc15987f682d320dc42f867710c503ee430885f0cfa20da010c0fb0041041e5f4899081ff1efc13287e481f703ec15c8e1c81f7208c161882c81e71bf442740af857a1b9415b82c51045019646188bf0cee229200cc82710360b2c15c88530c2e20ba00aca152049002e00a8bbf002a209400a83ab00ca3384126800b003202ba005c00b11f22b44079801500ca093468c8ad500ee0eac66784391f26338421281fd03aa03ec69680ff1a3a38bc1f28acd0f4627dc8288a5081ff041c3d189f701fe2bda083c9e915ce03fe01588ea81f72c544f3817b148503ce00588f900ca03ec00a80770756333c71c824d08723e4c1df80f301fe01dc01b8d1d064103fe03280151c7203ec2a783ab00ee3e4c667824d001603cc125816881e703cc56840fb802a01dc1d58ccf08723e4c1df854f0b56197407d859d1a3a144c39d40f383fa2b2c69680f3150e1e8c54940f3896240f43d7406580ca002c47c4065802a01dc1d58ccf077e03cc2d4850f05524024032820d19223fe411786910a65019600c8065015d006603b83ab199e014c00c81c081e7005468c8ad10016005410681f703fa03cc64086fd098e03fc69687af111216ac2bb903d11162a1c3148a9281ff00541068aca81e703cc68c801481eb00ac7ce40f38016005407a8ad503fa03cc5778adf1ee62be401588eb076227b412383cc81e703cc00a81fd01ea03fc6688dc3051e2744546811320ae28d207fcad509620a3c1198107005623ac07f423395ba2b9c696827c81e7005400580770756333c079823281eb01dc1d58ccf041a324407a844285530efc2a785a90a1e3092126c3ab0a9e01dc1e1839f1f2616b4106824c853711447314237807a339a11ac11f0e7907562d5823682f72c8408f850a81f716ac07d40af80ee0eac66783bf0a9e303c2d481d480cb01dc1d58ccf087e11041df854f0b52143c6128b991fae18e40578ca8803301dc1d58ccf087e11041df854f181e16a42878b99046a36547eb9009055201940bd80770756333c032854f0af218e400c40f3826603ca126cc8702d108de1df854f00ee0eac66784391f262ffc32e859d0b46144c11b85d505fe18e435285e31fad075628781c103aa19a2119c3ab00ee334401a823284971bd42cb8bad09223b52119c053077e027c3ba821109b632120e0c3bf0a1e40241bb861b091d05a62bf87c91ec903ee00a80770756333c1df800b0a9e19748268513174618e47eb85e30d46120c76a40f5806a04cc04740f380a60efc079843f088210f484180350be621ac26c842e81e7396465440af877e144c26e81c10cd10066654851309ba00640444065820a1dd2011c66f0989008640988150562205a00dc381100d00564b68065002a0efc28790090b52153c1254015801623e456a8065201e0efc005854f003607dc01080fb004616ac07a81fd015e03cc46a80150f2234b456e8b210bd617dc2fe87ac815f07f456a83b1079a1cac39486c10eb631540898169053602bc0bf8d2d1d261e44403856f13d505fe5218e1513cd05a60ff811b148503d601487b114fe1b047ff89f680470e9c2a7802313ce2b7441981fd0afe13cc3d480f481f700a41d38079174a) (q (ReplayFast.packedGroup 6 0x2b42217c6d3149d105e1ec8376881b3e54569440b8f7a1eec5ca43f7876200b41fb436f881a0032125c36f1a26092a1cdc4c3109d0e16779877e86df102c125837b06de2b4c1c2839b15750e16205824b15a612741c2440b9932092e125836f03ee1de4407436f86de2efc20540038006001c778440d8f0e11dc695440b81e632041b743f19a2603ca1b7c36f07e10da66b9836887f7155c5d843f195a60fc412581f72102203a1f8c8f90762416a1f1c4c302920ccc1db877b1bfd0f661ef8a0d019d0f4619983b70c8205242f38fb08777049c5d48c32876f130c320901a8737131c25288ae872b0e7c2cd8376870b131c1bd88ae86ff005442740ed9f6e03b21b7c37b10850da65e58e5c86c703bc48f409993de0264583401f8742007c6a743558002356217ac3790a1e0efc45a8bc6857f1cc417a872881330ed404c83cd0e620afc3944341843e1a7a181c02f06fa1dc2088c3c106f2014c1b9850d006e044217dc37f1b5601a475f42f581320afe35d87630c1109c61be884284970de4421405587420de436b836f002601546a1835e839f1df40e3c37916d903ce26380f28087080c2a2821f07761d5417a8ba10f0e34ac74a858f038e396c02182fb1929069e10a881c82e739d41b64151803e17441e08da081f70e8c77580691e9d01fe2b7835912cd0146028867e8047129c03f866f0016098432a80fb02a2230c65a802281f7098432a866f001603ec55c886281f7002c337817310c60c0c07d417384e2218a0a8cd91157220f203fc17300fe19bc041811b034e12ec0a8411b823605cc0e78b2716662624124c12106a9073e08d8173034e191c0e78bdd0e561b0438d833d1311073e08d8b32834f020c0b9866f099212ec427417381062a0a03fc1cf1efa01fa0b4c3bb1a2d01fe0e7811b010619bc0058169049212ec0b98b27062e092c03f81a7022604840558307179a055426f83b3164e0c5c25d8bdd0e661b840d480e51fe6235c03180311fea32e20d3c11b0492073c0b4866f010605cc59384bb062e2f7439986e11f46069a03fcb27137600b4090834100fd092e18b84bb134e2f7439986e1057d09260b481cf0236020c005896515862acc01683b320220c1a0b4c1cf0236020c005824902d22c9c1258b4906c6048408b894e86c70ecc593831709760d544a78369126e018c1b188d686d312ec0ac888117b90d8e1e587330dc22fea1aac02d1aa9092e18b84bb134e3e846aa8bdd00521ccc49386e100c6092c67e416982d2073a124c96515862acc51a83b3096a00b412486db1e55073e6948369010619bc00a811b00160d8c1d98355164e0e144d689a7024a2f74395873907da073a1c2c1211e5600b459943558236262408d80830cde0054264835506d20e140168d5502462cea1c2c9a716e2048c09a887c86d3020c08d800b12ca2b0c55b8f2f15650d56041866f0992005408d8355184e054c43e43558016020c08d83550cde0054105836307660da41c289ad129e046421486d3126e018c46b802b07963c3c39584df0e7211d21c2c02d1aaa048c53b4369934e2dc453981230da6355450d802900c6249a1b1cb7513761dac5bc43558cde00544b28ac3156e2acc51a802d07660da21a0c6c50dbe0afe7d18cfc82a3132c0a882be858b1cc439487630e460b1219ec3a7005a380c6db81fd022615f47b28eac865b132c4274315942e3b44492411b810619bc265811a85ff002c4c74151874e054215fc341207a229215ec3c100a619541d884a70e52013c2568723043614145d6848106ed0aee7458a6e8493082c01683cf1e561cac089871b1aa20d547ad417389961d920b4c20b0579046e253884e8107020c0b4875f02e605a4005811b04920aec59383150cde090441b833d1bad0aee0b9811b057633444cb42bb82e6020c08d8d7b131109264738988823705cc0b4800b05762c9c08d831503fe2ccc70186c70d761d1c124411b964e2d2408d891100c62c6a08dcbd10e56296c360811b18a90aee0418173001605245998b49076600b432382bf16dd020e0b4808302e60aec00b8988857705cc59d8363076605cc76e8b32810705cc0b4800b0576020c17f8cd113590bfe04182ff19a22c9c613894f08523a0a17fccd11375020e593807d184e0bfc0ff80830d821cac196802d1d220e52196ce5f1b2e2dc217fcb2705fe2d2459d83b3005a0bc217fc07d184e2c9c5aa8b7100c618a417f42bb82e6239c4c48173070a00b419683b305763cac525811d15f10e567a28b78870b2dc4539811d0ff50da608e8f2a86c705cc196c00b169105ce0b4866f00160cb43358eb102e62eb2027c3c100a6129c1db86550e621ca425687630e4614146208377070e013a196c38504c10b3616682c70d090c861e7872b0d823fec70142c99dba2bfa161c00b163d09860058ad882d33344569800b02d2098456c83b1094e0b0c164892d043e0f3c394875b1a56332482542c993ca0ec425383cf0e521d6c39887630e561b041d3821f174229e4620800103fa150c74f857f20224052161cad90caa129c1d3866f15ba25bc4f3802d1d5607f44088862857f0b0c1f281e884c32b4c567896d07623b745684169920205a2117c87b11220b1c16488a30bda22720eac15502c2411a0b4c96d03aa146402e8b33001605a413082bf094e397c57a8655045d) (ReplayFast.packedGroup 6 0x3a44bb84a307961cac38d81a18c7a130c0a18e531e2235d2074c0e10096002c58180e9137626b40dc893681d3012c070800b160603a46f387290eb6072449a821f034233244a641c9894636f40008c07125d06e61aa8dbc81d324f44d98d6b034205844aa40e181c203a4036c04706fa01b2074c0e903722bdc7d68b328373012c0708091001601640dc83b3076224120dcc04b01d203ac56d40e981c2012c005813d05c5038607080e91666012c07081b901d3012c00580e9035a03ac58441b98016379c3948af7074e130c31e8f050526291c4f58e3115cd06b61da848a81d7130c0cb40e980960ec42518f9b079607f439588f50c8e18f45f440e18096002c0d68b2101d203ac0708adc825703bc01881b881c3128c01683b11b7a3e6c1e581fd0e561c6c84980e11c7903a60d6804b001603a4075cb6316aa3cbc5ad40e9835a012c00580eb16a6282c5ac8cd70e5203a401880ef0256298a0d6c04b001606b4599802d03920ecc6de8b3a83932de47768a28835b06b456741b99b0e024c0b58167063906b61d8804b035a00b45b783ed160106b601683b109463e6c6de83cb03fa1cac38d8e3d09be15f431f9070834303bc018812b82563bdc05580930be6179c7af841482ff130c0778c23028630fc6618d75036a0ca419c83c107ba3bcc678413d808e00c40778c23078216643ba8bab039605bc18e87090cda06b406583d907fe3c9a070c4df1fed02f6360871b0679012e12580bd1639007e569824b017a0ec44cd801f1552012c09e891b00520bbc53480e11b0a395401d8a0f0782027409b8e4481c312a40708ed6827b266c55484a90762344c76b8b57012223245348437052a03fe1f2813708a1012e12580bd1336007c5548ad307622d740258d831235012e05e824b1336007c5548b5d15a6131c025837b155212a441f404b9dae06845ab401f817a092c5908ad301fe128c261899b076204f448d802907961cac39481b10d821d6c62a81130096007c80b404b9336246c0148ed71afa012c490413d933604f46898b56827b128c1d882951f360f946ff8dee81ff02f41258ad316ba03fc24e899b0762326448d802920b903fe5ae899b07623b745ab40bd817a2efc07f80f2821f0f6c087875c81ff02f464080fe821f07f47ab40ff95a6092c59080bd021e03fc09e8bbf16a504f607f8909047a0ec46fd872b0e521c6c3ad8e4907ca2b7c0bf84c31b25043e569824b017a30d458c80ff9f2a2c5a05ec24b15a6085c1d880ff017a2574254810f11a204f44c983cb0e521d6c76881b9126104f611e82371261043e08783f11325043e4ae823d1262210c219837d133102f607f8ad3042e092c05e810f152a04f40dcc5990eea0c2c079814f1efd05761bc883e827b03cc09e802905de39542fa89c8827b23740af88010bea061a087c4a30762043c6f28edb0e521d6c47d8ed113f1043e55388f3047a0f2c14289d50e56079481140e182be359a05ecad30496085c07f80bd0946344c1bd8b9c817b3b6c079814f150a02f407081871486057408a87f08007048c25483b11d2e3cac608855f000503fe1258981021e2b4c1d8821704962c840e481b9047a03fc00fc01f07a103fe48b80ff027906e61db8dff0bca190419984c30d4e052418783e303721adc15182a5146e17ec1f98d99179233a46f887e88393043c569821704960ec40e489190052128c7ee81b083932c841998191121200a424e807107620abc0d888370f5609b477887130a92151c2af83e7053504f60148fe30361043e569821704962c844c084871932043a097cc73009a0dec0198dab05f60e2c1b48370821f3b6c0758b53141603fc213810f18f6298a087c14101de00c477b840d025e024c744810f16b20b4420540eb847e2b7a070c13d086e00c45e680ab01c23fd407581c906fa07d210bc24b16422b4c24783bb042e12044c08b150c160ec43f6806f024223ca240cb151a26264c2498aa6842f0eec4c0860b0986085c2404397872e13443bf4493974e40621ddc981162a0eec56f4433876210ca247c24b091e2b4a1ddc60b084e12741dd448f9302182c7cd440d815600c40778ef91ded09c63168c108497092c1388b37081a2efc247430f8292130c320833303721adc353830f031d010e35d87630eb6010a248ca991ba6295a247c2710496069e7f081a6852705242618dff0c820ccc1db85e50d4e0c2417380c3052606dc18786971b32180c21a8d4f0716098a243c4c3066630fa240c4a3103509c61388ad688c712a42404271881a2efc13843f788c61bcc04a427195a608f41fb892d15a6121c13883f712b212a40af8d67119d09c612580ed84e203b2243cad30762121c2418990890f10347d68ad2890700b4721418d82aa1aca075cff51a4a03ac0c640e18062315c69280e088a3315c6928f8703191036125840d08a22cda23acbd918e911462068b3f047a103456983b108a2120c23a8e630e561c6c6328d6b02be23da241c40d049640b42288ad3081a3e3c54744819ef20f4a23fc00117411146569840d08a2398c395871b18ca245223acecf11c511462288ad3081a092c017902d1ad605540b080ef18da2932228c40d047a2b4c1d884431dba24ea221ceef12f5110623e84010e4910fe1818dab143d1036206824b159d10e61df8f9688673784673440d881a))) (q (ReplayFast.packedGroup 6 0x38cc1d28077178e0bd47c98c1e84db3fbc14d83b5053e18b4092826c853f3fbc566429b9fde27ec14cc4b10cf61cac39c80d50e9d0a4e7748acc84db413c48340fd8a8a10a41d98e57172a1cac394834b06921ce407e8455053e18ac31285c684a707643c2424b884e3d0211fc00b166d08de6ec872a81b316c428780d90b3d085e01489eb1caa2a220fac12703a33b8462a41c980162ce20d6c1271d81029639986e10e561b5439c811919be39340d283e50149063673a834282ff21a46c0413d9c760c142cc412b83d613241bf40ed8cde036e2d7804a81930ef41be8745009a1a22058c3c5008e01e41d58d2f17e62f0411c8c091846074405840c19932010a04fc3f91ca5022e1da8fb30799020638d900480df0ecc508404380862b2a036c3b10359019e7f58d9c80872b3c033806d008630d44b6406d809a0304663823d0b3201b41e0877500160e9c69381eb14fa130c31e837708120f741eb84668087019c060806f0116010c2da837d13ca2b6456d821f198207fc5668f1f15a6129c1628de6808701bc0168067186a28f404089e515b2010c56b408b80de019c06081eb0b7e130c31e83a71e0a279456c8a41043e1d9c71f816115a501be0338c35001628f46d5800b161a3402033c06f19a201bc04580c1013e019c2df409f818216142cb809f078e331c023802f027e3c8c033808703ea084c1348416811701bc668806f005e0304064837d161e14bc0458744819304ac037c06f01821664036877501b6002c06440db8782011c03c83ad0b7e165c2ca837707ba312a064c04707822eac2cc8c091e4500361da8e63084e0034394406f80de2b3a04ccb971a5501be04c897500de050406080db01de00c402680c881b702640378141018207ac19980db001627b407783b515fe087c09e8e3f149205540b081b709822be206dce7701da05fa04cc06f028203bc01880c1009a0264064c1f306fa14bc06440999fb6030403780db00161d0c496814103d639841e68d650e8603bc09e8d6b02aa06dc2608943013233244bb40db9fb601bc0a080ef006203040c68dab009a07cc1be8e8501931d147de83bd01b60f7c40f80c8831b25e472088bb079901be0c68987031a01bc005802d0392288c09d8a12839306348388b0c831b01bc0058fdb0e86063409e892c831b25c48468942827b3bdc6c383e5031904ee0ff8e908177087c4c7409992fa087c496406f81de00c406080bb013201341be81f30d2a1db429787451f7a0ebc1de83df1972044c0378974813302ec0778031018201346d5837d03e6170434a876d0a5e19bc84287451f7a0ebc1de83df1972044c7a2809916563e545934099813242344a940998c5a304404c40bb95a228f40e48fb7017618b409e40bb9f6e02ec09d892c83933d144c6417f82fe26c209ec68d12e1022e1c58cd31056022a095c0c10b7e07ac0178bc301de04fc1c5838d071e021c10981c9066604f475d812b05be1a4c0268a3b04a634d40fa4067808e00c4077806683e700c41b141eb8b8a002c2e140438d8e010c35f40ed84063ee2070c3bd19d9030606081eb01da002c0708083198e07cc61a83a7086212fc10b8981046e2c7a10bc23b042d08de4748fca83e703b466881eb130207ac58b81eb1fb62c620f5c1eb018303b41d18eeb001603bc0608d9f077a0e120f5c0ed001603840418cc703d630d425f823b03e6085e80384b5113107ce21884bf1e3e0e9c0f9821717a21cac360871b189a24ba10bc93d20e633020f9c431097e0e9c16b84b51c321cac474898e83d703b466880e101da002c04181eb198e07cc496898512ea3c64394875b1eda2e820f9ccc7213211cc14c8aef1e321cac394906d0d821d6c23f89b483d7331c57a81eb127a3f6c51141eb92fa00b47768afe81db326407641a7876a0ec449b40ed81da2cdc07680e1034e30d4337853f15fa0fb44238ad51d92311a076c0ed159d069e0d381eb16ae3b5c1da899b005a038425a905c83d7069c58b81a712de03841598cc0834f069c070897b15e6234c0f5902d06fa36ac1da84b5079e110c57e8b111f6a087c25f82c5160907ae01681eb13e23c2a0f5c02d0cde0ed425a8cc11b7a3c247958ded1cee0f9456a8113006203bc4768f851f0e17dc30288bf10e612fc20784091179069e07681a6839712d42fb873514c904ee1da83cd0e561c6c06a87390276159c2ae89ae8393024c168850681c3038456d41b99dda261a0d0c4ab115d038607084c101de1fbc427841d08261064421885f1092211c29c836b147505fe0168a7f144105ae28685f882cf09dc5db413d89820ccc095c0ef1cdd03860258cd10096002c06080e081d30e8c1f28359193d030607783a319960dec75f8eeb1b3e01341fa84f317220dd4060827b1b89038602580e101d204ac590813d20c6265209ec997027a01b4498413d932604f48488946827b03bc0188d8702d6059c0f9891e825703a4070804b001604ac09e9063135504f68328143027a379c39587290e361d6c0d0806d127e34ac0aa81611b0e255a09ec6e3138504ae070804b001603a409e89a9134a269c03680ef006224cc10f8eaf123e252c0f5812a827b03844bb80e1009603a40058b0300da25f40e4897481d303844b780e1130a0384025800b01d204f40bf897e827b04f44bf40e981c2012c0058b0312fe) (q (ReplayFast.packedGroup 6 0x1ca43b187230e4a100414c40219c7638e45938c270041074628b82830b9632c20a9c27b01c603de1bb851705063b9a057c0af01ee054c0e88aa10766360c4c641d180f211144a483c107660d940bd83e5084a3f120bdc3a30aa60d948108d8a82a711144a481530dfa1fe2084c03903f60fd420440f7807202bc2c3844501ee044c08488cb1656248c092896882131c5c055805300f600e41e084ff1cea0ddc0fd835707ea102413c81791ede042207bc05300f603dc1bc84d9121903de0298f4300a601ec1d980af0156111437e83cb0e561b0462a858707820ecc22286fd07961cac39c805300f205ac4c683a3019a0f941fe83f508a632f482940cd80723b1c26a8d4101ee03320b5c27504e61562074c3c100a616643ba822b02f21562057c77502aa38ec53883351c720ecc2c38445007203c40578113184e06f424e8427098a05ac59588cb0b723754382872b0e521ce439187ef0f561e9c6b1847d0a86103c074884682d7049c08f8944815f00e4538827304ea166471c83c100a601e422280211656232c2ac824d004e0f941ef8ec717720dda010c0f11c76014c04d82a7066a09cc13a8e3900720f04029807902d6008401384d91eee1562010c0b5016e008405782190af23b1a0b5c7f502f606f43fb8219098a0adc1d187fd0ae218c41f0839e8127024c774809302d607441d98c8113a612c46ae872b0e72035482a41d183a2320422289d3140a07d40f189ee83eb08341d28077077a154c1b283fd07ea32f468e85830afe16e464541e389620ecc1e587330dc2305c4e241d199020e941478133015631f44ef8b2b07ca04943ae8a27077a10f442b41ad8eae158a0b5c0931dd2024c0b58c81007a0ecc54184b11ad23574673872b0e521ce406a875b0e9e02545938f4914a905b675180fc82d7325c56b4093876605ac049896d088a05b435c8ec082db024c0b5896d00520ecc0b687011b362a5a0b6c09302d625b4222816d03a23b8c49141a583f209620b5c09302d625b40148701159905fe1fa870a82d725b404983b302d605b40d689fa82db07d401e802907662ca42558edf0fda38d439481e31ce505ae0b58ee3140905ae01483b3046e2b4c0d28adb1dc605fc0b6816a846f12747718029122606c20d2c2f11dc62caa049c093034a25b20dbc4cd0b7a213a0d2c3b30052366c5414163805239545504093812606944b689e50052156c19783b30b0e00f40b18de308221fb47388c590e561ca410d81fd03b20394360875b04b6315404a85bd022605540db84c115a5058e01e802900e215142ad832f0766161c24e83b91de2398c7558f2b0e5207f4089875b17a6025410d815502c60a843378ad51ce231640ec823701ca1bb40db869d065e0644520803918be09141ac87c70a3e1f0a11bc4730a8a161c3c482370fb61a4c34c87df0fba162c23c8561089e1f643e787d70f9a13fc1ad836c854311cc22285bd098a0b120d2c09312da0de44f28519034a0a8456d85bb09820682150c029076641645f38f18834b15145698071088a3bc411b87db0b761312049c1a512da279401482af076600f404983cd0fda39cc62c872903c7081c0ee81e30eb61ba45e986b50129024e01e802907662d2c1058edf0e561ca4360875b19e6315404a811302aa297401c8c57181a316468f8f3305a6039404941a59dc6263477183b3140a06940bf8ee31af22d1a0d2c03d00520cbc2228473093a398c7958eab0e52044c0fe875b17a6025410d81551ce231640ec80e5054241f20bfcec314bd017e567805f05a20b5c0bf8aa30962039c4be83a5006e02243ba811302aa069436f872f0cf50b8e08981190e2e25520bfc2d102fd0b7e486805300f20e9401b8e33011213645fb417f82fe2a8a0bec17d1a1e399c6828bac85af39fc02f42d19cfe0594640898e82cb38e471d81650d821cac7318b4885330ec424e8efa82cb33cc530408f874a184c232864f1c5d017e567805f011e279414c897d02ca0b420b5c4c1077a16ec1bc843d1b9a3a6424c840708062e3432d84f90a8205ac29e42d180520ed42558edf053f2f9c0d84023965e008c5934299853e023c0b28ad504db0a641364165805200f41da81911bc610440b287291ce61d6c0ee81e3012a058c17b86f082cb00a401e83b51bc61044395872918b239cc360875b03ba33cc04a82f701a60592162c49d0fc23bc211bc49d1cc61f5411b42a3937a38544ab429f80be25b214cc5b107860de45e3850f080e100c2ab859d0f96198c5c684f90a7909b62d883791e4a0fea047c05f011e25b40abc7151505038617b80d30de1023e02f808f125e048c4e9408f925e3154360872b0cf6274202fc3a5178600dc03b826d0852017c0ab829305462b1c106808f0226304c82b83e5158638bc38580e082af1b4c4fa800b1409017e136805f09563b7c39587391d4635a47748a8680bf281c4e9829b14060464258867b05321cac39687330e720654370876901ce30c402f81a503c607740ad81570a060c6a136c26d053e293c0058a4c853f0a7c151828f158d0a8e0058a8e853f3fbc14f82a3051e2c42151c00b007a3584673815519f10a7e151800b053e277a151c28f14590a7e1d2800b1656049463e83e507fa0fd42aa875d144d0a4e4ef800b13c109b61368a3505320a4a136c26d15050a6e1bc8b9309e2) (ReplayFast.packedGroup 6 0x12dc795817d14d901965a0800f1536019478980df20fd01964d9800f12c638e471d89ad129a10b43ba8155135a0ecc0f18de70e621ca43b18723088100264f280210012019404f8ad0818f1c5454d40c59dc62cfa04fcbfd02ad0196496803d0e86261c03283cd0e521d6c04a8155208e2ff468b896a80cb00f46ce87290eb602540aa8bfd179a017e4a28d1712b50026010805f018a01940638a01005201b404f800913c2379c25182ef0e5206c44e7875b040a17d418a4009813e367439586c118aa044c01480710946367439681950e560354394854500720fe406781fb084a2e54004879d0d921e8204fca071b3a1cac06a80291d2207f406b854509460524197855b00720fe4616809f019e37fc22c85bd1d6a388c45589f681af00a46fc8e90819f0e841fc8c531d5211ba063c0c500ca01b40638b49019e36740c98a8c819f035c593832f0052156c6ce85a5019e39ec394872d09861d6c0ca85bd0a321dca06bc02919b1031e01e80c701ae339c54840d79b3a1ca43ad89211f46092a063c06d185a031c2ad85bd019f00f401485a51ce236940fe825c818f130c19d8e7a818b24b4032806d13120f34394875b1242055470a9044813f314c04f84df0c46031203fc41104a639ca032c987005201942ad806d13fe01fc34d84c5079e3cac39481130eb6031c0ae81b6818f0cbc12c407f930e019401e8331005201b46d28e710b4a086c0ec8e7c80cb01b44c3806514260bcc5114065807a00a41e685a51ce631646d2872b0e52064c10281c505121b043ad8b2718aa248470a86b50331017e02f806500fe2cfc0638c2d00da0a841e7872b0d821ec40fe80291e56044c1d085f507f20a64320833105d211bc21a82ad060a0692063c5f50521019603f8b3f018e00a403685a503fa06bc03240c7835e0a4203fc0c700fe053c323820b1ae2132c13d407f8292191c34783f918a63bd403f40c79dc6261c014820b074601b41e6872b0e521b043ad8c550226033c26386fd01e616e40c38eb50466215401c80ab181620d47f2832305b60b3c0e680c701ae3ae2119cb7b157e3b4451240cf84160cbc11b80cf0d3608ca11bc3091d6a18fc1744233865e033c13c405f80be2cfc03683cd0e521d6c5028b47124238547e9405f80be08cc153823700da09341558fab079a1cac3608fd118a90aae24d85b908e232746b78ecc849b01b43f681fd00da00a47958113074609341fc863d0b72351a153c3f9203908de03681af046e126c6298dbb178908de0148f2b079e1cac36087b103fa08dc126c1fd02260e8c1fc8c5309f613cc15782ab0ae6008c18985ed057108ce02f806d079a1cac360823318a9017e4c382a700be3ebc126405f87f20e8c0a18c5300be13ec27980ad055e18cc68e42af985211ba153c98707f20e8c34542a1894612dc56042998b7a0cb2032c299185a0cbc150849b029201b41e687290eb60fe46298dff176a3ad42de8065150228bc70a8b848543052403683f918a637fc5da8eb50b7a0a845168a27145e312451542a1879e1ca43ad8029007a380412e8e72853328845bb8e6514f50a464a9893b137238543ad87291f4d09ee1d1835d08d9061e0c383a3002a132479587ff0ea229dc60586f31d3a289213cc06d098a27b412cc03d1cf238d2126c3d30e521d6c4bb892d04971bcc49042378b7235b2119d06915d107e625189b883c7128c37c410180a60f043ba85991bae2eac0bc81012075074615e8bdc835b00d40a940c5835a0f4a05ac037018a02d45198e2e82970e94438814b042507063ba85990782014c03c848505020e520bdc125023e28d20b5c17b07ba29f41bb41539a4e0f040298079047209cc0eb837707be2382010c021159504d61da849d084e04b4081c75b0e46025c23d821b1f2101be1da806e81271d6c04940e985be0de41d2803701121dd40298c5100f203a2010c02111f101ee029807b07823d1c07bcee30782014c0b540df8b32014c04d8e3b14e238e40f140af8072232c1398275074602bc07b409382be024c12540cf841618fc2dc823305d5001e03883b3172a001c795409381be37a202fc0391d8e0cfc6a080ce80432b3c222805f012601e41e0802110e20e9401b82df192e08242cc877501120de4128824f0206023c09a40e999ee04040748026826b070456640a58eea0f04029807903f10086567805f0126008409a80931cce08dc052800f146a01d421484ab0eea395c5ca87310f4a1d8c2448724814b12ac0298d3b04d20cac3ba815507822eac7338039046e01e41d98153014a00a46ed8d7e814b25a44a980a51ba9054e22283a30416154c1b2817b055a0f9421282e502263812084c0390782014c03c83a31dc604243ba8153031209dc31a802707be07441bb410982121dd209ac093046e161c09a41f982a6084209ac3c100a62eac3ba807900720bf401381090422038c0fc4109826a0422122c2e5052206f211bce3914e211142c38e3b0b32014c04d81e384e609d41e0805300f205041348bdf015e032c713837706ae0de46d9859b1dcd02be01c83df0812009c2e981c2804302bc00785450766161c222877502aa00846ea872b0e521b040f18113129204260bc83c100a61c5c03d810903f3389c1bb837909fd078e0aa844518aa316c4af8a3518223dea010c587088a29c40108e630e62)))) (q (q (ReplayFast.packedGroup 6 0x4fc7df8050812f044c13e406f812e01bc00f800913fe03a40058bc3027e03e457e802b06a60ed47db8797043600a207cc3b500561c7438d872d1c3630ea037cad1001203e40378a0681f300243738ad081d300ac06cce55153502be1da83b31445007e004801f015e002c7ec40d1878e08c402980d9175902be4c3809781ea002200fc097003e00240688ad101d201bc057876b154503de1a6809a815f02bc03781650b6e00ac1a680f7023632246db8dd105962b0c5649001033503de037816518ce00ac6448d7e81d303a456840af869a02ba074c06f169d035e48985a481a3025c004802b130e035c037896b01a200ac06fc2e304f9035e0048097130e00ac71c80d1960636f204bc01f0012025c0688b410dce035c3b5829281af00ac767806d1af2079c4e740d1812e0024015874320c1027e73189ba812f0ecc00f800900560d1c04b807100ba367477e84e109ce1cac5628b6f0d8236dc568812707d61124381854d040e1c1c37540978012261c037c3b31d9d00a601e80971b1a00f40158301012e008620c8d3f0d99007e004801f044a00ac01089b300520e0c5818e3912d60b8c69e4029844a3b3c4d94021844a00ac1a383b30a8a003c6ce87291b7a258c71c8e3b135a1f8c4a6401f801208943a1802b20c20024112874300560d1c2a28d9d12ea24b47878b6f0e5601cc0f280d50e06111c2b34009801224240048b170012007c014809f004100a600f8009004200a44628ae2805303e4572401f803e00240378021001603444cd8a3d0f6200a4360839316c103464c082b30f621b043958029079a0ec457040298efa002c06b401f804201bc00480290782014c00f80790d1e0fe46298ae309f613cc2b78c29196e04dc0a180d1080a0842014cc2d014a035a00fc029185a156c2df801f15ca367415e8ae080530f0403c84310b3236a40e3859b03ee156c2df82b3042a13f44438895112625bc28e80291d222d9206bc053078201e42188da90b32166c1bb83f918a6134c06b877480df01bc5df8020813f002c107406f801201bc4fc800b12de00a41da906e80df00244fc809f004200240378b1b1bce1ca43ad8be51c2a05545e68a52813f00244fc80090042027c4c040cd86f22062010c02100122c6205ac6f50702033471340a580f205441e083a1086236a46b7815c8013002447c408f89362faa004c0090042023c07b8e7f177e32045f78a9b13fe1d3452c408f8012037c01080f7177e0b7c1bc8c790b3221c4128877505aa093c10480e9192e0e9411583c100a601dc640808f014a05fc05a81c1109e20c44308e0d106e20a4555826681f3314c6c784df03fa2da206fc0090042037c07bcbbf1661038601a8c7681bf037c5df89ed01c200f407b8ce715f103de77481f515f9038601b83a51dd22f0c55d89db051e3b140fa8a3502261bf455b8df307a5037e06f80e101ee314c6c784df03fa2da4503803d19ce2c1a07bc0370f8a314c6c784df03fa2da454840e181be01b464086fd07921ca43ad8a8b13da3b4457c40df806e0ef43248c8115362bfc6ce87290eb60ecc4f6816917ca031e7a48a4880ff039c25b86dc80bf0e2452f4009801239fc03f805f018e085a03fc0c713fa002402f80c7047e00a441981fd17120cbc03f40c780be002401089e501be031c070800b02c503861da826d0052161c07084111bc61fb438a8c591ce61cac394820501ca0774360875b18aa2f9417b82270dde1b64089812902c22a5c54e8bf90f6503860148e55153d031e06389fe81bf2b445fe80df13ca00a42c383b50822378c62c8e730e520a240ee875b01c22f9206fc26d14060ed40148b4501be128c14f40df9bce2d1202fc0210012261473f898701be24bc1da83cd0e521d6c5f28155179a0ed402f40df930e2ff40d383cd0e521d6c4c480df1c2a24ba06fc1af1289033e49c817d12a239444db400980122b3a066c3a7078201e4218839f0aa2166c5d68d03021102be71c809b8702026a056c3c100a601e407c84030a56389a04dca71121a389c13a8273195901ee261833b0b76014c71c8a71013617ec30e4065807a0ecc0148d9d18b21ca4072875b19d606d2004c0090042019403d8c2d01be03340578167015902be01480af02920a841e5872b0d82315408983c100a600e41fc8c5303f6033c1bb8bb91759033e01c83f903f6336c0678376815f05241e0805300f229c42cc877504ea0cd405783770b4a166c6d98da90b9e04f407b41498766313a07bc1fd122605247048459048903364c6816701be02b61e0805300f200e41fc8c531e1a13ec2798cb7015a009c07b80cc82cf0f0403c816714e105f625189b682cf0e8401c83f918a6050c07888ed2006347206fcc2d078201e42188da902ce0f0403c843101be36a20b3cd6f06c90426218810882bb154421883c100a601e42cc87750b360ddc084c403091232dc321846681e716ec25e83270cc101ee0328c2d01e6042403d8ad88213156c1e0807914e21dd413a80af15b23f3439240f3878201e42188da90ab6037e27e8c5281af10c41d0848908ce17a462940cf98a6059c17e40af87ba135a03dc00f150501960328975019e02bc59f8f5d0dfa0f2c39586c118aa042403d8838815f29c471d80cf0782014c03c80af167d033e4ba83c100f22bf41d18553168238e401483b31516) (q (ReplayFast.packedGroup 6 0x2c581819100560d341c084b7121a389c1e5872b0e360d4c26f8c9d0eea0a0c0718277060e0622020c34d0b6e046c4c8800b160600ac31e84b707961cac399871b0dc20d441a983e509be18440f481131829009600c800b004a014407b8aa3001600640128051008203dc1a684cb0702389c54983a717a21dd439583dd11d10106005834d0b720104027405180160d342db811b00a2019455285b7005629c479f81ef03fa22e4701828507ca1b0c24d871d1966017a032c3b307622e1a02fc3c1074e01e47aa8571194e0e7c286845b052e14ea028c5b7001601ec027c03f07660ec4561403f8c7a065c24d8320804b0064012803e8083002c04d403f80160d3404d8958804b00641a685b702362644005807b12b5006600c834d016a02b42db8d0d007e1d9c056800b074e01e41e28431073e15442a98d030e160a2c2ea81fd0ae2338c7aa811309360a141d98b2d050a0ecc70186c50dbe00945a8403f80160e9c03c83c508620e7c2a885531a063334385828b0baa15c46718f550226126c4c1898f07660f2c39986e11322009618b8bfa80330d3471c80b5015a16dc4ad83a700f20f14218839f0016340c385828b03fa15c47aa849b050a0ecc551400f8012004c00b8019004a003c01f8b471ea6387c254872d032a1c9c56a834d0702389c0738c190802147c210403f931a2d1c70f872b0d8236dc0908b2b02260ec4254828505de39fc01f81d1169d00fe0fe8a4d086e2f346928179171a2c4c2dd82e0801f39fc0078225131d0096012834d00822a0a012c025007e2a0c0158e7f14e2050c0788149066a06f406b849b04d20a1470881fd08b900fe4dc89691cfe01ec2cc89bf1382086c01f40419cfe026a01fc04f1b91009611283c1068e2a0c73f865114e2050c0788b03131e0cd42a281bd09360f2439489890fc6250a00fc3471b3a151439489771ea2250a00cc013002e3cf400c801f131a009473f8b4e804b0ecc02f401f8012005c00c8053078a02441a68225001e263c11880d103062eb437a8979068a055428a80a304fe002401583530e421af438f86df069a12dc0738f17070206a4020803f0452225a00cc017001238e4550822512b1005e0098bbf0026002400c80171fb2002c036801f004a014403289e11c3e12a439582850d8207f46db88f50242191c50b40659fb20144005806d074e00ac77e8d9d09be1cac3988ac516de1b043a081fd07ca36dc6dc88f50c8e019405082ef02421a2c4e540a193c6275c32a82cc811b274409089e880df0e04265883e80cb12a47104051801601b44ee8a291b3a1cac56286c103fa36dc47a81210053191c593402592822f940aa8025179a092a012c7151539007e7ec800b00da007c56283cd03fa1cac36088f51b6e27bc7ec86470c46017428c800b00da00a41a68381004a28c450b82c7039500960898fd9001601b40148ab90c8e07f44fb89e90caa08ba00fc05d003e39947ec800b00da25045f28155121614641a68381004a385c52740298b7203aa012c83303fa1464005802b068e3bf46ce80250e561ca464184c311ea147c55c85e1116611dc2c48db0803f017400f8fd8804b20cc0fe83a71b3a1cac47a88e908b6019200fc51900160d341c08b49106607f428c802b1dfa367426f872b190636e447a851f0bc2211200bc92f0032005c01e898919ce256a00bc0190026002400b803d034e00ac1e68b6f0e520f943ad89891946412200bc0090026006400b81a7005600945ea80cf1f46007a00bc019034e004c004801700260024028806f0a1e16c41df802b0052007c10d81550f2e30742cf839d0732194c2ec810d02863014046846f0936188c70c8d7d0e561cc4394871b0e821d6c1a882a308361a0a046c143180a11a2037c5b109860cec53583bf0052086c3cb8c1d073a0e640a18c05188901464dd81d5003d005e00b8025937207e46b3815502c23e0a00cc013001200ac00c8fd900ba002c3b3802500a201bc4f08a3109762f7479c872b07ca1b0480e8e2b139d01be28c83a708620d341d98d9d158a1cac0fe88e911ea0e0457d87990ad60ef423040518ece0e9c0058431097e23a43958286804b055c1da8fd9074e10c425f88e91bbd00664978019001200860158e5512b500660098009097e006200fc3b51ace0bb40108be48033050c1da802b1a162dbc07283e50832032c729831f1acd005e1d98d9d0e521d6c0158bd5007a320c6858da517ca034c144822304421bfa00acb3f00162d02009c06f1cfe005c00f806f001234a400a802b002605246de4015967a166411583c100a62eac3ba8025002601dc1a680a102f230bc59f83ab041a0234082839f002a0a0c37a401580a216dc19b828d002a132400c8022804b334459f4013804a004c59e80531e8600ac6948a3f04f901462db8ed2804b34a459f401780de39fc004801f00de005c028834d0142014c1e085991e8e08ac0298035026602ac19f80250685028603b8035012f014c1e087750422038c0c08c8480a3005c00f806f00122b4459e80510056025c38b405180a22984028802b04fa04640bd8aae80a30d1c7dd8a40802f007c59e8009003e01bc0098051002e03840fe80a11cc61cac56680d50c5a318456c40a1964e292c01584290469014600b8347168215146ce8a4910da2be2009cd77002602841168175078a) (ReplayFast.packedGroup 6 0x3c0098009048216645d581ac804f0444009c013001e0024120802100560de42ad82b31031004e5df801305360082009c027006e003c0098008806f003c004802b0ab6013a013c0211c72014c03b83bd001e002401582410ab600dc1d2829b06f20d7c1b0817f06e20dcc26f84f109f2144429485270876184c0e1839f004e187c30c80b9016e177c0fe821305ce3e945d682810d46026c1ed8b431505026e0d08afe80ff003c00482410056156c25a80db0d3501c603e800f001200ac01082030ab609040664051801e002412081cf004100f60ed84ed0a1100d65b98e6316e900ae47c8ad7004200d44628021006a3cb40078009048207dc696802b00ee002c11d8c7910e215d44078805100e044c71785c30ada00f41f2805113fe12ac7cc88090e561a7439c851b08a60d9c78a4051843e2b6201eca03043e2d3201ac02b0016003c0048241047600f469681f7100a34b401a89e4807b3b8c0104035876a00f473880ba805700d4010802b001e0024027c241029500d601580530042003c00480350dae00fe1208a3d042a34b42e64035801e00242cc80210056014c1e0824117562db460483790b7e203c0f08b4a805700ac010800f001209040058053078216645d5803902a500ae01080a515a2002c02983c100f2003c0048241088a05ac04e4021801e2b3a009c9eb11ca2bd2007c00f11f100467d983d2801f003c038801100262efc01f8020802701c4008802b0dce0362008c00f00e2004c01a8d0b076a0f34394875b17ca034c641803d1c021cac0ef81db11e23924015835315ae138c10e803d00e600ac1a38ad304de1ab470a83e9037e029c008403580e20ed468583cd01ca1ca43ad8be502aa00d425f8143036900d60078071009e0ed40158e43079a1ca43ad8be502aa342c07288f11c920f940098241037204fc01a80cb0366021c16c8212809f003c03888f11c9200ac1a985dd07ca23ac1da824100a2004c1a6807f097e1abc04d8c831a160f340ed872909d61d6c5f28155013e1c34027409f8a1e1064426409b807e26fa03fc02b001e01c4475801300fe3bb45be407f80260144015800f00e201fc4788e4906a61774475850f1906342c0ed84eb1082216c29a841b10b901fe7768b7e80c312dc101806080e3003c0098241047a2792028c07100fe0114028407180a2004c120807111b502661d98d5900022dba03fc013122a01c6038800f002600ac1d98b6f07ca367439580d5048208f4472807f01461b2c2128437068e271c7b5407f848240fa038c07f00e20142022c21f195601cc1d983471b3a35647b58fcf0e62000402287631e1e2dbc3c384e909c614241ea8748810b38ac0ac809880ff0ecc009800f11ca090411e892d048208f40158e4313e501c6466802d0766004c83c4065805a36747fe8e908027004c47c4025805a04ea009c025177e004a012c02512d9004e04d80130146003a009c025001601940098071104a26ca038c07100260194012802b00163b3c412896b01be2c0a038c01300ca0094015800b11ce3e744d94013801601945a0807100ca00ac0058ecf0762004c5618b27024a09f2009c00b0056003c012807f00263b2c13e817b023229ba009c013155d01fe4d1896b0eea12c4092815518061b7c06f872f013d01c6032802500fe00ac038407f804a002c66889b280e3334400589a31b7a09f4581811f1af22552032c02b00bf0ecc82f405b928642344ba403f8156016a012c00f00160284012803f015a00fc015800b0ab61ec4360872b14fe017c1498e1f14521d9c5ee8a3080bf00ac53f88b907ca00fc1d3800b1f361d4c514403f805636744728e910e5607f40ff88f50c8e27ea012c00f00e20f04050824100160094541803f16920ec4254805e804b003c03281fd00e20284120800b069a00945a483b1079a1cac47a864720e5019600787b10d821cac45c83e500e2014c1e080a1074e090400580650b320f4c24d807f0c8e3bfc0428d270862084203fcac5076233043ba8155001602d45938ac3024201fa05ac76716a1019600787b10d821cac361819511720f9465f84df00e20284120800b069a009456283d3076212d420c80651856237c5c040a1801e0284051809a815b281c055c3b51bc6320c39482431fa9028e1d988e5005636f44ff40a180e2026e2ad80f5002901c60078599043600ac1a683b31b3a3fcc5b7872b0e621cb43b186b1032a01c428c81e118561bd4282852280e31774038855b068e0fa42a587030b22163c30684cf0e9501ee21b813718c50106020839e80df36240aa8d6a80a3003c47c40258da20094350400f801e2b2a027c1eb15f501060a68fed1b1d00fe0058431074e0f1403c839f0aa21dd40298a7d1a0604241bb402588620e9c1e28079073e15442a9800b0b32100c1868cbd0cce302411c8ccd03ae179460f86f50b6a14ea00cc03502663a34043838d0215004e765817b04f9003e0098bbf001d005e7db8568801f005c0098009001e009400c800b0782010401f80512072013c02fc3a700160a141e581fd0e5623d436086471b6e38ac09082ba80a301440e8824917ba2c9c395820b1dc901460158e8f0d821c6c6db835106a6044c09083e509be0a74597403f801616e401f83b3009f0ec45a44041804a064400c834d0082013c820806e809f006401280410b72))) (q (q (ReplayFast.packedGroup 6 0x16a00dc031003500ae5df802b00a600cc11e8039001236ac4bc804e805700ac4ad4053977e002401c802b006636ac4bc805192b20024031804f925a00de1da8f0f079a000401b872880732efc01c404b80062a62024c04513a100f610f8fce807300e44be8033047a25bc022892c8073002401e8039005e352201cc97d0012018c3a1803d005600e40f883bd06fa098c3a284010806101c28285110a1a18dc07980310192247c07289590a8a3674398872d0e6624b44bf89430ec61c9c37084b702b216342108677035100e600480630e8600ac01f89791e1e367400087290072256201fc003159d00f65df800900c61d0c026802b0066256401e837d03e200c4064806b01ca0f343998971125a250c37084b7022e1c4201ec9590e8625e41e68f0f0e52000401cc92d006f1d6c04a8d5f209500ce00189728057002400190670085009e004801381822a52001c0030012004c02b401b865e3aec0a080ef02ee006c0b8401584320052009c0130012000c6d58ad48027004c004806313c9004e0098009000601341df877f19322a0c00ec6d30075004e0048003001614640098ad08037007402440158b660cec32e84c10d51000e0048d130005004e1d08eeb1c960e5c63f40079c160afa001c015000600ac0038036800700ac0018015167e00540158003154200ac0018015169e001c004801b002a004c1d98a3d1d2d004e009801581f60022009c02b0012006c001898c800f00ac00a8a9b000e00540048063002601b4013803317b60022019cb3b02be387c00487b502420454592803914b1009e00a802b00062cfa003c007002b004c0158003002a009c551800900c600cc7a783e5140e1cfc5a44033824601341bd8a2d17061cfc1f28ebf0716091c1b84027802a004c0158027006600247a783e5153a1d7408e8127146a2a5c01cc2a5187900ce013802b00062a82013c0150012018c00980271e9e0f9401981230eba27ba019c0091e9e0f9439f8ad2804f002403180130056000c502800900c601b46ae872901262d1a00ac00900c6004c03680390056000c1bd8059002a26ec46c896b137e3d3c1d183e50c1e13cc6c58de70f1e1d744aa8125054a268a00ac009007200ac4ad8013001200e4015800301f6002403189b91276024c09640138056000c0138015004e00ac551802b0006009c019800906f601341de837108061dfc091803d07463d2c30785531de61e0c00987b8807b00ac0018027162100ce1de80090072018c02c874311b225ac4df826507de3b7c3c78954804f00ac0138a9b004e001c004837b009a0ef41b88403080e1dfc031802b0006031459f826507463d2c1f7860f0aa63bcc5db878304ee004c0c289ff0f6e2962013c027006600241bd804d077a0dc4201877f0056000c54782651e9e0e8c7a583ef0c1e154c51a8ef3023a1e0c05f87b88067009c1d984b1024600241bd804d077a0dc4201877f00c600ac00183cf1d2e1cac39981fd0e721b840198ef309a21e0c07281ab062200fc73a8bb904b63b64250803d1e9e3d2c6768daf01863a6c303818b01b900fe00484f7019200f64f986d3149900ce1de837b009a00cc3078e5d07460f9466f8a4d01920632013c009007200ac4ad802b001200e401083bd00060ecc00483cf0e561ce44c682651e9e0fbc013402b99320022001c00315a1001e0048039130d000e003802b154600f40018b48807b002401c898e8057001c0158a8300062b4a01cc37b172601a4719402b950600ac003806d1aba1ca42588039007a07f44388989012624ba01ec009009a0dec01983db09be183c1c583910efe05cc1b84039825e0022003cad915a22a0c01c8009009a0ef43bf81230962001c214803b89b2128452040398766151400483bd0efe141400d80211cae1cc43b1858d0b1e0be402684d90942395c39587390582251403a816c806f002409785bf025619bc025402b9b960022010c4ab0041009e1f28cdf1289008625b896280370dec02683bd0efe01dc5c98e331de61e0c0e980b2801f003c6f34013807202fc1af400d82320032007c7310e521d8c3ad836e8013002447c400d8766151403a80fd02b6316a004c00d001e0024009802b0ab600fa009c0130042003c00481e1001a09040fb801a8027003c00482410056156c0a28a8300260086006800f166a00ac0078009001a156c6968241028a00347148a9e8027003c7988008801b004c010800d00aa00ac0078009002601c40138051034e003403f83cf0e56035439480210ab6143c1df86d7178e0bd401d840118de155c26f8977125a040c09a83871cee1592006c021185a01c40098027006e25dc4be89750056009c038800f001200344964037801e002412081c70041009e0108c2d06f238cc00982f50026009c1bc803715b200f4251800f001211d44f6403d9c660f945c984df00561274087403780da003c00483cd0e521d6c5838c7513dd009e0078009048200ac2ad8013006e009c0768053087200f402783a900ee00ac7098bf1028e07f40b783dd081210ac62583d70c46150c27a808f0acd013e2658401001e2a240078bed096e039c394872d0e461c9c578841f07620f947b48d93148d00f60078009048200ac2ad8013006e009c07684c500fe39a42878519109a213c29885350a6e212c42888090bae00f201bc3c100a6) (ReplayFast.packedGroup 6 0x2bfc00a8013003300fc00783b5005a000400584b71f8e3ce47878f2b03fa0f9426f81130242337457640158012000469082ff00270024007801300220ed401f802d1b3601340c88091000212dc79c805d1e423c3c1f285190226048408a84df00622ba4524834308d63a1c58084cd0bce3a72009c03f002200b40078191076a005425b83cf1d563cac39581fd02420454360871b0032132c0094019822a04841de81fd00020e9c033864700f6291200ac0010b7218f425b83cf017a1caa009c001074e019c6268647086e2912008c00900220002007ca83001e004c1da80010016005400c82c9002d00660008de30e561b041da8017005a2dbc7878db71c060f9426f811303fa3d8c66e801a802f000c0e48000802b004c1da8091002a006401f801d002e131476e8b011d3a21bc01040178006002402180010b720cec00b8836803b000c004805d0085005e01683b50002005c77e82851e56137c163846b1dba2ba200cc019076a00b400180090086000477e8d9d16de3c8453f84df0e560f9408981fd11ea0a7400dc00901de09ac010401980020e9c00180090086002c5788ad50946379c39887290e5a1d04391872700322bdc32a85f71b9e1a0c3438a470c460c4421b81311e0a11bc1f28ec908462194072848d036500662dc839a802b004c01f8009009a3c8408980030012010c01880ef0029005e01683b500023bf453f8b6f1e42137c163844d08d62ba2009ca83001200040018043002334844b6400f8a7e0022006c0770081001617f800195ae003c000800500c200fa000c005007e003400488d300022742006c00300121c3c0214001800a0ed40078483000a003c1da8203001a3a5c25b8009048203041da8003079e068c395872900021b043ad809502aa2cc45e68490801f2b2c0028fd9007d00160088017000a003c00488d313c9003e00483030035001e2178afe800b001400c8017000e003c80f8008801f118c56540078012005c6d5801901822a4400480170032001400380910182012400480190025001e0048dab076a001c25483cf0122000c0048dab02be1ca43ad90071bd1001e1da80090182000c553800f156900160028019002e00240038dab15c2011458340198012004440680168023002401988d3125a001400b801112ee007c00c84631301006600480c112b10046004803311a624bc00c8011002e0024002803311a601cc2548191068e007c2a28b951de2339c21289750002007200fc0091b5625f200ec0091e7203fc00f401992b6002400b81f103e5005e002803f003a2b5456980170012234c00c843313c9006600c805700a5006600480c113a20ec400480c117aa0f3400087290eb60fda00bcad5009e005c015800911a62efc00c803702f609c201bc00900b22a2c21988fe802f005c59e8b26802f00ac5df801715f100ae56a84e5001200bc7368003068a04fc0708021159a03bc0f682550366095c84288a7033a21fc15a88a08043097c004401d801200fc4698005003a0904060897715aa24b42198958803b00fc4bc800911a600140d3801d03c6381c1a783ed12e90076008803f001225e4469801d0182257401b8930803b00fc4bc800911a600140d380510012128c1e4872b0e621c6c358834f15aa0f9461b80ef0286076457585250bee25fa008c00512ed003600482410095001e0018b32800b00140158011000e08f40068021077a00241be804d06e636ac1a38003003a27d415880c9205d007600e800880430084002802b0022001c11e8009009a0ef46d5837d06e602bc28289ff079a1cc43b18341168100860068005005600440038b19001236ac1a38ae5056200240648a42801b00140158011000e08f400480c1009a0ef46d5837d06e61414013800d0956274c1de800906fa01341b985051b560ed41e787310ec60d04548400d801203044ed803d1579001e0048055000e0c0c01940078012030425584730006016c0038021009a0ef46d5837d06e61414034843f0766080472b872900060024691800d139901a600183b5079e1cc43b1834116710086001800913b201341de8dab06fa0ed41b98ab5079e141401040078012000c49983b51b563f841e780071351016e00484ab000601341de8dab06fa0dcc5ac85051cae1cc43b185da80ab00240608003134a2d4c3c9804d077a36ac1be830306e62dcc50c85051cae008678e83408023001401f802b004208f402a8ad5047a015c258801080af0024060808b13a101560298fb713da12dc5f683b5033e1ca4000875b012a357c063405380120304545402180120304010897507a61cac0408ad480970304025401b800627f2002c009000a00bc67a803f000a00ac00d8ad1002e013e59e8acc802f00240178017010e3cdc089862d1f6e0024031804f13a2423c51a40178c5a07f456a80170eb21c74802404f8962115a00dc0050036002201cc3bd009a05c40dd8497064a101c3bb401b809a00bc077813f002b05c4649400580660054015801b12ea0024031892d12b200140648942803700cc00a802b12f200844ba801b1176386200dc00900c6000c50e83ed00350056019802b002a013c0048dab0071006e272834f0e3a1cb41e683d3076a1e2a00ac0090036000c0198979068a00ac4c38039002a19343138858809f006c00440398012018c3a189711af2)) (q (ReplayFast.packedGroup 5 0x7c009803f00020084012802900c90086001800906fa0044486850d0026389c1e0803f00f200042018cb70c86019200fc0090022018c56540158012004403180148037004c016805e803300041d380030b6a18f425e84ef0cc20b746a6400380060984000400f8012018c06080790002002c007897c800f2efc4ce40038766000c01f8013005a005c0038d9b15a1005e0048241002b03045414007807e004c01680030012090406083b31b3a3a447878b6f0e5607f40038a828027000c004824101820004005801100f2003c4b64011800a2792007c0b1005e0eac04b81010111001e26f83e5000d000e565800f0022000c000800900c6348400289ed0ed624b2008c00f000600240008d21000a018c0c883b3096e395c395871b125a00b47e382951c7a3cac0fe83e509be354c046400380060024031800513f9003e013800d001e00240008d21000a018c1d980111dba27b2008c0051259003e00780050012018c4e9400f802200b4004800101de050c009820b0c8e003c24f4013801200c407780210002004401681ed0286005465c90850152004c00b849b1cae1cac38d8c3912060f9400d4017828603bc0318c3f036a0c940c74015897e10c401c401380020024077814315d6018c002800304ae095480680831411003e24d844b120500360048005000640ca003c6c11b6e044c0c8800111ea0aa466e863d1c8e40f483a4005801e003400c800503221bf40098015000e005c000800b15fe3e3c58340178002002c001800916e626a45ba80350da600bc0af873314ea1b8409c8e6b16cd001600280078032003400783b50002002c00b802d1b362bfa002c00d002e001400c800d001e00040058aff00de001a00cc01f001a006200fc00d003b00040058bbf12f9005e0068016802b0b0c000400d802a0ed4007801d005a366c006801315be087c0428463202638fc0aa8794803b00540068013001e000c5778add043e125200ac00f007e0ed40c8800d003a1bf41e787290eb600542318ba120ee2be200ac00f007e0ed40c8800d003a1bf41e7872900262b7c0498014803b11cc01f800d002a3e3404c40158026003c56f896f0da635ac521815520690036009800f0322003401f83b50012007400f837d096e005200fc02d0002367477e85a50e56137c0fe86c111ea0aa46db863d0c8e15ac0908022803b0ed4009803f001a0244000800b001200741be823b0cae2b2a00ec02d00fa000456a8d9d0b4a1d9c39581fd03d623d432385e1188e041a00ad04300010036009800f001a2b2c2318ad2801b00041d38431077a00344b64013807e005401683b5001e366c00980010016) (ReplayFast.packedGroup 3 0x5002a00fc0168f890002002c001801316810016009800f0021000e00880050012000c1be803108bd0016001800906fa004448685110a1a389c1e08007007e004c000800b000a011c03c800d0862100c65b80170d2a338c67f8113029e2eb46db831920e6086c37b401780220014003800300120df44868e270806101c288807d04820062006c0170009001e009801c800b003400080130016001458f80030a3232ec0044005802600040058009000a018c003400580260014000800b001224f46908a10802700fc00d8013002a00fc016801f17660024008804700060df401d890c803f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24519 : (runProg 6 (evenMask 217) (s24519,get4 s24519 0) p24519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3935 := (m.poolC true [35] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 49] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 49] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 50] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h36 h38 h44 h56 h72 h74 h82 h85 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6349 u18 18) u21 21) u82 82) u85 85)
  have u89 := (R (R (R (R Z6350 u18 18) u21 21) u82 82) u85 85)
  have u59 := (R (R (R (R Z6351 u18 18) u21 21) u82 82) u85 85)
  have u123 := (R (R (R (R Z6352 u18 18) u21 21) u82 82) u85 85)
  have u40 := (R (R (R (R (R Z7493 u18 18) u21 21) u82 82) u85 85) u104 104)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s24519 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4780 u8 8) u56 56) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1110,(R (R Z7102 u21 21) u85 85),Z1110,Z1110⟩,Z2170,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z5187 u56 56),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z1395 27),Z7396,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2407,Z3283⟩,⟨⟨Z645,(R (R Z6801 u18 18) u82 82),Z645,Z645⟩,⟨(R u91 Z1585 91),(R (R Z7556 u18 18) u82 82),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2591 u82 82),Z3572⟩,⟨⟨Z768,(R (R Z6959 u21 21) u85 85),Z768,Z768⟩,⟨(R (R Z1870 u104 104) u108 108),Z7844,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2803,Z3883⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,Z7160,Z1167,Z1167⟩,(R u44 (R Z2248 u36 36) 44),Z3155⟩,⟨⟨(R Z350 u72 72),(R Z5694 u56 56),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1470 u25 25),(R (R Z7420 u21 21) u85 85),(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2439,Z3310⟩,⟨⟨Z685,Z6834,Z685,Z685⟩,⟨Z1632,(R (R Z7577 u21 21) u85 85),Z1632,Z1632⟩,(R (R Z2670 u36 36) u56 56),Z3641⟩,⟨⟨Z793,Z6986,Z793,Z793⟩,(R u101 Z1936 101),Z2855,(R (R Z4019 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,(R (R (R (R Z7307 u18 18) u21 21) u82 82) u85 85),Z1201,Z1201⟩,(R u101 Z2322 101),Z3200⟩,⟨⟨(R u74 Z500 74),(R Z5848 u56 56),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1510,Z7480,Z1510,Z1510⟩,Z2471,Z3373⟩,⟨⟨(R u74 Z709 74),Z6917,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1656,(R (R Z7621 u21 21) u85 85),Z1656,Z1656⟩,Z2699,Z3750⟩,⟨⟨(R u65 Z872 65),Z7035,(R u65 Z872 65),(R u65 Z872 65)⟩,(R u101 (R u99 Z1997 99) 101),(R Z2909 u104 104),Z4526⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R (R Z4899 u8 8) u56 56) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1252 u72 72),(R (R Z7330 u21 21) u85 85),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2369,Z3247⟩,⟨⟨(R u91 Z555 91),Z6743,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1544,(R (R Z7507 u18 18) u82 82),Z1544,Z1544⟩,Z2544,Z3475⟩,⟨⟨Z739,Z6936,Z739,Z739⟩,⟨(R Z1761 u97 97),Z7679,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2771,Z3823⟩,⟨⟨Z1008,Z7080,Z1008,Z1008⟩,(R u121 Z2109 121),(R u121 Z2973 121),(R Z4659 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4792 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1135,(R (R Z7106 u21 21) u85 85),Z1135,Z1135⟩,(R (R Z2219 u108 108) u123 123),(R u57 Z3106 57)⟩,⟨⟨(R Z295 u72 72),(R Z5399 u56 56),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u27 Z1402 27),(R (R Z7401 u18 18) u82 82),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2415,(R Z3290 u56 56)⟩,⟨⟨Z665,(R (R Z6806 u21 21) u85 85),Z665,Z665⟩,⟨(R u91 Z1592 91),(R (R Z7560 u18 18) u82 82),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z2618 u35 35) u59 59),Z3591⟩,⟨⟨Z773,(R (R Z6966 u21 21) u85 85),Z773,Z773⟩,⟨(R (R u37 Z1888 37) u38 38),Z7852,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2821,(R Z3935 u36 36)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1173,Z7165,Z1173,Z1173⟩,(R u37 Z2285 37),Z3174⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5747 u56 56),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1495 u85 85) u89 89),Z7431,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u40 Z2444 40),Z3315⟩,⟨⟨(R Z694 u10 10),Z6846,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1642,(R (R Z7584 u21 21) u85 85),Z1642,Z1642⟩,Z2675,Z3689⟩,⟨⟨(R Z802 u8 8),Z6999,(R Z802 u8 8),(R Z802 u8 8)⟩,(R u101 Z1940 101),Z2886,(R (R (R Z4034 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z7314 u18 18) u82 82),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2336,Z3206⟩,⟨⟨(R u74 Z507 74),(R Z5871 u56 56),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1517,Z7488,Z1517,Z1517⟩,(R Z2485 u104 104),Z3380⟩,⟨⟨Z713,Z6921,Z713,Z713⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7625 u21 21) u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u37 Z2708 37),Z3776⟩,⟨⟨(R u91 Z964 91),Z7056,(R u91 Z964 91),(R u91 Z964 91)⟩,(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R u121 Z2931 121),Z4546⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5022,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u74 Z1345 74),Z7340,(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2377,(R Z3260 u123 123)⟩,⟨⟨(R u74 Z592 74),(R (R Z6766 u21 21) u85 85),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1550,(R (R Z7516 u18 18) u82 82),Z1550,Z1550⟩,Z2558,Z3527⟩,⟨⟨Z752,Z6943,Z752,Z752⟩,⟨(R u99 Z1799 99),Z7720,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R (R Z2779 u38 38) u56 56),Z3837⟩,⟨⟨Z1022,(R (R Z7084 u18 18) u82 82),Z1022,Z1022⟩,(R u44 Z2119 44),(R u121 Z2977 121),Z4722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4796 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z7116,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u44 Z2229 44),(R u121 Z3132 121)⟩,⟨⟨Z300,(R Z5472 u36 36),Z300,Z300⟩,⟨(R u91 Z1423 91),(R (R Z7409 u18 18) u82 82),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2421,Z3294⟩,⟨⟨Z670,(R (R Z6813 u21 21) u85 85),Z670,Z670⟩,⟨Z1606,(R (R Z7564 u18 18) u82 82),Z1606,Z1606⟩,(R u99 Z2630 99),Z3615⟩,⟨⟨Z777,(R (R Z6970 u21 21) u85 85),Z777,Z777⟩,(R u101 Z1893 101),(R Z2830 u56 56),(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1184,Z7172,Z1184,Z1184⟩,(R u101 Z2304 101),Z3186⟩,⟨⟨(R u74 Z486 74),(R (R Z5785 u36 36) u56 56),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1501,Z7447,Z1501,Z1501⟩,(R u40 Z2450 40),Z3326⟩,⟨⟨Z701,Z6889,Z701,Z701⟩,⟨Z1647,(R (R Z7591 u21 21) u85 85),Z1647,Z1647⟩,Z2685,Z3694⟩,⟨⟨Z819,Z7024,Z819,Z819⟩,(R u40 (R u37 Z1960 37) 40),Z2892,(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4886 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1231,(R (R Z7319 u18 18) u82 82),Z1231,Z1231⟩,(R Z2350 u38 38),Z3210⟩,⟨⟨(R u74 Z511 74),Z6719,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1531,(R (R (R (R Z7495 u18 18) u21 21) u82 82) u85 85),Z1531,Z1531⟩,(R u121 Z2516 121),Z3403⟩,⟨⟨Z717,Z6928,Z717,Z717⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7632 u21 21) u85 85),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u101 Z2732 101),Z3789⟩,⟨⟨(R u91 Z973 91),(R (R Z7068 u18 18) u82 82),(R u91 Z973 91),(R u91 Z973 91)⟩,(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56),(R u121 Z2940 121),(R Z4561 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5039,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1379 91),Z7356,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2381,Z3265⟩,⟨⟨(R u74 Z603 74),(R (R Z6779 u18 18) u82 82),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1558 27),(R (R Z7526 u18 18) u82 82),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2570,Z3539⟩,⟨⟨Z757,(R (R Z6948 u18 18) u82 82),Z757,Z757⟩,⟨(R u99 (R Z1813 u97 97) 99),Z7754,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,Z2788,Z3861⟩,⟨⟨Z1034,(R (R Z7091 u18 18) u82 82),Z1034,Z1034⟩,Z2148,(R u121 Z2981 121),(R (R Z4751 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z7131,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,(R u44 Z2236 44),(R u121 Z3142 121)⟩,⟨⟨(R Z324 u8 8),(R Z5568 u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1428 91),(R (R Z7413 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2432,Z3304⟩,⟨⟨Z675,Z6823,Z675,Z675⟩,⟨Z1626,(R (R Z7572 u21 21) u85 85),Z1626,Z1626⟩,Z2647,Z3632⟩,⟨⟨Z783,Z6978,Z783,Z783⟩,(R u101 Z1901 101),Z2841,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4856 u8 8) u72 72),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1196 u85 85),Z7297,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u101 Z2313 101),Z3195⟩,⟨⟨(R u74 Z495 74),Z5799,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1505,Z7475,Z1505,Z1505⟩,(R u44 Z2454 44),Z3352⟩,⟨⟨Z705,Z6897,Z705,Z705⟩,⟨Z1651,(R (R Z7595 u21 21) u85 85),Z1651,Z1651⟩,Z2693,Z3743⟩,⟨⟨(R Z827 u72 72),Z7028,(R Z827 u72 72),(R Z827 u72 72)⟩,(R u37 Z1973 37),Z2900,(R Z4150 u36 36)⟩⟩,⟨⟨⟨Z141,(R (R Z4892 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1248 u72 72),(R (R Z7326 u21 21) u85 85),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2358,Z3239⟩,⟨⟨(R u91 Z546 91),Z6729,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1537,(R (R (R (R Z7499 u18 18) u21 21) u82 82) u85 85),Z1537,Z1537⟩,(R u121 Z2529 121),Z3452⟩,⟨⟨Z726,(R (R Z6932 u18 18) u82 82),Z726,Z726⟩,⟨Z1752,Z7650,Z1752,Z1752⟩,(R Z2748 u85 85),Z3813⟩,⟨⟨Z989,Z7072,Z989,Z989⟩,(R u121 Z2096 121),(R u57 Z2949 57),(R Z4571 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5134 u56 56),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1388 91),Z7384,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2401,Z3274⟩,⟨⟨Z622,(R (R (R (R Z6793 u18 18) u21 21) u82 82) u85 85),Z622,Z622⟩,⟨(R u27 Z1571 27),(R (R Z7552 u18 18) u82 82),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2581,Z3550⟩,⟨⟨Z761,(R (R Z6955 u18 18) u82 82),Z761,Z761⟩,⟨(R u99 Z1847 99),Z7835,(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2797,Z3879⟩,⟨⟨(R Z1039 u82 82),(R (R Z7095 u21 21) u85 85),(R Z1039 u82 82),(R Z1039 u82 82)⟩,(R u74 Z2161 74),Z3089,(R (R Z4761 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4784 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1111,(R (R Z7103 u21 21) u85 85),Z1111,Z1111⟩,(R u99 Z2207 99),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5261,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u27 Z1399 27),(R (R (R (R Z7398 u18 18) u21 21) u82 82) u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2409,(R Z3285 u56 56)⟩,⟨⟨Z647,(R (R Z6803 u18 18) u82 82),Z647,Z647⟩,⟨(R u91 Z1586 91),(R (R Z7557 u18 18) u82 82),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2593 u82 82),Z3574⟩,⟨⟨Z770,(R (R Z6960 u21 21) u85 85),Z770,Z770⟩,⟨(R u37 Z1879 37),Z7846,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2804,Z3886⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4826 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1168,Z7161,Z1168,Z1168⟩,(R u44 (R Z2249 u36 36) 44),Z3158⟩,⟨⟨Z352,(R Z5716 u36 36),Z352,Z352⟩,⟨Z1476,(R (R Z7421 u21 21) u85 85),Z1476,Z1476⟩,(R u44 (R u40 Z2440 40) 44),Z3311⟩,⟨⟨Z686,Z6836,Z686,Z686⟩,⟨Z1634,(R (R Z7578 u21 21) u85 85),Z1634,Z1634⟩,(R (R Z2672 u36 36) u56 56),Z3661⟩,⟨⟨Z796,Z6990,Z796,Z796⟩,(R u101 Z1937 101),Z2856,(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1202,(R (R Z7308 u18 18) u82 82),Z1202,Z1202⟩,Z2325,Z3201⟩,⟨⟨(R u74 Z501 74),(R Z5849 u56 56),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1511,Z7481,Z1511,Z1511⟩,Z2477,Z3375⟩,⟨⟨(R u74 Z710 74),(R (R Z6918 u18 18) u82 82),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1657,(R (R Z7622 u21 21) u85 85),Z1657,Z1657⟩,Z2700,Z3756⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),Z7036,(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,(R u101 Z1998 101),(R Z2910 u104 104),Z4531⟩⟩,⟨⟨⟨Z183,(R (R (R Z4900 u8 8) u56 56) u72 72),Z183,Z183⟩,⟨(R Z1253 u72 72),Z7333,(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2371,Z3251⟩,⟨⟨(R u91 Z557 91),Z6745,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1545,(R (R Z7509 u18 18) u82 82),Z1545,Z1545⟩,Z2547,Z3483⟩,⟨⟨Z742,Z6940,Z742,Z742⟩,⟨(R Z1762 u97 97),Z7680,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R (R Z2774 u38 38) u56 56),Z3824⟩,⟨⟨Z1009,Z7081,Z1009,Z1009⟩,(R Z2112 u97 97),(R u121 Z2974 121),Z4662⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4793 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1136,Z7108,Z1136,Z1136⟩,(R u44 Z2224 44),(R u57 Z3112 57)⟩,⟨⟨(R Z296 u72 72),Z5401,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u27 Z1403 27),(R (R Z7405 u18 18) u82 82),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2417,Z3291⟩,⟨⟨Z666,(R (R Z6807 u21 21) u85 85),Z666,Z666⟩,⟨(R u91 Z1596 91),(R (R Z7561 u18 18) u82 82),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2621,Z3596⟩,⟨⟨Z774,(R (R Z6967 u21 21) u85 85),Z774,Z774⟩,(R u101 Z1889 101),Z2824,(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4836 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1180,Z7167,Z1180,Z1180⟩,(R u37 Z2290 37),Z3175⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5748 u56 56),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R Z1498 u85 85) u89 89),Z7438,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u44 (R u40 Z2446 40) 44),Z3316⟩,⟨⟨(R u74 Z698 74),Z6873,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1643,(R (R Z7585 u21 21) u85 85),Z1643,Z1643⟩,Z2676,Z3690⟩,⟨⟨(R Z803 u8 8),Z7000,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u101 Z1941 101),Z2887,(R (R (R Z4035 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4883 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z7315 u18 18) u82 82),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2341,Z3207⟩,⟨⟨(R u74 Z508 74),Z6715,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1518,(R (R (R (R Z7489 u18 18) u21 21) u82 82) u85 85),Z1518,Z1518⟩,(R (R Z2486 u104 104) u108 108),Z3382⟩,⟨⟨(R u74 Z714 74),Z6922,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7627 u21 21) u85 85),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u37 Z2712 37),Z3780⟩,⟨⟨(R u91 Z967 91),Z7057,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R u121 Z2932 121),Z4550⟩⟩,⟨⟨⟨Z191,Z5026,Z191,Z191⟩,⟨(R (R Z1355 u82 82) u89 89),Z7347,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,Z2378,(R Z3262 u123 123)⟩,⟨⟨(R u74 Z593 74),Z6768,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1552,(R (R Z7519 u18 18) u82 82),Z1552,Z1552⟩,(R Z2563 u18 18),Z3530⟩,⟨⟨Z753,Z6944,Z753,Z753⟩,⟨(R u99 Z1800 99),Z7721,(R u99 Z1800 99),(R u99 Z1800 99)⟩,Z2781,Z3839⟩,⟨⟨Z1025,(R (R Z7085 u18 18) u82 82),Z1025,Z1025⟩,Z2122,(R u121 Z2978 121),Z4726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4800 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z7122,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u44 Z2230 44),(R u121 Z3136 121)⟩,⟨⟨(R Z321 u8 8),(R Z5495 u56 56),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1424 91),(R (R Z7410 u18 18) u82 82),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2427,Z3298⟩,⟨⟨Z671,(R (R Z6814 u21 21) u85 85),Z671,Z671⟩,⟨Z1620,(R (R Z7565 u18 18) u82 82),Z1620,Z1620⟩,(R u99 Z2632 99),Z3616⟩,⟨⟨Z778,Z6972,Z778,Z778⟩,(R u101 Z1895 101),(R Z2831 u56 56),(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4847 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1193,(R (R Z7293 u18 18) u82 82),Z1193,Z1193⟩,(R u101 Z2307 101),Z3192⟩,⟨⟨(R u74 Z489 74),(R Z5787 u36 36),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1502,Z7448,Z1502,Z1502⟩,Z2451,Z3339⟩,⟨⟨(R u74 Z702 74),Z6891,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1648,(R (R Z7592 u21 21) u85 85),Z1648,Z1648⟩,Z2689,Z3696⟩,⟨⟨(R Z824 u72 72),Z7025,(R Z824 u72 72),(R Z824 u72 72)⟩,(R u40 (R u37 Z1961 37) 40),Z2894,Z4093⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4887 u8 8) u72 72),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1234,(R (R Z7320 u21 21) u85 85),Z1234,Z1234⟩,(R Z2351 u38 38),Z3211⟩,⟨⟨(R u27 Z518 27),Z6720,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1533,(R (R (R (R Z7496 u18 18) u21 21) u82 82) u85 85),Z1533,Z1533⟩,(R u121 Z2519 121),Z3441⟩,⟨⟨Z721,Z6929,Z721,Z721⟩,⟨(R (R Z1735 u36 36) u38 38),Z7646,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u101 Z2734 101),Z3799⟩,⟨⟨(R u91 Z977 91),(R (R Z7069 u21 21) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R u121 Z2942 121),(R Z4562 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5051 u56 56),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1380 91),Z7357,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2382,Z3268⟩,⟨⟨(R u74 Z605 74),Z6781,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1559 27),(R (R Z7528 u18 18) u82 82),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2573,Z3542⟩,⟨⟨Z758,(R (R Z6949 u18 18) u82 82),Z758,Z758⟩,⟨(R u99 (R Z1814 u97 97) 99),Z7757,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,Z2790,Z3866⟩,⟨⟨Z1035,(R (R Z7092 u18 18) u82 82),Z1035,Z1035⟩,(R u74 Z2150 74),(R u121 Z2982 121),(R (R Z4753 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4806 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,Z7132,Z1148,Z1148⟩,(R u44 Z2239 44),(R u121 Z3143 121)⟩,⟨⟨(R Z347 u72 72),(R Z5594 u56 56),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u91 Z1429 91),(R (R Z7417 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2435,Z3306⟩,⟨⟨Z679,Z6826,Z679,Z679⟩,⟨Z1628,(R (R Z7573 u21 21) u85 85),Z1628,Z1628⟩,Z2649,Z3633⟩,⟨⟨Z787,Z6979,Z787,Z787⟩,(R u101 Z1902 101),Z2845,(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z4857 u8 8) u72 72),Z88,Z88⟩,⟨(R Z1197 u85 85),Z7301,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u101 Z2316 101),Z3196⟩,⟨⟨(R u74 Z496 74),Z5820,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1506,Z7476,Z1506,Z1506⟩,(R u40 Z2455 40),Z3353⟩,⟨⟨Z706,Z6898,Z706,Z706⟩,⟨Z1652,(R (R Z7618 u21 21) u85 85),Z1652,Z1652⟩,Z2695,Z3745⟩,⟨⟨(R Z828 u72 72),Z7029,(R Z828 u72 72),(R Z828 u72 72)⟩,(R u37 Z1974 37),Z2903,(R Z4353 u56 56)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R (R Z4894 u8 8) u56 56) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1249,(R (R Z7327 u21 21) u85 85),Z1249,Z1249⟩,Z2365,Z3240⟩,⟨⟨(R u91 Z548 91),(R (R Z6735 u21 21) u85 85),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1539,(R (R (R (R Z7500 u18 18) u21 21) u82 82) u85 85),Z1539,Z1539⟩,(R u121 Z2532 121),Z3465⟩,⟨⟨Z727,(R (R Z6933 u21 21) u85 85),Z727,Z727⟩,⟨Z1758,Z7673,Z1758,Z1758⟩,Z2753,Z3816⟩,⟨⟨Z995,Z7076,Z995,Z995⟩,(R u121 Z2100 121),(R u57 Z2953 57),(R (R Z4575 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5156 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1390 91),Z7385,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2403,Z3276⟩,⟨⟨Z640,(R (R Z6794 u18 18) u82 82),Z640,Z640⟩,⟨(R u27 Z1572 27),(R (R Z7553 u18 18) u82 82),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2584,Z3551⟩,⟨⟨Z764,(R (R Z6956 u18 18) u82 82),Z764,Z764⟩,⟨(R u99 Z1848 99),Z7836,(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2800,Z3880⟩,⟨⟨(R Z1041 u82 82),(R (R Z7096 u21 21) u85 85),(R Z1041 u82 82),(R Z1041 u82 82)⟩,(R u74 Z2162 74),Z3096,(R (R (R Z4764 u8 8) u56 56) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4785 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1115,(R (R Z7104 u21 21) u85 85),Z1115,Z1115⟩,(R u99 Z2211 99),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R Z272 u38 38),(R Z5294 u56 56),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z1400 27),(R (R Z7399 u18 18) u82 82),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2412,(R Z3288 u56 56)⟩,⟨⟨Z648,(R (R Z6804 u18 18) u82 82),Z648,Z648⟩,⟨(R u91 Z1590 91),(R (R Z7558 u18 18) u82 82),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2594,Z3575⟩,⟨⟨Z771,(R (R Z6961 u21 21) u85 85),Z771,Z771⟩,⟨(R u37 Z1880 37),Z7847,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2805,Z3890⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4827 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1169 u21 21),Z7162,(R Z1169 u21 21),(R Z1169 u21 21)⟩,Z2276,Z3166⟩,⟨⟨Z406,(R Z5734 u56 56),Z406,Z406⟩,⟨Z1483,(R (R Z7422 u21 21) u85 85),Z1483,Z1483⟩,(R u44 Z2442 44),Z3312⟩,⟨⟨Z687,Z6837,Z687,Z687⟩,⟨Z1640,(R (R Z7582 u21 21) u85 85),Z1640,Z1640⟩,(R (R Z2673 u36 36) u56 56),Z3663⟩,⟨⟨(R Z799 u8 8),Z6995,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u101 Z1938 101),Z2857,(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1206,(R (R Z7309 u18 18) u82 82),Z1206,Z1206⟩,Z2329,Z3203⟩,⟨⟨(R u74 Z504 74),(R Z5869 u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1513,Z7482,Z1513,Z1513⟩,(R (R Z2482 u104 104) u108 108),Z3376⟩,⟨⟨Z711,(R (R Z6919 u21 21) u85 85),Z711,Z711⟩,⟨Z1658,(R (R Z7623 u21 21) u85 85),Z1658,Z1658⟩,(R u37 Z2703 37),Z3757⟩,⟨⟨(R u27 Z941 27),(R (R Z7054 u18 18) u82 82),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1999 101),(R Z2911 u104 104),Z4542⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4902 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1329 u18 18) u25 25),Z7337,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,Z2374,(R Z3258 u123 123)⟩,⟨⟨Z565,Z6764,Z565,Z565⟩,⟨Z1547,(R (R Z7510 u18 18) u82 82),Z1547,Z1547⟩,Z2553,Z3508⟩,⟨⟨Z747,Z6941,Z747,Z747⟩,⟨(R Z1763 u97 97),Z7683,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R (R Z2776 u38 38) u56 56),Z3830⟩,⟨⟨(R Z1011 u18 18),(R (R (R (R Z7082 u18 18) u21 21) u82 82) u85 85),(R Z1011 u18 18),(R Z1011 u18 18)⟩,Z2117,(R u121 Z2975 121),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4794 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1137,Z7113,Z1137,Z1137⟩,(R u44 Z2226 44),(R u57 Z3117 57)⟩,⟨⟨(R Z297 u72 72),(R Z5439 u56 56),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u91 Z1421 91),(R (R Z7406 u18 18) u82 82),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2418,Z3292⟩,⟨⟨Z668,(R (R Z6808 u21 21) u85 85),Z668,Z668⟩,⟨(R u91 Z1597 91),(R (R Z7562 u18 18) u82 82),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u99 Z2623 99),Z3613⟩,⟨⟨Z775,(R (R Z6968 u21 21) u85 85),Z775,Z775⟩,(R u101 Z1891 101),(R Z2827 u56 56),(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4838 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1182,Z7170,Z1182,Z1182⟩,(R u37 Z2291 37),Z3178⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5749 u56 56),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1499 u85 85) u89 89),Z7441,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u44 Z2448 44),Z3319⟩,⟨⟨Z699,(R (R Z6887 u18 18) u82 82),Z699,Z699⟩,⟨Z1644,(R (R Z7586 u21 21) u85 85),Z1644,Z1644⟩,Z2677,Z3691⟩,⟨⟨Z807,Z7022,Z807,Z807⟩,(R Z1957 u104 104),Z2889,(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4884 u8 8) u72 72),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z7317 u18 18) u82 82),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2342,Z3208⟩,⟨⟨(R u74 Z509 74),(R (R Z6717 u18 18) u82 82),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1520,(R (R (R (R Z7490 u18 18) u21 21) u82 82) u85 85),Z1520,Z1520⟩,(R (R Z2487 u104 104) u108 108),Z3384⟩,⟨⟨(R u74 Z715 74),Z6926,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1712,(R (R Z7628 u21 21) u85 85),Z1712,Z1712⟩,(R u37 Z2714 37),Z3784⟩,⟨⟨(R u91 Z970 91),Z7058,(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R u121 Z2933 121),(R Z4555 u36 36)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5029,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u27 Z1363 27),Z7350,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2379,(R Z3263 u123 123)⟩,⟨⟨Z596,Z6773,Z596,Z596⟩,⟨Z1553,(R (R Z7520 u18 18) u82 82),Z1553,Z1553⟩,(R Z2565 u18 18),Z3536⟩,⟨⟨Z754,(R (R (R (R Z6946 u18 18) u21 21) u82 82) u85 85),Z754,Z754⟩,⟨(R u99 Z1811 99),Z7724,(R u99 Z1811 99),(R u99 Z1811 99)⟩,Z2783,Z3841⟩,⟨⟨Z1032,(R (R Z7089 u18 18) u82 82),Z1032,Z1032⟩,(R u44 Z2128 44),(R u121 Z2979 121),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4801 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z7125,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,(R u44 Z2233 44),(R u121 Z3137 121)⟩,⟨⟨(R Z322 u8 8),(R Z5499 u56 56),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1426 91),(R (R Z7411 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2429,Z3302⟩,⟨⟨Z673,(R (R Z6815 u21 21) u85 85),Z673,Z673⟩,⟨Z1621,(R (R Z7567 u21 21) u85 85),Z1621,Z1621⟩,(R u99 Z2639 99),Z3619⟩,⟨⟨Z780,Z6976,Z780,Z780⟩,(R u101 Z1896 101),Z2836,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4852 u8 8) u72 72),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1194,(R (R Z7294 u21 21) u85 85),Z1194,Z1194⟩,(R u101 Z2310 101),Z3193⟩,⟨⟨(R u74 Z491 74),Z5789,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1503,Z7451,Z1503,Z1503⟩,(R u44 (R u40 Z2452 40) 44),Z3341⟩,⟨⟨(R u74 Z703 74),Z6895,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1649,(R (R Z7593 u21 21) u85 85),Z1649,Z1649⟩,Z2690,Z3727⟩,⟨⟨(R Z825 u72 72),Z7026,(R Z825 u72 72),(R Z825 u72 72)⟩,(R u40 (R u37 Z1962 37) 40),Z2896,Z4095⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4888 u8 8) u72 72),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1238,(R (R Z7321 u21 21) u85 85),Z1238,Z1238⟩,(R Z2353 u38 38),Z3219⟩,⟨⟨(R u91 Z541 91),Z6725,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1534,(R (R (R (R Z7497 u18 18) u21 21) u82 82) u85 85),Z1534,Z1534⟩,(R u121 Z2523 121),Z3443⟩,⟨⟨Z724,Z6930,Z724,Z724⟩,⟨(R Z1737 u38 38),Z7647,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u101 Z2738 101),Z3810⟩,⟨⟨(R u91 Z979 91),Z7070,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u57 Z2070 57),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z4563 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5098 u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1381 91),Z7360,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2394,Z3270⟩,⟨⟨Z608,Z6787,Z608,Z608⟩,⟨(R u27 Z1560 27),(R (R Z7529 u18 18) u82 82),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2578,Z3545⟩,⟨⟨Z759,(R (R Z6953 u18 18) u82 82),Z759,Z759⟩,⟨(R u99 (R Z1815 u97 97) 99),Z7761,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z2792,Z3868⟩,⟨⟨(R Z1037 u82 82),(R (R Z7093 u18 18) u82 82),(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R u74 Z2152 74),Z3052,(R (R Z4756 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4809 u8 8) u56 56) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1156,Z7133,Z1156,Z1156⟩,(R u44 Z2242 44),(R u121 Z3144 121)⟩,⟨⟨(R Z348 u72 72),(R Z5616 u36 36),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u91 Z1430 91),(R (R Z7418 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u40 Z2437 40),Z3307⟩,⟨⟨Z680,Z6829,Z680,Z680⟩,⟨Z1630,(R (R Z7575 u21 21) u85 85),Z1630,Z1630⟩,Z2651,Z3635⟩,⟨⟨Z789,Z6980,Z789,Z789⟩,(R u101 Z1903 101),Z2853,(R (R Z4015 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4858 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1198 u85 85),Z7303,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u101 Z2317 101),Z3198⟩,⟨⟨(R u74 Z497 74),(R Z5832 u56 56),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1507,Z7477,Z1507,Z1507⟩,Z2464,Z3359⟩,⟨⟨Z707,Z6899,Z707,Z707⟩,⟨Z1654,(R (R Z7619 u21 21) u85 85),Z1654,Z1654⟩,Z2696,Z3746⟩,⟨⟨(R Z829 u72 72),Z7030,(R Z829 u72 72),(R Z829 u72 72)⟩,(R u101 (R u99 Z1995 99) 101),(R Z2906 u104 104),(R Z4355 u56 56)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4895 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1250 u72 72),(R (R Z7328 u21 21) u85 85),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2367,Z3245⟩,⟨⟨(R u91 Z550 91),Z6736,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1540,(R (R Z7502 u18 18) u82 82),Z1540,Z1540⟩,(R Z2537 u97 97),Z3470⟩,⟨⟨Z728,Z6934,Z728,Z728⟩,⟨(R Z1759 u97 97),Z7675,(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2758,Z3817⟩,⟨⟨Z999,Z7077,Z999,Z999⟩,(R u121 Z2102 121),(R u57 Z2954 57),(R Z4583 u36 36)⟩⟩,⟨⟨⟨Z247,(R Z5174 u56 56),Z247,Z247⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7389,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2404,Z3277⟩,⟨⟨Z643,(R (R Z6796 u18 18) u82 82),Z643,Z643⟩,⟨(R u91 Z1580 91),(R (R Z7554 u18 18) u82 82),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2589 u82 82),Z3564⟩,⟨⟨Z765,(R (R Z6957 u18 18) u82 82),Z765,Z765⟩,⟨(R u99 Z1854 99),Z7837,(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z2801,Z3881⟩,⟨⟨Z1095,(R (R Z7097 u21 21) u85 85),Z1095,Z1095⟩,(R u74 Z2163 74),(R (R Z3099 u108 108) u123 123),(R (R Z4766 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1117 u18 18) u21 21),(R (R Z7105 u21 21) u85 85),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,(R u99 Z2214 99),Z3105⟩,⟨⟨(R Z294 u72 72),(R Z5323 u56 56),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u27 Z1401 27),(R (R Z7400 u18 18) u82 82),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2414,(R Z3289 u56 56)⟩,⟨⟨Z657,(R (R Z6805 u18 18) u82 82),Z657,Z657⟩,⟨(R u91 Z1591 91),(R (R Z7559 u18 18) u82 82),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2616 u59 59),Z3577⟩,⟨⟨Z772,(R (R Z6965 u21 21) u85 85),Z772,Z772⟩,⟨(R u37 Z1885 37),Z7848,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2806,Z3891⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4831 u8 8) u72 72),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1170 u21 21),Z7164,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u37 Z2278 37),Z3172⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R Z5739 u56 56),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R (R Z1494 u85 85) u89 89),Z7424,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R u40 Z2443 40),Z3314⟩,⟨⟨Z691,Z6843,Z691,Z691⟩,⟨Z1641,(R (R Z7583 u21 21) u85 85),Z1641,Z1641⟩,Z2674,Z3665⟩,⟨⟨(R Z801 u8 8),Z6996,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u101 Z1939 101),Z2858,(R (R (R Z4033 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z7310 u18 18) u82 82),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2335,Z3204⟩,⟨⟨(R u74 Z506 74),(R Z5870 u56 56),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1514,Z7486,Z1514,Z1514⟩,(R (R Z2483 u104 104) u108 108),Z3378⟩,⟨⟨Z712,Z6920,Z712,Z712⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7624 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u37 Z2706 37),Z3763⟩,⟨⟨(R u27 Z945 27),(R (R Z7055 u21 21) u85 85),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z2000 101),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4543⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5021,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1330 u10 10) u25 25),Z7338,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,Z2376,(R Z3259 u123 123)⟩,⟨⟨(R u44 Z583 44),(R (R Z6765 u18 18) u82 82),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1549,(R (R Z7512 u18 18) u82 82),Z1549,Z1549⟩,Z2555,Z3512⟩,⟨⟨Z751,Z6942,Z751,Z751⟩,⟨(R u99 Z1797 99),Z7695,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R (R Z2777 u38 38) u56 56),Z3835⟩,⟨⟨Z1021,(R (R Z7083 u18 18) u82 82),Z1021,Z1021⟩,(R u44 Z2118 44),(R u121 Z2976 121),Z4670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1141,Z7115,Z1141,Z1141⟩,(R u44 Z2227 44),(R u57 Z3118 57)⟩,⟨⟨Z298,(R Z5450 u56 56),Z298,Z298⟩,⟨(R u91 Z1422 91),(R (R Z7408 u18 18) u82 82),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2420,Z3293⟩,⟨⟨Z669,(R (R Z6812 u21 21) u85 85),Z669,Z669⟩,⟨(R u91 Z1598 91),(R (R Z7563 u18 18) u82 82),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u99 Z2626 99),Z3614⟩,⟨⟨Z776,(R (R Z6969 u21 21) u85 85),Z776,Z776⟩,(R u101 Z1892 101),(R Z2829 u56 56),(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4842 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1183,Z7171,Z1183,Z1183⟩,(R u37 Z2296 37),Z3180⟩,⟨⟨(R u65 Z443 65),(R (R Z5770 u36 36) u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1500,Z7442,Z1500,Z1500⟩,(R u40 Z2449 40),Z3322⟩,⟨⟨Z700,(R (R Z6888 u21 21) u85 85),Z700,Z700⟩,⟨Z1646,(R (R Z7587 u21 21) u85 85),Z1646,Z1646⟩,Z2680,Z3692⟩,⟨⟨Z810,Z7023,Z810,Z810⟩,Z1958,Z2890,(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1229,(R (R Z7318 u18 18) u82 82),Z1229,Z1229⟩,Z2348,Z3209⟩,⟨⟨(R u74 Z510 74),(R (R Z6718 u21 21) u85 85),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1530,(R (R (R (R Z7491 u18 18) u21 21) u82 82) u85 85),Z1530,Z1530⟩,(R u57 Z2490 57),Z3390⟩,⟨⟨(R u74 Z716 74),Z6927,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7630 u21 21) u85 85),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u101 Z2729 101),Z3786⟩,⟨⟨(R u91 Z971 91),Z7066,(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R u121 Z2939 121),(R Z4559 u36 36)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5033,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7351,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2380,Z3264⟩,⟨⟨(R u74 Z602 74),Z6774,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1554 27),(R (R Z7525 u18 18) u82 82),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2568,Z3538⟩,⟨⟨Z755,(R (R Z6947 u18 18) u82 82),Z755,Z755⟩,⟨(R u99 (R Z1812 u97 97) 99),Z7730,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,Z2784,Z3854⟩,⟨⟨Z1033,(R (R Z7090 u18 18) u82 82),Z1033,Z1033⟩,(R u44 Z2129 44),(R u121 Z2980 121),(R (R (R Z4747 u8 8) u56 56) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4802 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1145 u85 85),Z7126,(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u44 Z2235 44),(R u121 Z3138 121)⟩,⟨⟨(R Z323 u8 8),(R Z5545 u36 36),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1427 91),(R (R Z7412 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2430,Z3303⟩,⟨⟨Z674,Z6819,Z674,Z674⟩,⟨Z1622,(R (R Z7568 u21 21) u85 85),Z1622,Z1622⟩,(R Z2642 u123 123),Z3620⟩,⟨⟨Z781,Z6977,Z781,Z781⟩,(R u101 Z1897 101),Z2839,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1195 u85 85),Z7296,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u101 Z2311 101),Z3194⟩,⟨⟨(R u74 Z492 74),Z5793,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1504,Z7474,Z1504,Z1504⟩,(R u44 (R u40 Z2453 40) 44),Z3351⟩,⟨⟨(R u74 Z704 74),Z6896,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1650,(R (R Z7594 u21 21) u85 85),Z1650,Z1650⟩,Z2692,Z3742⟩,⟨⟨Z826,Z7027,Z826,Z826⟩,(R u37 Z1972 37),Z2898,Z4122⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1240,(R (R Z7322 u21 21) u85 85),Z1240,Z1240⟩,(R Z2355 u38 38),(R Z3234 u59 59)⟩,⟨⟨(R u91 Z544 91),Z6726,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1536,(R (R (R (R Z7498 u18 18) u21 21) u82 82) u85 85),Z1536,Z1536⟩,(R u121 Z2525 121),Z3451⟩,⟨⟨Z725,Z6931,Z725,Z725⟩,⟨Z1749,Z7649,Z1749,Z1749⟩,(R u101 Z2740 101),Z3811⟩,⟨⟨(R u91 Z980 91),Z7071,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u121 Z2093 121),(R u57 Z2948 57),(R Z4567 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5123 u56 56),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1387 91),Z7383,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2398,Z3271⟩,⟨⟨(R Z616 u108 108),Z6790,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1570 27),(R (R Z7530 u18 18) u82 82),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2579,Z3546⟩,⟨⟨Z760,(R (R Z6954 u18 18) u82 82),Z760,Z760⟩,⟨(R u99 (R Z1817 u97 97) 99),Z7834,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,Z2794,Z3875⟩,⟨⟨(R Z1038 u82 82),(R (R Z7094 u18 18) u82 82),(R Z1038 u82 82),(R Z1038 u82 82)⟩,Z2160,(R u44 Z3069 44),(R (R Z4757 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1158,Z7135,Z1158,Z1158⟩,(R u44 (R Z2245 u36 36) 44),(R u121 Z3149 121)⟩,⟨⟨(R Z349 u72 72),(R Z5659 u56 56),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7419 u21 21) u85 85),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2438,Z3309⟩,⟨⟨Z681,Z6833,Z681,Z681⟩,⟨Z1631,(R (R Z7576 u21 21) u85 85),Z1631,Z1631⟩,Z2662,Z3637⟩,⟨⟨Z790,Z6982,Z790,Z790⟩,(R u101 (R Z1904 u97 97) 101),Z2854,(R (R Z4018 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1200 u85 85),Z7304,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u101 Z2320 101),Z3199⟩,⟨⟨(R u74 Z498 74),(R Z5847 u56 56),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1508,Z7478,Z1508,Z1508⟩,Z2465,Z3372⟩,⟨⟨(R u74 Z708 74),Z6900,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1655,(R (R Z7620 u21 21) u85 85),Z1655,Z1655⟩,Z2698,Z3749⟩,⟨⟨(R (R (R Z852 u18 18) u21 21) u25 25),Z7034,(R (R (R Z852 u18 18) u21 21) u25 25),(R (R (R Z852 u18 18) u21 21) u25 25)⟩,(R u101 (R u99 Z1996 99) 101),(R Z2908 u104 104),Z4442⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R (R Z4898 u8 8) u56 56) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1251 u72 72),(R (R Z7329 u21 21) u85 85),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2368,Z3246⟩,⟨⟨(R u91 Z554 91),Z6742,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1542,(R (R Z7506 u18 18) u82 82),Z1542,Z1542⟩,Z2541,Z3472⟩,⟨⟨Z733,Z6935,Z733,Z733⟩,⟨(R Z1760 u97 97),Z7678,(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2762,Z3818⟩,⟨⟨Z1006,Z7079,Z1006,Z1006⟩,(R u121 Z2106 121),(R u57 Z2956 57),(R Z4587 u36 36)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z5179 u56 56),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1394,Z7395,Z1394,Z1394⟩,Z2406,Z3280⟩,⟨⟨Z644,(R (R Z6800 u18 18) u82 82),Z644,Z644⟩,⟨(R u91 Z1584 91),(R (R Z7555 u18 18) u82 82),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2590 u82 82),Z3570⟩,⟨⟨Z766,(R (R Z6958 u18 18) u82 82),Z766,Z766⟩,⟨Z1860,Z7840,Z1860,Z1860⟩,Z2802,Z3882⟩,⟨⟨Z1109,(R (R Z7101 u21 21) u85 85),Z1109,Z1109⟩,(R Z2164 u108 108),(R Z3100 u123 123),(R (R Z4777 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24519 ok24519)
