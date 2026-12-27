import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s39692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 57349) (lf 57349)) (node (lf 15503515811) (lf 1035953272043389028) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276964864197) (lf 8781370829800298774536) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 13429788191944845590572) (lf 1062934181703188506) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7379454317793297612932) (lf 3441023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026049777679) (lf 1112492471583473678) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 8190993956846249820172) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 8781650066171335786528) (lf 2056419) (lf 2056419))) (node (node (lf 10805780617) (lf 95669054717996) (lf 10805780617) (lf 10805780617)) (node (lf 1515687) (lf 12617932860) (lf 1515687) (lf 1515687)) (node (lf 140202833862815) (lf 999876089399083020) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672121417788) (lf 13153992772) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8191210140077751713934) (lf 9150593950447406153752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 140746078945331) (lf 16980091053) (lf 16980091053)) (node (lf 134706081112293) (lf 8191147080333092323342) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224751809) (lf 8191345268403510935620) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 97318121824393) (lf 806229004821676040) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595131529) (lf 122054918258696) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960495) (lf 6493992592248802672672) (lf 7449960495) (lf 7449960495))) (node (node (lf 43432789794823) (lf 15301959780) (lf 43432789794823) (lf 43432789794823)) (node (lf 1450033) (lf 846761396367941658) (lf 1450033) (lf 1450033)) (node (lf 1549291054145634328) (lf 6051252709085342334988) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16712114405) (lf 140748495257636) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832378011) (lf 13423247412) (lf 14832378011) (lf 14832378011)) (node (lf 4362543145) (lf 15838576691) (lf 4362543145) (lf 4362543145)) (node (lf 6510338081) (lf 9445777877827245113356) (lf 6510338081) (lf 6510338081)) (node (lf 9445872513899808129212) (lf 130856648556636) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 123708011454623) (lf 9150539916047970631720) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325103) (lf 1071978764487606323) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798886) (lf 990869989521752078) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227913) (lf 1062970465587003472) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1155205) (lf 3162463) (lf 1155205) (lf 1155205)) (node (lf 8560118005452542083208) (lf 1153019920025387016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15906611405) (lf 8781496930589865377800) (lf 15906611405) (lf 15906611405)) (node (lf 7449944145) (lf 130852622024736) (lf 7449944145) (lf 7449944145))) (node (node (lf 14161207443) (lf 123158725222496) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544936) (lf 846764694902824992) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846119067) (lf 8560027917512914272268) (lf 16846119067) (lf 16846119067)) (node (lf 2023639) (lf 990882084149657636) (lf 2023639) (lf 2023639))) (node (node (lf 990895282853200012) (lf 136352327729216) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 11585104751533025091634) (lf 1112511165563125808) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 141302345490593) (lf 6936696425724523053070) (lf 141302345490593) (lf 141302345490593)) (node (lf 140204578824383) (lf 8560172052492199690288) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88255274414894044227608610) (lf 8265006130714777223212) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 96718788228421268288241696) (lf 5239505895649074839560) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258153) (lf 8781713106670514438158) (lf 7047258153) (lf 7047258153)) (node (lf 3195163) (lf 8707908158857985982556) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10134610055) (lf 3391859) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577765) (lf 1044933529236733964) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 8560289124092278980616) (lf 14698569875) (lf 14698569875)) (node (lf 13577380159482921549872) (lf 8191237162221244547104) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 2080579607) (lf 13423067166) (lf 2080579607) (lf 2080579607)) (node (lf 103916265447589) (lf 792723697793630244) (lf 103916265447589) (lf 103916265447589)) (node (lf 16980353237) (lf 8117360102938608271372) (lf 16980353237) (lf 16980353237)) (node (lf 16980599019) (lf 107763951239216) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606352326807) (lf 138553498501216) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221977645) (lf 990899682174271556) (lf 35738221977645) (lf 35738221977645)) (node (lf 59930162520133) (lf 8707601871202370748430) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023611969) (lf 8781695110963702595632) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 125906229502117) (lf 9298167918430513791028) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197630113) (lf 8117206978352254140424) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449976939) (lf 129752707727386) (lf 7449976939) (lf 7449976939)) (lf 3522857)))) (node (node (node (node (lf 155655) (lf 3375425) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 9150548947436481200212) (lf 1384489) (lf 1384489)) (node (lf 1026937276964839556) (lf 738665111048454152) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 139104127590605) (lf 8781641055673546145818) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 122891) (lf 10604339230) (lf 122891) (lf 122891)) (node (lf 131403519221927) (lf 1112511163281424398) (lf 131403519221927) (lf 131403519221927)) (node (lf 14967038103) (lf 9445372553860781031436) (lf 14967038103) (lf 14967038103)) (node (lf 1859763) (lf 9445777888822361391136) (lf 1859763) (lf 1859763))) (node (node (lf 828750302635278472) (lf 13423181868) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466535) (lf 1466448) (lf 1466535) (lf 1466535)) (node (lf 140202699579551) (lf 1152998479011381260) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768189) (lf 129755526299716) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 53330676293663) (lf 900822191330246696) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592303) (lf 1044956071842349148) (lf 4362592303) (lf 4362592303)) (node (lf 134705812644005) (lf 7231970431693979353102) (lf 134705812644005) (lf 134705812644005)) (node (lf 1157564759124410560) (lf 8560289157077627813956) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 729663413244969092) (lf 3211601) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 97318121808009) (lf 846775145363636232) (lf 97318121808009) (lf 97318121808009)) (node (lf 876635) (lf 140746616209416) (lf 876635) (lf 876635)) (node (lf 131407411994799) (lf 8191093047033168429088) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 9961593105864873598986) (lf 17046790270) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 35737416622121) (lf 98416626106394) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794139) (lf 720652911562194956) (lf 1794139) (lf 1794139)) (node (lf 16980549845) (lf 8117360116132747804708) (lf 16980549845) (lf 16980549845))) (node (node (lf 12684845197) (lf 139650057355316) (lf 12684845197) (lf 12684845197)) (node (lf 8120639529) (lf 15972810803) (lf 8120639529) (lf 8120639529)) (node (lf 6510321745) (lf 6051225688587089690638) (lf 6510321745) (lf 6510321745)) (node (lf 70927023726687) (lf 130856782774366) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1008911880453079192) (lf 9298167911833444024360) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325167) (lf 1071984262045827123) (lf 17114325167) (lf 17114325167)) (node (lf 16040927463) (lf 1152999578523009038) (lf 16040927463) (lf 16040927463)) (node (lf 3195149) (lf 1071978764487606352) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1613957) (lf 3391845) (lf 1613957) (lf 1613957)) (node (lf 33538393350181) (lf 1112473779751305228) (lf 33538393350181) (lf 33538393350181)) (node (lf 6376005711) (lf 8560172030501967134728) (lf 6376005711) (lf 6376005711)) (node (lf 7449747505) (lf 8117360113933724549152) (lf 7449747505) (lf 7449747505))) (node (node (lf 14295441555) (lf 1135043454868357240) (lf 14295441555) (lf 14295441555)) (node (lf 105564995944616) (lf 87968916832288) (lf 105564995944616) (lf 105564995944616)) (node (lf 68725987057749) (lf 96766418878476) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956283625) (lf 1071946878650286116) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 52229017165851) (lf 15034024032) (lf 52229017165851) (lf 52229017165851)) (node (lf 855787295844221082) (lf 1071955129416925232) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1153045214564941984) (lf 8560009904213916385294) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445881521099733975230) (lf 999895880608383024) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 95119098552483) (lf 9371954890327439704108) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115691323553) (lf 6936606350433440595976) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608659625) (lf 6936696432321592819738) (lf 128108608659625) (lf 128108608659625)) (node (lf 3178785) (lf 9445795936206219739228) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 1071955127001006092) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933445) (lf 9445777875628221857800) (lf 5704933445) (lf 5704933445)) (node (lf 1007667) (lf 999887084515360800) (lf 1007667) (lf 1007667))) (node (node (lf 14429659287) (lf 138549069316126) (lf 14429659287) (lf 14429659287)) (node (lf 16443187381) (lf 135800692539428) (lf 16443187381) (lf 16443187381)) (node (lf 69825498701911) (lf 8781442889593360089100) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816731) (lf 127555160834096) (lf 17114816731) (lf 17114816731))) (node (node (lf 87421577519247) (lf 138555109113976) (lf 87421577519247) (lf 87421577519247)) (node (lf 11658630518499585720364) (lf 1071964475467087940) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 64328745918533) (lf 103363622961166) (lf 64328745918533) (lf 64328745918533)) (node (lf 8658067521) (lf 8560172059089269456956) (lf 8658067521) (lf 8658067521))) (node (node (lf 8412526040113757855906) (lf 1008916280579457088) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445602264933595480224) (lf 84671522357256) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16846266603) (lf 8191147086930162090010) (lf 16846266603) (lf 16846266603)) (lf 3309873)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 31338833158153) (lf 9372063005305799114848) (lf 31338833158153) (lf 31338833158153)) (node (lf 15436792008) (lf 8707601867903835865096) (lf 15436792008) (lf 15436792008)) (node (lf 1135037413930598604) (lf 9445732849527552720922) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1269899) (lf 11678081070) (lf 1269899) (lf 1269899)) (node (lf 131403384938639) (lf 1071955127135223822) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167513) (lf 6493947545257412608012) (lf 5839167513) (lf 5839167513)) (node (lf 8389599349) (lf 103365099356196) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404369013426501148682) (lf 136350985551916) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2023615) (lf 14765416540) (lf 2023615) (lf 2023615)) (node (lf 1144036915530088606) (lf 8781641047976964751372) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224719069) (lf 14898937936) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1297089473536073758) (lf 1008916278968844328) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 8523341883) (lf 1071977669606621276) (lf 8523341883) (lf 8523341883)) (node (lf 130307497435301) (lf 8781496933888400261134) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162371) (lf 8707908145663846449220) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3539287) (lf 4630585349) (lf 4630585349)) (node (lf 128104447385737) (lf 74774777298952) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679499) (lf 8191147077034557440008) (lf 1679499) (lf 1679499)) (node (lf 139654017663150) (lf 96767761055776) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 95668115988618) (lf 1144001176099864606) (lf 95668115988618) (lf 95668115988618)) (node (lf 3288703017) (lf 1062947928685772826) (lf 3288703017) (lf 3288703017)) (node (lf 14967087323) (lf 8707583855704349605900) (lf 14967087323) (lf 14967087323)) (node (lf 9298276040562678857908) (lf 9445525689442251440164) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1548449) (lf 125356808634426) (lf 1548449) (lf 1548449)) (node (lf 12953526441) (lf 17181335680) (lf 12953526441) (lf 12953526441)) (node (lf 53332555735073) (lf 8191048001141289992206) (lf 53332555735073) (lf 53332555735073)) (node (lf 115457101795695841518534718) (lf 130857722298476) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15235080355) (lf 9150620980841263448104) (lf 15235080355) (lf 15235080355)) (node (lf 35738356260897) (lf 1153049056546455603) (lf 35738356260897) (lf 35738356260897)) (node (lf 16040911015) (lf 9445723835731228196878) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 1153049056546455632) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1543577607) (lf 3195245) (lf 1543577607) (lf 1543577607)) (node (lf 59927477755949) (lf 16577036300) (lf 59927477755949) (lf 59927477755949)) (node (lf 6375989263) (lf 1044909887320621064) (lf 6375989263) (lf 6375989263)) (node (lf 8657936465) (lf 8781442900588476366880) (lf 8657936465) (lf 8657936465))) (node (node (lf 1253509) (lf 105563317338136) (lf 1253509) (lf 1253509)) (node (lf 417827) (lf 1044923082466983968) (lf 417827) (lf 417827)) (node (lf 1567320846287716436) (lf 120955675049996) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 9445854497302812360888) (lf 8707854084876131860516) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 52228882915343) (lf 16913072252) (lf 52228882915343) (lf 52228882915343)) (node (lf 1126004372998078618) (lf 990895284127760444) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504023779) (lf 90169483231246) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841401) (lf 8191345257408394657840) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125905692565667) (lf 7084387492795500675124) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557171361) (lf 9445363544462503018504) (lf 106115557171361) (lf 106115557171361)) (node (lf 136904835899561) (lf 738675006653104154) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293473) (lf 9445777922907221852254) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1188972292462395396) (lf 3375485) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 846773498580074636) (lf 806229005224329230) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510330785989) (lf 5903597691702104670220) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056437) (lf 1153009474127659040) (lf 2056437) (lf 2056437))) (node (node (lf 14429708439) (lf 98967321215016) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424759972) (lf 1044933530847346724) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105785658228184424664186958) (lf 8781496932788888633356) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9372081034554964132026) (lf 107764756545596) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122608365592731) (lf 963880281621315608) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472891) (lf 135804450734160) (lf 139101174472891) (lf 139101174472891)) (node (lf 107598678058756990325784612) (lf 122055320911886) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70926620958785) (lf 8781695117560772362300) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8412526040113757855876) (lf 9371954901322555981888) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1613893) (lf 8559982879317617229832) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 8560136011600552755226) (lf 1941613) (lf 1941613)) (lf 3522869)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678582280) (lf 806221308240166920) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15436791942) (lf 103363220307976) (lf 15436791942) (lf 15436791942)) (node (lf 9298226494919463764140) (lf 8781713113267584204826) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 147337511018506) (lf 1638539) (lf 147337511018506) (lf 147337511018506)) (node (lf 1071953480082833550) (lf 806234503587856410) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8120967253) (lf 8559982881516640485388) (lf 8120967253) (lf 8120967253)) (node (lf 8389566517) (lf 122056797306916) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698143899) (lf 123156980039726) (lf 14698143899) (lf 14698143899)) (node (lf 9076653869361316282518) (lf 15570108467) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329693) (lf 8781650055176219508748) (lf 70925010329693) (lf 70925010329693)) (node (lf 139104664527069) (lf 17180917840) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12953329823) (lf 1135017068535447592) (lf 12953329823) (lf 12953329823)) (node (lf 12953575611) (lf 1044957166320730163) (lf 12953575611) (lf 12953575611)) (node (lf 8707908163813707907236) (lf 8560172033800502018062) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3547567) (lf 9445795923012080205892) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3195229) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160329) (lf 1044933528968298504) (lf 128105521160329) (lf 128105521160329)) (node (lf 128657491853450) (lf 7231970428395444469768) (lf 128657491853450) (lf 128657491853450)) (node (lf 8657952877) (lf 120957017227296) (lf 8657952877) (lf 8657952877))) (node (node (lf 1237139) (lf 1116998270033264704) (lf 1237139) (lf 1237139)) (node (lf 97318524526761) (lf 10737836064) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967070931) (lf 6936714439023520940044) (lf 14967070931) (lf 14967070931)) (node (lf 974935) (lf 8117450188125295378468) (lf 974935) (lf 974935))) (node (node (lf 1548429) (lf 139650460008506) (lf 1548429) (lf 1548429)) (node (lf 16711622825) (lf 135801497845808) (lf 16711622825) (lf 16711622825)) (node (lf 8657838113) (lf 9445426598155821203470) (lf 8657838113) (lf 8657838113)) (node (lf 141304358887647) (lf 8707709976285125509168) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 55528357437477) (lf 7084360466799689891884) (lf 55528357437477) (lf 55528357437477)) (node (lf 70922862567473) (lf 1071986461069115443) (lf 70922862567473) (lf 70922862567473)) (node (lf 66527500755045) (lf 9445732842930482954254) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260687) (lf 8560289170271767347292) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 135799081926668) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 8191345235418162102280) (lf 14430150867) (lf 14430150867)) (node (lf 8657903665) (lf 8560136014899087638560) (lf 8657903665) (lf 8657903665))) (node (node (lf 14295441541) (lf 92369580261406) (lf 14295441541) (lf 14295441541)) (node (lf 1466531) (lf 1112519960582537248) (lf 1466531) (lf 1466531)) (node (lf 14832853205) (lf 130851279847436) (lf 14832853205) (lf 14832853205)) (node (lf 8523849851) (lf 8707908128071660404772) (lf 8523849851) (lf 8523849851))) (node (node (lf 86441664369572064459407374) (lf 139652339056726) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723839311931) (lf 1062952878165819452) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504007331) (lf 738668409583337486) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808609) (lf 8560289146082511536176) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 125905692598437) (lf 9297996781644673400884) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728417) (lf 78074452492296) (lf 141300197728417) (lf 141300197728417)) (node (lf 1049465172316979368) (lf 107762474844186) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3309861) (lf 8781713156148537688168) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110512261243017) (lf 3539325) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877763625100) (lf 9530433550) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14832804037) (lf 6936615359831718608908) (lf 14832804037) (lf 14832804037)) (node (lf 2056439) (lf 8781641058972081029152) (lf 2056439) (lf 2056439))) (node (node (lf 2214797321) (lf 123156577386536) (lf 2214797321) (lf 2214797321)) (node (lf 417815) (lf 1153019921904435236) (lf 417815) (lf 417815)) (node (lf 140202833862875) (lf 8560172032700990390284) (lf 140202833862875) (lf 140202833862875)) (node (lf 68726792364093) (lf 127555966140476) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8191075032088930599054) (lf 8265096191712208519192) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953559213) (lf 129754385449040) (lf 12953559213) (lf 12953559213)) (node (lf 128108474425509) (lf 140747018862606) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304359002305) (lf 1044942872669454404) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6912598055) (lf 1117010368754810966) (lf 6912598055) (lf 6912598055)) (node (lf 11953940565910645915652) (lf 720650712538939400) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 59930565189677) (lf 9445615755937240875034) (lf 59930565189677) (lf 59930565189677)) (lf 3473719))))) (node (node (node (node (node (lf 155653) (lf 3277117) (lf 155653) (lf 155653)) (node (lf 11745419399) (lf 1117018065336205412) (lf 11745419399) (lf 11745419399)) (node (lf 954875284611965060) (lf 9445453616455050592264) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 139104127639781) (lf 1071941381092147226) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 900812294652502150) (lf 3473791) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11142328850567662002214) (lf 882803942785318926) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12618104422856248672278) (lf 8559928838321111941132) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056403) (lf 9445732852826087604256) (lf 2056403) (lf 2056403))) (node (node (lf 12416458905) (lf 98967589650476) (lf 12416458905) (lf 12416458905)) (node (lf 1515671) (lf 13154803780) (lf 1515671) (lf 1515671)) (node (lf 140202699612375) (lf 1044912086343876620) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792886373586534460) (lf 120959433146436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1318945) (lf 8265006123018195828766) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697964) (lf 140746079264848) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307766132933) (lf 8560081961807954444302) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304224555201) (lf 8560280149878373056580) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1204363) (lf 3244363) (lf 1204363) (lf 1204363)) (node (lf 128104984289447) (lf 9127223304) (lf 128104984289447) (lf 128104984289447)) (node (lf 127556839309448) (lf 127552476479496) (lf 127556839309448) (lf 127556839309448)) (node (lf 8523735143) (lf 7231862355198526914592) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961448981879698046982) (lf 15436177510) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 26941189365801) (lf 846775146571595802) (lf 26941189365801) (lf 26941189365801)) (node (lf 12691900407449786155032) (lf 87970325725196) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16712114389) (lf 6936768495413189017636) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269901) (lf 123157382692916) (lf 1269901) (lf 1269901)) (node (lf 4362543129) (lf 15839158380) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329681) (lf 8781713105571002810380) (lf 70925010329681) (lf 70925010329681)) (node (lf 9335178535360133824700) (lf 140752253354076) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12953329817) (lf 8265105207707556298792) (lf 12953329817) (lf 12953329817)) (node (lf 12819325087) (lf 1071978769118249054) (lf 12819325087) (lf 12819325087)) (node (lf 13208400242012188368934) (lf 1044913185855504398) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3260681) (lf 1071977664975962192) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074117765) (lf 3211615) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034123400) (lf 806222408020246540) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14832738445) (lf 882780299124572168) (lf 14832738445) (lf 14832738445)) (node (lf 7449944113) (lf 140748226822176) (lf 7449944113) (lf 7449944113))) (node (node (lf 14161240211) (lf 136352864755832) (lf 14161240211) (lf 14161240211)) (node (lf 97318457409704) (lf 846764698862321696) (lf 97318457409704) (lf 97318457409704)) (node (lf 9224371956933029675162) (lf 8707601870102859120652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2039929) (lf 999889283538616356) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 138551351017536) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 1044933531652653104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345474209) (lf 7231844330904412749838) (lf 141302345474209) (lf 141302345474209)) (node (lf 140203773386943) (lf 8707746005082144538672) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88255274378863047984037892) (lf 9298023798844391161900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96718788228421268019740704) (lf 5903588682303826657288) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8121032745) (lf 9445795893325266255886) (lf 8121032745) (lf 8121032745)) (node (lf 3277083) (lf 8781695135152958406748) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511117) (lf 1044912087350706188) (lf 103915728511117) (lf 103915728511117)) (node (lf 981902380739747986) (lf 9445732839631948070920) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1007733) (lf 8560172043696106668064) (lf 1007733) (lf 1007733))) (node (node (lf 10268893331) (lf 117658348077086) (lf 10268893331) (lf 10268893331)) (node (lf 12685090997) (lf 1112485875990003748) (lf 12685090997) (lf 12685090997)) (node (lf 9298167940976811344076) (lf 8191147079233580695564) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599003) (lf 11811815472) (lf 16980599003) (lf 16980599003))) (node (node (lf 105014166282383) (lf 139653010145376) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311925) (lf 999906881429028932) (lf 68723839311925) (lf 68723839311925)) (node (lf 59930430971973) (lf 8781388847497343172622) (lf 59930430971973) (lf 59930430971973)) (node (lf 8658067577) (lf 9445777897618454413360) (lf 8658067577) (lf 8658067577))) (node (node (lf 125905692565637) (lf 8265006138411358617658) (lf 125905692565637) (lf 125905692565637)) (node (lf 7121298999747529801888) (lf 8190993954647226564616) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8255283307) (lf 130852219371546) (lf 8255283307) (lf 8255283307)) (lf 3440943)))) (node (node (node (node (lf 286727) (lf 3408193) (lf 286727) (lf 286727)) (node (lf 22542605918217) (lf 9150593983432754987092) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503909065) (lf 8117306057544056471560) (lf 15503909065) (lf 15503909065)) (node (lf 139104127590573) (lf 9445723842328297963546) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 221195) (lf 10603749406) (lf 221195) (lf 221195)) (node (lf 105015240155279) (lf 1112516660839645198) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108007568553951382) (lf 5903651734897633214476) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1728691) (lf 8781713116566119088160) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 117659287601196) (lf 1269787) (lf 1269787)) (node (lf 1466519) (lf 974928) (lf 1466519) (lf 1466519)) (node (lf 1144037465621479638) (lf 8191345237617185357836) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 139105067180253) (lf 130855037943876) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 53330676293657) (lf 900825489865179176) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592287) (lf 1044956067815817308) (lf 4362592287) (lf 4362592287)) (node (lf 128108474179749) (lf 8117414147233648443406) (lf 128108474179749) (lf 128108474179749)) (node (lf 1157564759124213952) (lf 8707863109667572662340) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1089541) (lf 3244369) (lf 1089541) (lf 1089541)) (node (lf 128104984289445) (lf 882803942382665736) (lf 128104984289445) (lf 128104984289445)) (node (lf 12175328519692063621130) (lf 7231916385199915925512) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 140203773452463) (lf 8707601881097975398432) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96217938911367) (lf 109961364463640) (lf 96217938911367) (lf 96217938911367)) (node (lf 3288719401) (lf 135800021450778) (lf 3288719401) (lf 3288719401)) (node (lf 6376104027) (lf 8117288045344570212364) (lf 6376104027) (lf 6376104027)) (node (lf 16980549813) (lf 8191147092427720228900) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832328845) (lf 105565599039546) (lf 14832328845) (lf 14832328845)) (node (lf 12953526453) (lf 15973376110) (lf 12953526453) (lf 12953526453)) (node (lf 8657838173) (lf 84671925010446) (lf 8657838173) (lf 8657838173)) (node (lf 115457138711704186634747966) (lf 129757942218856) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1335331) (lf 9371954888128416448552) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 1071984266676387944) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777063) (lf 8560280120191559106574) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244301) (lf 1153043558988234832) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3424613) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 1112477078286237708) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 8781532959386884407304) (lf 7449747535) (lf 7449747535)) (node (lf 8657936489) (lf 8191147090228696973344) (lf 8657936489) (lf 8657936489))) (node (node (lf 1482899) (lf 1144050654123114616) (lf 1482899) (lf 1482899)) (node (lf 1466419) (lf 990879885126164512) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441861204) (lf 103363488743436) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 136905641238713) (lf 1153011673150914596) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 18144022421519) (lf 15302459492) (lf 18144022421519) (lf 18144022421519)) (node (lf 1126004373065261234) (lf 1153019922709741616) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140752589668512) (lf 8707583856803861233678) (lf 140752589668512) (lf 140752589668512)) (node (lf 9445881518900173848766) (lf 1044931877553176624) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 99517145063587) (lf 9372062976718496792620) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197744817) (lf 630578719991365640) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835915977) (lf 90170288537626) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211553) (lf 9445804943405474496604) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 130304812884133) (lf 1071933685114978316) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132995625029) (lf 8781713103371979554824) (lf 51132995625029) (lf 51132995625029)) (node (lf 811059) (lf 1044923081460154400) (lf 811059) (lf 811059))) (node (node (lf 10671546515) (lf 139648580960286) (lf 10671546515) (lf 10671546515)) (node (lf 12685058213) (lf 990882085961695268) (lf 12685058213) (lf 12685058213)) (node (lf 53332690001951) (lf 7231970430594467725324) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816699) (lf 129754184122416) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606218076311) (lf 139654620758136) (lf 122606218076311) (lf 122606218076311)) (node (lf 95509714830349899919687724) (lf 1153029268759904324) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 59930162274341) (lf 107761669537806) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889394241) (lf 8781532987974186729532) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8412490009117514285188) (lf 8412724209487914467392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9445602264933327044768) (lf 6493947543058389352456) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16040943843) (lf 8560081968405024210970) (lf 16040943843) (lf 16040943843)) (lf 3391797)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 9372081019704308629600) (lf 57727112224777) (lf 57727112224777)) (node (lf 14362935430) (lf 8781388844198808289288) (lf 14362935430) (lf 14362935430)) (node (lf 1135037413930598572) (lf 8707908122574102265882) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1155085) (lf 12080734260) (lf 1155085) (lf 1155085)) (node (lf 131404458745999) (lf 1112519959374577678) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120967255) (lf 7231817308207136849932) (lf 8120967255) (lf 8120967255)) (node (lf 8121131109) (lf 107763145932836) (lf 8121131109) (lf 8121131109))) (node (node (lf 10404369013426299748362) (lf 138550008840236) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1368215) (lf 14764925020) (lf 1368215) (lf 1368215)) (node (lf 1843297) (lf 9445723834631716569100) (lf 1843297) (lf 1843297)) (node (lf 141304224719037) (lf 15570108496) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10625756967207516225560) (lf 1026930677478359080) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228243487) (lf 1112519964609069148) (lf 4228243487) (lf 4228243487)) (node (lf 134705543946405) (lf 882783597659455502) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195139) (lf 8781695121958818873412) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3211609) (lf 2483134469) (lf 2483134469)) (node (lf 101716705222793) (lf 135798813491208) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925339) (lf 8560081958509419560968) (lf 1925339) (lf 1925339)) (node (lf 139654017630382) (lf 103364830920736) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 783713206178758790) (lf 774711504212951080) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362477613) (lf 1112518860668239898) (lf 4362477613) (lf 4362477613)) (node (lf 14832853203) (lf 8781370831999322030092) (lf 14832853203) (lf 14832853203)) (node (lf 991351) (lf 8117414159328276348964) (lf 991351) (lf 991351))) (node (node (lf 1810593) (lf 126456320278586) (lf 1810593) (lf 1810593)) (node (lf 12953526425) (lf 17181892736) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313249) (lf 8559982882616152113166) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358985967) (lf 140753327095916) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1017911383462019235) (lf 9298275998224501112872) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 70922862583857) (lf 1153049059969204328) (lf 70922862583857) (lf 70922862583857)) (node (lf 9076870068535266394278) (lf 8560289127390813863950) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162383) (lf 1071986461069115472) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 806241099718197260) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731087) (lf 1062924286098538504) (lf 7449731087) (lf 7449731087)) (node (lf 8657936433) (lf 7231970441589584003104) (lf 8657936433) (lf 8657936433))) (node (node (lf 1482905) (lf 13423018008) (lf 1482905) (lf 1482905)) (node (lf 417811) (lf 1062937480237834272) (lf 417811) (lf 417811)) (node (lf 1567320846489067604) (lf 122055186694156) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 1153058410315284664) (lf 8781641061171104284708) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52228882882575) (lf 17047289982) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548349) (lf 1044938474622779443) (lf 1548349) (lf 1548349)) (node (lf 15772459235) (lf 6493992582353198022670) (lf 15772459235) (lf 15772459235)) (node (lf 8658083965) (lf 8560280138883256778800) (lf 8658083965) (lf 8658083965))) (node (node (lf 125906229436579) (lf 8264979113515059462196) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197728441) (lf 5682236760618164142088) (lf 141300197728441) (lf 141300197728441)) (node (lf 128108474212521) (lf 8707601877799440515098) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326241) (lf 8781713150650979549278) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1188972293469052934) (lf 3391869) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1062952877965025444) (lf 1112477078420455438) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14832804051) (lf 6051171644292049518604) (lf 14832804051) (lf 14832804051)) (node (lf 2007267) (lf 8191345248612301635616) (lf 2007267) (lf 2007267))) (node (node (lf 14429642887) (lf 102265856147496) (lf 14429642887) (lf 14429642887)) (node (lf 466995) (lf 1062939679261089828) (lf 466995) (lf 466995)) (node (lf 105784551419033653416149022) (lf 882782498147827724) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2072701) (lf 12617121852) (lf 2072701) (lf 2072701))) (node (node (lf 122606218043535) (lf 1008916277895102488) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685107373) (lf 122057803939920) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076773038304034852) (lf 127552879132686) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 8657838145) (lf 8781713131959281877052) (lf 8657838145) (lf 8657838145))) (node (node (lf 1368103) (lf 9298276011418640646208) (lf 1368103) (lf 1368103)) (node (lf 1459221260487139394) (lf 6051252706886319079432) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7315742821) (lf 882790194729222170) (lf 7315742821) (lf 7315742821)) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 1112466082901360648) (lf 97318121824421) (lf 97318121824421)) (node (lf 15638012101) (lf 107761266884616) (lf 15638012101) (lf 15638012101)) (node (lf 1135037413527748780) (lf 9445795899922336022554) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1206988890263601156) (lf 14228217940) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1071961176731410574) (lf 10335182874) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6510256153) (lf 8707556834106585333772) (lf 6510256153) (lf 6510256153)) (node (lf 7852564533) (lf 127554355527716) (lf 7852564533) (lf 7852564533))) (node (node (lf 8043618172539877081226) (lf 138550143057966) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515577) (lf 15570722920) (lf 1515577) (lf 1515577)) (node (lf 53332690051105) (lf 9445732841830971326476) (lf 53332690051105) (lf 53332690051105)) (node (lf 139104664527037) (lf 122060555403356) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15100813471) (lf 1144024267790204968) (lf 15100813471) (lf 15100813471)) (node (lf 12953575599) (lf 1044957171353976926) (lf 12953575599) (lf 12953575599)) (node (lf 9003056068993060733092) (lf 8707745986390446866446) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3383707) (lf 9445804930211334963268) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122437) (lf 3244381) (lf 1122437) (lf 1122437)) (node (lf 6789194545579406164104) (lf 1112516660436992008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14832738501) (lf 8117414143935113560072) (lf 14832738501) (lf 14832738501)) (node (lf 7449976913) (lf 122056528871456) (lf 7449976913) (lf 7449976913))) (node (node (lf 1269907) (lf 1135012668542779456) (lf 1269907) (lf 1269907)) (node (lf 106114751783085) (lf 12013797408) (lf 106114751783085) (lf 106114751783085)) (node (lf 16846151899) (lf 738667310071709708) (lf 16846151899) (lf 16846151899)) (node (lf 2040055) (lf 8191237164420267802660) (lf 2040055) (lf 2040055))) (node (node (lf 1810573) (lf 13423345728) (lf 1810573) (lf 1810573)) (node (lf 16711622809) (lf 990888681219186736) (lf 16711622809) (lf 16711622809)) (node (lf 70925010214945) (lf 6051252710184853962766) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304358887615) (lf 882802289357127728) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 55528894308389) (lf 9297969755648862617644) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862567457) (lf 1153051258992459884) (lf 70922862567457) (lf 70922862567457)) (node (lf 8121032807) (lf 8707908115977032499214) (lf 8121032807) (lf 8121032807)) (node (lf 3326223) (lf 8707863122861712195676) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10134560903) (lf 3441009) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723149) (lf 990890333708189708) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698586323) (lf 8560280116893024223240) (lf 14698586323) (lf 14698586323)) (node (lf 7047094321) (lf 8781496943784004911136) (lf 7047094321) (lf 7047094321))) (node (node (lf 14295670937) (lf 94568603549726) (lf 14295670937) (lf 14295670937)) (node (lf 1466515) (lf 11006271524) (lf 1466515) (lf 1466515)) (node (lf 16980353243) (lf 140746884644876) (lf 16980353243) (lf 16980353243)) (node (lf 8389615675) (lf 8781713118765142343716) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521357615247) (lf 125359358771296) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064504365) (lf 1062952874139287612) (lf 33539064504365) (lf 33539064504365)) (node (lf 15772442787) (lf 8117306060842591354894) (lf 15772442787) (lf 15772442787)) (node (lf 70927023808577) (lf 8707863098672456384560) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 125906229469349) (lf 8265006135112823734324) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115288670369) (lf 6493893499862860808200) (lf 106115288670369) (lf 106115288670369)) (node (lf 1117020816129196200) (lf 10335420442) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3375401) (lf 9445795942803289505896) (lf 3375401) (lf 3375401)))) (node (node (node (lf 756688309476966532) (lf 3359103) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8707709976289488437388) (lf 16577052686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16443482325) (lf 7231763265011608305676) (lf 16443482325) (lf 16443482325)) (node (lf 2023651) (lf 9445723845626832846880) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 125355600674856) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123072213014) (lf 11811577904) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025195679) (lf 8781532961585907662860) (lf 123710025195679) (lf 123710025195679)) (node (lf 114852675792889672658419804) (lf 129754989428796) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8191210140627843104918) (lf 9150539907251877609496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980123837) (lf 135805524607056) (lf 16980123837) (lf 16980123837)) (node (lf 130307497681093) (lf 7231916388498450808846) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358969537) (lf 1062957271447371844) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11745435815) (lf 1117015866312949856) (lf 11745435815) (lf 11745435815)) (node (lf 117111747322053) (lf 8117288043145546956808) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389501029) (lf 990876586591518746) (lf 8389501029) (lf 8389501029)) (lf 3522871))))) (node (node (node (node (node (lf 286725) (lf 3309885) (lf 286725) (lf 286725)) (node (lf 15503581351) (lf 1117019164847833190) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878649892996) (lf 90169080578056) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307900350637) (lf 1153006175592775706) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 900812294652502148) (lf 3539327) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 91277957943850287122137102) (lf 990890333842407438) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14967038163) (lf 8707502790911056789516) (lf 14967038163) (lf 14967038163)) (node (lf 2056371) (lf 8707908125872637149216) (lf 2056371) (lf 2056371))) (node (node (lf 12416393353) (lf 102266124582956) (lf 12416393353) (lf 12416393353)) (node (lf 2023609) (lf 16577495108) (lf 2023609) (lf 2023609)) (node (lf 122610245099679) (lf 1062926485121794060) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224768237) (lf 122058944790596) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 35736342749209) (lf 9371954882630858309662) (lf 35736342749209) (lf 35736342749209)) (node (lf 1564735) (lf 140754065293392) (lf 1564735) (lf 1564735)) (node (lf 130307766132901) (lf 8707655914397899292686) (lf 130307766132901) (lf 130307766132901)) (node (lf 141303956119745) (lf 8781641078763290329156) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1335435) (lf 3342667) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 12013600776) (lf 128104447402121) (lf 128104447402121)) (node (lf 745551) (lf 129751499767816) (lf 745551) (lf 745551)) (node (lf 7449927727) (lf 738678305187987488) (lf 7449927727) (lf 7449927727))) (node (node (lf 9961593097067773902854) (lf 16644137080) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35737416622125) (lf 882803943590625306) (lf 35737416622125) (lf 35737416622125)) (node (lf 1549304248956272664) (lf 6493974566855176880140) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16712114357) (lf 7231916400593078714404) (lf 16712114357) (lf 16712114357))) (node (node (lf 1548443) (lf 126455917625396) (lf 1548443) (lf 1548443)) (node (lf 8120705081) (lf 15838666860) (lf 8120705081) (lf 8120705081)) (node (lf 53332689952801) (lf 9445795892225754628108) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445872510601273245884) (lf 127558247841886) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15100813465) (lf 9150548923247225389096) (lf 15100813465) (lf 15100813465)) (node (lf 17114325179) (lf 1062977062656868403) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777123) (lf 1062927584633421838) (lf 131407277777123) (lf 131407277777123)) (node (lf 3326217) (lf 1153042459476590672) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 8560118009301034107016) (lf 1112467182681440268) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15906480269) (lf 8117450172732132589576) (lf 15906480269) (lf 15906480269)) (node (lf 8657952849) (lf 7231916398394055458848) (lf 8657952849) (lf 8657952849))) (node (node (lf 1253523) (lf 1117015862219309152) (lf 1253523) (lf 1253523)) (node (lf 105564995961004) (lf 87966299349024) (lf 105564995961004) (lf 105564995961004)) (node (lf 1810525) (lf 8781388846397831544844) (lf 1810525) (lf 1810525)) (node (lf 8658034793) (lf 1044925280483409956) (lf 8658034793) (lf 8658034793))) (node (node (lf 18144022454287) (lf 139650862661696) (lf 18144022454287) (lf 18144022454287)) (node (lf 138001528627387) (lf 1112516663121346608) (lf 138001528627387) (lf 138001528627387)) (node (lf 140752589668572) (lf 720654011073822734) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445881521099734106334) (lf 8781532981377116962864) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88255274414894044026257412) (lf 1008916279237279788) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691421873) (lf 76974940848136) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835916005) (lf 9445804900524521013262) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359007) (lf 9445777921807710224476) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1171591) (lf 3408249) (lf 1171591) (lf 1171591)) (node (lf 130304812916909) (lf 1112516660705427468) (lf 130304812916909) (lf 130304812916909)) (node (lf 1744981) (lf 8707908112678497615880) (lf 1744981) (lf 1744981)) (node (lf 958563) (lf 8781532972581023940640) (lf 958563) (lf 958563))) (node (node (lf 10671562903) (lf 123155906297886) (lf 10671562903) (lf 10671562903)) (node (lf 12416622757) (lf 846766897885577252) (lf 12416622757) (lf 12416622757)) (node (lf 1826911) (lf 8560081960708442816524) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 120958090969136) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606352326799) (lf 136354743648356) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311917) (lf 1112516664463523908) (lf 68723839311917) (lf 68723839311917)) (node (lf 59930430971941) (lf 9445471634152094990350) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889590849) (lf 8781713125362212110384) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 125906229436549) (lf 9298023806540972556346) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595545776) (lf 8559928836122088685576) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040960235) (lf 7231916395095520575514) (lf 16040960235) (lf 16040960235)) (lf 3457327)))) (node (node (node (node (lf 548871) (lf 3440961) (lf 548871) (lf 548871)) (node (lf 26940786647049) (lf 9150593984532266614870) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503794311) (lf 8191093033839028895752) (lf 15503794311) (lf 15503794311)) (node (lf 130307497500845) (lf 8560289133987883630618) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1155211) (lf 11275427880) (lf 1155211) (lf 1155211)) (node (lf 131404458762415) (lf 1062947927880466446) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510272597) (lf 6051225687487578062860) (lf 6510272597) (lf 6510272597)) (node (lf 9224480056518695862450) (lf 9445804910420125663264) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404224882845061103626) (lf 123156845821996) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1564839) (lf 2023504) (lf 1564839) (lf 1564839)) (node (lf 1008928926708973726) (lf 8560280119092047478796) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 139105067180221) (lf 140750642741316) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1297071879269629976) (lf 8265006128515753967656) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 8523358271) (lf 1062970470351863900) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079493) (lf 8560136005003482988558) (lf 134706081079493) (lf 134706081079493)) (node (lf 1157564758855778496) (lf 8781650085962545086532) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 872488965) (lf 3260753) (lf 872488965) (lf 872488965)) (node (lf 101716168319113) (lf 74772159815688) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794253) (lf 792708306576998408) (lf 1794253) (lf 1794253)) (node (lf 139654017663206) (lf 8781388857392947822624) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 86871016292486) (lf 1116979578335592478) (lf 86871016292486) (lf 86871016292486)) (node (lf 4362477615) (lf 990876586591281178) (lf 4362477615) (lf 4362477615)) (node (lf 6241869851) (lf 8191075021639542636556) (lf 6241869851) (lf 6241869851)) (node (lf 16443547861) (lf 8707655926492527198244) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832607387) (lf 13423296570) (lf 14832607387) (lf 14832607387)) (node (lf 12416622761) (lf 15972884590) (lf 12416622761) (lf 12416622761)) (node (lf 6510321697) (lf 6493947546356924235790) (lf 6510321697) (lf 6510321697)) (node (lf 115457138711704186634616894) (lf 130857453863016) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11208532131) (lf 8486529186987256873000) (lf 11208532131) (lf 11208532131)) (node (lf 9371810785588751483038) (lf 1071984262649856104) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15638257831) (lf 8707854072781503954958) (lf 15638257831) (lf 15638257831)) (node (lf 3260685) (lf 1062977062656868432) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3408231) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 1112479277309526028) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465167) (lf 990866690986868744) (lf 5436465167) (lf 5436465167)) (node (lf 7315726417) (lf 8560081971703559094304) (lf 7315726417) (lf 7315726417))) (node (node (lf 1745043) (lf 1144052853146370172) (lf 1745043) (lf 1745043)) (node (lf 434227) (lf 1112510064977739808) (lf 434227) (lf 434227)) (node (lf 1567305453124927572) (lf 107761535320076) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 141303956185273) (lf 8191345250811324891172) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 52229017165839) (lf 15436677222) (lf 52229017165839) (lf 52229017165839)) (node (lf 9224227824150620029082) (lf 882808893070671932) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589652128) (lf 8781370833098833657870) (lf 140752589652128) (lf 140752589652128)) (node (lf 9408965512754617893054) (lf 1062946276331094064) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905424130211) (lf 1008916279371497518) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197744801) (lf 8707493781512778776584) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835915945) (lf 6493992588950267789338) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244321) (lf 8707908159957497610334) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740061028098481635332) (lf 3187075) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130303739076749) (lf 1112519959240359948) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241820741) (lf 9445804897225986129928) (lf 6241820741) (lf 6241820741)) (node (lf 111830139851395718072385586) (lf 1062937480238071840) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642899) (lf 94569274638376) (lf 14429642899) (lf 14429642899)) (node (lf 134702859460773) (lf 1112510065246175268) (lf 134702859460773) (lf 134702859460773)) (node (lf 69825498701855) (lf 8117414146134136815628) (lf 69825498701855) (lf 69825498701855)) (node (lf 16846250171) (lf 130853695766576) (lf 16846250171) (lf 16846250171))) (node (node (lf 105014032031887) (lf 139654889193596) (lf 105014032031887) (lf 105014032031887)) (node (lf 11658900734477227950124) (lf 120952453726259) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 107598678076773038304280612) (lf 9530114062) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 8658034785) (lf 8560280145480326545468) (lf 8658034785) (lf 8658034785))) (node (node (lf 8412526037914533249156) (lf 9150593972437638709312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602263833815416992) (lf 7231817306008113594376) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16846282987) (lf 8707655920994969059354) (lf 16846282987) (lf 16846282987)) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 57727649128457) (lf 9150621013826612281444) (lf 57727649128457) (lf 57727649128457)) (node (lf 15436677254) (lf 9445471630853560107016) (lf 15436677254) (lf 15436677254)) (node (lf 1067481769849749676) (lf 8781695098869074690074) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 147335430619140) (lf 12483387450) (lf 147335430619140) (lf 147335430619140)) (node (lf 855780697969049742) (lf 1153019920428040206) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6510272537) (lf 693631313797922828) (lf 6510272537) (lf 6510272537)) (node (lf 8121131093) (lf 11006509092) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671579283) (lf 105564793733166) (lf 10671579283) (lf 10671579283)) (node (lf 2023591) (lf 14898937907) (lf 2023591) (lf 2023591)) (node (lf 6510338141) (lf 8560289126291302236172) (lf 6510338141) (lf 6510338141)) (node (lf 141304224653533) (lf 15838576720) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1297089473536073752) (lf 1035937876733116456) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 8523341871) (lf 1153042459476590643) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041039229124) (lf 8117450176030667472910) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227907) (lf 9445777908613570691140) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3227993) (lf 4630618117) (lf 4630618117)) (node (lf 128105521225897) (lf 990890333439754248) (lf 128105521225897) (lf 128105521225897)) (node (lf 1794187) (lf 8707655911099364409352) (lf 1794187) (lf 1794187)) (node (lf 1144045712696983726) (lf 107762877497376) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1204243) (lf 1008900883859898412) (lf 1204243) (lf 1204243)) (node (lf 4362477609) (lf 1071941381091909658) (lf 4362477609) (lf 4362477609)) (node (lf 16846135515) (lf 90169349013516) (lf 16846135515) (lf 16846135515)) (node (lf 1040503) (lf 8707709969688055742500) (lf 1040503) (lf 1040503))) (node (node (lf 14832377997) (lf 136351925076026) (lf 14832377997) (lf 14832377997)) (node (lf 16711688377) (lf 846775148047990832) (lf 16711688377) (lf 16711688377)) (node (lf 8657838161) (lf 8707556835206096961550) (lf 8657838161) (lf 8657838161)) (node (lf 141304358985951) (lf 140753461313646) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1351717) (lf 9372080988917983051816) (lf 1351717) (lf 1351717)) (node (lf 35738222010401) (lf 1153049056546578536) (lf 35738222010401) (lf 35738222010401)) (node (lf 1908841) (lf 8707863079980758712334) (lf 1908841) (lf 1908841)) (node (lf 3211535) (lf 1153051255569743952) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543626759) (lf 3309933) (lf 1543626759) (lf 1543626759)) (node (lf 33538124849165) (lf 882803942651101196) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510223439) (lf 1071931485487497224) (lf 6510223439) (lf 6510223439)) (node (lf 7315529777) (lf 8117414157129253093408) (lf 7315529777) (lf 7315529777))) (node (node (lf 1745049) (lf 117657945423896) (lf 1745049) (lf 1745049)) (node (lf 1482931) (lf 1062937480976498720) (lf 1482931) (lf 1482931)) (node (lf 123709890978005) (lf 127552744914956) (lf 123709890978005) (lf 123709890978005)) (node (lf 1121531563521933496) (lf 9445723847825856102436) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52231030431759) (lf 123159530176596) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738222026805) (lf 1044938475629772860) (lf 35738222026805) (lf 35738222026805)) (node (lf 15369789603) (lf 6936714440123032567822) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841345) (lf 8707854091473201627184) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 99517413531813) (lf 8412553066105004310580) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557105825) (lf 5903597689503081414664) (lf 106115557105825) (lf 106115557105825)) (node (lf 136904835670185) (lf 8781388854094412939290) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195173) (lf 9445795937305731367006) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188972293469052932) (lf 3416479) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1062946280693858444) (lf 9529876494) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916741) (lf 78074720927756) (lf 14295916741) (lf 14295916741)) (node (lf 2007251) (lf 8560280130087163756576) (lf 2007251) (lf 2007251))) (node (node (lf 7895918115861830975622) (lf 105564391079976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 1062939679999754276) (lf 516147) (lf 516147)) (node (lf 105785658228184424664121374) (lf 8117450174931155845132) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492573) (lf 120958896275516) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122608365592719) (lf 1117002668952191000) (lf 122608365592719) (lf 122608365592719)) (node (lf 16980091067) (lf 127555362160720) (lf 16980091067) (lf 16980091067)) (node (lf 130307766132963) (lf 129751902421006) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304359002361) (lf 990899676335702084) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 3154452519) (lf 9372062987713613070400) (lf 3154452519) (lf 3154452519)) (node (lf 1459212463387459588) (lf 87970057289736) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8389501035) (lf 8560172040397571784730) (lf 8389501035) (lf 8389501035)) (lf 3408183)))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 806222407751811080) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490495625) (lf 9127460872) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 9445804907121590779930) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 14362435670) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 12013748250) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120868889) (lf 8781343810401557757964) (lf 8120868889) (lf 8120868889)) (node (lf 7852433461) (lf 129753378816036) (lf 7852433461) (lf 7852433461))) (node (node (lf 1319067) (lf 102266661453876) (lf 1319067) (lf 1319067)) (node (lf 4362543157) (lf 15570231400) (lf 4362543157) (lf 4362543157)) (node (lf 6510338129) (lf 8707908114877520871436) (lf 6510338129) (lf 6510338129)) (node (lf 139104127525053) (lf 127558113624156) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 106113677910169) (lf 7896161319033439420456) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575583) (lf 1044957167327445086) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041038983332) (lf 8781532962685419290638) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178761) (lf 999920069864292432) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3277149) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034123428) (lf 1062947927477813256) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906480325) (lf 8560136001704948105224) (lf 15906480325) (lf 15906480325)) (node (lf 7449976881) (lf 127554087092256) (lf 7449976881) (lf 7449976881))) (node (node (lf 1728659) (lf 1144019867797536832) (lf 1728659) (lf 1728659)) (node (lf 106114751783081) (lf 16577200160) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070875) (lf 8117306059743079727116) (lf 14967070875) (lf 14967070875)) (node (lf 2089207) (lf 8781532974780047196196) (lf 2089207) (lf 2089207))) (node (node (lf 1810621) (lf 117660629778496) (lf 1810621) (lf 1810621)) (node (lf 9150449853405299277976) (lf 990890336124108848) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345490653) (lf 87970459942926) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358756543) (lf 8117450194722365145136) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 55528894341157) (lf 7084387488397454164012) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862469153) (lf 1153052358504087662) (lf 70922862469153) (lf 70922862469153)) (node (lf 7047274537) (lf 8781695092272004923406) (lf 7047274537) (lf 7047274537)) (node (lf 3391763) (lf 8781650099156684619868) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511141) (lf 999897532962947084) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698602707) (lf 8781641045777941495816) (lf 14698602707) (lf 14698602707)) (node (lf 8657707057) (lf 882793493264105504) (lf 8657707057) (lf 8657707057))) (node (node (lf 1745077) (lf 98966650126366) (lf 1745077) (lf 1745077)) (node (lf 93091568025198314593337380) (lf 12013830180) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101305045) (lf 7231916387398939181068) (lf 15101305045) (lf 15101305045)) (node (lf 8523833403) (lf 9445804912619148918820) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606352326811) (lf 126458870415456) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860085) (lf 1071960077420576828) (lf 68723570860085) (lf 68723570860085)) (node (lf 1053968771944571042) (lf 8191093037137563779086) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 8658083937) (lf 8781650074967428808752) (lf 8658083937) (lf 8658083937))) (node (node (lf 125905424130181) (lf 9298023803242437673012) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197695665) (lf 6936615357632695353352) (lf 141300197695665) (lf 141300197695665)) (node (lf 1117020815994978472) (lf 120956614574106) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3408169) (lf 9445804950002544263272) (lf 3408169) (lf 3408169)))) (node (node (node (lf 900803497552822404) (lf 3383707) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433647) (lf 806241099852414990) (lf 1433647) (lf 1433647)) (node (lf 16443416773) (lf 639588118269378572) (lf 16443416773) (lf 16443416773)) (node (lf 2023635) (lf 8560289137286418513952) (lf 2023635) (lf 2023635))) (node (node (lf 10268893321) (lf 136350717116456) (lf 10268893321) (lf 10268893321)) (node (lf 1515699) (lf 12013928496) (lf 1515699) (lf 1515699)) (node (lf 140202833862871) (lf 9445615748240659480588) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792889672658419772) (lf 130854501072956) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8191210140627843104910) (lf 8265105198911463276568) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12685058221) (lf 130849266335795) (lf 12685058221) (lf 12685058221)) (node (lf 130307497681061) (lf 792711605111881742) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358772929) (lf 1071964470836330564) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15503532199) (lf 1135030264822464608) (lf 15503532199) (lf 15503532199)) (node (lf 125907840344261) (lf 8560009900915381501960) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693613) (lf 999883785980477466) (lf 7315693613) (lf 7315693613)) (lf 3359035))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 8265105231896812109908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026937276696404100) (lf 6936714436824497684488) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 139104127639725) (lf 8560280126788628873242) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 106507) (lf 10201686040) (lf 106507) (lf 106507)) (node (lf 97318524477583) (lf 999897533097164814) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134423) (lf 8781289767206029213708) (lf 14430134423) (lf 14430134423)) (node (lf 1859795) (lf 8781695102167609573408) (lf 1859795) (lf 1859795))) (node (node (lf 101715631349897) (lf 105564659515436) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564851) (lf 655411) (lf 1564851) (lf 1564851)) (node (lf 140202699612319) (lf 1071933684510752780) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224768221) (lf 127556503011396) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 53328528793625) (lf 900818892795314216) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592315) (lf 999920075568562268) (lf 4362592315) (lf 4362592315)) (node (lf 134705812644037) (lf 8781442890692871716878) (lf 134705812644037) (lf 134705812644037)) (node (lf 1157564759124410592) (lf 9445723865418042146884) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 101716705222821) (lf 806241099449761800) (lf 101716705222821) (lf 101716705222821)) (node (lf 745539) (lf 130851011411976) (lf 745539) (lf 745539)) (node (lf 8523735087) (lf 8117306070738196004896) (lf 8523735087) (lf 8523735087))) (node (node (lf 9961593105863866925062) (lf 16912572540) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3288719405) (lf 84667764465690) (lf 3288719405) (lf 3288719405)) (node (lf 1549304248956256280) (lf 7231844329804901122060) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16980549861) (lf 792723699739787300) (lf 16980549861) (lf 16980549861))) (node (node (lf 1810587) (lf 138550545711156) (lf 1810587) (lf 1810587)) (node (lf 3825541145) (lf 16577822828) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329633) (lf 9445804899425009385484) (lf 70925010329633) (lf 70925010329633)) (node (lf 2089087) (lf 129757271130206) (lf 2089087) (lf 2089087))) (node (node (lf 15101075617) (lf 9150593959243499175976) (lf 15101075617) (lf 15101075617)) (node (lf 12819226783) (lf 1062977063395098728) (lf 12819226783) (lf 12819226783)) (node (lf 15638257891) (lf 1071934784022380558) (lf 15638257891) (lf 15638257891)) (node (lf 3178765) (lf 1044957166320730192) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1351813) (lf 3342687) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 806229005090111500) (lf 1417261) (lf 1417261)) (node (lf 1062970472097415308) (lf 8191237149027105013768) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8657952817) (lf 792721500716531744) (lf 8657952817) (lf 8657952817))) (node (node (lf 12147957907) (lf 1144037459983581280) (lf 12147957907) (lf 12147957907)) (node (lf 105564995961000) (lf 98417028759584) (lf 105564995961000) (lf 105564995961000)) (node (lf 53332555817045) (lf 9445471633052583362572) (lf 53332555817045) (lf 53332555817045)) (node (lf 113643749955258445950943288) (lf 1062939679261327396) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 34636831121435) (lf 14228717652) (lf 34636831121435) (lf 34636831121435)) (node (lf 138001528610971) (lf 1112518862144634928) (lf 138001528610971) (lf 138001528610971)) (node (lf 123709958095008) (lf 8191075022739054264334) (lf 123709958095008) (lf 123709958095008)) (node (lf 9445881521099734106302) (lf 990888681219424304) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274414894044227608580) (lf 9150593961442522431532) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197744829) (lf 6493884492663606050824) (lf 141300197744829) (lf 141300197744829)) (node (lf 128108608659657) (lf 87971265249306) (lf 128108608659657) (lf 128108608659657)) (node (lf 3522847) (lf 8781713149551467921500) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 1112518859728715788) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241820755) (lf 8781695088973470040072) (lf 6241820755) (lf 6241820755)) (node (lf 958515) (lf 990879885126402080) (lf 958515) (lf 958515))) (node (node (lf 10268893319) (lf 125354929586206) (lf 10268893319) (lf 10268893319)) (node (lf 134702591025317) (lf 98417297195044) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332690034719) (lf 8707655913298387664908) (lf 53332690034719) (lf 53332690034719)) (node (lf 17114816747) (lf 122057602613296) (lf 17114816747) (lf 17114816747))) (node (node (lf 122608365609119) (lf 138553766936676) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570810925) (lf 1062957276212330564) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731139018789) (lf 96766553096206) (lf 57731139018789) (lf 57731139018789)) (node (lf 8658067553) (lf 8117450201319434911804) (lf 8658067553) (lf 8658067553))) (node (node (lf 6641602578041397330052) (lf 9298167921729048674362) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9445602264933595545760) (lf 8781289765007005958152) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726115) (lf 792718202181648410) (lf 15906726115) (lf 15906726115)) (lf 3211569)))) (node (node (node (node (lf 286739) (lf 3522881) (lf 286739) (lf 286739)) (node (lf 57727649128485) (lf 9298276029010826690656) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503908999) (lf 8560027915313891016712) (lf 15503908999) (lf 15503908999)) (node (lf 139104127393965) (lf 8707863086577828479002) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171595) (lf 11543863340) (lf 1171595) (lf 1171595)) (node (lf 131403519221903) (lf 1112518859862933518) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120885333) (lf 84671790792716) (lf 8120885333) (lf 8120885333)) (node (lf 2007157) (lf 96768029491236) (lf 2007157) (lf 2007157))) (node (node (lf 10404368998033136959498) (lf 125355869110316) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1564823) (lf 14764703795) (lf 1564823) (lf 1564823)) (node (lf 1144037465621479582) (lf 8707854071681992327180) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304224719085) (lf 14764703824) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1297089471455674392) (lf 954873083440300072) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 4228341791) (lf 1071977664975962163) (lf 4228341791) (lf 4228341791)) (node (lf 134706081079461) (lf 8707709957593427836942) (lf 134706081079461) (lf 134706081079461)) (node (lf 1157563659344150720) (lf 9445732872617296904260) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160357) (lf 98415418146824) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925325) (lf 8117360100739585015816) (lf 1925325) (lf 1925325)) (node (lf 131407344877742) (lf 9445471644047699640352) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95667109314694) (lf 1134993976845107230) (lf 95667109314694) (lf 95667109314694)) (node (lf 35737416605737) (lf 990890334647713818) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376087579) (lf 8560009903114404757516) (lf 6376087579) (lf 6376087579)) (node (lf 16443547829) (lf 8781442902787499622436) (lf 16443547829) (lf 16443547829))) (node (node (lf 1319053) (lf 123157785346106) (lf 1319053) (lf 1319053)) (node (lf 16711622837) (lf 17180917811) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313297) (lf 6936669404126758780942) (lf 70925010313297) (lf 70925010313297)) (node (lf 115457138711701987074490430) (lf 140753058660456) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15235063971) (lf 9150611973642008690728) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 1112519965414375528) (lf 1581121) (lf 1581121)) (node (lf 16040911075) (lf 8781641049076476379150) (lf 16040911075) (lf 16040911075)) (node (lf 3293453) (lf 1071984262045827152) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1006706695) (lf 3539303) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350157) (lf 12013633548) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449862223) (lf 999873890375827464) (lf 7449862223) (lf 7449862223)) (node (lf 7315726385) (lf 8707655924293503942688) (lf 7315726385) (lf 7315726385))) (node (node (lf 14295670931) (lf 94568200896536) (lf 14295670931) (lf 14295670931)) (node (lf 483379) (lf 1044923081459916832) (lf 483379) (lf 483379)) (node (lf 1567320846489067610) (lf 9395896332) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1153058410315284712) (lf 8560280132286187012132) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 17044242358287) (lf 16644636792) (lf 17044242358287) (lf 17044242358287)) (node (lf 1126003273486450842) (lf 990895278289027123) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6913040483) (lf 9445453619753585475598) (lf 6913040483) (lf 6913040483)) (node (lf 2105473) (lf 1071953475720052784) (lf 2105473) (lf 2105473))) (node (node (lf 99517413499043) (lf 1026930677881012270) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557171377) (lf 8781280757807751200776) (lf 106115557171377) (lf 106115557171377)) (node (lf 136904835899593) (lf 7231862351899992031258) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277089) (lf 8781695136252470034526) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1188963496369373188) (lf 3219847) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304812884109) (lf 1153019920293822476) (lf 130304812884109) (lf 130304812884109)) (node (lf 7852499029) (lf 5682236762817187397644) (lf 7852499029) (lf 7852499029)) (node (lf 2023669) (lf 1071944679627030560) (lf 2023669) (lf 2023669))) (node (node (lf 10671546503) (lf 95668786282536) (lf 10671546503) (lf 10671546503)) (node (lf 16443154597) (lf 999897534573559844) (lf 16443154597) (lf 16443154597)) (node (lf 69825364418591) (lf 8560136003903971360780) (lf 69825364418591) (lf 69825364418591)) (node (lf 16846119099) (lf 140749300564016) (lf 16846119099) (lf 16846119099))) (node (node (lf 122606218076303) (lf 8265006119719660945432) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953559227) (lf 120958292295760) (lf 12953559227) (lf 12953559227)) (node (lf 107598382910851810972958756) (lf 120955809267726) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 8658034753) (lf 8781641074365243818044) (lf 8658034753) (lf 8658034753))) (node (node (lf 8412526040113556504708) (lf 9298167925027583557696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 693629114774667272) (lf 565315) (lf 565315)) (node (lf 1126030764565946594) (lf 8781442897289941483546) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3473717)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 89464347826477860678582308) (lf 2023475) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 126458200129670) (lf 96766150443016) (lf 126458200129670) (lf 126458200129670)) (node (lf 1135037413930401964) (lf 9445777885523826507802) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1206988890263601156) (lf 12886040640) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1071961176731410598) (lf 1153057303823384590) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120885273) (lf 8191048000041778364428) (lf 8120885273) (lf 8120885273)) (node (lf 8121131061) (lf 120957285662756) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550660251) (lf 13423198254) (lf 12550660251) (lf 12550660251)) (node (lf 2023575) (lf 14899634270) (lf 2023575) (lf 2023575)) (node (lf 53332690051153) (lf 8707863078881247084556) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224653501) (lf 15972810832) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805829785) (lf 1117002670025932840) (lf 10805829785) (lf 10805829785)) (node (lf 8523341855) (lf 1153042462899437660) (lf 8523341855) (lf 8523341855)) (node (lf 9003074085041039229092) (lf 8191237152325639897102) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3252619) (lf 8781713136357328388164) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 3178845) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289417) (lf 999897532694511624) (lf 128104984289417) (lf 128104984289417)) (node (lf 1925259) (lf 8781442887394336833544) (lf 1925259) (lf 1925259)) (node (lf 7449976937) (lf 10738073632) (lf 7449976937) (lf 7449976937))) (node (node (lf 10109185075051814371347) (lf 1008911878976176192) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 11215908654132681343016) (lf 1112479278651703328) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832853147) (lf 6493992581253686394892) (lf 14832853147) (lf 14832853147)) (node (lf 974951) (lf 882795692287361060) (lf 974951) (lf 974951))) (node (node (lf 14832607393) (lf 138550948364346) (lf 14832607393) (lf 14832607393)) (node (lf 12416524441) (lf 96762392371248) (lf 12416524441) (lf 12416524441)) (node (lf 6510223393) (lf 8781343811501069385742) (lf 6510223393) (lf 6510223393)) (node (lf 141304358985919) (lf 7231970450385677025328) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 55528088969251) (lf 6862999537914772619308) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738221944865) (lf 1153057309863182440) (lf 35738221944865) (lf 35738221944865)) (node (lf 7047274597) (lf 8781650056275731136526) (lf 7047274597) (lf 7047274597)) (node (lf 3244303) (lf 1153052355081388112) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723173) (lf 98415686582284) (lf 59927477723173) (lf 59927477723173)) (node (lf 184724396580942) (lf 1152996279988125704) (lf 184724396580942) (lf 184724396580942)) (node (lf 8657903697) (lf 8191201133424225517600) (lf 8657903697) (lf 8657903697))) (node (node (lf 12147957893) (lf 123155503644696) (lf 12147957893) (lf 12147957893)) (node (lf 1532083) (lf 1112518861070893088) (lf 1532083) (lf 1532083)) (node (lf 139103053766869) (lf 129751768203276) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315186360) (lf 9445732855025110859812) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 86441664369572614550765582) (lf 123159664394326) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738222026797) (lf 1062952873400696883) (lf 35738222026797) (lf 35738222026797)) (node (lf 15772475619) (lf 7231862345302922264590) (lf 15772475619) (lf 15772475619)) (node (lf 8658083961) (lf 8781641067768174051376) (lf 8658083961) (lf 8658083961))) (node (node (lf 95119098552453) (lf 9150422829054728552500) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197728433) (lf 6051171642093026263048) (lf 141300197728433) (lf 141300197728433)) (node (lf 1117020816129425576) (lf 96767358402586) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227941) (lf 9445804944504986124382) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110512261111941) (lf 3441021) (lf 110512261111941) (lf 110512261111941)) (node (lf 1062952877965025420) (lf 12013649934) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 134705007206597) (lf 6493893502061884063756) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007219) (lf 8707854082677108604960) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 13423149096) (lf 1253401) (lf 1253401)) (node (lf 417831) (lf 1071955128611618852) (lf 417831) (lf 417831)) (node (lf 123710025195735) (lf 8191237151226128269324) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926889361469) (lf 122058407919676) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 7010483411371519295630) (lf 7896161310237346398232) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472885) (lf 135805256138832) (lf 139101174472885) (lf 139101174472885)) (node (lf 128108474425541) (lf 130851414065166) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304359002337) (lf 999906875724660804) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 6912548903) (lf 1008923977697722454) (lf 6912548903) (lf 6912548903)) (node (lf 1459221259480481796) (lf 6936696422425988169736) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742765) (lf 8781532969282489057306) (lf 7315742765) (lf 7315742765)) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 1112467182413004808) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638012041) (lf 120955406614536) (lf 15638012041) (lf 15638012041)) (node (lf 8523735147) (lf 90170691190816) (lf 8523735147) (lf 8523735147))) (node (node (lf 1171471) (lf 15033524320) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 792718200235491354) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120967193) (lf 9445426597056309575692) (lf 8120967193) (lf 8120967193)) (node (lf 16980582645) (lf 130852890460196) (lf 16980582645) (lf 16980582645))) (node (node (lf 12684894363) (lf 105565196386356) (lf 12684894363) (lf 12684894363)) (node (lf 8120639541) (lf 16577790056) (lf 8120639541) (lf 8120639541)) (node (lf 8657838175) (lf 8781695091172493295628) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513900345000124) (lf 129757136912476) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 123705863954585) (lf 8265096200508301541416) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114341567) (lf 1112516666208354398) (lf 17114341567) (lf 17114341567)) (node (lf 13208400242012188368994) (lf 9445615749340171108366) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3211529) (lf 1044956066809086032) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3342685) (lf 13221568645) (lf 13221568645)) (node (lf 8560081976655523119240) (lf 1071955126732570632) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13758931085) (lf 8707709954294892953608) (lf 13758931085) (lf 13758931085)) (node (lf 8657952873) (lf 129753110380576) (lf 8657952873) (lf 8657952873))) (node (node (lf 10403111059) (lf 116561655455828) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766697) (lf 792721498770374688) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698569883) (lf 8191093036038052151308) (lf 14698569883) (lf 14698569883)) (node (lf 2023655) (lf 9445615761434799013924) (lf 2023655) (lf 2023655))) (node (node (lf 14832607373) (lf 123158187999296) (lf 14832607373) (lf 14832607373)) (node (lf 67624059232283) (lf 1112510066051481648) (lf 67624059232283) (lf 67624059232283)) (node (lf 123710025212065) (lf 6493974567954688507918) (lf 123710025212065) (lf 123710025212065)) (node (lf 140204578824415) (lf 8191237171017337569328) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88253503491431971867082756) (lf 9297996777246626889772) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96718788228421268288241712) (lf 1153057310265835630) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8121032805) (lf 9445777878926756741134) (lf 8121032805) (lf 8121032805)) (node (lf 3162395) (lf 9445732885811436437596) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 1044912086343639052) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 9445723832432693313544) (lf 14430134419) (lf 14430134419)) (node (lf 13577380159482921549904) (lf 8117450185926272122912) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 954862087250788484) (lf 102265185058846) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 11363716799950966136882) (lf 11006828580) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16980386013) (lf 792710505600253964) (lf 16980386013) (lf 16980386013)) (node (lf 17114833147) (lf 103365904662576) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357582479) (lf 136354475212896) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860077) (lf 107764152664132) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 8560027918612425900046) (lf 1876069) (lf 1876069)) (node (lf 8658083905) (lf 8707908134668730171440) (lf 8658083905) (lf 8658083905))) (node (node (lf 99517413499013) (lf 1008916279774150708) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197695649) (lf 7231763262812585050120) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925227) (lf 127553684439066) (lf 1925227) (lf 1925227)) (node (lf 3424553) (lf 9445804952201567518828) (lf 3424553) (lf 3424553)))) (node (node (node (lf 900812293645844612) (lf 3408255) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026184060943) (lf 1112485874513608718) (lf 61026184060943) (lf 61026184060943)) (node (lf 1098999269653364932) (lf 8117206980551277395980) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023603) (lf 8707863089876363362336) (lf 2023603) (lf 2023603))) (node (node (lf 88520954929289) (lf 138549740404776) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564857) (lf 12616958003) (lf 1564857) (lf 1564857)) (node (lf 123710025162911) (lf 990868890010124300) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792889672658288700) (lf 140750105870396) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627843072142) (lf 9150548914451132366872) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980091061) (lf 130853897093200) (lf 16980091061) (lf 16980091061)) (node (lf 125909316706469) (lf 8117360104038119899150) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304224751841) (lf 1153029265336959044) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 11745419427) (lf 1144037464077221984) (lf 11745419427) (lf 11745419427)) (node (lf 125908377215173) (lf 8707583853505326350344) (lf 125908377215173) (lf 125908377215173)) (node (lf 8389500973) (lf 1044919782925271066) (lf 8389500973) (lf 8389500973)) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p39692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ec43e880920fd0dd63a7906320d506160718375112e3bbc1cb84350d2a423428888a90eb61b040c288a520c6229a34ac8b1115e1d6c45686bb20c606121bac0e3086a1df444b81850e9e0e5c0c18091011a1e1444488a70a7a0e2c0a083750efe03540698353112a229444d8893064a1a547f1880b05bd038e1cb80e3114e1ddc0c184df0a99418e19d900a8efb143c3c2469d8122023c1ce84c981e205da071c0e3112d0e5e1cb889f0d3a13243be8886899303542644785830602440478179211d1df604781830122061c444839d02ee03c424a889c89930e5c44f86f3086a10c4271889b099214dc7a3469d872e060c44f88970ed6038c836818b2126221a1cbc3970d3a225a1cbc39703060fa409e854c8bff125c44e43978d3a225c3c2877d0e9e418c0c18091011a222445488a52116423435a83970db21a4429e872d10f621f4438814106a61bf42ff8379111d0d0e1678342a0c71a740c18091011e05e427f9063113a225c1ce878502ee22940728497110d418e0c1869d20c6225a83dc091011e0c0c17f8176a0c70244047907a8d3b060c8448eef0eaa1a7483188a88d3b1a7444450898e9e1a74844818301220234047888920c605e427288a90d6a1b6484a838d0e5a221c43d832310fa20240a08353077d42560c190938122023c0728177070a05e427288a920fe1ad436c872d1012424643e887a8d3b42240c18091011a050c1c590910e9e06140a0835301a60354449889b063a1a7416f880b077d424684481830a994226844853d0ed23bba844d089211f2224846c091011e422c6f481451b01422e048808f02920534696508983060244047906302f214f477787551151421e35d83390da142162578151021d420e18783eaa10341c404b507f8122023c07280d302ee224c1d1839d112a3f8c44b507d8f6a20564378814a0f70e741f5830302ed41e67f887a6a0ef0fbc839c03520e602524cfc5d5133d41d61f7809720e70fd4838c7b1100e2072837c84110da209a407c80f102221e2071c1830122009400b801d011e41b40bc8509075605dc071889f0316221a836c8890312227a0c2c889030a221a3f6c8690fd91ff643e87fc99170e9c14a48918122023c0468cad1916054463842a5854a2242835c897114a1d6c45442f18d4e0cc416a837703b60bc2830c5750d19217e35d833910bd417635d85d10da1232e35d885e918b232c3ae88c4a0a707ec14a50018d061c7a463c3a90c5d22e645c876f0eda22da3b0c8c70ec11f6e3b6905c842f085c17d90010fb5231e82988c68fe30e9483047998f321fc216fc2cd05bd41a635e86df0e89419e048808f02f202346458c9718de0534444504d89be069c048808d209941964538765112d418e048808f0a0205e2830c09105ae1bac1a848c7917a1dc44634867901a21a4433505f8d4e1c7a82ec757118d414e3ac875b116d219604882d720a505f63f5886482f305e4187817ca0b7063c82cc7a920af21bc3e550478756411a82ac6ab0dbe1c7a829c3990691411e048808f01e2411a828c6bb0d4a0cbc368480b90161fae43a87ea8fe71bac3a4479b8f361fcc17d504f901a1f7e43487de90bf1a7c368485d90be2172826c37b0281412e36f868ca0930a2418c48b991721dcc46250478a120602822c2d70d7a1bac346504385aa0bc2820ce8f1dd6096466448c99192232c3aa88b8a07f096c76f4341859e0d0214dc1b9042d0a6614c830d05351c960d682068e431c943388720a07b0b5c372834ea0771b040748459091540e635d86a112f540de16b8348a0671aec81950358d521c8a4cec2fb200220222cec6bb1339166635f82010ab216ca1f6c5990ce616721f4c3ed05fe0fa2819c3390d461b52818c33704850676199819d021140be1ee83cb063140b6046826d088a010c04e485390a6205e4318816a0570cc41219029861a0f927f5c3350dad20ce40a886f106526960228fea850b0a1417d87e310d21fda4d1c6bb133d26860468045087e02724cfc3390dad1d8646588c50ec222e24c0c331066e06a2441c6710d0611fa3f2c25f01391cbe35a83950e5e0a14441885f0fc925fe19b80e90211091616d80eb03f908fe11f8301048925ee19c86d481c70394071850d086a00a24bcc97912f625fc2468980933b0cec36a497d92fa26944d3848d134125f64be89a3091e267a4bec493093226724bcc97712fa123c4bc4977892612644bb5027811e02ba812c2050aa216ca811c6a10d9d1f9e3d4886f0fcd408604780ad015e01fc03e80f1074e0cdc0fe409b8f4e026a80fc3ef0ac600c41fb4797812e1eac3cb881707ed40763d6901b90ae20f280cc3ef0ad600dc1fb5017805e084c03850158bca10e2809c81b0fb321143ec501189721a32807c27f014d403625e84388faf00cc3eb8097810e025a805c69f0da5029e04480a6a01300dc10785670385401e11b807ea00b0cdc11e486190ea2182801c7d510de1e7a800c87d0fe53ffe1cd829e9ffb09f41614ffb845201fa7fcc23100fd3fde3d38ff590da1eca7f9c0ff06313fc643687be9fdf1f0443787b48faf070c3d588630fad034606280d1005107f635f81fd06313fb60e681dd00513fae21f8404936316dc2e089b09fd307f42d94fe781d2122a111c23504460c627f2c06708313f8e18e8355077d3f860e481d70051) (q (ReplayFast.packedGroup 6 0x1e5e1f78796908300ec7f14835811642123f2c08d0fc91cb624f89768b471adc2d1459f8d6e167a2d0c6b70b410fd61f783f487f30fbc1fc43f387de0fca1fbc3ef07ed120e35c84828d8f1acc36346b58d6a1cb2398c6b50e611cae35a872a821b022c08641138116044a088c08b0221043e045810e8153022405442dd859a0b72051c0890145029604480a4812b021c04a4099810e0262408c2d721ad200640888008fc320443f047c790221f1a3dec8690f79201e434884a8f77201c3dd47f790de1fda009c86f00251f5643787d4816f21d405b482390ea21ca410c87510911ffe43a87fe8f8b21f43e24805908a20123cac8630f29207e43188348feb21b43fa479190da1e423fcc86d108110ae411842a8fef208421547f5903e10aa17dc7f905f51ef63fb82fa8f271fd417d40b78f7a02da009c79300251e563ca80128f231e4400950ad8122023c0bc5063807e101282ec6bb20c522f622f88bca0730ce482e50238d76408a7f5c6bb1fd525ee35d897aa04b1afc812411b8122046a059c08f01651d1635e874486a30b5c1a8434f85ae0d3a3a6c6bd0e991d1e35e87468dab1aec36a46d18d761b42367c6bb0d9d1d2e35e874a9fd31afc7f445b38d7e16ca0d9c2d9036502b604780ac813b023404e4fe78d823f9a245c6c1091519fe33f90ac8ba3174481c42078b62081a8afc8150f3d45762d3868ca2b7012c21d84770b2610228a0c4b5228145661438724a2af0a1c18c51558aee161c346506d896214fc836515387b645328a8c04703d51e5e01a82590ad61e5a8a6c05b2299453e1e4828d058d453602e8318864f42940378327042d1e9640387a4a29709647484085846e020e04180150109452621291478df2133a430c0f90a5a0652336c2fb0cda21843fa5145845e0c620f8c27703d307c400d81e8815f023c0318291015d450e0b48318a28312cc346513f806a1e5a89ec52121c54446872862c907320e443787cb032108e611c83188ff70bec40887faa1b31e2c86c878c8f8321bc3e047cfa2221f3a89dc02701bd415e82b8838a2731b243c7513784a6332a89ac21500e544ce3cf87a990de1ea2898c3bd1dfd44be1298efa90af012c202483d907a215c40c512d89361342853c6e90e9126d601690a6936726cc4d48759136944ae02c9129807601ea893c73b052618c288fc39d223e05fa1a6c2d707460d32892c7a910de1e7c891c0f900dd448629984cea23f0c0c1f144c9874e132288ec2e503cd446e22c868ca23308b4082807aa22f00840f551158042079a889c421133d444642b87a2a21f00d42b18796a21b14b4266510b81f201ca884c1490a42441e07c818ea20b133487bd0c310511e8621d90f680eb218c3d0807380ea0004039510388da41da880c30f07c543de87b84e2a1ff11dc23890e4a1fb11e4271419d81ca067287dc7ad218a065287cc049081143de23b847121d143d63c58787066a0f8a3dfc7bf10da204a879c1fb052d43c640a87ca86970b5c1a550ef8f7e21b43e450ed86760c62875c82f0fa7201c3e950e9a1ca10e2873d0370de143962f685eb0d1902c604780b0a1c70edc0c850e183da0b9418c50a38a82428a86fc7430a1d437633986810e45436e39c8630a1b31a7c39150d78dca0d2a86ac52121a703e40ca50d186660f8a867c519099d43360828318a197040403e480390ae200a3d8c8070f61432602c9026a18f0644862c8570f9d430e4378838a18314a426750bf8962143a85ec4b10e7214f428750b7811a42da85dc43f008a162c20250b9811e42de02c80aca16b00b404b50b38d821af428850b1885a42be36086bd0a1542b618486890b6542ae2d4862ea15308b404050a7812a1e9c3d4886d10de1efc3cf810f001201c2365c6cb0d19429601680708f87215c3e150a38e72143a850c03f0101427e38487130d19427602f841d0829426e14a8634a13310bc2d4862ca12f0f341ef8318a12b10c4849c2db05b200a2847c20d037d423629485371ce5422e2948d0aa11316a420d8414a0ff14d47c347e9908a1fa283dc7390f0d41b60b2850ca0cb20bc41f904d88ae1094266500ba016413428e85291f7d41368058fa50a2a3eaa805c51f0a6a14ac7ce4fe384720414040499f809210ec23c8402919b057c0b1831890ab211442a48c98096101a45ec0ed09151fce35e83a50fe51d2635e8748917702ec01448b18672090a1a4c2d7069122be46488af11761d4445e48af8eb61d9446648ad80de1ece3d9886d0f3922a6048808f10f70c0c17f818090a341944524825809e202e04b87a910de1e7c0374785904a10aa3bfc81510511d8601a86d7812e1b4e22b869d8f62201c417434987460d2234ac6bb0da517fe35d899e872f218c3d043758d761b5a0c5c295040a18b2071c397114e038c0c1837b07d20dd407181830ef2062c3c2437581c60e5c82688a6831710d4287869d0a15038e1cb80e3114d0616437885081c7038c0c1818520f60dd42ff81830122023c21a81790a1603c40bb83a3070a139444f8897115222540c586b50dba1a5444345ff8e9e1df43b04375872e229c1ba81850122060c047817909fe41ec071880b1dde1dfc45285ff110d202e3a7906b0efb1aec805437581c622a40c281830122023c07281770746225436e86b5072e229c1c2831102f213941ba86958e5a) (ReplayFast.packedGroup 6 0x48a298dd2f508ad4c662f485e7262f11f4442531582860d2c08d5313a2de4c4634e92eea61f02dc22b530da35a1e72985c6bb0bad489e30d86150dc2489a984c22b04c20b223cac7950f554c1e2c191d0a60b059405653038d0e17ba980c82908ad4bfe2f485e708ee11c434652fd87c20b2297dd1ad104d4be6298814525ef11349798456a5eb1eec41752f3904e3fd48b252f1828a0292977c53108ad02de3d2882e8027004c05b8792a5db1c5427152638b22498a975c81102354ba634e8094a5cf43dc269510f82ca443a972c1650a1d4b8e2a88414a153041485452e18b5a0c628c3c031230d4b7e2f28630a5bb1eec3c2507da0fa0fda96dc47109154b66116821d1fc202e418c52d787ee206c40e87d90f4a070c96ac00b00e14b4e20d90baa5a300dc952c46d25494b3e07b80dea007400c0e152cd806e4b1a809d01303854b2e01480cb03dd4b2601892c788da4b162ac883d07e94b0e10482c2a5831e9403852bfa2ae4af60b980aca577154434652b9897612e494952b783fe06ca1fcc0370ad60fe295ac4ad0ab14666952800323314ace2ac883710763fc440b810f00060fd2958d0c30ab1496607c9258a47b108491e52af8e7218b2956d0b7074e4322955c175216d4aa6279848108254a9e13f80a8a54b4a8c1fa486d80be10544368412a01f114c80752a3907a4732950c31f0d8d1f7e3ef8218a53f0c4c14b529d8dd60e943a3529b82de42da94cc267013926764ce83bea52f1f3c0c75295898212fc949c57b0b1a1a32948d1cd249e4a3e3dd883ea51b05148b25259809e4962886c58b03d91566236910c840308042ac81b2a51710744cf528580b2455c43e9284a513157c3eb528786324a16082912a90670fd441984a08473089411c5199895a499428d8ff123314a0e3538596a503113c3fa527f851602ca8abc0ad22ae409a93ec3a1069549ee1488293063149e62399228a4ef12440c7527582e649ce0ba8318a2af0e9c8ab51cd8a364732938c79f24df1ea48b7526d817a49ae2428462a4d3162c8b6526783a600a2932c149095e043a923c06100c60c628a1c43d248d05b60b69142a4c709840f45261a45210e2877c4ad028a043c877818ea4bf013c89247c3895a05143e1810ea4bb00840f6525ba1ca403292cc14d0a42493c92bc18f218a1ee292ac79d1fea493a929c03d00f949460348318a49f11440a680a4a49b0294925cff7012949262f2900d81224032923c59123f1491607c9174a48700d42b19241a45a025291fc24b012d4836352920ca47b10f42c19062a37300f48dc523b807601f291cc45102a202a291bc1cb005148d60b290b8a46702bc46690b8a46300d41258567245f025c916d07107ed48ae8fa87b4a45317a4913c5e70d19489630b84390de612a42685223820245ca8e1c03f0b22098411481eb0042470a910c7b10f09487e8a0868d0bd210e2904c5e50b0a482290ec58322d9486e2af83f6a4331fdc4215217887a10e290ac5b324271a1c2455211841201c2907c5e5215548361978694a41702f423152098af247f2903c24b041a44ce85a91332149481600587d6a2bf00b410991c722be4292901c4bf0d194806887828f015e058c0af88cd04460f6c16351ff909a20842b651fd888218448fdc719228210e28fcc5e504c218528fbc59122d947d63d48096a36f00fc8db51f390fa01ea8f8c70f0d1947be22091ed8e2a18428f5c43d083a164483151e9807e04048db516384c2458a8f3c2671341479602585910811478e3c7878d23c31b7c3a651df874a1bac3a650618b0241828eec5510b65476e3ba871ea3b302b40308318a3af116424551d5841203740f4519788a6465a8e9c55f0c2947462f28614a39f12b40895163807a08a4161914f05920a247f99162a39b12ac2664ff3820e3fca8e5c48901e9469e25591a6a3931ec404a51c78ace0fda8e2c1b907ed470e080807aa383161430a51bf8f5202528dec6a90e3d46ee0188817230d46e6118807aa36f107402f807ca36b428c39c9194a3671ce428551b1863246be07580ef005146b67fa80a48f871f0c3dc80a4a3571bcc30051a98b5210428d3c5150999469620191a38d5a165a8d0c05f0051467e21990a2a33b40ec209519ba2be0fda8ccc837099945368a6807aa32f013c8075195886618b28c9c279059115e60d78578a323007c010914d05ca07b41ff80dea31f0f840d4518da112106c00a8406a31717040385189846e0b1a8c3c46d07e946160d68028910b11d43464801900222128c1c429099d164e2bf85930d19460625e90a2a2ff1a842e285510b2d45f639c878a81ff03fc43e517b807e017c20e807ea2ef3fc42569177021d45e63de8880a2ef00443fa5173807a45ca8bac04f00dd45ce114807aa2e304040d451538792454a8b7c02d012944a60809128a2db10ec0248479081145ae1479026a2d300d41fa51678836267a8b2c04f0149458e8a9807aa2c3094c85a513781f6040c18c45798af216942ae510f851e02c217dc85d05f5440e02780a6a1af000405350858a1e41de37583a5069541ce0a88835204300240524fe38b5210524bbc065211121f61108233063121d603280ac90e7013c3d38ff5014d21be21d9062864f00b4193486d80b24082434c08720e5218e12891369097021c881484987de443a422c08720ed))) (q (ReplayFast.packedGroup 6 0x519c0be8878a30b01a48c24e578b3610f42cb429b8b820a6a6e4cdc902a2395a34dc69b05bd062e21b808f03160a62a36c0f10301516e3d7809690ef0bac0f746ff8dfe516c43b546b856a51a63b78eee8d2f0c842e186970ede219a407c3a105291b1e34885c30d8d0f06192869106b21b6c1e0880f0df9519e34b82dca8cb0cac3559042a8c71e0419a877ca8c31b1468e545f811e34f2a2ec2591d29516e3f682dea87b0244a1e545987521d2aa2bc3a10c6151560128017241a268c0f654538b7a168a8d6c44d235a45ba462c4ad021e41e404c47db8fb62312938c02d009e49c4038544f8abe27e2352c6a5289d5116a22810e80ab015402b87bca8a30e741f3544f865e1b52a26c32f0d4a410aa25c09706da200e40187aca89310dc21882610c2d511e3a4862ca88b1094052544384fa0b1aa20c7170c2d50fe1cb806ca87b0e8481b543b8e3a185aa1cc89f005150de39e81670a1d0e261c484f2908f1eec4235435866e0c62a19c37907d150c601e82e1045a079aa17c24f0131505ea0b84a0a47f00cc91f542d8972142a4dac087136950ae0328028a72b11449ca5429a1ca4caa134c04304d20272a13c3b710c1509619b823aa8470e5c88550a9807a42a2a10c1b30051507e02f807ea83b120420c541b81ee065287bd0f7099d50661479330a82f207c415414b80aa052c052530da61a01baa0ac143075e064288bc015222d504e01085990829504602f84148713211c3dd80a4850b0e24142540f828a06443e587c90f823fd405480a3084a0024087540d85d6079aa05c0651fc5502610e81ad03cd501e05c80fd01bd501680e8098a80708a416454018b1e15f434653ff833621d29fec44b08923e32990c42d26414fee01f8406a7f30b3c1c787faa7ef14dc07c930ea7eb1794220932b214e10e29f9c585088a09b48e853f18a3612ac8a353ef80620fd29f6c53508ad4fae2109062a55312ac3fc8ff50a36493c0a6804d25514fa602782a3037242928afc04f22bd4f9e1068070a7cb094c04b53e38af616349f0d14109c520f61fa883d09954f7e078848aa7bb161430953db82b621d29ecc4cf239220fa9ebc16510e94f5641d93d3902e0fca9e8d07901294f3e38b8612a79b0f3c9e5c22705914f26258853d25d94f1e43a84ff12914da69b4809890af106c42b525180ce49429e2c43f08054f0e75187a6a78305bc08d53bf81ca14329dec0450811006e013801b01bd44ee023913b03dd4eee0189244a77343149dbc82d08ad4ed61ce817b06060f9a9d9c44908ad4ec60328412a75f0ccc1f353ad861e0bfc08450eba1d6064a9d5d299089a1b4a987c04f089a4c3c037525d802a49729d4c143274f14dc0c753a58c923f7a405c04f005a202a9d1c43b08114e8629b8456a73f011c06f939d804e07b29cdc52508ad4e661ab891ea72f113422b407580ea1eaa9cac15122c94e4e104807281b3095404b40c981b203240145391891625e29c7c593140b012c20449bb84b626ea4caca05132e16ec4ca538d84c24cba9c5c04f261a01c29c4cf2b270f096c77c538588924e0e28e8456a27316a4317829500ca270e2458418937f093c81f8eea937b1c4489c49bb84aa3a724dcc9b9138626ec1aa89be93734e0c4de835d13714e0e1ac8363136d4906018919b24814e063bf8456a48300c403751f5806a025a839c44d014d3ce622688ad809e22b40534ea39fe23fd42289072998315d48a04a09a47228243da800323e927e601a924081db03b401449f78b5e10624bac25b04b23a8a4b8c9711e7209547564971849e092c75a449f81d600a224accc10ad634721e1c04f01450aa61c482a903ea0f0a249c49f092a25cc2498974892b125c24a89fa893f27dc4b8849f13f14dfe7fa937d889a02a27f2c5af1fc94dee3bf83f2a6f310cc950c42d0c2121e634b92a08f331e6443c47fd8ffa21c2502c5c30b7a28129bbc03520e94dd621993738d7e1af43165371805e3fbe0278070941b019c20a4a0b8b961b52504d2391fde20d24bcc9790e5a281e50384950922282a503ca0909362832396c49d0e5a125c5034993932617042e18a029327265c2df8992a35b013c8d687a6a6df20a4977536da042043a9b5c4ad021d4da680e84cca5634ac441453678df24d9625684cea6c720a49ad5361895611243fb535f8d3a4a629aec3a7052d4d6e2948456a6971ea47fa934b01294d6680d84d2a6af00e430d535587aa0b129a9c03f083a21b28f9cff323e54d4641e84d0a69f0fd441e84cca69b05a494242a3805a013c88180a5214a01bc1c980e1054607d4193534b800202929a4c52908da115c3bf83f4a53300d404a43c386420f0a30dc4452531184e309842f0c354d1e10285b2a09f00a484981ff06310f0e10c904f07854d1637086e308714d0e19d8108a6830e54395533f802a00840f7533d8526058c058533b883e017c7f15339887610e2819c5d12066101a99bc78d0f164cd634f897aa27f0fbc89f533383024cc60329026869b045c1a6506fa0de13c2997c5e50c2d4cb636f8748a19f12ac86752dd8112054425792dd01494cae2588438a65300cc12c8096a64f000404a53258e7218ca3efc7df10ed4c8e97492ee8fcb177c37986168fbb010c3f2456d8fba15b2990c4330c291f7641087dc90cf1b1c43383bea63f14f48d9531d88ea) (q (ReplayFast.packedGroup 6 0x8ac30982c30516204448288f3126215b414d47958f2a04c455c4795810e1e54556804d015a050c5be479587de021c55a8795009a02b255ac2cb172a2e8416283d71569174e2e982c8974302ac1658b95156a1c5c1eb8613059252ec2e98414972b0a3c2f2937322d618c416180b101de0eac1114a23960e2ca42258a2326262c3a5c7c5a929952df616982cf006a04b404a87a71fe2043454d4ab582860b4c1678035012a1e9c3d48ff1105204345ca8b7d171e2ad40b7949517412e56583844b006a02543d4882925de19145ca51c185860b141988240927340bc160449f80b2023c43e8077093d21ae07e912a84330864a6a47e19272188c4994219a69a533410c880128b51b1e320864517610866220806b05420bcc17b82cf059a16d4847823723820b0c16485e905160d2c479891d04325134a3287e1126a24dc43586c6a99b4d3438e8441265e2ca4583945b046e0b241eb94cca69b53549a68b0ea383185c16782cd046e470416182c905165194408891ca9b31dfca4a54d5814229d29a6d4bf00b202b481383a705962a6c50b934ca02700dc80952dd88a24b728bbc08b22ed1a5e15a869687831d941e054538062448a847c26129a90c7e017908e82fb0c7c0be41f783ee514aa2ad02328a950de2a094368d8f1d8c36354d784b602624dfc353137d25d61298974a07f094c81f472d81ee1cb28a5c25b2295532e147862ea99300dc8e354a7805e471a8e5c0672395470613091c0a8131114a5354078076501a9a1c03d2811282e3518a0aa30303a49a1415d82ba4602a32c37728c94f1602293c4a77b10fc9de45798bd615e245ec6c1117940e635090388143028404494c915590b4630981c58e3a2c3a050c0a1006a0714a6594d7048e09ac04b87af0fb20b4457d8b1920122b6aa6bc0a129ae1c7422086170bca2ca40e294e0a9970714a6b94cb0bca516aa65c0a1297b1c7422082650c2d516ea708b28a8770bac0f441c5838a4cec5948afb0c922c1a976c71d0c250716a6b80a104ca08dc3c88ab9038a04b454d4aad87de1e524b6c96b128a1d944b647df888250ea3c8c3d50591071616982cf29b1028657f803507de022416982d1038a093c04b87a70f225324556844101422a6c04884b7202a2ca43ef94e0838b071457d47df80be1f7c7fcc41f15c300f47fc47df80d6071457f80a10be252f4a7187df1536047455c47df806a025c3d788050fb252a43ef94cb15c11f7e179866905ee199c16782d1059a52a41b6836915c20eec0df87df0df50dae1dc836a955b071457f80a1297a00d45568b3b049e025c3d788052952047456541c5a5da00d4a6d824704c2516c57f87d91632071456d54e384aa2b6aa6dd4d708824bb405082cb29b6538459485e5271a47449b987190afa450480a80911535538658c8641160d53763bf83f6a9b74bb457f8adb1632532e2b393aaa5db00d41f7808905a60b4497694db048e532aa6dd2ed15fe2c1ca6b844129ba2b6c2c291f929b5537601a83ef01120b4c16882552997025ca6587a6a5db08dc976824704c2107c1f7803501120b4c16880970f4e1e440268aff15b64eac2af80a10bb2169c2d6803b03662a6c45dc09111754bb605092ed29aa53740938aa6a9ab08dc01e858503d6184c38a841f00425352a6fd20d0bad5356a6a8080a9bb4bb456d844115fe4eac2af91d129b7184c5948715299b191459753ab806a0954a668096a5db0284a5e8aad16da04745658b158a6e4eaa050d4db07de022416982cf0f2a4a643d387ab0f523fc475188171052043408980a109522c54a5e8b0f088214fc583916927da11949768b2ea9b70b4c1678ab929b3051483cd29920f20432a6bd4bd161d535682e85dc853b0e6c14e54d38cea1a52a68c829299f14dc9cb54cd8f5e1f64a5954cb8f2253260278a22a98f08c404154c5895613caa61c62709e953063a48630a953093ca5441c5806a0b44166856704aa0712a5fd29920f2473aa5ec035296e2c1a8e7c2d3059e473a3cac2d305a200d43ca9298918f231c31654bb8aa217247f454b9806a52de2269348a81b011ca0654b58b162322a59c2d1059a00cc0e254b1887e1f72a57c531099952b620e9062a11f0b44166908ea9530b3c16694a8a95712d494954a9876e0da207fd4a900fa03fc03f54a980ba016c7f9887d0105529e137809ca94b159c4fc50cb8076432a7fdc03d1ff5401e01f8421200d528e414949ea94309c48e8549f889a4d6aa4ec0352691526e22593a0a93317cc3fa536f889a4dba8d3c46d234d525e037839303ea038419340c7818e00a28ddd1bb0f555256224851708ad524e2329376a73711249cd5491809e493aa47c04d2245523625584cea917094c4245423a8461eaa92ac04f24aa448a80fc2152502407aa44d29f02f5521e0189348a09b4fbc40c8817203620ac8265485884a115aa41c8d7092e255aa40c6a30d9d4b0e13e92c2a8ff10f487c547d872e20ac9ad547b90564e82a3cc4cd08924ede80d93b6a8ef11349b1d16f0f524d8aa3ac4512551479621e91e4a8e700fc20e8402a5e7113497992eea8e3204c40e8ff50f4a029c1558070a027404c1fb4389829a114428d84ab071151be05d811aa8cf113497752c188a20292940d2c1103921e62559280900301648b5472b8abe45b21c8c3910dba0d04400872a82fb) (ReplayFast.packedGroup 6 0x22e04584af243213ca939d27b01662e3c9395505a756333aa81d01b256954069d58f14a58b11b425692c4a0871a1c339847f280e04e482154ff824605ea94fc30f253d53f621c86290bad53ee2b59012a9f311b441954f782465392a7ac7390a7a1e32a79c36302f953c62368ee4817f02fc01454ef85aa0b640f654eda19253940fd8303047953ae16d82d501bd53a62988f50a9cf000c9b554e5a55a05ec85b54e3827209caa70c037269153763e0936aa8f7205ca3d54db8efe5322a6ac30d02f553360938c9aa99708b410e8318a5c34e6c6715119a406446497054bf81ca0c62a59c1ed03d60bac13b54a981fa02e407a47258e4a0c62a25c14921c54eae02c808f275600e4849886d083e512c7758059011e00e4849886d083e512ca2d54658cb63a12a2dc65b1e55512e32a864d1dd14eae66b865527271934672933b26bb18ec67452b388da12b4959534d8c9a18ec7b04f638c9a19447b1530b8c92196c7ec52e190d605ea95ec46d12a94a162368e74a4cf107c42092e10829487e664865519ad480e01e805902e6480a88cc03d00b244640b6511d807a08b488e5211804e079a901d119063147660ba9157852602c28a2c8bd005142a625684cca0f30bac1c14e83852605d40594ba1877a149c0c84b95843e45125c7c5ab0e492df642a860089e7052425784f2878f0f1c84f878885eb022c17a4b6d897a51ba5a7c87526ba4cc259dd0a906312cde2f28b8e965f14cc587c3bb03212bfe0478059007a424a57dc28b01620e741624adb83ca499a565c2d505b207ba55fc22705ca07a255cc04d2422445a556c2551d292a9ea3781409543407404b4a9f80c24af254dc42d0866185a53ac06510ea057c8ab4a178d7e1b0403284188f8b09842c2822b05e607a416a87c493af116423f480190023a7a4eac28b02c602ca438c5170a5e318a402c3d507c23bfa400c2551df91f163e28287051624cc11ac3db046a0b223e2d02701620b0c030816304450f1614783c5267a17943188aad058a1a141f087488df70994976467f9d1a148c740449f8a2e14bc741407780ee4cc4145828710ea0164047803b10d644ac8498105250a1e54119c6bf083101de998828b10ea200402c82370466127c03b8415082619fc07881fc893f08cc11b933105160a1c43a880100b2023c849886d0f2a106435f8599093d1b1e220921e8cd31104308843309c5199e147836d8bca436a1b4d4dd27350be622482f5895e1fd2169c0f727250b461138218859f12b42558dfc859b521426742cb8a62149478d41578a4a14ec7df410d815a05a48ab40a1814229d416586c701de091c01a809705a61e9c7f887af100a275426280a105f219a417a8667059e0b342f882d103062bfc1b6836907721bec43887c5023a2a6c089810d095e055a363c03501de091c04b87af100a0b2c16782cd15fe1b1c57d8b0701de09841238035012e1ebc3ec89d508822b6c4eb94b30866157c30849d781de2754220808f13ae181c21c49d781de091c01a80970f5e1f6450b8adb29661ea4414937708ca1104271851313ad285e1308afa93af157c22b844b0c22179459442cb93aa04dc4ea80ef048e00d404b87a71fe20b4c16782cd160e2ae40968a9b0596044c21287a91052115c1be837306f206244e849d5961e03bc12389b788da4dda168cab905a22bfa498c16f01590b4601a82d0925308b403d49258f5a406c8d348038982480a3f0c059219503bea2780ee8d8f1bcc1b6467b88924d221b5c42d038b10cc30c40ef81de184c37981c506d61b1c33d8b370fc23bca363c803297e1b1c3f0811d15411f8616782cd006a1f82363c11d153d19ee16782cd006a1b1c33d8abf0fc22b021b5c6130de603bc16782cd006a1c5449280970f5e201457d8aff06d62cba492cafb049e2bfa401c2cf059a00d45a78b3b0fc3093ca2546c7806a2d3c59d8acb05a3093ca548803012d071630981c505a252fc08e8a9a838b1c740e28b6d297e049455341c58de6071455c867ba53214c43d6901b08da134a33cc44b293903be07794d48c47108c20a43c582ca02c2165c2d3059e41e214dc0212819086617081e881df086416182c506620b2c0589027073a03bc0318a17063108661e286c705962ab414d8287051619ec8128ab904320b241ed86790c461af449946af8d5e410a311c2cf0fc22ca210cc21905360b2c556867b204a0a2c14383c50c4519e633c834a8c470b3c16683f1165224c40ed891d124a0d2c31186eb125124c616782cd0482288c196834b123919ee1458287078a1b1c1658aad053608643098ab9136e0b241ed89330cf624c24dbc61305962ab4143828b102226dc11382cb126221d433d88cc936f0b3c1668241065a0ce44db89d713aa538c2df8b528cf319e44994ab58706047c1a84a238ce21a042cd4933919a4762363d44f0d8d24c61678287051616cc4088931126616dc58c46c78c260b2c556829b0432288c38a8b290d8e2c1a556c28f0bca532c8b5863105860b1405880ef07560cc40fe43c585360b2ca2d828f0bca532c8b582c3058a02c40778331078a07f23cac6c101e20c62335c319035a50322b6c11707050bde38b932c85e71afc985429b8f2a16d415082f305ee199c33582cf0be20a6c3ca82cf15fe538c48293310516204456d86130abe4eaa14dc1b50b0a)))) (q (q (ReplayFast.packedGroup 6 0x49961f88a7724a20c640f894e5091235c2919cd6d237318ec6bb5121809e1e7c3da90a522060824a215075a30e35ba5d0c14917413ac62368c5e97771bd48904b27a4ca05248dc47bf806a138c23290748223044477581110f7e48cca98923317761efc3cb811126ee07c431d846d1d563abc7548b272a1619447584b2797761efca468797246604440f88eab0c763abc035809307e2388443a806529ca14dc59352338f7e49cc9198131207d48ce9398bbb0f7e5234035811107e219349bb913f03e211942af806529da53947738047011e01948498a1724663ba2939cbbb0f7e52340358111006a0fc493980650c763bb4a72903f1c62120429b80f9106611b409e8ee4a4e752343df8093008e2eec0888035011e19349bb809703e211b43d58397102e53b40328a17212638c47738ee51dd203e493954ed977618ec0888eeca2d300d41fb91690abe53b2a46cbbb0222305c31d8eed0c9a4cec7744bbb9dc604460888bbb1e2949de3cb8c08a46701948ec84892a3249ec5ca82e502064e7a5ddc7bf04a62eec088937708da04cc7874bbb82222eec78a4075841a01d491f4bbb8f7e00d408893e50f5a4314129923326ee11b443a814324322eec7795233822238da7b9c48d24ed2eee09e8f0e919b146ca4641118caa3dcc3df8111119a192476d824b26ee11b45dd4f738caa1efc0889541119a1974a9a87ab102e45a42368f73049625c409b8ed09ee711b40f8923302ca16a48da81331f912336aa081110f7e2334a8d824f04a619240988f72aa371efc0889541119a4ddc23686490caa2eee0998fc6919b1954466824f02623bea466c65d119a0fc49bb846d177607c4919c1331f752eee0b2952500ca476405894e5052216a48da8bbb2a363f220b9c05929e248ca088c6550f7e05cca9381111c7d52ce09e827a964f13fc13a890c82e738fc3df9541006a3f7c4148649273619740b991c9103905ce8b4846d1e622c9c7938b231e3e05cc7994fdf806a46fa0f8c4490a3a1d820b9c047006a0fdc2af8093217a05cc0ba8b95296600840f841118f7e4ddc01a9541012e11b43d488290c921eb486287a71fe2024c1f8853727361d8432e81111f8e3f4c7ef853d2a8631ac43a93a981f24ea2aa1c41f138a04f413b41118222550c7dd81271c1d550e43a816f1bc10446085811100ca4ceca728875266203c41d3817a82231094032933b29ca21d40a184ff0a120444871839112c5550632a945aaa7f049477d553d9e22547c6ed5237817248da1b8c39906e22042a9bd537227d54ee31e864f1f5d4f469e89264aa7306bc01455378ad6158c7625535a47e3a72a99c32b063154c612c8e8ea027159c809552f84ea2422a96c4491fa554ae2af913eaa53197432d8fdaaa4f092c74e5525a6ea42caa91c065082a54869988205169d487e23695208f7f1efc097921eaa434d448c3551f889e0bd2a8ec53f0962437aa8dc5a90af214fc2588489090a143c39f868d0b12540290fd21f199d54660b280b2aa2f18ac2eb551591060d42826c52908da4132a89c46527dd54460a18874a3ff47fca4a521f8f7e04bc90f550f85ca0cf2a86c8292929058e20a88750b5a058c0af808384723fcc041550b82ca42f2a80c319172a1b2c2eb48cd8202233257fc8bd0831233602c94f1007a01ec50b8875043a2bfc46654f1807a041c4944ed987360f923dfc7bf1db253c4a808ee290a70fdc4298600aa130ee473855019c6e307409d95011032431409c8ef3076e218478745c78b8e1062a80d1871e1d4b5601890190ad60934106881d20261e9496a52c9895a4b22a7cc39f0e9553c676c8ccea4e700c41fb855f153e01bc039804d041207c693982e5027a07c276cc7bf243e53e476c94f12a01541631d8e50aa0318ec77654fb82463732a78d4fb1db238c4032803107e25394240813b0a6e03e4a788832a9ff050c88354298e2250a2a7ed3491dc915662ac8425269143a623d90e8a9f73b6460b5359a6b22062a3dd47b20311bb6376834ea9f33b6477554e5882610642d48422a75716c420c4ed98caa3b6291bc0bb02f547fe4148815230d3b6671f8a17246e47fc09d865500ca3b6410693ab103a1e948854ed98c9200c47688edb0a62196ca7c8ed8a3ff19548ff541d835e15728ffd1ff259f192479851ff808648dc018813b0cba196ca72939b27421154a0e806523fe4b3ca7cc5a90832120407c94f8a3ff023c032909323b23f247e087390b5218cc316909908320a442198489090a0c648748b9523fd50760188fbb1f9a03e423680650b52507441954f78e7e18b2967c03107e2108c07c846d00ca4b3c20954ed88ca4e7aa72c829102a4eae8c38f1ea59f1204419529b81f214dc0ca52378caa3092901c73f0de147fe366858929f916862a791ff0b4146e60c79199816a4b3a3dfca1727563b8c9d595012a0a1efc88cc63d1e2d410e3278f128f7f0fc43df9119255a02bc85b8059011e04ec8cc94ff00720c0c07590432841466602c94f701fa46e288cce370f7e446409194e529da21aa88cc13b16124ab405790b700720164047812329ee44640759237280e11943278fa71f3e46646ff47bfa5364ab405790b7007204ec0b9814300b22c249018319020a01ec1048e951bb63c3c12694fb095a003c08787bf2031541e3938634a4330edc871849b0319) (q (ReplayFast.packedGroup 6 0x55fc193887502b64f5ca879581006a0fbc9008f291bc6112489f80970be60bd43d3550f864e543c998474da3c64cdc4bd86710e99543ea879585064d54f62618438aa1f54f41158327051655e49eb8a1710ea55dc1f0950f14ea18ec584550f8d9a478c0cf950eaaef18ec78c553d864e4f5c43a815b0bc20fbcabb90190c7654f44095581ab02091cabc957b1e6a0f84ac1957f9e2e55fc1935581864e5604ac2c5e1006a0fbc9eb887502b656142b183f710261904a9e55858c763c4aac0d57904b6201412395812b0708ac164558184b255daabfd331051e55f63268f2c85a309741685201a4023c5aabdc2591d3d214e2b58852aaf30c9ca0c86510c723c5a900cb0d161248025c0cb811d3d55de31d8e94aaeb178491055738b5246a4506862d118e122c3418748aadf11443fa538784ba0b0251dc6370c723ec251cca3b14720c62392d25109121062193c725064e4e1c424956eaae308a488b9222a70f1c9412d8131270e1934779556f9e5e1944789530d809e4c32ab6c6bd0c6555aeab3913eaad312ac26555678ad6158c74d55658f3e1ed415155618ca230a2aa7c6511dfd55360938e02aa1708acaa75121a16a1ea489054df8076507a5c1c5a9170545a617292508e4b1c947fec03b1f6f08dca0f47258e4a09647db8ffd1d2a0964602825b0ca22014a984ffd9f6e551c3924fb78e4a096c7db951b04563ff412d8c0f18313ff61238ffd20f93ede392822b04b6303c6b44725864e1c947db8c150f2e4ddc23681331d81305601a8097089a1eac3b0879726ee19441cb8c152103126c8ba4fb78e4a0c9c6b68db18ca235945c0c56b227d1c9639283270be244fc48485fb04ba254409987208e4b0c9c01a87251b622e0407b882518393ac614090b4970308ac1508b811d6216a431c93770266542a758c22b170744fc9bb855f08ca3ac25c0c1b50b6a00d462b8b81170642d4140913f26ee3edc2af84650b523ac6a6f939e9b6335b4392c327006a36c407b8725012e1eac9bb8651072e45d40998eb08e4b00d4840810301f61c92607c3d52a991c961158327006a0fdc2af82f322d20f24115863b0ca2303c6e28a950b5249443925169864e0b1c607c63b0ca22a546078dc49b6308ac19380351b62025c22687ab227e4ddc3b088170abe11942899561241a45a26d8d565034e08ac19385f1006a0b2412e908107ea11b401a83f70abe011c8b4920d039e175c206813301961c846d888510051559601a9565245f157c917556584560c9c01a908107ea45a4232920d2ac3175c20589789ff7017c7fd555f8d761af43c655578202557a8c9cef3098f0974a1d4327a3260c9caab84c704b23a54aa4c2592a6f193474d44c7aa6e00d41f78097089a1e9c3268797227e4ddc3b09549098e04cc7674327864e464c1f080350452500c16382472aae5584ab1cf130ac648baab0c27d045200d404b844d0f4e193431d8ff5163e2c6c79680a7229e0a240268ff322e5555eaab8d6caabf017c8b9428188a6013c3d387ab1fea0e5c05280a7050201ba193d193064e55769218f12a92f11447885049a2ee1e9a607d14f2091139e3cb8d58864f464c1f095570c9a139c19382592a62303a193d55723260a8419380350c9a1e5ca4b432785421e5c19344e7aaae464c273955d0c9a0f84a98863b18cd55768c9955709ce06d401a864d0542525aaadc3631205525e04b87ab072e1e9c7fa844d0c762ca46338bad009e440c052949700e1139e32683e109ce54c461144e7836a0a84193d55b006a025c3d488290f560e5c3d38ff5089a19341f78457227e5524611804f2206029403881f50726013c052806f0286139c07090bd17322e74193555b806a025c3d488290f4e113432683ef08ae4ddc89f9549098e3c72aacc7971aa1555e8c995558c9a35ca8c9d19329db107c02f90caa91b16a4a768a0d291a088aa4cc2591809464ea4c91930f2e3012aa9c803023552660999498aa9718ec613549984560f84a4c824705915266aa5919304565264aa7c03d283f107ca0f5499aa9e554401a808707de113404b913f26ee18ec3b087a718ba131ca4c554f84560f84aa79551936e3132aa7c035010e0fbc22680970ec244fc9bb87a70be6157c3fa82f30952131c51a844d0ec2144c0f88c590e7246cc3c685a9090a1b24888554b8266464c1f0954b048e500c5ec554d84ba0b22aa5c9b71add551e12c8d50aa4b04746945193a3260f84aa3952504b654c4a8d5549810e1134a4c5525809e5492aa3d54704b604c46b45547a326551601a80970f56205c83a554388da362aa9ad10308a63c5aa92c035216a4ddc3d587a9072e20a403792730d55542e2368fa28d5711b478745898b121aac0f45193a32609641f0950b2a4a3a54a98c04f048e00d483e827d0582082403885fd2335549612d824707c208ac160827d20fa546e0988ef2a0fb00d422691030bfa41f2a85d19304b604dc6b454ed8b523f8c2ed8a0d00d21b3418c948d851a1cec3195193a3260f842a18035012e1e9c7fa87ab072e013c03780f700e208240d482c72887050c13e83c2850303841c98281064d49ce24d9396a3274ddc09b8035012e1eac1cb83e10be2024c9199273232608240388073009a3f8c2ea849d04f22442939d23307c208ac8a782c7051244fc2af82f300d616a42eb86cd1ada) (ReplayFast.packedGroup 6 0x21264248fee95e73b1c2268af2958b091c2af8af5158a184c97687171c5e06e49388035012a1ea4414813118062fec58f8bf89c5f00d404a87a9105204c47128e2f163e389a562c147006a3b3c22680950f522b145794af58abe091c0a38d7925da2baa579caf515e655946084ecf9d8e314c762c1b924e135e60a38d74963f14bc9cb4aeb806a02543d488290f5a406c2af82471aea184c37987171ade35b46bc852f05992b160dc92711849212613e82090581139e6058aeb2ac9051e0a3807709ce2c7c01a9563158a139c01a80970f5220a458f88491d63533c6b94ac589ce2c7c56244e789ce096c7798b1f09ce17c432693889abf0e7c3184b838e0e1e2a144c2891705139e0a3807709cd2e0601a80970ac31ea4a6844e789ce051c1148b810ac1176e35f86bb0bb5139e5c08eb11abe139a758c4e70f2e3a545c08035012e1ea44148797028e18eca678e91a676358a6afc03510921e5c04b8d5f1d8a1ea4226882925de04f47674c158ada0d441c14bf385aa0b640f34b8f9056533a5c1c28d06312e062fe89f8963f3ff40a34b19a6be519a583c46d183d018602394ef0042018487045f385aa54ca10bd1250129051e9218217028e3c4a10bc147042e0aee3268c22842f051c15d85f3160e2e044248035012e1eb4562956b163e43143d583970f2e09741508b1d16323be40588143042d2c7e01a80970f5220a4562939b2ad61eac1cb8849227e157c55c80b3008e2afc5658b1f1e4a2c2c93a4b818c7621247964b2d83e239f2585c065043616c48ac4b07828e0aec01a8849158a061c6b94ac590920bd471e45f3828e0aec424863b04fa17cc6b9828f1e5917e63cb8e9a830f025c3d488290f4e3fd4226882522ca061c9cb42bb828e0aec562864d160e2c2caaa80b1161655544fc85f127122c7c58d808707de157c2fc82d1098e086c092927522de377c79282f90f4d2c2e01a93f6960f0bd43268e3c958b09f42f99555051e490c31d8f2c8577051c15d45698a7a45f215dc7972a6d051e0a38c1d057615a45628b2d028e21d489f855f028616d41508c151de600d404b87ad218a1eac1cb8797160e2c2c10b4b2d8f2e051c74a421781f2514c885818d00a2014c19083b1042d2b160a38ac504565172562c14704b63bcca2e88ada89e131a336d059012915a60a388ac8ac354ac2634147828e0aec032916b2a9511a63669274867f018c5c7414797060aec5628b81028e02c40a18035012e1eb48628bf2828f08ac89f85610ad2157c31d828f006a025c3d690c50f56205c1cb87a71fe24ddc5968b2901f214dca29910b230e11a43b0800900a2014c79084c7084a049c77e8de3021e0654089814706420cfc3364b81806a2e0c04b8ac505761eb4862863b17024ea40584bf381f24e9a5c0c28f17012b1615d8b830c760bd45628bf2982b08ac2634bf3816201941f88e410b52539431981f10a1238ea5c1d16f006a1eac40b85fd07ed2b1617a828f0c7639023bdc3d70581139e3cb82f51c3d0aee5f98c1d17e60bd415d8d6d1706139c01a804f216a1eac1cb8071041244fc2af87970b6a0a843bd8ac501f22092562cac515923ac4737477b8b520b0c16386330bae09743bd839f18030cd41f344e785ea139a5c1c247170651725f9c2bb05ea30543cb8e91089a44843b08bf304560b1c89f855f05ea1e5c31d844d0ec22fcc11586510a6e30043bd8c0297e714dc5f951218f2e091c5c18c049d232f6460ac035182a1134748882526ee3a8624d87609d23091c15d8b8304b630543cb8ea12a620f5c7484ea18f2e19447504d45a4de20a260ac2bb006a351404b87ad218a44fc2af863b05ea30541159121058e0ebc3bd929b1a991dee2d486330ef6175a890cd45182a08ac01a80970f5a431417a9121058e0ebc94d51218ca2353a60ac035012e1ea4414863b0f2e0bd469d8d63273616a46ae86330e7230526a2c2472a8e2e0e11582c2915b0bd471b43c38a6e1d8215dc8ad183a22b415d827d1ada013c5c190b50f4e1eac7fa839722060f0c229845102864ddc17a803522421aac85e8f1097070aec45687971d2a091c12d958307ae3bca456c2bb05ea22b45c1844d1a8a1d8429b8bf4a0fb14dc6004d458f2e3014123825b2b060f5c60c4b8385ea1e5c01a8bd517ae287c50e822b170618ec89f809717ce157c3d4828d051216a441485d70d9a4e6c18c872517c52e0e123825b2b060f5c5ee48ad857622b4115827d0be62e0c89f855f05e6351414682890b52175c36692649a8b17cc9194b83848e096cac183d71ad122b613e95590be700d4226907d10e6025a15dc2bb0be63074115827d05ea00d44568d45009e209485a80f70f4e1eac7fa83972206114c5c19121a24639ba6a2c2f5006a35146d4913f012e14e407c855f0f5a131c8628ef31b630eec0ca48ad845609f417a8035048e096c1648ef307364f346b68db1051216a45848b0d1c6e03e418c88ad0e4a525a6d8cd6d006a46242af83f710263fd4a9a45f385ea517493b84e7806a139c412879701f2389215dd5610be608ac13e92010b52464c89f855f0bae48340f482bb1b6211348905201806a464c31d9377012e1ea441486511b8a49cc79c5193a0fa36c63288d788be73054a4c827d0be5305660a8db0a313096c8c945f3a0fa551a193c3e123110bd619394192a1e))) (q (ReplayFast.packedGroup 6 0x2c1e0a393970a6e38fa3bfc77f29912bd612a8ef895e712b46ff4adf87ee157c3094aad955a3bca562d04f04060c62561cd6904aa354253cc7150a8619a2412cc1904aa301215cc2c1060229e2141d44f0c2503be01a80ef05060ae4412922f15864ddc5628b5326ee2e049424ac595863c4c9bb8465089a1d8428986690e2a113401a80970f5220a45c093ed1d112b0e099937716a600d4a5b8f1c904b3ff44124a7985fe0a7a412c82501de29e4547c6ab26ed29e641282b901de06e453c487190e231642918c5e94f300d457a482585720a0c0778035026648bc53c8c1d006a209407c8e3694f311343b093770a2611943348715089a1d840dc85370a6a300a15cc2b91ffa35ca50fc315053d1e4611b82650f210ae615c8d7290d300d455087bd8dee433a197c16b06310ae6077937708da35bc6b680ef151e0f0c22581f10506110401a80970f56205c1fb855f26ee11943de8a1f143a2f8c5f384b110d217948e882b9202a0cbc19d8023002e037a3dec0ef0786112c29b8035012e0a0c3d5881707ee157c37d87ad218a0e5c0508147054203e4891910b00a601446b48195031e0e2c19083bb0cc2216c53c87bc951f34f40778a8e857316a431782b90bad234e4a7849d11a52a3e099937708da2a3a434c5e50b5221a44638724951f55145f04a8d84ca4f3a434c5e50b520a2431742cd889636da141c0ef05060b347fe81471f5a3ff40a38035296e2e047e081331d090b3614180ef028e36ec9bb81471b4a0b343b08da508da14dc6d681331a950b36225933b1b810a0e0778d7905060a8e0a38c248507051c01a90b50f5220a49bb882509364e5c78a41b9a6ee00d4412844d1d4103be166886901de091c01a89f9012a157c3d4957110523c4c7588e3c81df2a3416682830372095412380ef006a02543d387ab1fea0e5c6118f13163a0a8a546c2cd1ae521a616681b904aa3a6a166cffd0599139e41493a0859b2a34023822b048e0a0c2c281eb035a2afc9ee81b906a60b340c1930905860e6c56183e6859b091c0dc828304aa0b3401a80950f4e1eac7fa839709ce38dc58f8bf489cf0fbc434824701de139c0998b0689cf00d404a87ab072e1e9c7fa89f907de21a4099846d1e1e2c4c2734a8d837209541238283059a03bc01a80950f522ab46028adf089a5592166ca8d1aa2011c115858527ba2fcc98482c305e607ac379839b004a06b46b68bd9053e45bc90487ad0f5235bc80d882905992a3669e8bd922de1eac40b813320e90a0e0dc835305064e22456c6f709a50a0e0a38035158a0a0c6bc80950f52534478a4283828e091c14182371e2a38fc22688ac850708dc01d8d4b151a2a3c1414ac59af2051c01a89f9012a1e9c3d58ff5072e3c546128b21164a139e22693e886ff114498641b98372139c562837f15e52d4e2368f9e95e72c547894ae5828a4daa1bfc37f162a3bca569c8110c250dfe11b803b048e0fbc569886913f211942af86130e2e0dfc57280df003e2bae20f808095cb417420f85dc95ab158404a4ad3828e00d41f7813d10d202543d48829299e11b47d04acf883e104a562c1b91ffa3b3c77c4ac1820200ec02f807a915b00ec01a8101058601ec13e804d2496029a3bfc77f272d139e5608d688507040403d9153059106e601a84e705063bcc61e8d8d16a62d5422689f9012a49c43d481b92ac90a0e2738283115a3c4c1238ac5089a00d44fc80950abe1e9c3d587a91fea0e5c41494670df62fec62d4ac5889a051c01a8c65174a2e9c56281b515a922b66b984e78506060c123814709ce3bcc45681b5008e08ac5698acf089a00d45ad8c3f16ae2b52569c22b008e060c6c78acf8b0a4f7498482c3157e07ac1cd83e7035a2b0e14f8779213247e2456c28309ce3bcc12380351ad2113445689f9012a157c3d387ab0f52184c7fa839710522feca339397187614ec38a8efe915b3bcc0a38ac3187d139e273822b1159139e0a38ac109ce3c5460e824713f249c42af82090c260dec16447e3903a1e9489144e7848e00d456284e713f202542af87a925da184c414871728ce4e5c29d8c5e89cf091c077844d006a4c4c3f183f70abe025493892ed0f5206e42734ac5828e3094561c44d048e051c01a87e307ee025493887a903722bca166c53105992b0612381471aea27e4575855f25d90a0e5628ef3006a0a0c0da8acf1a822fdc5608ac3181d2b3e7798035159e2b4c09994b718752b4e1238ef3089a00d404a8ad18f4e1eac7fa839717f52b3e1f781332a8621a2402c7050d190a0e56282831c651f8e409881d1fea1e945fd4283958a3bcc6b482831832091c22680350fc60fdc409881d102e3fd43d2882b22063fbc13e820905824fb440247e3848e03bc2268035012a49c43d481b915ca5592141c44d048e051c01a82a11d6a2d6c61f8b57009e3b141fb9241102620747fa87a5220602947f7827d03ea0e4c070820904221ef416087e3100a19141414ac5806a2b140da8ad3026235247358bfd15a22b3c607c44d15ab46fcab24ad385d606d41238147006a08ac0f4855f0b0a0fdc409881d1fea1e948708c0f15aa2ffc7368ad3054711341514c0f8456303a870c22b028e303c6a54ecf826238f2717c71d08821862562cac513f12fee7f792c322052c7e0278fef089a4b0c0534af5a96e307a33ec67d08fd) (q (ReplayFast.packedGroup 6 0x20a441387c11fea2c840918a2096c70b5c16d8143028a0534552949716c52e1e16b82db155e525c5c354ef9fea209c9ad54e5806252daa68c46529d5443616c82d522192b46016844d15a14f461fb855f27d131661148c588ccf2aec04782d905b6199c03292c9809200a2867c43d0836433a333d4d127a22bf43338b0296cf14ec22b46678cce049c0478307061628dc0a38b67051e02c40bd84b116462eee220901496cf2caca728b61889614dca554b4d95ba292612a8b00946f0c241838a2b85fa0c2c528466780ee0c2418382fd06160b5c3338a5b14ba286452a8ffd25922922333cb4d00ee0b5c3338a2b16c62d9c5b08ffd0a6245bc55287ad095a431480d84cf0de62d8451582d705aa21840a083af04ca0e0a333cb4d00ee0b5c3338a37146a3ff494c8a21171b540c3d6466790962e1c5c6916f0f5220a4333949b1721199e3338b970cae2cdc5c44b4d800e2d345b0814714b52d3603b867705fa0b5c29894ef14562d8c52a8b6922de3ff414787ad154a406c256936517761bcc37c8b6b169a0f5c39c86330f1216a436a54ef80ee0c2418382fd06160b5ca778ffd028e29249648a18a9df051c52e54d1811e0b6416d8065008200a29e8d4d129dd085e01693d10012085aa7fc449262553be183830b09ca05ec43a54d195fa01dca688a24a9cb01dc51254d1824e2c44224931329a1537614785e50c5d5346224808f05b20b6c032802900560124020934914a952ae369916ea3430b6416d91a0a753017c9d4549980b23ac2a4bc4bd02354fa602381eea75300ec8495287944e192451f51ab8882489c38c8612a28b019404793b1082a22f42d69420937b1604363446980ca023c234499f842601ca43cc065011e108c234d3b128264512003c63b000d0a2e24484850b4e16b44de408b8abe46ac271400780ee0a2c5e580070116051c621813d189a14b443c8077024a2fbc50b8a2f027a3134256804900ca106c91993b1082a302424485ad0066096404b87ad203618e49b284cd18ae1bcc23283d71706101c27e85c50f11022e00385e100ee313c227928710f2012403b8065011e106c09e93b1082a313424085a70b5a022c5f780bb08d1001e03b8ef3000e21e403b81471886106c9d4899f17de313437c852d26ca20fc3d894d6a58714b4767400780ee313c9438007189a267c20d88798c6e3142003c25b010e17849f88837107e21e43d88007012d4a1e03b9286a52f4a5c039522180ca285c10d8227258528ee3e4818e89e7157c232840688d34884014408b8a36052404584f300225374421428b999e4fa4145846914754b0e93a80aca06b53fc43a4a3b8c6e3c4a234c02d1476019420d93b10bc218e423484ff015911a601693a9012a1eb480d87af10aa019420d84150b4e16b49d884850912023c0249093142e11a478c83d7213e2e0a234cef304b611a49618fa526ce3812234c065083610542d693b10912023c8498a170be240bc5c186f30c02157c2038405206a10b439a84690a1d4ea60328930851700b49f48a3b051645bc01680870bc218dc3d583970f4e3e7c7d38879001a448a145c02d27d228ec2a3804900ca023c20d93b1082a22f42d685a700520a2c910814085170254032841b082a16b42d38049011e00a49108ef30c3a1eb480d863905164ea2910d23303650a2e0328049011e106c20a85ad2126285c145914b8606043251dc08f00ca01248498a17133e11e48b6843b0836049c91084b12672154c9368a3b096214f42718711229548864cf841b0bc218dc0438dff1f4e12bc9e8844f012a004491053e9828e3c025c1c78f0f161b3439e8318937b40bc29e89bd0d1a1cd45c1507984ba41e29d4cfa527e23eaa981d30326714e9ea88818ea607122c34193028aaf155c2d952c38a5a3e92942cfa50a363eaa904c58b24110a2e0328a17205e4a1436691e30f1a0a2c1d580b088d311a43c6529b8f5a406c29684d2a50f051c621528582da49fc18c527781b24074269527380664c8a660c581198149be2cc81eaa4cb02ec0a052338456162c263522f84c62682909c16f01654826025843b0809480638e8adea32709842c88612a313190463251798de6134a8acc7150cd1454e10485d6a2974d143465125896652aa890c7150c25438629282f8a19f160c200507584ca160c976504f90963c3a810c44504ce4006020809c9ffb05bc5b64edd8df23bfa767c6f909a50ed61da91789d8b036c0f44eb5819a00a2758c03f21253a8601d807d01aa4f1217cc4af0292021c22793d1012a00443d387f905f2187c27a40d9806603626d2c5471291363e2cc81b3242610622f7c5530bde19c42cb48d58f2a2352273c4e7012d35e674982591999317e77882551d25139e3d484e694932924523831894a32944527831898b300f45f94c3f8896112468c4c198cae349a57acaf51d35303e33a900090d721ac9434adf806a205456f4ba78962110429e8ba697f7190432b8edc974f1c543df4ba589fe122a0abc53102ad2e062998f9c9377452c4dd4b5b8f6a1edc40a839723160fda5abc59922a12d561dd853903212d4e83b8811051a18c2592c37d01bd26ee4dd8efa963b089c10d8318960f2c746bc8147006a02543d48829160e3c52590c14520424daa58ecd79163a051c78a4b1d806a04cca5b81471e3d2c4e4a785bf1295) (ReplayFast.packedGroup 6 0x290417e830b060e0c2454e8a38970f161458d4b638d2a175a5a8c2d905aa011c0f6404385b20b54021826d03cd2c5e2f28309060e1a2c1859138954b093c57e4a8780762a1a551c5e508824caa54cc10129d52a1e0f781d70cee1a2c08094eb026611fa52dc23d00f5290e03b8110947f53bc0534a3d925e248c1ae8960945704cc0eb41ef83de2c8a42cc89511260d5444b41ef8092199c0f78b1a848321649f6866083df01245158a3f147a07bc0da8a25009e113480b82130f3a3fd4053827d148644cc1208a4894871134512804f03de405c1cb882b03ae28f48f3813326b6296a51ec66715fa196c58d41ef8cce2b7418482fd03de28f41308242947f107402488992341199e21e8666947b0b6416a859103d928ae53b804911170b6416d808f2855199e2c1841b0809090618482fd0482075c13283d505811566047949883af199c0eb86551645075e54386670cba192432d81d7177a483c5d941d78cce196c0eb87170ab2110444585e50c2228ac2c18b1a9457199c54381d70ab2222c2f284c50cb619748558aa29117075c2ac86670c92222c5218abb01321eac3d48397105228ac51f8b689457196c3248bab0542287491e8a3d22164a1a2acc1d70e2e199c32d864911162a1c55d82a106120bf451587ad20362a645d58b910ab22da450e923d0b0628f411d861311de0ab41bc88f48ab300d42ac4a998cce196c54385e515321124318873921562e6a54cca2b0f5220a455d92ef162128ae4458a430131222e1848307111628aa543c6670cb62c6c0eb83090cce0a8418382970bca197432d8a99154a2a1c5d98b9716d61c7452e4aa59532199c32e830903ae0a8418382970bca222c5528a6f172e2ac62208aaf8e3a513c3084aa583ae0c2433382a1060e0a5c2f2865d0cb62a641f88a8715471a2433b8bb317121c5c22087df0c2209ac2cd4a99957614c426286670cb619741508309060e0a5c54c8b1b06120c1c14b8a9d8bca2a1e18483070d160c2c5434a9985fa0c2c5d9933b021215345208a9181f2235a52ec43d0b06184251fd39b174e2e8a0ebc66705420c1c17e83e31576222c1848a5d04e22c041db889715220a5451f89150c0e192415588f503ae468412190ab16552a4618382fd07c6225c1388065008e424a52ec6671486297455d4a878b524abc89c4a5d85420c1c17e83e316020edc4834a439116199c5218a51946e093c5804a4391160c2418382fd0616290c5284a55884a4d3a521c667048e0b6416a824b15ba2874581803525321eac40b93d0943b012c13581ee9117237450e8a431116199c5128b0315ba4b545918a478082502250ec66714860a8418382fd07c62aec58083b71439290e4458b03205a289401886670542044455d93f714ed222e09c8b011116199c55d82a1060e0bf41f186850cee0edc51f813b0e4528fe16b82d5123f247c495835d128528f651f820d15ed222e445866715760a8418382fd07c60c2456e8b01076e287491e823d1636083c47a4a1d95ba0a8418482fd0476289410688f49117011413681ee8ccf199c55d8a1d1115237604688dc946b023402290929117222c53b48e9a91e4222445c44d111623a4514c1451443533c50cc8292696209a474c88b11d228645428a20943323a44458a290f4e3fd450c4187805a061a50cca2505ae0b6c02791ad249e050c50c4a29a2de026451e812504b628a2474ca911539222e474808d11ba222a50cc11b097a2c5a445ca431fea2864445844d148e28d40278b8722c9291e4748123111623a45588a21292e2a94022853105fa0c2ca338829218604e4551810929a23b3a521c827143223a4445812328ce2aba50cc13b11d3222c5238a43024e02442268a5b0a624c6c52d844d014a4594026800114323ac4a5b8a549117113452e888b14b6237e543882728cd222e183830b021605dc44548dd80724682445ca99011a051422686850cee0b6416b82d505b62d8c01c888b11be2374014804d014a1ed462c81390e4623a45a84c59a18611340448531095a1fdc2fa84ce96c70514226804116b228d429884ad150e1f2441b818f099a03dca684b59828a11348b28ff5104e533a577c44d028a45943da90c3009e022429884ad0f86133c00885f50fed2a660a286850cee0b5c16a88df11ba04e45ac872311d30d744744a5d827628da50ecabb0cce2bf4184830705fa0c2c50e8a5d14a229dc54c8aef048e15862b0809895df316456e8ad580662b5254cc145235a2892543cff51fe22c82538d4a701dd297650e8abb0cce29c2521c14305ae0b6c5218a47029a046c25e8a5c9507098462c4a7194e2049c54e4a7194e24be453b8a83150e28d45578a9181224ea2543c44d28ce20a441387a91fea025404c8001005600cc123924f014a050c5b18a8703df0b6416a859103dd2a1e16b8a9916da2bba541c44d05ae28645238a5b14aa0244a338eb1104e01347fa924f014a29740a18b6c94e34be45388a8314b62a1601693f69507113416b92f32626540a538ca8314e22a14521843d2626112c2248a9124922a1aa81ca47028605345b68a5ca5f30c2418382fd0616294453b8b191621287657e8abb0cce4d5c50e8a7725f2048c54e52f9a5f204ec5884b87a49e050c5c354978a6200c45389467261e010441480f7102a544ca754a1d943a113409d8a3528ce))))) (q (q (q (ReplayFast.packedGroup 6 0xd844ec53e786020c4c08452f5a7364bd4927529781f24a5a9e8c03f083a017c04049f593ea468e1068c07842a3a6a4facc3d041e301a4dfc9bf23451d663ad8758867f092c4fa421f843e0cfa9e6c6552a754c2e32a930aa69b19549a64f638caa3d8a24fc531093d29d612e93cc940f285c53a43c1870e0f02396c72d140d21b6445886c9dbb15f476e4a9980762a62137c44504dd49b625c926ca6a715649a953c982ce54729dbc05b29514e0e35189d6a6e309849ee4ac783ae2b1a5bcc04316f1026e043809aa597011c965534b841a00b491f87d70f56002ca1f533d8a5a4da2993c14525654be682c9298a4bf497c8b752d5887e017c12f900716214b0601f858b0462101c0f480db21414aa695483890f4e4c9a95dd05b22dd4a9e224929b904e4e0a8cac739232a46ca948c45101123fd43fa800d249d4a1e057933d1265499e02f9266a393114c0a291770f4e025400080030f8547163d494a2875b1d0c1e483aca34740fc77d519da76e13328c8c41d00be08c42c590a1230746749fd517d8462507a886c05f15c143fe8168a4295bb20a456e8826a0071cec3c54ffb805e4f9a4dec57513793f8e02286669dbb06bc5dec5af14552ece10693709757106ca464ba380620e5c40b91c51fdd2e6e01793f6972f00bc8018fee9723422400a86668b2f1a1c2cb4b89918e0a525c3c62d118e429a5b5c0490ccd2da6236929b25312d76811948121f12d3622992a69697122c2094a0d941a475a5a4c6f51db92d0e1299526967b244c2fd890e966b1c9c27849759bca3cfc0a88d7a92e325d44b84b3193320a5a337c66f0cee532a591c39b074e06a24f9c7570ebe1d4c4f947598ea21d644f7468b86161a2c2454495892a158c2b38cc290f721ec4c04b1b8c5208142ab4b17a39a4a4441f800123912c46a56841d00be4b8c5374b038abe4ef2580c0a7108e13c257cc03f20c6100c35685530b2d289e2f4805f28e6289c22c841295ef0edc0c64af1a1c61f2c3e48add8f823fd45904ad1a5fe4ce2552c05f082a52ec03f42818f4e3fd48cb8280953b15048be4a95897212ec2198739265e1854316870f25751f8e8c38031009e1f8a543d0ff144909be1378a7d8e2e4cba53bc039281129bea5691a328e529a6225935a94c311049e44a5380b202ca527c0990f5e1eb442a901b1493460c30040ff807603fc080922304524642520c07701dd19f63b294f28cdf19bc33e46778d1619dc23f477394821dcc4f6875f142127d612a8ede8ee71d743b989f494831dbc3b6875713e121de023887681cf039407380ac9473402c4ab895f091e2552515c5e70ab9289e94994ac944b10ec9954999a04e0e9c05644f989f210e24c7c4410e2a4cba4c4c24f012d261e02781450f86000c9864695809e4b02156c8f5055a23ba342c41d1ff50c9e0eb804305ea0c9c34280430c76193457b8b690d2a2eaa342c32703ae010c17a8685008619443268af916d61a545d94685864e29dc0eb804305ea1a145818add0d2b012c115910c8d0b1a1441487a90086075ca6b813116011a160eb83e1008617c434293970c9a144c5158b89292a2e6c39c813121b10c9e02186950ca218ec53b8b1b0086096401980970f5220a49cb832703ae14a40998b90864f010c12c8033012e1e9c7fa844d036a024c2f881d7130e09f4193898907aa09e45684989808600cc12c8097089a1e9c7fa898704fa075c2f88093036a0c9c3d583971fde0824160813104f10c9e0eb8b31064e28924c3d1032676289234ac64d00851a26032841483df1f040874043808607bc58142d5889a440a021c2d30d121a5402189b705b20b5412393e91699010e59180430d120b4c4c385b501de2c4401a80950f56205c1fa846503ae29e40eb89891656191459849898d0a0c1c2f2828f221e47bca6049879646010c344869505a6261c5248add16362c4422091f90c822caa4c3cb1105a62c6c2208035012e1eac40b94c90c822b748fc8b2a8d2b04c40eb4689a89e0b4e527812f03ad01c6130822b0b0a07a2021cb2303de2a1c03886890cba192432d82d3008640b45348a9d14dd010e18482fd0486010c53042d3950e2894344865b0cba2c8c0f78a8700e22e1c34a90b526ee1eac2328397008e2d4416994ea8d2b024c1238a510c261c5c5984689964607bc5438a2700e20b6416a898916921a242c293f314a61a5412393e88d2b075c9bb846d130d1a26513803105ae01c40eb867706120bf416a824308461b545a180430cae264c5298b4b0abe0fdc40e87b1012e091c5528b350e2e0f641c140718d1219dc18482fd047628e403889890d2a166c21186d513262d0a34acb490bca00c42d4862d162e483c0eb867705fa1ce434a8b4b2a2e14d42af83f7102e20ac9cb93d714f9262601881d708964d244c3c133167901c651c82fd061208ec32e864900e2108c4c3820d165600c40eb86850cee0c1c17e85e5241e16a43168a9d0d2a1d24a8b855f07ee20743d28fef27ae2a524c3caf9153a2bda038c65b0c921974345830b148201c457c8af70bca46a42d492af091501c63248031041a261c2af83f7103a1e94038804d1fc62caa4c3c2d713120b544c381d70cee0bf434585dd0bb21a542d4899916ba04dc23f8b9108da263a4ccc35506ba262c3c0899894832bc410688f69473289c943865d0cb6) (q (ReplayFast.packedGroup 6 0x57b68a0847121ca4ce2301c6030c1210e2af5c2590066025c3d583970aca084c3eb800b2149526695c9498abd30cac19881ec90ef09ac43b52d780624b5aaf3c30d05fe090a8e9c24723a54f7e28293dea90b0e740bf44cb9032205c80d882b290a132a3fbc81d0f4a204c7fa8b1e8fcb430c3fb87e5099d4bee22694b726b6000497d54798a2e12aca3c514fa03620b4a4a405d846e453c02e55e584fa1c9c3184aeb80be2baaac2c03f154951c63cd90aaa633013c226803128e1140e22e850309854c1e19881fb04752aee1298abb1c7d4bb62428418957b3a8c41b4abb9576092c70f85851c7a196c71b4abb849e092c12392ed1c72387c7198abb0e2e390c71b86451c822af421e93070cae38f255ed5d11c692aee71b958506d62af455d95d11c6a479498c9216a5db4bb47194ba3809e2e8c3db9072abc7023401c9260abc326640bd519b8062466a80fc04f203d466e8cd8feeabbf01a42d884148e571cac0e153598df2461c2369358abbb157c8f755db8a521b5a904c42124111e8688b81e901a645ca26ec4dd09b213843d0470384261c0aaecc5e52979575e12c90b4a9d71644a7591e4abab00d4ae9c4ad269d574601a95cf8a522012ac1c43d0092560c93690eeab9b1be49ec4d4f9a9e2eac6a455cb88464ec2ae4c5e50a8e436c2a6556f811255ba3bac7752659571e19a86d0ab8b0e7c85354bf874e52faae1c69906c60b721a4c77906ee0f92079c117069103b607980ecab831b9c8348616ab7f00e47db4b0388ca2c0a041c0df05d6050202ed5bf00ba016c04155bf80fa01fc1128ff2ab7b11342258c86ab770f8454e55b98de64f62adbc14316a91e162f084530f094b7602792dcab6b16d4077516b8df2134a595c8dd14ad0b4e03b82d2864f2bf41938b09008601948b5863b165556ce25595b18a2e4f62ad7cff70d290c9e1698afc800b157c00242d3864e0b4a16bc2d709562dca169c2d3161156b67fa8827292956ae5238ef28c47019431150bf8a7e059485f487390e642d23adc75b12a556a628d94c4ab4f09d44804327864e2c22ad2c0431611568e7fa9072a78309f483949378d16106216bc2d705b612a425693c11551249e4938355126d1e6e8448015083646a421785ed0806101422c915487270e4c070879aa1df163487755a1809e4902acfc52f0a663972acec95f12c21d444b149599c962564724559b80ee294c1f54e578b36395c201559999a23b941258e96ab2f0e7c3a4558b807a562a820d041049a32d2529c39d0736294aacac1111e85564e0a28a18ab2310dc0144d799af23c22ac7c24b03e156365a19040ab170874abc5589978e33941098cb6ab0f14c47dc5585886210dc30c5583887a10220e2c4eb038a143a313c627268142363c183e892b3146c28b8e4691d7111430848e38a3a4232277c1af0d1913ae216850e89d313bc27588eb09d2238a276ceff1dee148c77944eb89d613b44ac44999292251c24c894eab0302b414a45f38736080c2f953ab80d24eaaabfc077190629046cc5579835a07aaabbc40b0a214b9e9738f6892af03bc78344ef92c6255c27788e4aa9f3becaa78ef2aae31aec35e8786aad716142ee4a1584b63c22501d1850b65280635e839f0be526c63a889aa84671b0411949ad8202108a2dbc5b7140616ec50045b78b6e25322dec9ad136216f450a55658c763f0aab1c25b0df2293aab0c3990695556601686d6aa9755147a2863b1e75551632a863d1ef9035e56d86ae818f035c0635543a68e1062a9ed4db270954ee0a28ea31475497e016925eaa6b181c39055338bda10e2a98c03510093a8621080591d41530e01b94b690870534255844d0a621ed442194c3015154aea5b952780024bd2a8ec83f0fa6063aa0bc46d282e4d6aa89c5311009543e2fa88cca25b12b48969364aa1b14ac37a9364aa074a4c8b6543f82a250fa954c45125510dfe0a6837ea45700d4915924ea9e7231c9965435806a4a92973c0ef19dd48b6018922d2169316636790230d3e18423e1d0fb22dd004622681450f8602940088c590f69027601c809c98170164057807d00fe2664073943494ab106c34445558aaa00a2373c6e70e8920162368a55269116065308465108915d60479014838f14c497392ee83830704914870f0b02184a0e0c6150c2e16042ba880480db00bc0364005838e00140e04c07a9e63aa46038c0aa9e753cc7a9820d18b553ce1078213185d53bea648fc0a7ab11f49de4a498aaa06ca4f0c9e106aa27ba429c6870d02130a0c2d0c3030a2922269c46d27aa134a339c03710a5156e0d986870d02156ca9e447f8d0e19cc23f49afa66e0b1a2dec5bd135d37260a681451c1926b62e185bb0b7e26b26a0cdc91a81498645e840f005149160a8938aa03f00c480f50efa5724982001d0ef028a000c0c787cf248953ae23a847d244d534695c932091bf113446f4605a572181490b53018a6e1ea42259300a98305840b394caa953096436b54a3842649c2a4cc5e5242d45e62329178a92f1ea4a86548f887a51ca0adc15b217150fe28e92f685f3149401a82f8a8573a8c3d39298a83f05249f4d05b253128968728a24a3c30a4c05947fda7860252381cfef0f3e2054a5343438db61bf43fe83428e031c04331870293b30ea48f049d18ebe284a1afc36706be27421abc35706ca) (ReplayFast.packedGroup 6 0x10e22b1c5632ce15ad6216874302ce1442860c4ad0df24302b59c4bb087150ee135943aad631af405d9553024a41dab57d6ab127d5a2e1d592de8be7157cb38405b8042016c2f981e696072c0c767565b8246378a859c03106d10c5e18b831102ee42caa6ec4410bca53742ba93732cb63304b4551ed8bca47b2b56c1111ae95aae8988eef07763b7ab54cd9d247a36f2a44d0b721924ab4a4456a786022b1215fca53057d5a9629d85251fad02fe05f8318ad47095c37c8184a6bb19549ae56a180ee3322b4fc0f721415a7603b8ee0ad37355c03b8ea4ad3308e443556979e12290c6ba56958c763c82b49c1231ba54f562328ecea6eb4dd48574885a77a4f544425691876e0652b47d35719990bee17d866094574d1480845a58b4a28aa898c3b7226140469b9901108715a3646f8de4a58305140918e08a22f445c960568b8e3a1842b44c25d0ef55a1e132870d265d5a1628e86d6ad07108411b803f0b164fec06d81ecad0348f471f54c78842162c118967d298e4fec06d925cacff1ce42a3567d88422b82277c26b09de1862b3dc49f1cf559e613593dcacef0304a005675902a4f7ab39d5d11ce959aeb358e48a613574473c4fff845201dc130858526120b0cac58ffeace311b41f9566f84e21852b2dc4410aea3304b2d566d8ace095489f566baba23292b34d35107e51e8611487a0a1ef1be429490f6accf3fd4413949ea8cb1954a3251058a524414a4f56659d46209aa79c6f70a5e43de87b939694b704ac9568059007242dc057808d205a2a8c0bd8303062e039ca798a5aacc742dc22281190ae95986377834eacbf12ac28b84cea69f11b4294934eabff1184a0044dd8876023c26e8402a9e717942228575011a2a8caff8cc10b4a23ac8f794f3115955b635f956ca9bb1794a6e93730b4a57fab2ed275248d4c7e258931eacb3091cb2c565b84e24c82b2cc98f1ddd595e01695daacab19543248e8aaca719247185651816e5252affc5e5011e1104aff91fcac9f14a423684cb230d593633a84c2ac971c148f852c981764b224ecc62b13b143f628985f100861c542bd858d2ae211048a090fcabbb1c542208283048e1efc4fc84332bb946968d29062a49b0544228924c88ff179c90b847e9407117422f90151405446e356911aac931a242d39144ac8f11949fd56458c8203bab21c65b1e5d0cb619681db0d5d59064ca9025132558fe0bd9246ac7b468c7ac821504263aaa37ec3630df958ee1bc8270ac7300cc870461f829a187ab1bc1391b1958d639a9060ab8707ec3175101860644023ccc30506220f9237ec6992b861e6437e51db8dbe1a7c8ed563390023362b18d6311e964f347d65631a6164d347af562f8222361ab16c6bb0d7a1e22b15cee304fe35b2b14c3030626090a392c30b0e49585632e961486930e7c1a4544184ca51021afc36506bd4f7e01a83f690af162c42b421f8522087a3c0c69f0f012e0e22e93de850300b41404a95aabe2e0a04dc0350135289e2178a2680c710b454a406180c60182392c3030e494f1e9e393b0a583108496052d584ce4b52003c183000d458e54191629de305446e34d5f8736357a50acccd142a3bc2b13c1a300f556366b5958d1dc13cdeb138f37077a394ab13c3b9077639125afc04316bd40a61809028ab870c74ae1559fab3e3dd429d8e5e95432a842675625829a493215ec33105794dbe3d4936eac4703bc7ca509b8d7e0c4418a86bd21355886a5b8d12ac3f196cb0ec6491fb9586e7fb90b4ac331a9c2ca5617811e54ce25d9532a1df10f487741df839e077c01450838606420a567c05f159d585632886451ec92be62178af8abfb024425b8bbaa1231ccc37849cb8b0a335216dc2db01865002480c4ab1201272625595fc938f195c7774947895a4f62480c51927b11e063c095c691a712eca00480d901a23da331c66313921d5c4e3480d8b86253a404c8d3128d1fb677f824f1ddd1ad66c180ef1b31198e3ae876d1395101647682ab12010efea4c843d08090b7e3af831d077e203440487ed21220b7c33186b4ac270a3486d5611883646a243bc33710ed138627091bcac1f0e740cc83e2ac1b0ebc15a82ac8dcb1b9439153d39c9214a472351f385fe0c0417e8305060647ca05fc09100b602fa215d3d30855582e199839b297e0c640748510857b0e6c15e83eaa60f0af498356099d3609847d642dd8e021e6416e4ba581e22e92079c37301e5581e0d190d0857f0cc415f83e2ac0b494420c5247a48e02ca070c0e127f1580e31682050c6143a621e85910c29211e21e84028c3f12ac22680890a62210c9b086210c3e02a442384f4915b179431645338a6622b2332c47321d115ce3d98fee8adf15bc3328572ab1b09fc7855041a082563466b5041ab1a4102b00c5e508824dcc8a08574abff33042ba55fd8a3211b441e55fb849626da43bc1fb297d13be386871b23ca164423a84ef10ed57e622686d6a5c725844af8765127d11de21d947308e211dca56805f083a00fc21a84b508224684971868cabef408ca4093a2abeb0f6454e55f3812e44963d4900f90524e123facff50bc21fd4006900e88231b0435f841086d744941b54401887612cc25a9155080211dcaf9534b84964d2aaf9c4332282169c2ae8021082957c6414824715bd57be5088a130eca27c2a0ec5af2839))) (q (ReplayFast.packedGroup 6 0x17c402185e5194e292c719d75502812af6110933b157a38cc7138e752a7a39cabaec81710564e12719cabd044238ccbadd4b919415cfe10088ba9c67530c55ecabd044217c40218e351c534cec02f843d28e652b420e857b0826577c208845922365a1cb9f4abd844217c402185e51c662adc7138ca11c52145c55e8e23292f525c94c4abd895610f4a39975508ca371c55e84ccaeb300cc12a86d6a0e3179421e94ad083a485c2089295028138ce11097591c6600dc99d94c31cea32ac8e3907101b15366a6c91c6aeb3088471a975780be10f4a39841d082640ec8db5755887a5424a56574fa43647b2ad4d41b056d549ea938368a70300dc9c091c6a6ff4dfc41344e78066139a953cea3254d1dfe29b877e9ee73dccad44221825e0882b86c5e508725c3c30887052c875c34261845d27554fb67778f4710d23d228f9cf9f1f6221a47d34221826604c4110518f88da12ac28a9368844308848f48ccf1e022ab45474ef584fa0db276ac65d1b7d362eb218eee9ab7196c79f4221826608826aac1612395325e32d8d5292ab37aca158f5891ab4eac18c448d893a2552110c131192e4cec8f4811d0442123446a97551aaa26da46aca4111aa356cb368d8a91ab00d452088d51ad25cd246ad72f1a5112368f48c971ad6088699d974f044252e475991f50f56205c78e80350cb6471c7544221a972290401a844d0be2010c99d805f0076040489491f304423bd404a88450f5220a49cb93ed0a26126c2468ed5135e23548c74ef5806a471c40e87b101b23bd2ba7cf0318be5d3a6aac33f1aaa093c6a957559afe356c9188daaaea707c47dc4eb3867e3aa41278eb2aea335ec32d8d98ae9f471404c574d82a24bea64bcc9723d24cec9f0974d1d36196c65b574dae9a320c32d8c76ae9b530cba4574bae5e3242ba4cd0d0cb63382ba3d4b71a19271e32d89c6ae8b32f497d8c72a7c3337432d8cf8992f4f848f48c96a64b56ec6444c97ae8a4cec02f811d192e5d1c6688cb52e8612b49928c98ae8f0f842a08739266e44a2992c65726495d1666884ab196a5d0e01b934ea7c347a4666484787ee157ca5043dfa3da4f842a187150b1a0f7c4235741abbe5cfe81d93d1047a5cf6181848aae7710748db917b2bbe4012b9cd00b113d576e12a95da81cf01644cc830301ce08f48a649af851a1cec1e589aeae6f0a341e482c49647150459155d3a3da263c2af8247227d2c8e2f290db0e7222b41028b230529422e41490c32ad1018e2f280630871325e67b8cbf2116342c64b846d006e574ab9ac567227d5cce1ec8544abeb1c5cafa573184fa18d210cc26b04314bae309932125d55a6602c803b2d3112de22084b70ae95cbe256934eae5b4a64780546f897a4b7c83b946eae57399c9278f9c961f149c5875699a1265a62371c7e50f9517262f284392e1a1b8c37486110b9218b252dc039026a023402c909314b53bc60a68ef0ae53571431857278abe47b2b00d1ed0afa163cb00572584e2263ab91c3e911e95c86b9090f8a1bf059c86f5721a68a4c5a808d53320215c7e28c8d08ae3b03bc7bc571b8a564d92829d5e720a55c664db8f00ae2f09ac175913aae2b402c2a28948aaa355446215713847e23b2b88c24b1d295c3e511859aae1b130c2ad84610051166e42984c30cea166ab85c0bd0176130ab84c85308711dde36f87770e3d5c1e44682b5112d5c1645d8140ae071ddc9964b89971218bab80c8eb2c9b4d14b26871eaa13024494a843893eb27d476f496f9de65aaca848e46835f14b407c896e80c306bc023808f00c254e406581eca4cb011c93280de91f723ec2df88fcadff11149de88eb0d525bf69a2871eadf35be460e52818ace4a02b7dc2491d2940062229000adf3468c7a582131d4d56268d19588adef0bf4184824317e54a06018928107ed559632695649ecb3d947af54d7888217944c78b870ae93f1632e8fc4a6234c44a6b56f59e8204446c151178b16445a813c65b1f8513be8f2847d08ea48a421e859109dd2cc65989026ade7093c77e56f1849e3bd293cc47b24f153360a294ccaddf1d3c2a556ed84d638baaafc6571a4953d613593cea64b047464f45aba7920f84aaf931f217a53d40b086cd05121e542d59324ad0717949b99162a3db11048f6537b88da4deaab4c5172ad10216803842100425a0c04256eb88e24792b74c43d23ca11d491356e789622b429cec01927395ace2f496b2aa4b520c4af53e188821c548f685430b1a15ec1ff93e0a21f2f3c03b8c869ac3443ca924c119ac23042b72c11d1a5d5b8e21e90fd23d90f7e23892930e661e1c3c583df0da94bf699b92fcadc3091c12a94bd8bca263ca5e8efeadbf145c36b56dd8c76191469256db895a44129aac26526a95b6609e8f708bb736fc3228dbc80bb0a841938237007e176c02e4d6984aa35a2b6bc46d1afd5b564c796d3826e09c2b68d3491a155b3e9a48d10ad9b4d2463f56cb84b2576ab64c7050f112cd62408b34a837082415a941b0101467e8cf90daac8f157cb234d6180ee3582b63c1111dc15b162b38368ad8700c43815595ab2a3612b60c65d1ac95afe06094ca9ecb19343208f64accb5994a4a56bd85563fba62dcdab00ee316ab5dd1a31bd55ae65518f58921f095c48756b7a02e3b4a2f5c43f00820234204888508ca17ac26696718952) (q (ReplayFast.packedGroup 6 0x1e9c3d685611fea3fc4862901b1eee4dac00480a30a5a09f49b2819106da1da47bf4ab180aa2ac45848ab6956308840a04a2980aa17941b48f008ac31eb480d90c50f4e1fe40a6845115790da6048805f087a3ac42b09216859701541108e3684df59b47794055a676088402a808d26ae09bc1658a2915460da45588d7294530b2c13785e500aa1114046843909524cec5148e9b2e8636aa514c2212676015413782cb14524d5c32d8d53149635fa558c65b1aa639ec6c04a29a6ae0da66a4865b1a7d0b2e1378055011a4d5c99d8221089a0b2cafe813f154605e45148ab11d363724578836916c92e2e3e587c90f823fd49b64b65811a2a8c09f8ef70a6e2b569dc90e286d300dc551852506d2157c8f696ab07d22b52578d5fd1bd64a9c7ac4ab194520b2cafe8055011a2a8c13785e5088a10e425493570cb62ac256ac54b13052ac62268ab11bd23aac0a294c910263fd47f8936c95634e6c4148827102a53247518dcc945308841658055011a2a8c137935714524cec71e4a298cb63884a9e8e4a859709bc02a935726760b2c5148e9b006e2ac4a5b8f531c0e051429b94cf105e291c3e990e31ed92ac699d8a2905960154222924915623ee42929397059601542229249267628a45588fb90a4a17940468439104e3fd43fc8ad4956309bc514933b076128a6165826f00aa4d5c514865b089a2ac429b93811d512ac646f946729b63732514c26f059601549ab85e5088a023421c84a92492196c5148f511cf63aa2514d2b128cd0b2e226826f267608841658e9b29c239d2165c26f0bca0154222808d087212a49ab82210cb63924ba18e2084df015413793570be2010c99d86612ea109be2f28055088a023421c93572676088413795fd027e2a8c23b8e3505963d046fa8f691f1237242928ea30f92438a165c65b0bca1114046843908ee2a8cafe93571e7e4a9c6f2426f889a01549ab85f100864cec110866114520b2c7c18f410a622ac46fa81450cba3e541378af11ed12ac6298933b16ca4d5c7a084450be2010c2f2810b025249247118f69029a438c862882d28cd0b2e1108055145217c4021866126ae0b2c32d968d1e790b2e02a9357044217c40218661145211142f2808d0872111492482cb1562209c7fa87f91ab62b5622684a9029a4df427a827d0e4e4b7a558d49f0cb63cf2514c5f10086198499d8a291cc519860468039077e1982514c08d00724d5c2f8804314521dfc1dfc41d08220efa514d3570cc21dfe32d8e448cc31794222808d08724d5c99d805f28e6107422d974108251586a56841d08224a5202ac0550ac219843bf933b1ae627e4ae9856710b7195c6b2477f8ac231d2330c0550ac24a2c6b5456180aa57f499d82210bca1584330877f1c7a2ac42268af507851dfe22694a50efe28a46e5477fa94a387a330c561267608846518cd50efe32d22b0c0552676198442d8ad515464a2c78385612bb2196c071456198be158256ac85b0cc22e2c56a844d1d7632e60a68a1927352e2e945805490b7015442d8ccd1546107444c485b80aa57f49458c93254e33da330c05504424a2c71a405580aa198442d8b8b1ade329e01a95129717216c330805518e631fc525c0372a25216e02a82211a79198602a85f10086198455b8d6a8cc3198402a8221194e35aa330c05504425d5c63d8d431aae36546cb84e780660286224932280ab4cec52584e700aa1984298953111be530c0928c8c80ab139c525933b00aa0284330cb15197a1dfc68640a1a67614c4a9880a10763530c74d40a1a8ce209c7fa8829102a430ca6494b708da32e400090730a6609f41b68cc680ab139c525933b0be218747198eb901423afc74d8fb91eda2e2c12a80d9029a149491587ad218a2c3c0c7819121c619841d8832300aa216a75fcfdf10524e6c77b966d1d993ae665e8d0d1a1639ee01b96c49c67139c5258b191c65394e01d88ba9c67530c65f814d2e89139e2f8804309ce2adc7818a4b09ce17c40218ab71c66113499188df006604946e74e3389ce17c40218ab719992306100841889cf292c2268221118238cc6538f6719ea3ae412a84e69c672304525933b0442329c7198e53089a49cc74d4e53889a394c991827d00660db432b8ebe9ca71134a4f9323104e0004ad14e338442292c4608ca7089a017c675949f104e20bc56e8ff50fa6324c25e8e331ca6389c92485e51cf6050c284973126f939ee25e84eb20ee2a9a729d1b30a1a56dc67e4e33889a292ca4f8add1926017c110854d0e7222b4713c03b2e7d2b36012855a91832b34525844d0442151c16588c12eae3d9cbac8eb8918317c402188c119e92b367138a4b089a2b34bab8ebb293e053450c4e27949611349398acc9c473e24baa8e0c959b292c11085470a6211342f88043293e20a4413882f21861fe43e988c119ee053455ecf732399230620e88c120e1292e226933b04422af45258e23159a389c73a80370cb6471c72488170cae20ac73d845707ae1c5c39c85130f15388e5668e271cea3954b368caa959b530cbad4a4b8be2010c1108a4b1c6a2ade99d805f087a51cca56841d0af6104caef841122365a1c8db900522f5292e55e844d0be2010c11085e51496397c5668e32949708842f880430bca292c55b8e331c45292e5258033194e576c7294ca78bca10f480681409497) (ReplayFast.packedGroup 6 0x8f402a80a3059606ac1b4933b077e48c47cf43bf85960c7411e8055014606ac1b4923f0f5a406c99d9231256a37fa1b4c03500ee3d1c9628de683570c7416580a300aa0da40d58ec12e2226da0d5c0591ca606ac99d824b247e1ebc3ec90091e250da6165831d2676028c02a80771e963a9cb9a8125067d0c760518cce859708f40c180a300aa023c78093a9063908f6051823d1c6e015404793a9059508f6051805500ee08f47128ea719763b0491a93531d865c448c78eb6847b028c02a81c3047a333c71b824b006e4cec91a92311f3e3e9c4928096847b015405193531e01070e03b8ee28147015402c8077011e17c402181c30146015411e933b0cb63a6a165c08f142e016403b82ca847b17c40218077011e32dc11e93531d4a0da45518eab077e388423bd35f27350efe03b8ae300b2023c165c2cb21710da603b8ea5006a3734b978ea8847b01dc2f2815b096e0da47108ea9194e3a92051c5f10086015402c8077011e028c0e1c4452cc600e485b90c9255a15d4148812f0216039e50b886b01ce2e0c43b823d06721b6c4fb84fb036600a4066897882174324148807714b64ab401c9663088a016404785e526e621acb4c8a9f0b91028e02a810b0146070c019933b00ee023c1df923f04961eac3d488171052471c23b8aa31e3a00cca894477a73626dc89f865d1f72157c8f68fd0877f00cc4fc8567253214dc3d4880510523d4c9cd96b8863b0c741df40a3821600cc99d805500ee023c0e180a3246a2a8cb35923f0f56205c8e396728147070c085803300aa028c23b923f04961eac40b91c709cd1b6eaf080ac89cf4cec596933b09ce285c2f8804300b201dc04790b905965cbcba944e783e2383223bc1c302160154051933b00ee11dc725953d1c9911de50b85f10086016403b808f21720b2c23b84e70db50b2e5dd8b8305951b6e03b8ee489cf00ccb97447780ee375a0e1c0550386196c99d93531e0d0efe2f2921708ee0efa0e1c05500ee4d4c770410ba676015403b808f0216139c0e18aa314965d220e1c4e70216015499d80a300ee292c0e18ce51932343468a81490a4a112456a813d19dd070ea64865b102e20ac0e144e7a67617c4021805500ee023c273831d27c1198632d8cdc89cf042c99d8055011e198436d8bbb08ee33e408580550cc2023c2f280770cb6139a36dc1830be2010c04783bf19e9139e66e84e719c1198626281830be2010c0478ccd077f38a4838410ba676015403b810b246a1b6a18ec03f077d042e99d80a300aa01dc0858661063a1b6e657865b19490c7650b933b0be2010c02c8077011e42e40af86db0cb60c7468646db99ca338432b96d51ddd198699d8661006e196c68a8c99095e4d3a330c03700ee5d2a273c477242d0c765dd84b309160b2e22085e513ee47ecb69932e82174d4c66640a380aa01dc25b80a3021600dc99d82cb149656648fa87ab102e471c78e42cb896e292c668422184960f0a0e1c07725c1042e02a80770bca042c806843d26763c1c32d8ee08217028c02a84b7021617c402180770bca4cec50b8369038633e471184e71f05070e25b865b1e7e3cf42738cdc8147015425b815b00ee179499d8369014659ac32d9673195d028e3bf8e6280ab01546b68055014657f416581c3011a376c5dd84a9027e023455193571de63c440a28451171614848718ee28387070c16580a32bfa015499d85e504422a8c0118017063a374465d8d59253205144fc95d3108a1eb42af8ecb08ca431429c8b55031e3bcc07b8b251c5d0c7655184c5199e19841a995d90e3a038c453824b111e0df41b983791126225444b831d0d321b6c1de86fe8cc32ab4b9a8f128443070c05195fd00aa08846e88cbb1ab250ac761422180aa35b405195fd0386015499d8561027a08822b0cd031bfe50ac7d3422180aa070c2b38ccf155a44fa0e1c0a300aa4a2c7804129a6765cea051c05526760b2c051856126ae19846d08ec11f3e3d1c10781291bf605145238ef3049228a2094c22100aa19846d08ec1014600dc99d8f9f0ace15849ab8f47041e0b2c222924902523bcc12481c31f3a053489e41c38f961f243ea8ff50386002cb95466181460b2c02a87d10cc237449938d589453532480988130016003c7fa8ff128891f462b09357088a028c16580550252492477986611ab23a9c761814d0a36438c3e590c3234d19861658561088a1794046843909524b3405145618146015499d86610ac2028c165805526761f4474d8d031bfe00dc5c680948fa3158405182cb00aa1f4401a94a511bb4b146e847d18ac2028c16580551976325401b92c48ac3028c02a933b0ac219867608cff294a3e7a2b0c0a300aa4cec2b0884b1a05158605180550ac2212c65d45618146159c4fc80a30ace1584165805500be14b42698e530cc20494779466180aa1bdc6848739040222b22b0c0a3059601542b08cbb286a3b0a2b0c0a30ace27e40518037059601549528d0081470b2c02a933b0bca028c046844526ae237433084391e763de475b8d931eea12a410785611be656ac99d8f79076e1f447bb852d0cb2503c77a8f7e8fa30514228851b1716512a2b0d3571e7611142f2812924923bcc7bb8249076e0534228851b03221f443e487e90ff20adcaf284f481470b2c02a8a29156233cc6c98df31d6e3dd40a28033012a)))) (q (q (ReplayFast.packedGroup 6 0x2e4413e8d570923599c16a440981461024248467b8cb63b7a248c02d0cf600b42488e990d8a3a6ca5b8c968d8b00b42d488ad0e7252dcb608d5289230fc402a84911d32108c29493c68923285c03285f1008616a445684191d321cfc2429061136e091c30986f32c9d1026051802d283252dc6a840e7809e48b42e091328147015407380a3183d070e59b80ee8147039c05180330bca12442da82130386013c7f791330f3a091c7fa82d504fa18bc2d8959900aa47020e1c0a308121124073803303861474acc86d68387039c0e144e7aeba529a248c4090146139c28e849089cf102405180e70d8a139c37f877f12ee3c0a3bfc44900663d4c12596848dff506427346c58146039c20485072b3207c2283d41901dd102605180e70812528c027809f0a0e013c90386c509223c745c885a9115a1ce483f46c5813e03bc7a9920f04fa1bfa283cfb917223e0407792071ea1102607381c30812039c32d8ee489cf36ac5c88d948813039c20444b79f8a3d4a204c1c31e363b9478e85a90cba22b439c8f22838750646b741b7851e15d4058850725bd055628495ca81cf028c073852909cd039e0aa80e700aa2f620aac0e70146055410981c324e201542da823f042600cc0db84e50892145ca6c865b0dae23e46bd8247067e10f453e8544836f01542da823f081214a410988f70b6a196c47c8d810a82108c0db8eee8813196c10980330efe34fa0e1c0a30066070c97494948387055410985b5014600cc02a85e50386013c7f791330f3a091c7fa82d504fa18bc2d891c08387055405180e7096e14a42048213006601540e186c501291f2698b926c8d8b10f42f29373042617c402187ab0f5a1ea41cb901b1052405c32b845700161094362824704aa4cbc8e886f32a124d946988d392bea34ba362c0330bca1f5c2af95b90c21070e2da8d970846070c32b8d9e881314a410980330f92350c6a3843d249202546e387ab0f6212b41cb906527b2012480b84650de6102400586c5265d1f2610980330eff508c04a46c5848e4a2225bc155294a028a0aac0a301ce12dc224851702aa483c13e86c50efe4c6c881477f80661f2436b46c5806602845c880ef1c6a35ac027924d023a37620aac4b70a2e112405180e70d8a1dfc0aa804f240e3ba20aac03302aa360a3bfc517089200cc9c286d7104e20ac1238ff5072e35cc16a8fef04fa082416083d515e912de29484b68dff0b545d1961a896f039c02a84b701461bfc3bf8b910b5222b43e884e71af6365c39c865d1b3d1f4627389b70f93092c6b3477f847e139c6d98d83041a23e42a08ed48dff12dc05180e70d8a2e4442586ff1c8a02dc6a146ffa4be03e403a8d7a8d8b039c25b86c51c9a02dc6a446c58146039c25b8033012a1ea4414949f01f201d46c144b78a5212da2e4c48520c1139e01992e9272d12de05180e701de12dc5c884911ad512de6b984919a8a4e5a1dfc76312bd039e07385170892028c01992e908ad0da6837845681cf028c02a80e706d250641df8c230b5222b439c8c170cba30a21dfcc3118c2092c4bb89b7188d0da605180e728320da40328875077e16a4456846b8a1210621dfc875028601944988ee91bbe083416543698146039ca0c8f2512ee3b9cafd8f0481cf015407394190cb6305a073c52901cd0b2e25689b481cf028c50b808f0be2010ca0c82cb0cb63b9ca4c916f0f62039c83242cb8cb65294770423ba0e63fd494d40a399a208ec255851708920efc0518065292a209c3fc8cd50b520da211dc52901460efc0d5805508d608ec9eb8cd28477023c02a85e504762e4490b9589047e0b2a11dc8750286019411d820d19c6329466e89312566324211dc05510ea02bc032823b11ee23e421185470b521404456423b80aa08fc11d83370b5222b420c8509195a151c548446b811e17941478b370c6202c468a85070a12485cae543bf8146506432d8cc886d322b459a8418863b152447c42cb90ea23e427d8546847b197469041b7887a1b145ae88fc814706ac0db80a318ea00bca5b420b805e1c0c63a41c38e7215041f093371321028e2f28c7b089a013c0518cf7038633e4855827d147d070e02790170cae1e7467e8ff527820db2051c04f089a17940518cf9215609f4ad680a6836f06ac0db81c3172217949b985f10086320c68a804f293e209c7fa907304fa18bc31885af0e7e4c5c936929328fd070e63a8213005e1134a3e8fee836f12ac28b8449172210f40d5802f0bca4dcc2f88043292a20a441390c31fea1fe40db8c83009e4c3c9ca80a7193209f4a8486310c221c9c37984f1092255a20dbd49510560e5c01782131fde31d20d5c0551789055612586d6816f11349ad80b71765054e02796248217054428b92f680270fbc017804f0112145ca4a92f7105220ac0a98155102a0e5c9f783f71fde11ac108820b036e004a073c46528fd028eb28901680ab015405181ab01261114b318b2b0aea042c95690c9052201dc85b812f01262cac01c8059011e039a0d5c0a300aa023c11e81ab096e2a8c18e82cb03860da46e88ec325321eb48628ba12ba63b2a1b4c055011e06ac55180a31e220c7411e81c3059648fc3d690c50f56205c01a8055035612dc99d80a3246237fc5d0974f1f61070e02a80a3038506ae11e80a305960c7401a81ab06d223747604369863a) (q (ReplayFast.packedGroup 6 0x9c4459420b8882179480a91fd0b1a45020d5d5d90bca2a8c25888050d5a008c00e858d0af650f411e40e181c206ac07080a3088213142f8804300aa179430e820b0b6a2e44a6e85a9115a231c423823b1712228c27381f30b460d4c38e8aaf109a229c615882304831974380423b972216d40e18c1a8417028cafe80e10be2010c02a820b047609041b58369154612c460d84e7026e0c5c38e8aa3003a008c25885e5100a1f7c2c6857b0d960dcc90144e7867e09c4447436b89ce112401985e506d61f7a273c44900660cfcb4243699862196c6304241abfa17941f88369149609021b4c441155e1124019833f0ec2025c28987a72bba271c1b44241986248c4630423b841600cc05180e10be2010c02a95d90422090441295f304750da65f28ea317e109062f29373154612c440286ad00460074a1e8c1b0b1a15ec11ec6cb0e16480a11dd5d917c631846238825089a1b5c32b96e318c50846a5280ee8417028c070844100aa285c2ba9419096a12cc10585f10086084432d9503185508462f88043189230cc94991ed0cba31a2105c0a300aa5064070820b294a30ca105c4410bca092c89f855f155e21da070c241014617c402185e5041616d490794dd0b5222b44638847003a1fc420c9047047609f401785e50c3a2e244518889112a07cc0fd86b70b462234427820d0422038479c8c76847716a42f88043115a17944638847003a106424080250e4e483c13e95fd0b4a334c224823d009e08ea11ec44918de12bc28e8368841708f410584e7014609042b343dfa3da16342bd83df2282005c5dd45678bca4dcc22495fd005e17c40218cd50426159c33086571912491464f466189ca57f48f6858d0af645045dd801707be05e48338889029222422b3cc7b248a324a11ec0a3142e17c402184410aea12d42599503014609041058a17283211042ba84b5096619842f880432a0633e2105c4e70482028c11e95fd04163264a1f8c82847b090405180552832562411e86570ace196cb2c92d6847b33943628247131e08f2362d2d70abe47b411e44e789ce090405180550be2010c66a821318ea1134027802f1fde1e747fa80a704fa1ab466944e78482028c0478aa319a50dae12396848483028c2f8804300aa1794afe824106d61b1427284e7241e2e442d488ad118e211c00e8295083207ec823888d0dfe2224106897489cf08fc273870310d62376123898f138d1c0eafe892511ba1c0c5dd492595162d14027920691bb12cc25a85f10086179446e84b3096a112401790b514521b5c3d391ed0a463fd46df93951c2d1b16051824106d617c402185e50d8a483c5c885a9115a231c37f8847052a07ec446820d1dc1211e2f29373088210e49fa8cc123d91bfe01784410bca2abc19f90b50f56205c42346c58146090402a836b088217c402185e5047e1bfc3628213111a10e455184b5096621ac1258b4112491b163628703911a083477446c58882179421c8aa3096a12cc5cf86c48dff01540178a5b0dfe1c0c9188d8094b70fc4525caa30e57108c44c436b8146090439584410aea17c402194dd142e139c525865b10d6091c19f871d06d63b82435c21310d65c9c4e34a4b888215d425984b50be2010ca6e8a170bca292c46ec24704960cfc46e8f40949711042ba84b3096a17c402194dd142e17945148a3f8c221c7443b4a298be2010c2af929310d608347a0487788825282273c5e509ce21dc12387df067d21de22487610a26148caee8f2e8e57028c2208575096612d40478aa30be2010ca6e8a17048217943958877124b091c125833f1e7e23769498e2e90ef028c12085f1008653740478aa32c7a1cac435855f22da3c12362c5f100863d647c492930d891cae0478aa30dfe48c477346ff9eb2092c916855f0d8b47b432e8fd084835764a0c86ff04821b149078b9104fa317c85a87a71fea0b546b546c5abb21cac1098877009e1b148994877889200bc6b496848e5711240178af52d09090602a85f1008650641208aa3003a00942d288050abe17c402182411546007401285a52bb21cac10986c510d7481489946ad900a2a8c00e8023096217949b9844125be18bc39f85af0d961c642c686ad0846138c27e8412900b2a8c012801d004617949b984410c221c643858bbd0d9712c434684850826118c23884228b4b17949b9920f0b520a34456872508321cfc1118289090a41842eb85a50d951cae2588aa30882179457a90b50f4e1ea47fa88291ae61134027939705aa0294289827d02860db4317850d18b2102c46183938eda3cba120c6ff2bb20a8477b80d90f560e5c3d787d904aa00bc1208213202e3fbc005872b1b2d090606c87a910521eac1cb87a71fea00bc2f8861d0fa2113402782d51fde45d4052827d03ea08449078b9d17320e4c12047d19b2e2e446d946ff81de084c2b392d70d8b195cb70440982f603c4ae540a380aa028c60280a31d2e028c2048cb4892300b4a5b44098146102424886ff0d8a3a6c32d94771aa51bfe248840901461bfc3e88e9b1d32271c39c88ad0b5e3a6c50b85f10086196c0478ea5087a5264b0b931721f11f465c88e928923124437fcd45292912460518409283200b43628e9b0dfe1244294885b089a527c3bfc6d7104e20ac1238ff5072e2c7a248d41906da09f42488d508dff028c74c46c5a41e) (ReplayFast.packedGroup 6 0x1114133901515364d1430a86a70e3e018c37994190952028c07084c308ba116c0e1920f172216a4a46827d051a22b420c85cf2e0601340db814f1b29070e03a808d088a40542f880430bca4dcc1338a9b268a1854353871f00c6506437980a301c2479cb8741b78e5a3ce20a7c529099e20ec80d8397105a405ca4a87d081c317949b985f10086542425f880320c21544317827d01c2113402780a70f6a1edc8618397202e3e24b2f8f8281c336546cb914f2cbd028e2f88043011a17949b9844504ce405454d93450c2a1a9c38f80630abe0fc4091859b0986483c2d4948d08ba116c14688ad0b9e1064b81804d0e5a490203ac07501463a5203ac0a3199e03842f285a9118e22b45c8920f014618740db823b00ea1104afe95d90e3a18445c4830903e64eacaef81fb108e173c3f88895111a228c8238aaf114a07dc35b88891b2637cc194884f029e4fe203ac1b701c2028c02a81c30a0e2e44907827d0be201d2120c04d083101d62da861d00e908ee0db80e1241e09f45c885b5014601542f8861d166e0904283807586a600ccaa880970f5e1eac3f487d9072e205c11d820d1ff601d418f82b70016014402983230fae06fc34d87ef0fd6217432f83b3077a1e4c0988ac884770dcc7a341b781c217942d488c7115a06dc11d84e704e2263c9fa42418b52023c03294dd154624da0dbc0a31de6095407085e50b52483c5c88055036e090406c87ab102e0e1c1b5820d2aa1126e401901486d709541b543879e8e30b41b9d1871e750dae1388b8903f623b2120c0e10477028c0e1cb910b6a070c78041ab8356240a0dbc0a31de609540708b9100aa2cdcaa881b7041a3d1c4db8f3a836f03842d488ad241e41dc59b82711722028c77982550066015406c87af0f561f641cb9551214a002c3eb81bf0abe184c8ed9517260e06ae4828355120d038612081b7027a00cc0db95fd01c2028c02a8ef304aa0dac0d596f9047e08ec4468bbb096a12cc1b98387012e1e9c24d85670cb25c946d48ea31f55159e6d18ea31f4d126e59c849a870f57f45548aab2a050dce6f98d931e763ddc9e1898886d316bc31641ab80aa028c0db95fd06d60da46ed85e526e60a8419381ab1de6095401980970f4e0dcc6b6436b836e0daca0c84410aea12cc25a8a17070e126ca0c97250146172224dcafd2a050e1ea0c84410aea12cc25a8a1701462dd494985a486d7028c0db80e11ef2506479d86592e4a3dfa0dbc1b704810d0e4d48755135506de02a81b7047e028cb7c836906d6126c60e86ad111a10f42b3824b11da0e041a1843d0bca4dcc3088b090c090d0e2f2834286e73a8c7884343849619644768353006617c41bc837307020df447a88f30c2223fc47883870abe1a641a187d700163c449268d6c8d5b49c46d14661887a5c843084567a4e235f224dc1b700aa08fc05196f9067e09c4476436b836e028c283849b06d5141e1258ee28937126c0518f0e8937141c1b48055036e028cb7c849b1dc610f42b385c98cb23c622b3c033012e1eac1cb85e50e2e18442af87d700163fea24dc033012e159c3d6901b087a15d4254808f0bca09c49978615244a1bcc2af84cf09364d2a2d1c6f72e35159e0518ee28a0f028c78943698146038478041b7836e09060518cce836f028c02a8c1d014603847898213006617949b982a1064e0da412382551de606dc1208f01087a4744b43949925724a4c011801d090a104c1ff8462848317949b982a1064e3c0421e91d12a12376c6b68f11009e49320dbc28f01624b7c0a18507036e090421e82cb1ee9141e1d582f7265e10f4780436981463c4ca0c836887bf1eac1cb8fee86d300cc04b87ab072e084c7f78d6c84830a3c05881b702de10f46f940e18146333c02a8241014603841ef836924623b8a1b4c055014603841ef823f2df257f47a58dff247e1e9c7fa83691b4622349ca8aa31f4d0da605180e107be2dd41b443dfabb23bcc12a941923ea1eac40b8a7081c3028c66780e106d70154120c0a31839038607080a30482529c40e87b1247e3b8a120cf9f1e96092c8dd90b481c3028ca0c850722be35b2051c0e1014632d2105c03116b5028e2f880430146082c1ef85a9115a1794463884729ba2e4490785b501c21104262861d06d60a5445181f30b462134411827106a61c7455788a704823a921efc5a9115a17944638847003a10649b98441131e4744997870b0b924cb21b5cb910b6a070c749420b81c2015460280e10146082c1b585671d3617949b9865b1aa63a9446e8e9b0be2010c0c389c707be38822b3ce9b088215d425984b5142e17c402185a52526159a2d2c4410bca28fa2b3c65b1d490dae05180e1041617941b58e9b0882196c6a980e723a627e21b5c5f100860da60478aa3142e11042f28aaf10ee157c9ef881d0f6247d4123861729ae16bc8fd420b888217c402180550bca57649b9836906d6091c4c7932f23a21c643858c5f035615ec949820b228211c401180171cae118c20588c7288d0dae2f2937300aa17c402194191d3642d43d387a91fea20a41b581ab0ace4e5c32b96e3270a3b5a2b3ce9b2bfa17c40218d291aba085c32b8d3b07be35921b5c36900aa17c402194192bfa355c6e782d5272a09f43568eba86d311041b48247289e47421b4d4191d36039cae9885a847b0534587423b9546))) (q (ReplayFast.packedGroup 6 0x2f2461c8bf7163230ea02ac04104c2018c0fb91431dee06c404885e526e60a8419380bb036e4bac02a8203a2d22b6a0fbc28d25be0e7c1624055817606c422492eb0abe115c02a882901ee1ea48b78ceb2b4231e20dbc4490286115c41488270f523fd48b7869518f106c629285171ca9055e2f2937302aa0a34b4541558f2a053e928841280c70104130914300ee0f1414780b125be0eac031840900820a3c96f80b100ee450c0aa407582ae59ea031c041161617949b982a1064e0a3c058816d04c2089c16083dd25be0eac1e293af02d228040b787492286220c93240558892115c34e926508ca51e48b78cec8083010409d8074808301d40468445202a018c5c884a9008201540d8826723a24cbc0a7855f0de63134621846d2cd106c60468445202a06c411d8065040506c62f285a9118e02342229015097a12fc0d8830b061244e20a7c04100ea0234222901500c62e442548267265e1bcc780921f1e1d018e02a8041183a01d452380411d2a07dc0a78063036e01d404685e521360104584838729325bfa0dbc1b700aa053c03181f700825be403a808d088a405442990010bca426c123802f00822c246b68fef0f3e1f041918b970abe1982191c00f1bb620d478841f780aa053c03180412df23c046b6804f25023c4a0f9cef11ad9053e0db80630646019403a8a35008a010402a96f9047e04bc0a781f712de5c8a0a7c07500ca023422290150082590c2a386e9268a07cc0a7432380ea01040318b0900aa5be411f812f064607dc4b783e90846262a194c04f08a23fbc3d980a6829f25bc1f4900b1319018e03a8a4700ea0a84193808d088a099c997934523a2405403181b71342166a020c075027601d4523804081c31c6c30c40418be2010c03a8445029e4924031804101c2080a020c041029e01d42f8804300c60ca20fbca1700ea02342229015097254cc2f2873903ee18b494985af11090ca674d865b1d1d053e03a808d088a40542f880430bca0ca42d4814f26e622b40d8826723a24cbca4687790ba506c607081b1040503860468445202a0194070823a865301d480080411d36196c03a82671d1e010603a8a470081053e2f285a9170d018e22285e5011a10e4a99826726e6018a051d08b292901a602792f48027042c0094041865201d40348041014601540a784452492080c0469015095217c402185e52136526460f93bd08ca305c32d910517c9053e02a80a300ea111403492490652080c020814f088a023480a84a90be2010c60f83b3070e0daa1d9cc2b29862f6a1b5c65b17ca53cc634432980ea02342228069142e54cc2f8804306525264442808d088a4054032836a8653015403a8069011a111480a924900ca08ec2118329276101a602a80a300ea01a40db820300820ecc32d8c22876730bc5f58bdb2cca30c2101c08d088a40542f28202836302342229015097e13042f285a926e62e1c83081b111d50d0e2a388e31291083e83b9457069506c638781b11005053e33d8c3c80d301d4032804101460234222901500aa06dc11d823f029e0114b2186710dd24d14097854711c601a40f98c0713ea0fa4367820f2bde1bdc3ac8a0e841f31a41078eee80d3151c47181f307d201a44c696ab180507ce2f2912721e9053e03a808d088a4054032823b00aa108c9d88b8310e9010603a808d088a405405181f3008212e4a9985f10086179484d814f252606c4442431f8ed60d6477f406380c60c7a0a7c0a3036e07cc0208075011a111480a84a90be2010c02a85e5070e080c11f8423068631644cb89c7029e3cbc2978757132213e44cd43878bca4dcc0468445202a12e4a99836d0e7218b4b0185af052a1a341cd870f0f121a844754343a346301c10989f51dde53cc6c1406986862632020c0410bca4dcc02a80a300ea3f8c11f808d088a40540db885303e617c402186610b1a4dcc0228853011a0e1c0348b89081a4f1498b86e9268a18c414a82ff07361b543c485450ee6362a1c3d6430dd24d1431696030c62080414a926105fe0e6c20986d507fe1e242a287731dde08344be43738846104a020c1f3036e028c03a80550082023422290150bca0dcc101d20f0b5208ec1018b8886e7023422290150bca08fcb8788eb268a590c0348b89081a23dc8d18c0704265aecb1e810b1b0507ce0f98075011a17c40218a17064652642229617202a0194442836b93ee0ca62828874864701d40978041011a11140db8065015e21d436d855b235d07ce03a808d088a40540db806503e608ee2d488ad08321ba428141f380ea010409781b70146023422290150be2010c02a85e503e6585c0fb823b063f185482f8a9a847708fc11d91a304263ba211dc24707d208ec2af92d711ea271c79b8f2e847723ac38f869f11ea23ec47e876f1e5d07de03a808d088a405402a85e50e7222b42d790110e1e23ac350878709ee572a0f9c065011a111480a85e52e1e5c34b8041c397120c4c24593aa836f048c03a41b18b5e15740d88b8881c3023422280e12029053e4e384b681c3046443a40a380ea015405185f1008602342f29373088a099c80a8a9b268a1854353871f00c6506409180e123ce311c5ef8c452cca2fb2070c4c308ba157c25483f1006e166c90785a904fa106402683f710263fd4839934f17c1028e01785f1008601d404685e526e6) (q (ReplayFast.packedGroup 6 0x15405d8047230a0eb493282c502fd0eb617e824316a10b16458925d075905fe020814100aa02ec0238091230a0f7414a92df0bca2e2434d962902fe1cfc28087390a120b142068fe08d3701040a08055052a024408c85e5242e4dcc0f4869b28660db488f469b867a1a6621181548cbf271c2e743dd8bca01040a0809124ca046490b811700ca3ff40b483dc8c0b173c68188451ef1173e2e788451f1251e47c145cf9a2a51e468645a599ca3d044aa8d828397072c0ea8029086218522adc5e526e63b7421e91e50cc2184423a821b0aa3062c31845058632108caef43c5ac520f1412143cd879a3b641cf92de89ef0eac3a1850287570eac1d386308813055c1eed1d706e50f160fe95c286d71e3c1abcedf0653197477f421b8d52412a02ac04104c2086c02a83230a0a0daa06bc4231329015610d804101ae5a0c02a85e526e60a841938261228607dc03182ef05ca494406e83290b4a2b6a194c2a1064e17949b9804105ca49448a18261078a47e421892cb0396108c352899305975c74681421b81ae0104130973704350b1630984e12275086e02080d72d06098402a85e526e60a8419391431dba011c0fb811d0436163c03180df058a08241138b1d04764944a2483ad0aba141c38286df0286066c3ed8d091f4a38141658c56858b011c06f82a1064e079c16482c300420f6c0cc855a80c726b4031421b81ae01048a182610bca4dccb41811d05420c9c0fb83c500aa184c99f81e90412086c58e8551226e44ec23286a9075a141c0cd819928da0b1420c827d0c561e341ab8cf31886364c7bb802d06510d5e77981b7108a081a06bc5e526e60a84193804104c23b740b88141012202ec023918506ae037406982ef05ca200c92880d70c264bac1ee879524161a3438290510a9225e21abc0410282024402380bb230a05c402a8ef30bca4dcc150832704c2450c76e84f70abe163c11d880303ce180c20483b311061194107955306ae050c2e78cf31eea3974b96852d0ba7431c3d645cf93f20fcc67f8ca9103214b4863459b93f20fcc67f8d01254632a2204c041008e098415083270bca4dcc0a080bb02e2024427b823b03ce008476e858f1006180c8c2914308120b24161859b00360ccc9d794bf0b3a151cb5887868b37010413082a1064e17949b98141017605c404884f70476450c02381e700423b742ae80412286220a27bc0410282024402380bb230a05c4150832704c2450c55f81e909ee4baa103ccff2e3e340202ac5e526e60a84193804104c2450c103968300aa163c2cd80cb01ba076c06982e50646494406b85a588461b5446188ab093a22fa2cdc041040e0984b9b859a881b1034249459b8082011c02a82072d0617949b982a1064e09848a18edd03ee16941ed81a324a2166a2d2c04104c20a8419385e526e607dc023914300aa081cb418edd0592089c10d9251226e166e06f85679106157688d83728ab70a24283c9d701e90eb69c1837282cf00940f34063abbe44da02ac20700aa17949b982a1064e010413091f90c2610c481e8063008e2afc0b381f7230a141c18c4167851a059c1d6455184362c74283d1371aa9055e39c85410f19018e0208261040e5cdc0208261157e011c8fc84310c26081cb41805500c617949b982a1064e450c76e81f724a246149658319226e055c07a8487084612bc00d82ef0d1a1c14b8a44af8d52275a0abc5e526e644dc928968304c2450c0a1819b033251b40ab82c9058a106410481cb0c56006c2328a0b0f1a141c0db84af0a4614bc68588451f0112be43885510a2e382c68984af136915467088d1b05963efa283c7731dfd141614692df0e764152281d5770c5913de0ab82290845081e02a814083ef011c00f802701722c740f382e506320a241034171808209840fb4055823a010402a8171012217949b982a1064e011c05d918507ba080c02082a1064e17949b9809100aa05c405d8047230a0f7411d914304c2163c0f380210812139e1d980d500f50d7e1ab89b906be27741ad89e4881302ec150832705920b0c20493af01be108c25bc9d70825102625e8739205e582c0b591ca87bb02ec1308abf07b905c6146817128dd0f7619792ea80ab047402a43bdac4634821c3c9f312d90dae0ed86128477089c9288fec80ab015411d854706d6010413082290646017c7298091008e02ec8c285e526e60a84193838707650c8e1468322870f01048a182291dba0a8419385e526e609840f4858f10060244301855f01760e1a1d9c01b280e43321c3c8e326e61194441820f2aa6050c1ab836786ce1124a3c8457105220bc40a87d307e6064472f436786ce0e1c0c84357875e0d5c4dc43878f961f4c40a906507e63e021b3ccad13f2398211dc0410122011c05d918500aa17949b982a1064e09848a181f70476010413081f7228606c211dc2e524a22b6c975842302ad06c621181b0836f248c486836706b62584408892e83632424490836706b62544408892c80ab01048a1806300aa06dc77b81b105420c9c2a3823b06d7010404880470176461402f82a1064e09842f282e501a6037456d86a524a625e420588c70f2a4baa11dc05f1ca6024402380bb230a08a422485e526e609848a181e90abe115c41488150476119400d9407020a0a2418c8323a5be0e7c160423ba8f20fcc7b341b797ba) (ReplayFast.packedGroup 6 0x48b4517455b870e3bfc1ab855b120e244c1e08904881310243b7875f12d519de1ab89072ab6244a1acc92f127e0d644b0466fac06322c318466188ca0f740d5c35b03550556aef81548b931e2c3c7873b21d9083e2e48cde8237461408d9077041e18c41a382948cbf0eac8ab4605a0ee515c81b45c9a7da3cea249c7530ece27c2207c40f0925156e49a896906b22502270c8a51136127444344af936626c44d343b9a0160ca21abc7ed19b50c767028fa52baa3422031c04101aa479403141cb8976480a0dbc951129e1d444a941a9942e426a0b5c549063a24fc157890c82cb19f477940e58082011c2f280e500be0594894816b0196072a0b5c3b901ca017c0b2805502d604042f288c7008206dc20583ab23c247ac0d496b51646185412389c70b9213820d4c3b902ca17940b583ab01ca040402a82ff079a06a402f912900824dcc1838edd0a8a1cec31883a106ae25ec34f8119095d0d5e0238245017a037c232855b1fc20d5a2adc8a10b7e22921dcc1650bca05ac1d580e50202015417f83cd00be44a44638041036e102c8f091eb0ab61d0cb5a8b230c2a17fc12382070c0a0ee479746059ea633944db8f4087730ee4204455b80aa010407291eb00be17940b583ab26e60c1c0b2810105fe0f340d49129008e3b742a2873b0c620e84302846501be44ec05e8247048a4cd41b0c1191de63bdc7b481f119dd0916b6491f10f1105962f2816b118e010407281b708160c1c1d58edd028202ec10d81650ce2083c5538b6d085a151c308869f0e1e28e20dbc5e5060e0eac02f80471dba432c91d807f02820314048821b1fc219c4990820f154d05ae072805f00821794023816b0196034c0e5807a82d7010407291eb00aa17940b581b702e7011c9b9817300be44a4865821d1712102c9db94cb0cde2a620dbc041008e17949b980e502d605cc08e90370202017c8f58055033244a4a78821d1712091406f84650cee19bc0b08605036e0d5e2ad835b06ae3bca1adc36106b64e621b0c91d06c224aa1abcedf1dee51e41ab455b835612ba0dbd2d910b212ba0b9c88b02e505ae020804701ca017c2f293730282024405d8e53275246141d9816b036d0ca619489e113cd0ca6194836306ba278a194c9d306b2276a0dbc14101224ea405d91eb0bca4dcc76e8883041e0ca20b5c0e5028202449d485e526e6010405d8047230a017c72983b301aa11948f5805500f6532c96c816b0a8e181425781b711c63c044228d010a4232a2270cf3b19be26dc7a344af8cf63bca072c04101ca037406991e50d4a0b1224cc75f12a510264a0875712890b16211880884370eac9b99553068e083a072c05501ca17941d595e705fe0c34187804103024dcc0238edd24ba07b401380250cc213841e6821b058a037c0d286d506ea1a7c801421b893203540d484230812104c44184af041e086a24cc0df034a26b424c44e18082011c02a80e52bce07b401381811dba05949d680de82cb05042f283ab26e6059431883a10653554c55386a9254105962f2873b20ee1d0455384e1254103960208055030217949b98edd02ca039417782e50196034c92883290282077c1c9c39309f3580cac0863087270d243bb81a883bf1844309843103bd0ca617780912aa6077c56940e5808201540c0855b0bca4dcc02380e500c61a7419488b1058a4e7a194c5e50082015402381810d3a039408e90370ab64dcc03181650652033443a829517124b7c27c91cb16461cfc18c84e10c2210b410d850d1302102c34d89490726253a10dc1a7043513e6232903709f21a6432f469d860206b41e281ec8cbf06a418c9097130207a4123865f1de605fc34dc8fb0b8617044b2469990ea58a421189930b9e23846ff8fa702a2368a27cc465034e5c0c08c83dd9de63b7c1d6c65b0b9d0d5eb788cec8653010402380e5023a40dc02a81810ab617949b9806302ca3b7406f939f2276007c01180bd078a0cc418089812b024b7c194860f09f25c0a194c6b102321a347798edf0e660ca20b2c04100aa06042ad85e526e60594172925106ae05041d683730f2a51b42849602875b02bc4994357808206042f2937305ca032c2ad80470122461434c4165808201540c0855b0bca4dcc072806302c9060618483ac82cb0154020855b07ba05949c193ab058905961ee80e50332047481b80550bca06040b28b2306ae1406b0182950c610d5e39f84e104370464103c3571de506061ee80cd008201542ad80e50332066c08e90370bca4dcc76e85012c520f140c09333115201947f0861304361e3434d8ee31de606dc103824f03551a6e3c684650cbd19f677b8eff0a46252210dc62b0436116420c45018082156c02385e526e607b419e81ad0d3110361b58ef287bb010402a855b01ca047402385e501be4e7c00f80b9017a0f1418083dd052a060496f850906e50f769eb848b2b9505fe68191f31ef1046648f892706b20d8c48e41098f1e1ccc8f840e58082011c02a8edd0282024405d9185075a03942ad8875052a042496f946f01be5ac4818867524ba108c7f384128213050405d80470122461476e829525be41dcb588aa70d524de2072c04100aa050405d8047012246142f281b50232485c80a817f2062434407281e908460424307833b132624844a7893b0cfa25420bfc5e50282024408c92170082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a34010802514060dca260c33109351186020805504d6007c53e80e10b1e571c1a9861d06de5ce480a95c52016258c497959d072106a6070804100aa007c0b5c37b27190386020805504d6007c53e85450b9e010402a826b003e29f407085d10bca06a4260870d008e130c5c3846108b616c477782eb01be04c4818816b0c0701d49428e708983010402a826b003e4cba0d4c04100aa09ac00f8a7d0b9e3bbc2f284390aea009444b888f281a414c15240e1808201541358edd0bca024480a81a9097e130416c88032802038216cc26b05b20bf4184824328191746020805504d6007c2f286150b9e010402a826b003e29f42f285910ba21c3402396f726e614eca00901508ba2e1cae586028cc3149c28c8e668c070104023859104d61794a04860311960bfc306c2f70a01180e204932d0c56579c20785a5080a0e4a2e8c0410b22108c4a889490ed624ea29dd4551171127e29d849f0a4639ca2e7c0410bca4dcc1508327003e47e402a9687280202f42f2937305420c9c020914304d605c416485c9163a007424383728b9317949b982a1064e0104135817104760b222b3cf750a323dda2aec6570b9d13e6828908703d10eb61d6831d1efd139e24092a88937579cb14824303fa07ec31a4405893614642978f4886d70dac202449b9ea2148c7a3445f8e661ceca0092510052030422f88d4881f0ab41588404881b256429294e886c30ee41b043dd927e0efe3af8962874b0f541c183a50dd60dc2146c28d05124944076841287731db43ae896a8727257c2e188f886e30f5455a401f80aa04c402082eb008e10f41358edd0bca4dcc00f871b0e1a1824a1d8acb267e1a341b9845912fe5c5a00fc43d0846010402a826b0c2617949b98131024a0bac02395df04365bdc00f8d5f0cfa5034010841306e2006c19980e906310dc6020805504d6179421e81250262184c10d80472dee007c33e940d0042104c2c789d686d70ac415388ee86c30efc4b0401f80aa04c4020812504d6184c10d95df05d60e0c1b09629116240c41b5801f017a2d2a1b5c041086217947f685470f1e1fcc207862c86c3015402082eb04d60e0c09881250c26086caef85e503c6503401084130692460407486db0a8e1e3c3f9880f0c610d262c78047087a11144eb80828437577c020858f0bca4dcc023843d088a10c413582a102e20c9c0fb823b281a008420982c9079e055418c80e90a0e020a02ac041205a01520b9c04f04164e5207dc59d00be174403d40e580be08cc01e91a1005257fc80a406380be08cc01e80810826073407694ca80ab018c07d804101ca015402f85910bca357c10194f12c1e05ca101c03d07c6434449440fb80c6017c020803d01ca03ec0ed80d300f503ee020806301ca017c1019343007a163c2c88edd0bca086c0a0810101f618241a4905f268a220c01180de86930104031805f0bca3b74072858f04064d0c10d814100aa44a407d903d0c121744080859102ae1c141a480232e1640521a4c03d0cc2037a07dc06300be17940208edd01ca163c1019343043600f402a932f153610c484a860506be03ec103421b80be08cc01e80911ca602ec8d081cd0436139a101c03d03b20744894970483470ee420641998f1e59fc3c4411780be08cc04891a1093503d624380f480c7015403185e51abe581c0cc80e50082011cb7b867d022e0dc41a481e7004200940d14117808206642f2805500c6011cb7b867d03c6357c9b980e5265e10c410180410332179402a8063008e5bdc33e81e31abe581c9b980e50b223b7408b42c59226240c1ae890483c7032c00c411783ce037c010856680c7010403182e501a6037402080e50b1e164436a82c480c7066402a8041008e5bdc2f2937301ca163c76e81170c12126c30281ab01ca045c304819900aa010402396f70b1e3b742f28edf0236180c51593452e16018a08dc8970566223a031c0411dba03942c785e526e6182424d8141008e164402a860314564d14b268ef707ba5004232845d01be065c0d280630e7613a208bc1990bca046c1af8117023a181208bc19902360d7c99784311536015402080470bca045c0a0411b83324cbc2188a9b00aa010402396f70bca081c07d8605265e10c454d8041008e179408bc0bb022e21d408d40fb8bca4dcc02080e50b2201540f18a9d07ba119434c8047230a037c0d280fb0b91078e0208ef3008e03942c7859100aa2a9c0a08115230a078c1ee854708ca0dac2ce926483c73ff4645836c8347010402385e526e6163c2c88edd0c12180c51593452e16157406f41998bca4dcc02080e50b1e16442af80551dba17c412381d103c2078c306860b0cf6126c0a0860506c2068c0cc8d5f10ea0e4c3379015202213e46af9373005246140338295212e5ca2337c89511260d744534393872610d480883dd08ca037c27cc01f2e161ba427c43938e5610e21b0c5e500823b74072858f26e617c42af8591048e19ec306849b0c0a182c0f081190bca010476e80e50b1e4dcc2f8855f0b22091c33d860d0936181430581e103b2015476f970720223b7c779865b06c1006600c921086930b942f28d5f07c6034c9b9928724a2163c34e83490cde0e4a34ec5e51abe4dcc9978a9b08620b942f2925107ca2b6c34cc0bd2122500233ed5e706620f1224dc091093519ee0218b5f14ae) (q (ReplayFast.packedGroup 6 0x5004b018631063203041648501031615d456d845b280d01fe03f804082fb0b840d4416184d617945f982db08720094a0640eb84d6179430686168173405437780e480ff00f476e858f022e0bac13581e7070600941a886ef2029018e02f82332bbe3fcc04040278082163c00c805f046600f402a85e5086210b43049095004e02e403f95c90a9a1ce4b0181610daa06646af83d72c16018c2819275191501fe2c7805f046600f41358edd0bca01fc6af8349034201f403d85031fda532c39f967680ff017c119803d00fe076c7f68383034a066c03e850309ee5afc822407f80be08cc01e807f00f613dc0cf8ff30a0613f49d540b98032009c30480410b1e01542f280eb02c21b5405c8d5f02fa41ec1f5417d8bca015400c80270082058401e805f212a10b4135822902f902e6020803d00be4254304842d086208cc13585e502fa076c7f68383017a02e4a008345299505f602f8233007a01fc03d84f70cd612249df41618082015400c803d00be4254304823323d609ac18082ff045a50c41708161066601ea0b0c38307660494a8a40eb807a017c84a842d086208ccafa968321be03ac811873f280212149d5850d1fe607940b094cb06320f4419e402780aa05f401397330a8d009e020858f0536006436a85e502fa357c1d7803d00be42543048445085a10c42af823323d608ec0fb83eb0f0e117c3998027035a500418c848708c611949db814306ce238c2cd8e5d0a423dda1b3c3670b3639747ba8f77107247320fbc23b053617940be8d5f0082006401e805f212a163c11991eb00aa09ac03b822905d607dca06934306320ecc07e8507024a05e21bbc21b1ddd0d2606993431fe50a6e0be8609088a01042af801923d60154135822d28620b841e7833507a60f4419985492016049400d84651106565c14d82d9875a3bba14dc663095e157415882d882fb01540be81310a8d05f6020858f02fa015400c86d5007a017c84a8609086208cc13585e50f1e0a6c11481db043a3fb41c187f30c6202e493d880e853701042c7817d00aa006436a86090f1e00f402f9095046609ac2f2829b05d603f49a1838306321fcca2b429b8032017c020803d00f505f600c805f008205f4a78854682fb010402a860904d60b841c182ff02fa0a6a16cc59b1e750a6e020801900aa0b8411690230353041419e417d8f161bac092835081c327b44ed898d003f170c0be40198082015400c94f506ed0066070801f0082015400c82d900821644211841111320b6c80a414fa022046c44b94691149006602085910352038400f80550bca182416c93730032357c1a4829b029d0d2602a81a907a20f4c2a640198bca4dcc020805501c20b64304842d0b2206a400f80190536053c1d587430a210a6e2f293730082164427e8485053618c4a0083a10395006630480e1003e010402a826b0bca0bfc17083770e7200642b688750a010066020805504d60b8407083010c1208ec00f83770e72066445880190b22108c2c7859d05fe17941a493b10a010dde11d854d03510dce4678911092e242a1b7c93d1282125c468433186621da43b78968866325043b18942847704c402a41a98082015413585e50352185402080550352038400f82d904760cbe2c7826b1dba179433e861720220ddc0b3c04702cd08ee020805504d606a453e80e1003e0b640208edd04750b6e25c88d2854b0a541528eee8477163c2f290110a76046c7774219866208620d4c0e10082015413581a905b2007c858842d1dba1794309871b0e1a1a34242850d075608ec1e2943a8477007c858804100aa038416c81a904d6184c38d8edd0e1a1a34242843d04750a6e2448504851b41444d181e884770b8499f83728437243415389188353010402a80e105b2007c858843d085a10c413585e50b1e18240d48d5f0cfa086c9d5850d0a16079439f80192802118c211829b096d086e2f2804100aa038416c801f090a50041b781ca83530384304804100aa0b6400f90b1087a10b4218826b0bca06a49d5850d0a160eac39f8c1503cb0b840e981e5236106a602085e5090a108ca0081cb0dd61e2c81187731dde24ec159890881d710b42f2960309d618c49728c8a81c3007c02a80411dba17941509143064e4dcc0758041003e0a8419380e10bca4dcc8a1805504d63b740d494f50c260b4438d870d0d1a12142a696b5029f108c0a741a98862038402a86090352086c1eb854c843705c42f2937305420c9c020826b03ee17220d4c2a1064e01048a1826b084606a496f82c303b60e920d4c3d50bca4dcc13582c914ea07740e6828c81c3015400f85e526e60a84193804122863b7407080ebad0e47e4a00858f090a404400e837281c3010402a801f05420c9c0b885e526e6450c1358edd01c2184c168871b0e1a4944346848506e503860208055003e0a841938171086217949b9826b1dba163c07083cf01d606a439f868d05b6121411d96050c560b0a0d4d3732c060cbc27540eb8082015409891430846086a070c04105420c9c0b8842d086217949b9826b059217240ee81cd163a03ac076850c803f010402a826b003e29f42a281a901c2010402a826b003e29f42f282d908c2186438683772b2e13040f44461808201540d482d901c209ac00f8a7d1dba17942c8858f08c21c3402383772b2e4dcc33e81e70c5a) (ReplayFast.packedGroup 6 0x17c4ad280c10032007c5518055003a08cc01280170046010476e85e5004e038443281cb0d96163c8f695e907d24f241f240e18882179419796ec8183015400c801f1546030401385690032007c551804101c2456c39540e180aa03ac00c801f154601040608027003a08cc01195fd1dba179436581cb206e579c07040eb8082006400f8aa30bca5bb42c8872a81732a8c09b853f2792227c81b80b91129030617e8309064e090cb8340b9912e229c54e831e804f006400f8aa3003a08cc01180411dba1c6401340558032007c551801d0466008c22080411dba0a848fc938d064e163c013c70b0d95007e00c80410bca009c02a8075003e0bf4183807d07c5007e0208019004e015403a95fd08823b740da85e501721d3cb0091ed131e1c549b98d5f0cfa03ac2c781e1228240dc1f18bbb066a2294446866f003e224a05cc0410032009c02a807500ff17941f4807d84d61f7a03ac4410bca0984aec91f926e6357c4c7858f07ce089c03f4055804e0064afe85f10172015418582fd060e0c240218327145e2dcc5548ac702f6090c5ba82150292236202ac0b9003257f40208edd0bca01548f6898f0e2a58b42c7826b03b2078403e40558172009c00c95fd0882010476e85e500aa01d406091fb01cb42b444488972d56517c6e381511c75030602080192bfa015403a80b9004e3b7406091412cc2456c2a5842302ca0bbc08c40c1abfa11045dd8575215a229c44b88892d5635041b1889320a2034c06e84e080ab02e400c80411dba1794b76871d0b22163c02a86bb0d7a0e1c5c28bb70cb63bba05cc0192bfa11040208edd0bca0a8413095d923f24e3419393730c0a263c0b8858f0e1647ec3a486cf20d60b2444794bd03b60d6a013c019088201042f280272dda47b48fc80b901820bf418383e4818302e402080270032179403a844123f247b476e80c10e1647ecacb808f1abe1402060c0270bca0064220861081730104013801900ea11048fc91ed01720c1caf380e50e320302072c0b905fe006401391ed06ea110402091f92bce0c1c2f296ed030657f42f880e10ce2456c1a7842301c9038603a80c0817301040138019088247e40c08041004e02e400c95fd0bca5bb403a844123f247b40c18edd01c20754b1489a3022e10d42599141214e47ec245915b0d62126c21184d5276221ea08bd5fd206e17c45dd88a5112a225c44983c106aa229c77f932d081103860208027003257f42f296ed206e01d422091f923da060c2f880c10e32456c21180e106ea0396496893b12a20f044a740e18cea0c0c173848b24ba104a060c04100323b748a086cf17762294446946b112d02e600c85e50882185203fcedd05fa0cac8a08167177501f63029141177619bcb838ede80ab45043958bba804f009c020858f0b22157c00c8edd0be201d403e8055228101f6211801911322eea03ac5e526e50156816832714a219ea013c137003301042f2805504d6006401394f5047601d4146807d043250ec11480e480fb0104a7a854d007a09ac565805f04663b7403e874300fe02e43468485285902e613582ed0e360e0c1d181c480fb29dc02094f50a9a01f41168229007a09ac565958b00be08cc8f58edd0632122420980790c261c6c386868d0972030493584652a4a02e4777836f05660dca05cd59f0a6a211429c8ca880fb50ec02040758476010402a802729ea00641a985e50c3a152405c80750432566ca1d8229057a420c1f59485070a0e641cf892f0c6a258c36e83410ffe21fc39884e90816252203ac04100aa009ca7a823b0172152400c80e100fa0c3c08b895f023601e4a41848b08b201d208dc04100aa009ca7a823b017215244a4407d81c2010402a802729ea08ec05c8549003200f41358acb2b16017c11991eb1dba17c430e81170452532c53b807d0c261c6c38682f70d1a0304990846308ca1dcc09282d880fb017c01e81b501d203c403e840b2b0225744af895b123207e42dc86930b41045e0208055004e50ea070c04100aa09ac01394f5051901fe2f2870d068a072a03ac95f091a235a013c01900be08cc020803d00aa09ac0138a7d047601d4811854d02c208a4116807f07d60c1c1cf839d05b6143a03fc04104d629f42c78edd0bca03840a740758476010400c802700aa09ac53e85e500ea01fc114822d01cb357c1f5407f80ea17946af807e8173180c24f8661170239a203fc04100aa09ac00c803d17e6009c53e858f00ea571c11d854900be08cc8f5807f21060faca188333004a405405c940108ba116c4bc40b98d06220c9c8407f80820154013816b00eb010402a826b004e29f411d85490032017c01e807f03b6073481c80b9022e039401190ad2872222444b88a503121dc403a8e70822f1c341a28382817301041358229039a29f42a485e5201602e438682f70aa2039205cc04104d629f481c81cd043a076c11483830fe602e4457808f116e0a9445a40e1807a0c9c08d91a080ff010402a826b004e29f411d85491dba00642c7803d022e47ac1a985e52046402c03f832302fa1c3432f88c701c21dcc1d48a47081e0e4c2d240e180be08cc01e8bf32802408c77780e1116e0acc45a40e1807a3b740da901501ca280c22d81d312fa0ad4070417d808201541358027265d01fe020803d02fa09ac5f9805f0466179403f870d05ee))) (q (ReplayFast.packedGroup 6 0xf241ed9449002e008c21180cf8792017c8b982330691008e20892510396033a00cc019026207b477f820700f2008c77f81b5002e086412381dd03c2075434d8d211fba36fc5da8bb118d20a0485a41dd802e17c40ee42198882060c2f895c10c2e08642ad40238046091c101cf19138e34847e881f11f29008e02f84410c26185c119858f086e0864914802306bd07b610380790032110400b83872b821b9c308855f048e02fc06b89cb227e3de200cc017040607b482881b50be2006210cc1270dd9081e03c844104c2185c3098591002e5704a01813103360e1c77f8423040e0b040d483bc840f0cb41af81f782421bb20f2d11529e1077e11483492299074e2a281c481af18fc32c8f4e817f19744e386451ec101e68168131017e035c02f807904c253c4805854507ca081c1cc81d303aa28f20e9c03d00f6034c51e407981ae00f48f5805f002e04c4309858f154a44a4a5d832d00f207da06bc017026202fc7f580d704c240ac0e981df0d35074ea7c81d31e5d077e06b8261017e04c48159029002e0a647f594f90b2247740e98423132a245c4a686251fb9035e309859101ae108c20840d78c2615f405f8131002e035c81594490792072a06bc017026202fc7f594f901ae40a414e81a386d6074c77740d78c2615f42c88017017e0f6c1e492510846033e20a9347058502fe00b80bf0d761af41c38b85176e19045df40bf8262005c06b826103ca00f40f68219019e07240ea822d043a15140d180bf074645c2067c261007a005c0f6854523d6017c080811d043e073c0ef88bd019e25e20efd59103bd087e2a281a3273e220c1a74219802e035c0f281ed00d6098414c818303b2402c2a292e3123224fc47c8393055102fe05f903683ef106445e89d701bd07b681189a320a200f402f81ed0b321b3c1ba84190cea5cf20f2c0d704c204c40f281d52bce081c08c811d206d079606b8261002e07940fb83310d363bbcb0e8fb083ef06d400b85f103f207dc101c74b0e8a0bfc33886d083f352048f241f7a0a200620f2c0d704c2005c09881b50be216440f0820703bb046494e80198846006206bc0d70c26163c098820703ba421c19683310ced0776309858f03ba1b3c19841dd81ae005c777829906d5035e309858f0b2204c400b940301ae0824843832d03ba0e1c8ef835f09da151497141dd8c26157c08e8f1903b627e45e8919b1911076e6cf8f8f1f0e59946fc40d7a806184c2c7857d0b22005c1609459268e076c17f86d1070e035c1de41db802e0b04a24804703c6461414f41d3834e0d820e5c1cd044e3fa458e81dd01da58120d0c0ad034207161dc89630eae257a0e1d34d1ec906a62da9640834b0d4cb19419fad4a19fa0cdd0230519065e3b48492831708c488b4189943a13ba02ec42100b90606360911a82fb0244964417181121fd2041c047010505ae1c682de82cf14dc94b4165883610020b0c3ff2b09053e0448784823710745134109862a042208bc8071101042618882952ad903ee2a283dc81eb0aac48a40eb893224ea072d20d0efa08bc0f440e19dee51e477940c1895600d4ad840b9860a0c54121407f93f61d6c4f4407d807a4144465925d067601ea03ac94f0b76253202ad25d29e10106067939c804b06b41d94023817a2b6a00fc35120f100664a8892112a624ec36c87550df9005e02085f1002e0064ad285a9115a1b7c2f288c726e6161476e801f0e4a1ce45ca85d7241a1a7c92e92ed0d19007e2f285a9118e22b49b98585241e3b7499697030eea1de4a8b8109045e2e5424396048033005c2f280410b0a4fcc5c885f10c22110400c804316be295c4258b6e8033005c2f280410b0a184421885a9115a231c9b98edd00321c9439c873f172a175c906939d24ba106424280232a01006600b85e500821614308843127ba16a44569371118e4dcc76e80190e66007c5c493ab117a008e0239184803f16a4032821f083222f47f085d70d9a1b2418c84870d1900662d488c70e921a0c33881c30b52231c032821f083244e445e83031fc22d8a00bc5f12b4a006400f8aa3002e0104012870b0e32008c258805f04663b74346847324d5009600c801f1546023cafe802500aa42f498f84c906d9015600c801f15461104020938d004a229c2f2807528aa225c45287650d220c94777805512de5aac4e38e8880ab13140da85f106a609acb7682dd111e224c15781db1119009600c844100824e3400f8aa3011e005c02f95fd29e200945918197217900969e48137088201049c683e50171007e2f895a5004a007c00b805f003201042f2805500ea263c6af826b040501d6020807f00310156012801700be010401e801900aa47b44c781d92c4d0156020801700be009400f813129e20f341f24025803e0064afe802500aa01d438a807d01c901d602a80250082005c01e80192bfa179403a91ed131e18142c781d903c201f4856888901f6225c08c88a5111a224c44a838f0d2d01f6099801880eb006422085e50c2201042c78055003e1b3c4288eef1e5e196c78c4055802e017c11980410032110476e85e523f610e4013c4b5096650043084025808200642f2807c803f005c02f823300820064afe84411dba1794130807704522a0c8b191f9271a01d416081790b1e1c2c8fd868d0046007c14480fd01e9007e012911c802f) (q (ReplayFast.packedGroup 6 0x3ae0758037025e03d2075c0770892148ca558c5d019e310203cc079025e33ea060c0171e1603ac7ab8edf1d5e03048168ce881831bdc06040eb813e03ac097910f006203d66888cf10dee2722075c0770892148ca558c2680fb005c776874f002e09941ea935528b20b243a784090bfe03aa009c0f50c8e004c03e8ee281eb01f4040c0171e2d01f6097801300fa005c040407d802e004c3a785f10086006403e86451d3e19747a28ce9026e0cfc0f840818c8a19747ae407d80261d3c2f88043003201f43228017010203d432e8d8681eb005c01b865d01cb52dc7ab40818cba3aba03ec0170026191432e8f44802704bc099801280eb56bc85a40558cae03ba009c07d199e01f4009874f05420c9c00c80751eee3e7476180550f223bcc80586f708da49da02ac07d0e9e0a84193801900ea3b0c7bb8fa700aa09ba03ac07d00ea01547798f0f006a020206bc6f727b101d603e874f05420c9c00c8f751d6e015403a8ef280fb1d3c15083270032005c03e864519f6331464394c31a2101f63a782a1064e006400b805500fa19147c68fbd297236da03ec64500f2525c7b78ed304aa07c203ccf851d7a3dac03ac0d9203a1ef202ac01305420c9c3a7879100a9004e0098ccf00f256d403a40799e02004e03a85b50e9e0a841938019002e01e403e86451652004a067c25510d101f6322807c802703bc6438bcf14d634440098d1880fb03bc6624079802e1914785407585420c9c3a78055003207b4779807900fa01d460e40818dee240203ecf7519e6159c7bb86f70956041c9ec407982fe3a6c12a8d0280eb3a54b618d6c80ab015403a83d5002e41a403c407587aa099402a801701e9015600b805500ea10f413283d50c26570430b858d070e17a4368905105fe0dc203ac0170171015600b80190172005c13283d50c26288c3a29023070d00660978019010200f402a8231083e2bac82e956a80ab01d402a801900fa1c741ab808123d6080a03ec05500ea020403e835723d600f48be820280fb005c14c826b1dde402c2a2821a80ab04cc00c808100aa005c08b4055819e01f4118877d241a015203ec85f00f9033e01e85850c1640e4465905103c902e605f80d71e2502060998075003202e4067860f10ae005c040801720d2074c379811d0352518c00b90690cba101407d40cf817201d400b82990032161400b90690a8a402c07281c506ed02e603a8017003241a405c826b2a6a183c30580cf03f215140e2900b12b6257c2df8f2e819f005c8348081019e1e040d381c4819f316420440b980ea005c14c801920d2033c2c8843d23ca07e42a286a908ea07149138eef01720daa067c075002e00648348081036e066c2044075826601d42c2822b05e6006413085892dd201d41308585002e3ffc2da81ad019e047478c81b11a26322468d8bd10216327a0d8c0ef03b506b611583c922a206b414f82c28353333c0838f0f059e4f6428c8f10820f00b401a8c42819f01d41308585002e006483480e500f101d61308019002e041c220871923ee06c40d484f90c2a179c0e480cf077a07747f4842300e9072613084410c2a179c38c84f923ee005ca0183bd03963fa40ef41a98032011c08391f70362098400b81a90f0207541de8423101a52ec03a41a98032041c0e4871d23ee06c477f8261002e03d41de81a9065a06aa0d4c261280647dc00b82c1084606a20d8c01904c207843c081b1019e07b41658423162506c600c81e10f020f24083871d04c2005c02381d503da3bcc0fb82f1036107de1658423101907561e4822903aa287c16141ed802e009a0f0c01904c2005c83480f50811077e21185b68397500c8a884232825072638e81212079041e00c810723ca098487486e1026246f2083c10704c2072c06781c883bb2d5c2de41d587920f6c0ef41cb84c2500c0e4c0171e320ef43208fd71b8a3f2c636810b023a38720dbc54503471e040e241078032041c00b8781022f41a40e941078032005c834826100f203d642f82b9119501e62a28772804f195c3228d1f01de3e4a00cc0190b0a009c8b6801926e203d477796791dfe161401384410c2210cc9ee8017053209b412380790396119408386491e31041e69393771f3501e603c81d503ee046207ac0170032161401384410c221b9c21993dd26e209b412380f503961194083865d0c8e341c9bb8f7c820f041c3228f3b26ee337a083cf4526ee33a207ac299066203d403c85d501d503d677186451e8a33a40f88f5c804f006400b9371053216142da81b50be2009c1f88a5d0a8a402c373891912c2256c4b186d90ade1d4c08b8626804f00649ee801726e209b41239679004e020407a865d0c8e3bcc6838fa31efa21a47d440f59dbe083c07a864519d23d5c4348f5c81eb0a64ac68f3d0dee246a040ceef1e3219246938dc51f963e6c2488c6c80f30ab4b0680f4804f107c02f8acf007a08c4040956b020e534c7f3401980f204d403c84410262005c00c859123ca07e4238915b0c26184491482610dce1e641c38b32804711042198026803304c400c8023002e53e403c8feb0346091c0e481b704050726814844100be00f4b1381d903921844ac8855715fd06de21181b6834740a400b829d0882184c54d86170afa47742f481cb0302106402f902b0345072e0d384e28047098400c86130afa) (ReplayFast.packedGroup 6 0x1a2c3cd8b8883431a2c2c588c908b2122c181830f02be4a7c923419b9e22195479341978072107c436417f887e106c03284150b4e215c022914482cb4fac99d816128e5019e21d841b211246a400a806725b6100a07dc7bb029d035e02a8b6b0e9e005c05c80170e9e035c834851f03460f7206bc05523ce035c07d805505420c9c03c874f002e18fc5bb816481af03ec394807900aa005c2f8863f1f3e340c255851902fe0994b0480d71de505fe21e874f2b82184c0bf8a130b1a1d8cae38a1082cb0594a40851f25c653e40cb4165887a4f8c33440fb80f2020206bc03301ad03d60b28ad1219d033e21e94ad02c2523a03cc07900aa1d3c00b8b6b017101e63a7805501f606842a58017033601e429181a50c8a48740e2874f181e1bcc2c1923d0b6a148c2f88043087a1aec906869f28c641749138071048e099c06780f519e234445e783bb035d069600b874f00aa066c2a581968343005c32286571e5903ee32280fa827f164435740fb8cae015409f807900aa005c07d419b8dce41a452e40fb8cae2dac07d40cfa47a066c62e8c130956033a0cdc4492ab1065e4b1875312c105fe0cb89d113dd04fe90e8117802e3cb207dd1e70a463dc468f8fc30dee47a425593d9005a319a03cc35300aa005c322865700f241d4b6c407980aa48bc07d874f0a92015421e801704ca570429183bf024a03ec3a785490c8a015400b807904ca045c5b586570c8a17c4021843d1a3e2ebc70a821706f6319c08d8616822f191421e874f04ca57042918773032e27044f7871b0d9e1df4906858306060bfc16889db13d605ec0de89830292375207dc645030604dc03cc055002e195c03c80f596d63a1a03cc74f0a46151403c40cf80664f6203cc055087a1d3c00b82652b820f541ee405580aa3c4402a807881431664a06405581f604ec07d801300aa028406780f5024e04f477983bb0a4e045c1239511199e00d42e98096822f04f400b8ef3022e1ca41dd84410a4e1d3cb7780172b8227c49da89850292376a07ac055014203ec067813d1de6333c07a8d6c822f0eec2938d0725321eb486281910292553207dc0a10a4e0154009874f002e152407d8ef30776045c1f4813f0dee27bc83489f10e523c5a09fcfa30c8e3d1a08bd021019e028402a80fb1de60eec08b8cff027e01dc62692990f5a431486a413f99fe03d46d041179096333a07dca47019e01548278cce819f015478040a18026015471b407d802e390202ac65d00fa01542918013002e19140508ce90e9e005c09f83e91ca2152c3a796ae8143191422085230e9e005c05080c104ce570409f861b002a04ac06784df0c2602b49da82c920720e1a067c61b002a1d3c13395c10e9e07141ee833528a249fc1f340c1802e3362050c13b002e195c3228d1f190e148c050814d25ee2f3c11b813d19e20eec97b8bcf00762bac07b90eb299d028609d8cb280fb004c3a7854900aa148c00b864500fa023c05080c11eae33a47288445148e3b7c1f496ab0dee27bc83487730d3e5bf2060c6450182033c29184490e9e115c41490c301f6111413395c1038a2bec60083dc81f734443de8cf0819f027c0678a47221d033e13285230e9e42cc2af861320d20dec1ee40c1a04232ca050c64519f640847a2407d8c8a01f40508f5719d2361c728814d148e030476f40a18c8a148c05083ef0c8a148c07d817f022e4d5c6888c87019e33c2060c0c1165d05fe224852308ae20a441390c31fea52446d787bd1b21045e224852318822f3c62e8be70776111413384ab01120534371819081f7045c07d93571a2254ac64341178892115c4138ff52922291c64340fb948e2f3a050c3ef089232cc73c8d4d088a099c255808908ae1f94414407d8892367467d8f851cca3d140a69357189645943dc90c5165e291c7b5405580aa112429180fa80ab191402a807d0026005c7328f4500ee312c10b81271bed015603e852300261d3c00b8645014201546c38e5101720534a1592f71bde30dc20f805f15c23a7c09681171dbd015602a80a0822f08f482c80d881eb4be411e40a18c8a195c03e8013002e39946ce8f451f26053409e8f6b047a1f2c8d687a9189603648478ebc80fb1914009807d002e028407a40fb8da64a62050c0171c823c8401a80a081eb11247328f451f0a01dc9898c4a80fb004c22480170cae01f409280f5006a03bc7ab93231ca103d67328d9d1ed63e14067c23d0183415c3de407d80fa01546f7942b1b0d01f67328d9d1bee237c7c2401380263c440098079802e1914794401380f2191c09980f500f218fc193807d0026030406780fb025e337a07dca07046a099c66740cf825e340a060c07d0026030403c80cf1dc63bcc3e28aad10d23c3a07ac01300fa01e419380cf1dc6281c1328234819f18fc78940c19e0201f632280798102197400b8f170026005c291844900fa01e406780fb018203d419f87608183005c09a8cd9002601dc2248523018103ee0da84491e8a3dac03b8135034a312c67d802f0dad033e009807d00f2005c78580cf01d7005c77640cf8892148c0098017026a033c66287c50cae347a067c01300ee030600b8c27006a11043a784570ec220a44158247100220541cb8adf2b821f149ef87190abe13e455c81a1081101e600b80c1036a01e40758f571dbe033c07ac12f19d1)))) (q (q (ReplayFast.packedGroup 6 0x15c41b85e12521015e0a684ab27e220dc41f8ff50ff24a443e9924f029602a427a85e30322015c9a0839507690a0609d8f3c814702242369495014620a42fa936084f704bc0954203a3161802095c07503360584224827b025632942929393178e080c66e8457104e3fd4a48828d18ed080e088815380d231da095c27b03360584224812b00ea0a0428e82031c62054c09e85470c76193414f82a508362522152d3131ea50a7e61b89771865054e0a9829f005a085c9fb812d1a590a7e32691671865054e0a9841b0685080e28e8449053e4ecc15281111856085c10142a59052209c3d48ff5054a52446b342a5a53230aa14fce4508ae1d8441485fd2ce90a766bf8c2f029a4bda0a9c4490c9a30cc0a98d828503066c03a812b02c209ec140851d251610746d24281ad8e112409e8280853719347a042818c7619340fc8281267652747a242819e82360c58c8e4c84f704c40954203824a37920efc259040623120d0c41b034259220b0c0751dc504ae03a8eef033604ac0b08ee303be0a6c14e8cc9207e0a04934841b04f62422140c4490a3a1934140429d889233746158e45207e00b429286d685374a2c14ad54b0c9a4cec7a0428d8c9a4d744bb8ce483bf058477181df19910a06aac8c3283bf40fc2a1827703bd093635f8416844318ec0f9c64d03f105866648221049a40fc76f81f302c230ba126c24d044216d476f81f30c7607e2126c221049a09be3268ce4849b3b7c0f9823d8c9a3d4a110ccdf207e3b7c7a384ab0a2a0872095c075033604ac77141f3a07e07ca0fccf5326763d5a0f9c4ab0a2e0872095ccc9207e07c203ac12b00ea021c78440fb8c92196c7cb933b1f21021e32a812b1e0201d608880fb1aea021c0fc807501f6066c612804f25ea38fa0efc51d1219021e07d812b2d2e077c0db819b010e01d407d81df03e604ec224865b28ca3474a1583c31c26093ca9f41f3835e516a0efc1f30336021c03a80fb03be04ec99d84490c92595476d82211a4507ce03a80fb28b5077e09a81df0c924cec76d958f1a45077e09a865b1d36563c68e414997aa05245e940fb8caa01d678a80fb010e04ec0cd81f903be04441f7823d03e601d412985f717964b7464a407580ea50ac667423d824e021a03acc9500ea2fba0efc19b010e07e40ef80fa845f1484a25420f84622baa0efc13b03be00f4093917d041d077e08881df024e05e40f994b311b5083e327856083f304cc043c12b010e3c240438f1f033607e4236947883f3021c78a41b1832e4cec6ce40878caa021a0d2d2510829021e0958f01010e3c3a07dc1111ad9021e0888d6d033612ac1f7808708a2069460e804f01f63c5c8c388131fea55bc0d880a681f70fbc07d9196834b021c60e901f1e25021e043822f208605c620f8acf28220804af141078f1e0e7c3c340878caa041c095819b047a3c04126933b041e04441f781df23ea1e9c3d6901b034a12ac137808708a205c423681f884df0fbc255808708a205c4751826b823a380a126c24d0c9e340a126c12b047a3c04ab381df227d08f6083822f80be3fe482141078256041c66741b18bbe06c2083cf01020e4f943d588171e1e461c60e4161a24a42d2095c23d02c204aa0e5c05f019a03540e5412b847a04ec11e812b045e106c0978342845f08bc0cd812b0892093432d94651f82319497780f9105620bc1cb87d300e60ad4430424d825e08f2121c0b71d3508f611e9167048508f611e8243025608bc0cd8cd72676464422486491db63f1c019824b2dbd090e095822f28b5054e0168152847b08f4095822f0336112422b88290f52335c8b78c24847b04ac28e819a84771e6cab9422f8caa04aa10fc78f13b21e32089c35d022504ae78a812b20850876a02914683b319d42cb4161887e51cca5689a122f607640b0421b94a6581a10cc0f91015081e21c8b1b083107660ec812882cb3f84895412b83360594097841b134a15dc022843f040e0864095817903e6238210cc85708364512103c41b278a069c2a381a50a2a05fc0918206834b18f47d14165834a0592107c63d1a0d069620d858b1192069c88c41a1883610442c588c9034e06849d841a389564cf20b2c19b02ca068c8b38cfe8347296452b841b0956145431e8d072352502c84485a90f36120463e804d215618b4228827d0e4e2c020b2c1a3033605948b3841b041e18f40d28f16841f45843d6901b12ee18f47d184ab0a2a451ca8d416582ca30720d1c1650336068c65d8bcb1952083429080f9041e459c2a3420f91ae23e49f394248347459c0ef841b0a8e083c10c91a92bbe502c2d486c1034508668b0863d0f5a406c7648e6f1f4603e446685fb2695083e6048c4d17f248fc29084ab267a1e9c3d6890d08ca3fc4862827b06fa04940248b2717dd081e0bc81f311c905960b294c70842077ca974203801e1f5a0fcce6f239a3e8a0fbc42103c24f440f6903b159d07b601f840722fe42720f0c05f0842173420a4087810e35646d381e1247d079639b878c83c3113caba41df849a094c65d419b83363b9a0eec08f07fe11c4af681dba1ca50720eac20124c1074e0a290e283973fb49e841c9ab0e39f20dec83d0bea10aa0dbc41f221906c613e90aa835f00f40d6c231035304045754165887e05920d3c41b0b522834b0841a58b525844aef84110347) (q (ReplayFast.packedGroup 6 0x64420f8acf15d62104a088489090a08940fd81fc832348d40c886490cb636f20c8c6490322113401a85810cb64d247e140fb80c6008c08080fb1dde2bf40f0813303f23d5459f805f083a42749e881af082652ec24494ad085a50dc933823c83f304c40f080fb15fa3bbc011811d020200ec03181f919ce2d1c6f684ad00be107484e93d1035e104ca5d8529091252b4203842d08ca50dc9b494cb12e107e607d802300c60784777811d02024e4c76f8afd207e02643d6901b0c76017c11981af218237ba0f0c13101f607840fc81331ea907e60f080fb00c6193431d813303f1078607d8063004648d40f08ce71e8652e46c241e181f6008c031811d246a078466e8c77192211b4b6d41e19dbe40fc04c87ad203614a44db93671bc903ee09880fb00c609ac32d8fdb26764e9207dc06301f6008c1358b790202017c20e909d27a2104c119848903c252eca56842d286e08e498540fb81f6008c031826b16f209a432d8101007608b402f820f225208cc9858fc1298242f207dc06301f6195477d40fb80c609ac134824f136e03ea135c65500c509a6324865b1a464cec68e422d81f604cc76892310c923f0499d8fc6829f1ec40a74063825e018c7714151883e2b3c0a8941083f7169c2e681fa844303dc1074063999e04cc098806282a3122424285a70b5a425cb258a9480c73bcc031801702020544780824f151d07ee84b873d0489018e0318ee2811710ec04593a283c304040d7406380c6333a0d7d33b0e72017c2a0841d27a2104caef93370912425a031cf191e2a018c88c415583c240ca031c0230a824dd439c81af03f62de47d090bd263e4f24258933b090a3eb40aa8f7b24623b1c01e94c100c6102c3168437085e50a409b89bf0f7d055699d803f083a427421d815500c616bc11691a483f706bc01181fb00be1ce491a8f01007e107484e84130b5e3c3c9e4843b10de140420184370bda3ac40c041fba67655720d7c0230e72150499d81af07b2055c54e93370e2616749e881fb10963dea0fdc2532e3106be78a8ef30df2093c011815d267602643d6901b04ee06bc780841d121106be236924315e613420bfc6432c61008e09780a3002e008c0b1c10102a310f491e841d295a4f4402f857b1fd21052011c02302a205fc66f8163026633820b1cce315fa06bc0b18c76835f337408e974d192105fe09980230146005c0bf81af0c9233ea0d7c023014605fc0a880170be2010c0b18101007619246438d11296e00dc1078cc482ff008c66741518046028c00b815119be056e672864119d105460118ccd02b6028c00b81af0266008c0ad80a3002e05443248d1882a3028c011815b002e19246438d1125f604740a88c9c82b7008c05180171a0e190c6814023814617c4011804302b605fc0b1c059083e285c0b1417f82b6008c051801703f605fc77741fb802e06be0bf961e82b704cc0ad419b889a0b320b0c5432bb9056e01180a3002e056c777819b02c23d7479f86791ea105860b08d7b007604041078ea5006604743fe8de482c300ec080851d006a11249a481f108ae091c414820f102a3acc0b093de8337056c01180a3002e066c7ae86411eb1066e0ad80230146005c0cd8f410c823d120cdc449002e039401a93490c823d4a0adc0230146005c0ad8f05006a066c22593491e35066e7de94b71b6d056e01180a3002e056c0cd8649020200ec2da96a9041e3af491f87a71d4604746fb419b802e0646324865b1f25056e0118035089207c49a481312de1008e0ad8023083e1f820adc1330146008c00b815b02fe3dfa0adc0a3004606448058fa508da056c18e4191802e05fe02c808f007604048959093142e4cc443a899903f6057c84b93ff0e99008e0518f1900463b8a0b0c55f279d008e01181331ada06bc78881611d6e48fc3d38ea3023a37ca0b0cf0f08da145474a84ab04964da2011c01702c2150c38a9571004635b4788827f0242190c6ff8f7924723f7c3da402388823df47d78b7f24620a0c764824700461efa0b0cd6d1e22005c0b08f0f04fe04740988ef3049e28244db8df282c33e8c7d48f7d08da1454aea826a81cb00d40728d868297025c095c7e7056d028e03a80a31dd502a60cd80750146339c0548e4f0256058461a821702950586673928b2b2a3d0ca15814b824e37b2095c07501463d3467380a91c9e066c2248f5502564c4c61a412b814601d467380a91c9e3d540cd8547025610747278f4d0a4a2522095cf4d2b2a2c647a140a9814601d40cd80a91e9a147467384490256339c0a5928b1e85052e0f88137137d02a605180751e9a066c7aa80a90a2e339c22491e9025752ac61a40a99e9a3d546738449293a3d0a051c12b027602a409580a304f601d40cd81611c624d4c0bf823d089210fc091814b25de20a4415882f21860e5c3e993f11dbe09a407c910900e65aec1098dcc8297193461940a9825604ec03a827b02c2028c05483430c9a106c6c140a984f6151c0cd80750256028c0b080a9081a0534472812302f102a620685471292193420d8e4c814701d409580a30502066c03a812b04f6028c7718e31022204ec11085250539028e03a96c7033601d413d8ee3014602a46bd814d0c763d1414d933b25e630aa054d52b0c761934b1796f5267647fc5ed40a39c8a34fc1f780a280af114428d84ab27e2) (ReplayFast.packedGroup 6 0x29413e8143233e557a154c1a5000a0c9c32682a90447106cb0885a908221224242879b0c5a231c39f822322aa1762154c04f089a527c41386511fea34848398259814a09f40a1919e845719341158cd4823f007c0d28005023e0aac6bb411f9aee0c9c63a864d023e09649b18449045636ca12cc529005a551c36b84491b662a243288bab1b7108ee20d8bab0475047e01682a90a52047c256916f0ca24f643d886f320ca56ec2328a971b7e4634936879b0b5253dc8aa411f8a5200b46b0932904b21eb436b901b084a451c32896e5055e106c2088bab023e34e2157c11d1a650aa69b18529005a109432893d90de656ec1158dbe853f096c10e42518de61bd499241a5800a069414f8251055e005ca3b8cb0853f0a9429882ab190e37048b787ab0f620e5c07c906508ca2dac8f28dbd133e358a0d2c005034a0a7c15482afa8ee32ca154ca8519b10a7e1938005034a113414f8a850c9a0aa432882af083610445d58e42855f00b4b658e9a855338f4115c41b04550a7e6518251809e527c07c8827105620bc7fa83970fa641cc039827d04120944163422b8b52162c11585d8834b17c40028327053e12b41548c8715263534016916f0a62085c02487ad27b236dc80d86f30dea1be4854864d1b8a36442328dbd07ae49b420d9233080e100c8aa842d085e1cd43c486f10d9a45fc1a281a485530c9c0028c750ca219341548a731a9d0aa68b787ab072e00b44748d72853f0a7c6438d371a9a14c48b780490f5a406c3268dbd08360aa46b18259024a364437c8ecf09e6293a154c125296a4f546c8429f9a5614a414f82a90c9a1944157802d0567087421286d6855f29146418bab19110aa612d8c74853f17c43268125150236345d5954e800b04bc0468327053e12b41548005054a0abc7458ad9220a59942328e81277a49b487742af809e12b421f808d002e02cc56b8e852cca527c8828e7f10561194a99839724da405c9c78e2a800b237c29884ad008a10fc1558dc11526199c1338a471b7a364407c94eb1ac6267c109879f0f461e9486187d5218a4194267886108ca0d8c1b2800527790aae00b8d7485530a7c256832705522bbc155922f21ee396a155caef016614a4a4f882921864d9c326922f1cb10aa66bb83270166555214fc327053e048c6e382a90556386413394cf27ee03e4415802f072e3754156c07323ca16448ea42ab9b8e14c421f808d002e2acca6793f724b220a40178e0f2186374ca9985eb0afe1f242c942a99a6e005c69a42a59a96005c6a6429f864e048c3268de31bbe02ce20d89a50aee4f1421f808d2c22069ca998180803f02cc00f902105010a769fb8e34816702cc60d429b89564a42059cf0b01660a0e00b8f0884f7193478340b3803e02cc09781231ad638d45778dd8803f007c66642398b5211ac319401f983609ec11c801f0896317cb2b4239983608e413d844b26260a0471a8265005a0f546b58a69104e20ac7fa839710920b52140c63b1e1109ee11c801f04d235e46b591c5216909ae3268e62803f007c6668c1b047a08e41348a15216a1ea4414826b04f6527c6cd427ba16a1ea441487ad20364d6c22a914884d7527c6c44269802e3c2a11cc23d016505d61308a0707b64f2a059d4191e1500863208f06803f007c66682390042306c11c825d22de1eb486280b302ea08ac1648251875e21820bad16f0f5220a400b8175005a4fdc6cc41758c9a519c6cd40b3a2de1e9c7fa8d9d089a4a340928df6803f007c66640a1905e1f4c41487c1218642a49b5818f08ca466200fc3270472007c010cc1b08964c4a00fcc1b047214c412e916f0f5a431400f822b281a0084785828f016650549c3401f8472285c0508f93051e2c2c0588125098a005c223916f0f5a406c04785311bea085c9b28f890de605d493a9533079e007a050d16f0f5220a412e864d26264e6c32b80a1002e0a3c7c58f9924421dea050c25d27fa48840508622847b112c9b14239826238d210dd56707da239a03dc059057e086c03d422d8df215ac1fc822d103610a45be422da6a20fe2112c41f282207f602f8e2683f3093c1288d04835b0e641ce8b6c8353016404792ab21920a5c879912b03fe03420cdc4bd154d058e2258d8682a311240cd4135849e44ba072cff7169902e613f8cd88103218c4df8cd6804700ec0d4401382c602040a8801700461d3c00980e5026a04dc29f8ee303f200f40d680b883f31d3c13880b90c8a107c67488010a6a2712072c12f010233240fc81510046004c91a8081002e191407241f98102337c0408f4710963cea0b1c151002e058a040c0230cba008c323808102a1056e22684491901055601f815482a3056c77581510ca2008a0adc1510cba008a0a8cee31e2a194c011410184fe3c82011c12f004503ee32d86551b75018e32d86551f81008e031802301f6005c0808eef02a248f4b0f41519dde005c0a886491a4d054600b81331dde48d40a886491b89054677786491f9652e47cd410181f6005c0b1810100c603ec2f88043002e008c91a815103f2056a0fdc64119c907e60fc85811dc107e6072844b03c319040d7cf41293a3d4a072c0e51e89040607d801702c6008c03180fb0be2010c00b8151020219240c8c65b1a3d054602f82330a820542080c05f004608cc03180fb0be2010c00b803b0202))) (q (ReplayFast.packedGroup 6 0x43bc21986110e2e02fc777404180ca0b34047843d2d66546450b84c5064e012415f9583027e43bc98b843305d659bc020953885d7579c87942cd864e01240ba4259809217a42f38b1b262e10648f288bd256e00a20bac065142e023c99888751332057c5a795210602042e20c88bd1589029e00281751ace0b3419380a7021602cc00b82590c9a39345778dea84b3393c46f8dec8217048c16640a7859a0c9c08e80b302160bac027844d1ec6527c4138ff504b2029a175c10b05cf005c172410b809e005c21f808d064e2d1c7af8ded02163d6ca9982bf0a52527c414882b21860e5c80b8ead0b2617aa172c65101450b7e29893d2855f048c6eb4175800a058c16682af05ca070c20d93c508ca0b7c6f784ad02e90b9600282af059a10fc4d081c310ae049413942df8c763baa157c2cd1fc60aba166c327059a005c66494771b0a29fc3288eef0c9a360c054c5a90f3618b439c80a885bb0b747ad42cd859a0b7c6c282e18c76361a16fd47719910b7632880a885b73fd43fc80a709e209f4a8342d9ac2a02a2168cce90c76339a166cb6b055d058e2268162855f3ba43208eec81973fd4065429ba6de026206ec7a90f82539c04a401f979a001c5e14005803e001406e410396d610f40328a17055e040a11ed50f0535037619380dd047a309c11182cb8576309211ec017184d06ce5c5818e81970534065829a82933bc40a4411f8c76309206ec63b184a2dac3208c22819718849be4005803e001406e80cb057a479c20d863b023d032e00f800501ba0c9c06581b301ba18ec2948065064e285c95f82e310ea050c09280490262023c225823d26c632c464d80a126b50aa607c8cb0847b131413294d1027d0436086841883670374098861d035701944cc8875011e012491b8029024a1b6c07881aa803744dc02488bd091600a4343847503660b9400d40cb8c76032a0d5d3b10832106c2cc410d8b66155c429921681c30c4c07884190b66155cb8440cb8196038408641758a52467209fc43d2d66560c23f9316821b13140a040e180ca05f450b80e108361a249d88201296a11d4498914b09150386032893100ca05f422580cb01761314471845710521ea48b7813f00ca187422584c50196238c50b810d02fa166420c80bb06060bfc17282270916498c34184bf262a038209fc61d0896131447184571052430c0328a17011e040c66b843d0232119423e8475099a48a4b384119809251fc524813f27ce037a081c3030602363a070c5990832115c2408829104e1ea43fc916f298a345a065c61d0092281c180830326624f5c032808f098a032c77d866702ea363c070802908ca22f4a3f90250831032e08193db00ca275481b83db06020c0c99893d70196089c172833d24c6046434f872121ba1c8c36693470d06270a065c04900ca023c0658029040229546c740cb819603340d5811904f2182ca3f40dd864e08f4154863b024635d416582cd04be16448f2826701ba4cfc11942cda3ca1194a3c8d70859704bc69e8a7b1aea3f8c13382cd0595099e133843f011a5accac1847d08ea48a49498614859b14c42258457105620bc1cb87d301f244240398d33042634a2165c6411b650aa611e863b05963f8c21f8857025e3a7401782a88597479c08f42c78c8238f211ec63b04790afe23a926c847b08f40ac8b6b19ad0ad62329478856700b4154d3f71c7d098e0928dde82b3190466a411f8c823caa002c01f000a047c15481590566390415a853101f20afc4d0826310ea050c0c787cb218a430c416864d25de45247b842bf8c9a347a15ac41b057a3362159c11f02b200b4720853122de1eac3d68651072e431432682b3175a2ea407c910b224621840b6818f0642014c028838b13390ace08f81591c82106c9d8848102df45bc32687ad218a1eac40f8397005a19443d8853101f2442c430816d20ca12940c78321071611bc433416d84b60aca0acca17011e0c9c0ac82b50a6205b415f8f31087a479c68f8d1901f25acc0b78c9d095a560c23294af20ca20ec3d2881f00e6170c253416d942e0afc16391e71a3e03e49c2882b105e01241cb87d300e6267c8848209198a32742c88261157e55e40b68874858f3f6469180f9270a52c44158edb072e267a15fc41b057a2dac69142bd8d120194047804529620ae69e282011d690ad665991e71d15056604f802d1c8214c48b787a70f561eb43d487b11fe20e5c40f90c5105253fc15a80f92246442c430935b20ca063c029805107160c84212846727b21da415c85c3094a1ae424188310f8e1fec8e7815885732eb45d482fa856b45bc3d690c50f56207c1cb8531005a16d420d93b1090203e4891910b10c212940c7805300a20e2c1908b6b0d661dbc5dc82fa82df05bc7fe812524fa02c2154d4190009047ea0c811f034b04bc66c411fa7ae45bc3d48829292a3ca2052c4490a2e5312002c01f000a069408f80a5055251dc294949f1052430c08e8c9d26ce04c467842a9864e51dc5368d23087a0aa4157c26129d50aa60278cc5293e20ac5b58397202e347a11dceff00f23bda111c22304750296a3b8017034a001405282a91a2e005ca4a88271fea4e5408e8c9a85530c9c326823b1a2a527c4138ff5272a047464c423b8836104411d40a5802e013c22681a5000a0c9c15482231a3a527c4138ff520e6) (q (ReplayFast.packedGroup 6 0x59c7818327050609ec226823b02ea3c1211dc53f0b561944786416780c201040028017064e059c6ba82232aa9059e0b3823b002e0aca11dc327044619340e2c02d27ee38f20b3c327044604cc00b8f1f0c9a3c72030c00500823334a0c806080d3084c0b34061864e33440308223002e071411d8c851a2e01a4658423b8c9a320c68a8069195d071600b81c505523214658844d0a6e533492b9164838b193421d8c8314ca32bc22694cf27ee209c0178ff51d364a348ad82bf24b63262030c13319a1010600283270082018466681c51e16093411d42598882023c25884390bce2c6c0589279040d09369eb81878846061a0e2cf0b199a3c0c0e2823b96c238d20e8c065011e26f424285c72761071678593d7026e0a0402a8f0c830f281c34493b106060c0490a41378a8604661f0806527ae281c4ea86cd23c501860208ccd00c202be6b5802d05390186002804102663c0a020c041000a0c9c0b481c522ce061c08c8061026647dc08140a186265352030c02d00c2074405794aa80c30744030813701410746225952c8143028436b4137826e26ea08cc32719ae04cc8fb81870207285c032808f009211e48b6813d0b1a15ec36380bd0052040c08c4187a2ce285c04784b12672074411d8f310896023c2589339142e0afc23c916d0bde061c8b785130da5074604784b12672285c0e8823ba5fe560a103c4b1040d089e2f384b1142e0194047933110ea2c6c20c8207890a13fc36381db8e32138a0e8cd230c8234720e2c16922ce18ecabe419f896210ec27f84e3250645b2030ca1700ca023c50389d5266221d41818227033e10649a3902500c1068631d8cd8833f2e0c981418788764e3c9a284e282d35a540d081ab1e4103ce31d8d1080830104002832702d2067c0c38d6f1aee459c016844b1aea03cc8fb813d158503ce36b80f302d9061e002804102d207140e8802d0266061a0e8d167039f00b409993f7058d0716790819f034206ae3208f1c83432dac78f419fa37205a40169695026618ec0c3d3f71c8105a6193818702d233420c3ccd10266459c66b8079a2da11e415f8049096210ec0938a610b1a15ec18b95f724521b1c346889b114a1c2c247849d09c604f444e888709fa4eb48734041800a0c9c02091b900f2061c31d8f28830f05440bac02d270a14743bf407980f205a631d864d22ce347a03cc07902a2334401695650c7648cc7de8ed30a3a52a203cc15119a218ec0168f6f1f7a096cb42404180f204f4020410d8d820932020c151021a343c0168fbb1b5a01043bf9384821b2dac132815102d2043422b416984ca144c471900b07aa1c5c3c7878b0d4a0e92086c15f02ea043209fcdc10c8a370a03cc13f00f205a48b3802d02a2028436b93890c823cc2050c0a10c8214747e9417b9b8219046dd417590560e5c4138ff5005a2c7a0b7cedb02d7190474d416996d647dc0a8816b02da08ec016816904aa1b5c0c38133058e067a0b6c5db0c82195c6e2416b81e652aa0b4cbfb1d3501e603c8d230c82459c68e407996d601e438a919302d204cc0ac8cc51a3232cc017925482d3320c3208c8680f301e43208c1880f3345403c8d20827f3c7c5b58cd102a204fc47194aa827f057c668813f20160f848b7804f005a1e9c3d58ff5072e0b547f7827d04120b041308f1d0c825ada0afcdaf0c8236aa09fc1512955043668886411a1903ce289871521fa47bcab892ff22b10386179915d0bb1037e30c8233245102be28e85371cfd029e7788694814314747e640418a3a3eea00dc06510ea4cc45a7899902d20454b534005800a305c00d80051dc1006e00280a700820c9c50b80a1087e006cb0b82bf008a005c052d4e3134101169c7859308fa076c98b401b803613142a380a102ea010400b8327087e011443a89a101e601944cc8a17011e048c91b81390db600a476f827301e23f9488081d1039e0ca49a288848143006c0ba804112ee005c0328a17098a0c9c9988875015e050c0528931278e49d40b68049057e0b8c050815f08ae00b4212809527b21e9c3d886f3021a3fc4832841908ca18ac06f8eef0a9a04fa06fc2e3057e0124032893110ea050c1e9878b0f12038419d833907fa037c9cf80b5208209d40878b3d1bd904361a984e5174a1424491896302d604fc49f83d31ddd028641487a922de32940508c90814b05d400b84c50a8e043441387f9014a120420c862b027e028a052c0a51c96338c0b78f5a80374f5c00d416d9dbe057c0168eeb0a5205b20afc28d19cd006e998804105220a4c4bb801700ca285c04784c5064e21d4943815f0036106431580a30e9e14bc2a2813f8e9e07147f583dc821b525416e40418082106c3448065011e043402290bb05710436020810d16d6106c16c8175278d04360208065260a01240d040e190ea4cc4032808f09f62e9410340418082070c43a8065142e023c2628327027e2e0c05fd521083101060e184c5017e01040d58327008a10fc0328a17011e038412c810b253e485c18682cd10a6550a070c065011e02c4070817b061a0434166c8bd091600a423a91e5159906ae02084c5017e06ac0a04175898a0b7a085d29f00ca285c04782970602081408540bf80ca2664998806502fa07fc14b4041864e010402293d702e901069a68f65059a0104047843d142e131419382bf027e) (ReplayFast.packedGroup 6 0x1d8423287ab0a26205c90d81368293112c2248fd6826f110404786690c0e136c21c40e7802e04dc053c0530896112474040538e2a577428984572be21d82028c04100a2014a03fc017030d014e00b83f1030e32cc3208cae80a301041f8805519b6005c09b8ca2808301041f88a1701ea074437d80530b02285c0e880170882023c258843924f249b48d582470c0e19a4289876108963bf43b0844b23ea1eb486280511e69014e00b8a170882023c258843924f2298493691ab0c0e19a42898ccb19b2112c22b882f0fa6336c028c3bb21a501061f88a1727ae03d40e88ca3142e110404784b10872005c93c926d2356091c30386690a261d842258e40804f001400a8019004e01040288cd708ee3c9a028d419000e051c66c4041808204cc71f4041828e50640d0402780a6014401380a716c2001400c8041064e488450b807f1fb24a643d589f9072e1704885404180823cc2053ccd700a7009c00c8007000a051c19380512442285c0298cd900ff0a3c58591d92cba02c4272809f000a0fc429b80f908464ec427f850912e626444e689ff067606740fa807f0e5d014e003814700823362028c019004e014466b8b6128323cc2028c327000a00640138065142e027c1f88147000e336414780411d0602c4311849507da050c2d8965d0636001401883f7103a1e9440c90c507e214dc07c9453084619340c9805300a2273c5318a5f0509009e00c800527ae38fc0a38ca28033005409d8015000a0c9c013815b160e03bc00b8019014e039cb2284771a99039e00b86411b6d029e018804f01ce082c12387f707ee157c8908149024e029a0a4c0170c82052200ccb07002e03bc2da816102da03bc0e28173160e005cb6181610c82006408e8dd4838b03bc58380170c823ca2013c015000a056c07785b5160e160400b83f10c82009c79a415b98ea056c002819f80624fdc65141758d1a43941b4415b8266005208ccf1f00f3005c790401580f20054002904d20423c7a03cc07928320462078c06510ea1b6c07888c1235d0466002904d2d2901e603c904d000901e600a80051ade04bc018801da7ee38e200ac005002a007400b9419160d007600a9419003901061478065047202c200ec01d000a005400b803119a201e40208005006252dc3268c8280f3005c0188041006216a4a728c712d9a14c423680f9084a20f441985fb09020904920401d800a0074668815b290d00766688015000a005c018801d008352dc642401d806214a423694b7230e09442654015803a005400283270082046403c415f87e2061a0a4c6571fad046601891bb012901e678f8f2100f2112c71c8103a6be4e8203ccf2107e24f5c0c38a0727ae112c1f8823500aa091c3b0851302323c8a020c005209a334200ec015000a00c400e8041160e03bc79094e5294a358c1308079054a14c498989f9084a157cadc861280f300c408e972f1a6d010600e8005006256f4b67401d800a59140028cd10896521a00ac005002a051c018863b1a2200742128c3f27ae4b1c659401d828e521c6884015800a051cade80310c765b3a002c041182e0104770801d00f2010400a8005002e0c9c0af8ce70206456c0a48f5b1a8a4e12081c01702be339c82090b502061ea48078f5a82bf0c9c0af915b02920b9a0afc01705ca040e4bb80170205052650b80650876023c9959331144a18a49764079808200140a48005002a010403c9167142e0194047832708f245b40e1858d0af6450436381270266482c24386da80f3459c1938103142e01e2081c065011e12c499c93311636106423c916d0aa6067c43a4015802a007609d8004802b010400281031ace005c00a8ce7005a4fdc0998e4e802b0c9c00a826f064e005432681330389005621d90892c22106c00a801d0d82100c54381a6820701046b38041020600120a4c14923ee3baa0a4d2692699040e6649167039e3bb2034c61d0b6a106cb0885a910ae162c2bc8485129a252c2a7859f109a20842b8868f0d1a1cfc84c4005800a3b94020c0690082306a07ac623084609649d8406980820014034813b183d01a6020832700d2088c00b82ca80f3023c07a843b09624ce497f822680d30c9c0208005183e01a40a48133024e057c03c8c2523ee040c5f38bd317c62f54b1c8bd680f311e46128079011e285cac1415f88f2286c5e68bc123ee023cac18102829301a48b381330c9a319c5f2800717f9007e5e0801f179d01a68b3809f089a01a40998127178a05d48fb80790292057a03cd16700f105d68c48c6a82930524320907d272d052641487a9013e286404a8149006630320afc44d17fa37245104069a2ce0aea020c041000a01a4a0c813b025e048c0af4167aa66011615f804482bf38e46b78b591bb901a6020815f000a059c09d82bd083621d48f394b1028604bcab28ed11f8201a473b415f808200140af816682d7051492b928c82cf04ec781415f864e059c09d817502be08ec0b58b931f8e49641338fbc82d708ec0ba843f0fba09340b5802f01f20dfc78d424d84ca00bc07c8123049909967688aed04cd0936226930d028a377211dc175025e39d43208e7882eb3f8c78f41678276559420d90bb02ce04bc31d8e7882cf18ec6d78b9b1da502be07c85372575018600b8e3e80830104a0c817500c2059c057417582ce35ac002804100c2))))) (q (q (q (ReplayFast.packedGroup 6 0x3ca40a68d76815f001400c8cd8814f017c20e918280d3001432a863b00d23d5c342863b00d239e40028537008a36bc0eb80191a2219547ab841d00be104c2428489090242742f8810d1da64ca43d587ad0ca2207c86295651f9616b411b902f214203dc06d85dd0b0e455439a878d0f1213fc38486e50336063c0a28e0880d3029c002805f0caa17c4034967d0385029e057863b000a107402f909d003217c401f957b0402029c13a91b7154a223c06493fa814f18ec72080af0c7655ec02280990f4e3fd47f8864d018e039c70a80a71b79039e002805f200d036e20e86c303da119425140c7800a02de0fe909c815f18ec0028019008a1954674801f015e001400c863b0caa1a1467440af800a32cc64395bd083a017c84e803f0402193468f8237214203dc45d8c9d028a12b40d940698d0a0012031c005083a017c01f822924a6018c2c5941303ce036c063843128e5018e20e8ec527f501169a98004803f14a429b8caa8033107402f909d134a4f14a5d80d52141005602480d50805001600a80050caa006200ecb1b0871006600c8c25003a005c00f401d96d6007200fc015000a192432d8c66803b005460d401980d204ec00f8069087e00640468063008a0054002885700860a8403a930b0212059a00cc063008a007400a80190009007600f806900c6011400a8005008602cc324801c80d300540028063003e02bc034801528b60012034c41b082252d40da8043259e01a40d340af80c6005400282a1003e410413a80e708362422056c65b1e5901160318015000a01d400f80ad087e285c02180af016e585c02240b780c6007c056843f015e215c00a930b000902be056801f00c6005400282a1014902b60318015000a01d400a800500c6007c03280b721124f5c05681430cb651940578d1c81cf0a84820827523465c4a05bc015000a007c03182a12a46106c9854063803e03d400a8005002e196c5b58f2c803f00547848017002a00143248f0a803b370476d80b71f8d006607d865b0486018a00ac0150caa007a00ac11f002a048400c801d0276039c0cf401d8242006401894e50039006600a801900ea005432a813300620054090865b003204dca5b8fc0826f006407a8031002a04840a485a916f200c498c83f70abe113432e81530e7215048da919526ea050c09b938b0d92454a0a9d4b71f910526a5b8fc68243005432a812080eb0a8403a41218032005415096ac81cb4a640a280e4823f309400cc0170032309c07ac649003d006600c813b01e9006600c811f018103d600b811f209a3c82073c1490371006600a801701ea006432481530c9200c400b85f1216a1e9c3d587a91fea0e5c414812102660a949cd8db70b02014e32e8dc4803300540ad811f01ea0a8400b80191576014c23b8f2880a717c4021801701cd006600a815b023e285c07a82a10be2010c1f88019048e0a8400b865d1e5211249c28053105248043f6415b802a047c07a815b216a1ea4414865d270a21d40a1801702be02bc740415f8b023cd20adc01526ee1194916855f023e285c07a82a10be2010c1f88019002e197453c81f11fad054e6bb81498062113415382b10ae6440a090d6bd05a9047e324801481eb005400b8649108a11b479040a7889a2c8203fd3012531009e294846d07de00dc2b581bc803f007c093807e803f01fc09d80a7003e009c00a800502b62f12053c005002a009c00f81491789007e0138015000a04840538015000a054c03f80a7004e00540028327013e0fc407a801f25321ea44148147023d03d60328a170962023c22080f5087207442f3927924da46ac36388750c0e081c9d884190b9616b435882e924e9047e635949b17fd01fe08f812300fd056e00b8b06823f005460f801517d2005401380a700fe047c5fa88df17b1047e8109419023e309a0a9cbf517d22f1461382f91841048600b8120814f04cc0534149ac8a309a090c2a31789029e097807f800a00545e2884b183d009e00a8c16803342fc03f906c802b006409d80a7002a04847778005004e19441f88ce72b2a393c2268d4516cd048600c813b002a009c3a780a30032048485e84b10a7a42bc39c931f002a121409e832702921c44383817482931e1c3c583352c1d04860028015004e0b440888163108a4a643d587a9072e20a422b811100620fc48408120826f12142d4911082430b84aca4027803204ec00a8017026e009c00c800507e2056c090815300a605220a9cce302a63292090c3f10292005c01380530242338c648943f18ed056e053933100ca04dc00b8019002a049c94f86da829301547774137814e00540028137006238c49fb8d66826f005400c8017064e039e2588441011e10e42f38a1710ea0194a909279040e1062053c133003101fe2588441011e10e42f396b3002e4cc424283a924521d1c879829714c2081435181810bae188a028c6f30c2101061f895950c7658ba00cc01500320012013c44b08923d7200cc0312b9e3b9200ac0150276006400a8005064e009c028804100fe029c1f88055002e052408140a7802e014c22584491e5101fe0208051002e30fc29b8457105e1f4c81a40518082005c02880e702be390400b804100a2039c03f815f0c8a1904744407f802e0fc403f80a681cf005c1f8805501ce05247218031140e08d4123937723ea) (q (ReplayFast.packedGroup 6 0x104c04781d4819300149a986550022359c030c00500be107408680110026075c031800d0826494c074917b299603dc07d806101c642742d7933b0192005c29b815500ea54a4242874301fe0f1c77d40ff876e43eca1740fb81c6018c002805f083a0434006933b0192004400981d7002e01d432d80c31a39018606480050022004c030800c81c7001402f841d001a018c00880130192005c72780e324a645ec06880d5039a4fea064c655000a004400980c9236e45ec19b805f083a003420980e902aa4a2c0eb810d2bbe0c6484e85af267603ec226801701fe0b947b184850e860f1a07fc011001a187400281f3002219549888ede81fb19549c9800481930014031841d019219540028011272503ee0028011001a4cec076c005002619543268e4c819302344d281cb2789030e046843f02cd018e006800502520046002800d002e018c03b80111ae901a613c80c680c7001434280c300d20324006801700c60044226949f15ba4c8c01981251ba501a6006806900220182064c00d00c6030c00b949f10521ea44dd809881870034008861d01860462008c0110c9a001403b800d267635ca008c005083a003407d822923d24cec06480ed0c9a38f4298801104c503ee0768063089a1934002800d007e4cec8f48e9b213a4ca410087a71fea3fc402f8e3d164222ec6ef40f5828a063a064c063000a01dc0068017267603b4326938923d203ec6c68d4901ea14c406440fb8c9a018c002800d267647a4076844d1df203d6002800d26764c4471e40ed8c9a0034002933b25163c72064c4250439018e00282d3001a088c006801701860014064922f00c6343c2948077190a0b4c20e805f0826427424085af00d232c4a6788df104e20ac64d9475103e345c24280ed094a03dc9298e2681db005c53386c328c234941eb909f0331039e06383812b75018e002800d01ce0b4c1114011889a00142568011028a2e2c03140e7819248bc06dc64d19a9032600280c9296208a4006806901860b4c03b8017003e036c6878cb114ce3214226841d00be4cecaef841327a2347424080f701d2527c32b8827105620bc56e8d2528ea207c3e98c9b205e345c25084a5031e1ce423286c302861e24a398b6d085e2d4a06dc0c9001a52c411540c981920014065d2d513410326006801719ae003400282d30446332c00280c300d2007c668800d002e017c20e8413007e427410085af14de10c493080ed15f20b4c37c80c9083a017c08690db2c260a2443e810527a10326390854d13f9017602e854126ea26bc07f40c787c21ce42a092fc81874a2c002400d800a4a2c00640af88762c42031c18f009a5a7a022c6490c823932006c069008a018c7988069008a003403186491dd5018e0678004801b0034034804500c60464002923d0355018e0068069008a3c7a006c06300d2011400680af1c82001403b80c3291e11946bb8b171e51030e02f841d1b823f4c2738412815f001403480af018648f416340c3815e01a40228e3e815f0034002807700c601a40eb841d00be0434057923d0236523c21e91eb08ca030c320816d1d3636cca2081a304aa3632061c005291e119491e8b170c823c92057c00d000a01dc0318069008a02bc6ba8531000a017c20e80c324a603dc3208fcd0196053451d40c38c8205bc7e68033237e210a057c00d0a62001403b806300d2011402f841d00d6464411b90a101ee02bc6da8c1100660254ad987ad027e1bcc862901b032a47341d7846503da151c3c740af800a018c20e805f046e428405380f7232214c4034804503ae043442080fd0a8e07dc84e85ad0c8a02bc0618fd52a76386a061c3190b0e40bc083821f03ca0b041c08722815f00148c8841d00be21040868237214203f484e85ad0632029c04885c5000a00fc06d8201205e00a40f280c322a900360028063003201a4022800d1a32348c15a948e801b001400c80691946018c002801900d20114067800500ee345c64286410c3e3474006838909022b3a031c069008a02bc08c80af00d23904002841d00be42740638069008a02bc064800500ee37040738063048e0a6a073c00500ee01a402280af1b82113406492731db50326002801900ee075c20e805f021a01acade910f1966348c08d9755293e2b7464e40af815e05a2063c43d20c652ec00a90a0815f00143428069008a02bc3208e3d2d020012057c0af0896001420e805f213a01dc03480450c820324a5d90a1018e504c74d8033012a1e9c7298ff51fe2039c06a948e81cf05ec5908e12818f001420e805f213a112c05786410192104c242806903ae04342c191550b8a001484e85ad083a017c2098489003201a402281d7021a031c06dc6451e650326002807700d2011402f841d007e418c21e80c902f605bca098033012a1e9c7fa8ff1164222ec70940c9883a418c21893fb00be427411b90a104020322057c0050032190466a8005083a017c84e8069008a02bc2098485091200640eb810d0b0616b48aa85c52dba031e81787350f121c241128140815f1904002909d0402107402f801920c64fec218843d1a3a08dc06490a080d347a4002404580d217c41729695008a01a431d80af000a4644abe40af815e3904063954901321e9c3d6864d20363f3c11e8dbc818f001420e805f046e428407b85312af602643d690c5031e) (ReplayFast.packedGroup 6 0x3b61128dd880c3107c0304023801a008c002408d8022005c04680ed0232047cb298e511576197474693090243004400b81f10b023a0208fc011002e003473286491c89046604f808d023256d40768011002e390407682c68237001411b841f00be00442f88043159e105424484850b4e40bc18c86cd0bba58d41224119820a03b604680ed089a04cc08c811b000a004c04f8210823700d400880171d3619049a48ed282330034008801700423c2a083c09f2c890086006802081e700341348010811b0044079800d011a005c0838e651c5a00dca5b813b1cf1041e002801101e64d5c046965281e7328c046c00500260234002801100264d5c00b815919b1018602f806081db53b400240638cb63a1a011d68f002300140088119004600140db81068047113403180ed004603cc5a183c281e700440028023148635d403180f30272004477d812301da14dca67882f0fa6074c0088de082330034b4b4107aa8203b2031c0ed000a0044150806281db004477580050046290c58380050046290c0088d75000a041c0db811901da004408d811f11be04e40928c9a823f04e4687411b800a017c08c80ed089a041c0c1802300223bec08f853128ce20a441790c30fa6046c2a3812104be45cc48680f7032a11b41b281c68243469c68b411b80223bec08c8107023603ca08fc0111e3e046609d80f2820f00140118a43002204646c2844d01da041c049904107850466011800514862c1c083c0111dd603b40028023148600440838d750046004499395cf006e5a4c6614107800a008c5218011020e321409d8dac820f14dc0118011000a533c414882f102a1f4c01d81071f6e04eca778ed0820f001401d80230022330c6878037238e533468e823715d603dc0c740ed800a008c52180ed160e0044079812f1c7d03ce0088cd681db004400280131c9d036e20f8061882a0a2c2094023801a3c24008c655000a00440db80da8023004403080051486008c006864d0d69036e00880610046051c3cb80da80c319540304069a85219942714061800a0034b4e8025004719540088005004601840db8069000a004c226864d1c9a00341e181af027a40fa034c0ff00c3004404f8b07000a008ca85806880470014011801300c21934076933b020d03b62fc801080c30014011800d0529008e008809f160e00440308023001a14dcafc80331d25008e030800501da08dc011810481db03b4006826a81db0044006813301321ea43268829293e3e0a030c011012600346bc40118022018417240db801a0014b4d8a431aa5034699d8eec80c3001406895bf00c10346030863b000a4cec66c408d846e008a030c01100d2036c1728005148604bc3268061011a001412f8e3d0f42157ca938d72811b00143ee84431f72072402f91730a8e035495e40618c9a04bc0028a43001a0fb4ab38061011a034409c81231b1a05e40a688e681a304e472c408d800a290c097864d001a0fb4030813b00d6048c0bc808d01da034462d40ed801a053410d408d81a239d2030c64d1d3600dc0028a431b6604eca5b8fb880b708a456080048083003478340118caa03b4008806100b6023400285371dca03cc99d8041000a2b3c2408039023e083c07b811928cd047e002933b0026041e31d810681db004402d8655000a004c99d9504811b1954002800d267618ec7a2405b80220234076805b01e61954006864d2dea03f699381231bd503ce00880fc80b70184008805a811b004432a80fe80b7193432a8f52804b00346b5401180220094002801100723edc00683ed01e60014008807700c2016c04680d1023e193409c81232c6e237c6f8411f8272193472c40d1aace0344487953681a3091ca9b846d0459023600280771ade3a5c80c8817171e38e202dc12f00210096002812f0fba10b412f8039011a048c11482a1064e01dc18b87a103c60b24161839b00b645cc0688adb01aa009208dc123000a003412f835300be45cc3ee8233025e08a401c808d05420c9c3d080d303c6034406a855526860ecc2ca96190ce20d3c1af83cb073a0e7c2a684ea81e7004403495bf000901a6006827a804f0034749401180d20044013806101e6334400f8005007a01dc99d8acf041e56f424080f7282d0466415881f021311b425040f3804e018400f800500d208a400880f302124e5c4148815023217cc2634119902a430c0028077001a11b42b18ecf25cd03ce0308cd080d30044013806100d2007c079800500ee4cecade84571052205480c8c7319424c9c086c225191901a6008802700c2125400f806902124dec9cb4109800a0034326957e80d3193468640278022001403080692a1604c400280f32676009a079c005267603ca034c0690113555c002406982620034008849507da0184668802700d21c845a48966804f001403b95bd00d618ec8878cf1198a022437c8257004e10a4339406182760184002933b01b5041e0888e511d5e058ca3d4105801a38d207fc00d1dc103ee9788c9c81930c3c18987250b3247740f5406182760682008cccd001b003400b806100ea0042031c0131c7d004600280110192003400b933b1ebe0184008800d002e195c051406180c6001420e805f0022004c0eb800d0826122408695df01f600340648061055503ee7418b3a81d300140098e3081c7427401f805f083a))) (q (ReplayFast.packedGroup 6 0x1400f8027032e3362030c021003e00040088017001a00140d88cfa80b700940088021002e016c776801f0b6a2904002405b8042004400b8005005601dc08c402b804200040088017000a321c9ab8d86804b00840008011002e00340028d9d00ee3d12011c02b000a007c11880110d9255aa010c02300420092011c005004601dc0099652804b008c002800d00ee1924770402380460094010c07f004100ae0088441003e17c402187150a7a0704b1d8a9480470094010802b000a0004011402bab6a007a010c01f000a00840cb80210c925a84002402180c60084012802b00c2112c32480010a6e115c41490c31afe5b5c85481231a5900ae0008063004214dc012844b003e00440029357046e31fc97796cd105600ac575881f159e03dc24081088043016c324802080c704ec02d80618002192463b40278276009a02dc001002200149ab8c748047004c69e4021800200140098d3e803f008400f81170021008600f80230cb60082022c00500ee004c0478011002e331401c81a9024603c200dc00500ee004c04780110be2010c00b8ad9196600e40d4801b2911008600280770041008e00f80010022005c6bb401f8c92112c006801f00e2078400f804500020014011806321fe016a011c023003e01c40228011002e001403080630352190474d8f5325a23d62038c0450046112c09d810300c7007c0fd4061803e000402dc6411b05011600f80fe804b00040124027800231d2011c0e9003f0004008800d000a4d5c320957e8003001400f81b7008a008c00080270022005c58c8f2100460004013844d0022005ca679593024e378a011c00500460a8400980270022005c03140238046011458a8000808b009c07940238022005c01380050046004c7284023803e001402f9223004e01f40084001803e0044011800104da007c00282310022161403081e88003008c2da80010542009c05c40238002009c00880170046011409d805b11be596a02dc02700f20042022c011002e009c00282a10026018a011c001004e004400b81908003001400f803d002200042c28231004609b402d81e880470004013801f0022005c0028fff19d1000600f8011205a00340088017004e007c0028ce919f6347c114826100be0004688846d004632cca6788df1052327440a8e5307e61664020c55f008a07a2000c00d004e004400b8cfb089a008c65994cf1052209c40a8ff50082157c1fb8001024e03ea020c011002e009c00f82611a3e448460c4027800a007c0db8041089a00340388641004e19240d740278c9219040388041004e1134a679593024e37aa038c64900e2023404486410082009c07e8f5281131904044408d8c8204ec044c0410c923392038c041001a19043248f408083007c002801100e20224083804081130034783801f004e0014008804104c208a401e844d0be2010c00b800d011a564c0448a1904fa05345828f051bb2032404880bb230a195c49c8f0c811b533c01340899052209c3d48ff521ae0252020c0410022007c002807180e2018601e805b81a6083a022c6a50b790106008800526ae0562013c041004e001400f81b70089009e02d8107004d016e0828041803e001402d8012804f00140138013003e00448168ca2804f001400893571946008e044801f804e007a010c0eb0021007e0208023089a5384046801f000a0084008801711be08946ea4021889a008400f84c5027e196c1d840418042007c046844d0022005c02085b500c204fc68894cf02024b049bf40618042007c09b811e8083008400f844d0022005c0209027027d010600f80210022005c056811e80430084013c08d089a040c011c011002e003400f8f0a8043001400893570182007e013801f1096008a00fc021089a1924013808d0c82003400f81af0c8a3bbc0088017000a3cf475483c3083e091c19f803b154a4f3a013c649003e00842268023004e00dca7e4027803e0084324808d089a3aa465b935b15ba53ea011c64901fe007e320809f003e03bc04686410042007c013800d000a113402080331e0602543d38ff51fe22c84076401f8042001400893570c8a19040468183089a007c01183ef00c2151c06d80372da25d1cb108237083e549c4c8855f03762a342ee944d13bd036e010808d197a187c65f4061800a02340c1801126ae0084011805f0c8a19042f880430466018401b9747046e107c5678415091212142d396210b5a40bc08d873d048a17143648a8d01c248a438284bb0de20d1c0a04061811a00840028641089a32f474d935b15ba0432010c0db00c20084324808d089a32e477340db80c2041c0308021011a003429b802700663c148708dd9025a11340068c5f0dad018632480610042190400280db02e23ba206dc64919920186010800500224d5c0468cd32736209c0938ea3191d008603086450c9200440108eef0b02192407f402180c2190404f80ef0c8a00442f88043001a001402f82330042036c7864061827619143248641011a00140308eef19ca14f429b841f129101860308645011a11340088537004600dc22b8829102a0fd42328a6119b5018632286490c823a6c09d80110be2010c0028cb7149a0184663413f8022005c0068f571d5e53847a24137827602e60088017013e0a6400280b91a3e107c48b411f8022005c08cc13b19d1) (q (ReplayFast.packedGroup 6 0x48f40bd84210b162324232818b048e097404c81a104161eb2020c03d008200640ebc84b01a501060fa91eb02f500f601e804101df16d400c809f03d50106904800c807b006404f817d12ae05f404f801903ae03bc30e80d304c208a401e804113f1075e00c809f0be2079a0bed28b001903be5838150806703bc01980110032030404f817d02f648f40f5417d803208742f0800d2392089408440ef806603040088019013e03bc88980d2806700cc00c80d3294a014a019c1d703ca0044a47805f08ca00cc0be8201213900ce00c821d00a600cc00681090a5a025480e90a8808316d42af926f008105ae09181068033001400c8453043a03e4108852d02d6048c084421b80561f8c0ca41fd897a42145b6401983fa00640028211043a086c296825f26ae4c9c0918139020e1e840d086f90abe134a10ec085003d0846002820f827600320fec019000a083c008846d26ae04e40d0805303fa05ea107c005041e56fc108420f80320214107819700fe084410dd327024603ea108c1d10119083e042800526ae04e409d81a1041e0844296817b2ace45aa108c1750c6e03a2107c1630c6e05a2105d01b1d9d006600880d30c3a00640024207812600820e3c63d02f502160978085000a212c0e340858306027c04280d2840b114416d407b86f201ea0d4d357035107f612b822c83f755b4a3840818542020206bc4e501ad07de02584dc838f04cc0064085800a114c0428013002200b40e3924b2205053e129817a810b00140a7804b03ee199c0fd8085009e00b491981a1012a1eac3d68397203605ec0f8811d02110216042801083f749a400641f7800a053c0fb859104c247948e1801123aa49c20fcc125021107de0bd81f58c6e03020f9c58d08fa51fa0a7c01f00a600140a7801301b648fc3d38ff5232e00420f1c07d0c7a06020a7c053000a053c0f181ea83cf2c1c06941e38262068412a973501a5053e00281e700a607cc0a78b6b0181053e09891e90066114c0d0825501b21ebc3d387ad10aa3fd480d814f220609f40bd92710412078a0a7c04901da060420d85e10df218042af840708ca1344213811d029d07cea5191e90021053e07d84ad029e025a0f3c1e7001907c637c912d00dd07b6009801083d703bc06941e9a6ee034a02ac0550175079e099801e83cb4a2c00841e384f218e416083e1017507860bd82f501a5075e31b817a83ab096c04b41d182760012000c00103f1073e00096fa839b0004b7c41cb80020b3a0e4c0012e21071e000962a838b000416b41c380022ab20e0c00128b906f600086aa8377000451641b9800228ba0dbc0011f6506ce0008fae8363000451941af80022aaa0d5c00116f5068e0008b7083430004779419f8002341a0cec0011a09066e0008e6e83330004584419780022f2a0cac0011951064e0008c9483230004684418780023eb20c0c00118a505ee0008f1482f300047da4175800239b20b9c0011e9905c60008f4e82df00047a3416d800233fa0b4c0011f41059e0008b6e82c700047cf416180023e920afc0011f39056e0008d0082b300047d541558002313a0a9c001188505460008f7a829700047ba414980023dfa09fc0011ef104de0008f7c825b000462a412180023e8a08fc0011e91046e0008e46823300046ff411780022c32086c0011be504260008dda820f000470041058002380a081c0011ba104060008dfc81ff00046fd40fd8002381207dc00117dd03ce0008de681e300047a540ed80023142075c0011f4d03a60008e6a81c300047d840db80023b8a069c0011e0103260008f108183000478940bb80023c6205cc0011ad902b60008f16811b000462640898002315a03fc00117f101f60008c2c80f30004518407180023b0a031c0011d4d01860008c0880b70004712405380023a52022c0011d81010e0008cba80730004764403780022b9a01ac00115d100ae0008cf2804f000466f40258002340a011c00114b10086000801b1c6d007e0008e36803704bc002401180023072006c0011e1d001666780018036000403880352a26004400b802300423c82000c005000201dc009801b004600840088017001a39e4ae88e648003006c00680010042004400b8d9d004657446d7401b800a004400b8021003e009c0cb801b004a018401185370076344423685b52b9e419401b87d3008a272c118820f287603dcb488cf0804b001401380770036008c0108011002e3d5c0128ce921fe06a475792d11eb9009e0118021003614dc00f80010022005c00680051b3a321c0158daf007211b45238d91076e573c83280370fa63a441108194803700840008011002e17c4002801b190e0a949ab80128047014c0088023000a007c20f803b0d12169c8a2802700b6005c01082310b0a50ecb79807103e23ca2011c01f000a107c02986890b5a009c03880350042004400b805b142e016403185f10086008c29b803b108249d409e80b1253244c4b79827d0f5a052c862941a804700442f8804300a6016c0138a17003e001420f86890b4e023c9d884850d8e12242d680930542008a038c00d0022005c0108f0a80a7016c01380010022005c0108005003e06dc6b1824b083e00346ce80630a6e0f0c4a481510a7a014a031c05b004e001415080130042004400b800d15763994090865d1d19009e0108011002e) (ReplayFast.packedGroup 6 0x10c002805f00c600b403381a104b60754006880b0f5e1eac3d686f910aa0e5c80d8015225a10a407e852b228d019e098800080c70174021800f0002018cadd83e102ae1a7c01681a10e4607542f684bb0f4e436c8518ff52885018e00780e70001017600081ed0022030400780410002017432580ba80bb0a8419380c701ce017413c400f801e05ea030c1ed0001003e002800f008201a420d961108221a2c030811f0ca602a40ac4061834e5844345841b08221e6ca5a9089009a12042d480670002004c228806304a60184439827d03f50186046806109561454040923e80c701f40b7806309561454aeb8081840a1e9a034c00f014602bc043800f8082003c02bc2a1016d003e06480570a2a12ac002800f053e0684027802d249a07e202fc11d0001015e006804382660002007c041001e0042020c0d3000a01040bd800101b6094c9bb81330379010600281e1000100660169161042a0f7a00ac02d0df2080a007c05f083a1a148db8413014e07647f34001803e008400b8019000202b2001cc8b0c65000600180570082005400781a10002048c4d08247008614b403487cb00db05ec86186f916060612034c52d284e074c07d404382ce05a4059864f02c500060018001001f04e400a80570006003c296812500d2000c02b8041002a003c09280810a5a0a8404181450086194c05a8089037206c403080a901da073406e4043832e010c02780f9041a063c3e7806c8107064c1298082810304940018057002a003c296801500ae000c03a8083028a12b4002808101a1020e07d82190325005600182a1008200540944081918a020c99e407584a6001200ac05f22f646dc20e8015018a03542188fed1191000603a852d02f6068400083b705421be404082a104ed0206483890d211a244a03ac0570019010602b800300ea0104040813903420edc04880cb02a21f8c0c040cb8a5a0684061c0d326b20042048c14b01fe02340a280f927761f3c0c640818006003c2968081012211b4aea87e301f502460a980b50219010603a8057024a06840918003076e003c04080410302054c37c8b68801f05b40b4800f0119020610d819680eb01d402b800d02124c9c0694075824601d402b80030122111ca9982a12676030c2968081024a15340d0872107d207f41a68358818705b40a581692916058a040c091088e54cc15081250342020413b83b7121a241c0d687832ac20f8c19582c480d3067408380b50301015e0018057027605ec008800f0009015e945813b00ea000c0938057020e06740a88145253221143d690c5243204f40d04057824e017c119933b00ae14e4061931f091201a2061c0c3032101a629c85130032027c98f90bd0e7212140bb8307074e0e741d180690c5e102c4968953019624ea034c4b1086e10bc0344057a67600640938057263e122404f874f0a7a42f439c817712c60e741d1893f125e032e1db839080af015c32980c38292522c070407580ea000a03cc5210a5a057a02bc64f0049003e12982188007000c09d800e800700340018057001e008403c8123264e041a03cc46d0a5a04e40d08ecf1076205c2b193272676048c08c4057801a1f8c00840038006036a019c6f702f1000e001800f0196034a007c0330009000e0078169001e00cc0ce818101f214b4001816a801f00cc07280d300ae0c9c01980b7002201e40b1816d0346013c91780c30342048c02280ff005e095c1098565202e05149c58b970f3e109400781ee80f3001429680f9009e48bc0d0812300f20514a8e936680f314b40d781190186040c2b290172d461e7a02bc03301de49640468197037601e40a6922f03424fc402b9057161d03be0ad815f02aa14b407c812300060402072c019025a067c090852d01f200640918003020903762b281de816b03e4016866d01e9020e07b80b508ca020a068d05b013102de1938222806700cc04f8b0701b502be32580f0806705ec01980af01a6036c05b817d0a5a08a49e880f70212051406e87cb01e902de0be841d024a068412d940501c902be068803301a602dc057800c816f03bc010803b0f4e3fc405b805f213a16bc1008a6f086200a405a8ae502110346019801901a24cec0db40d180660344a6380d281a300cc00c80d1006600640bf816101ee00ec11b8aea82ff4cec09b416181de444c3d690c520360034210852d01ca03d40fc81a081df070404c40e58a5a558cb238ece8067497c0084021815a006610e8021041e0064019846d0a5a039406d80ef0211039609180218066058400280e5021200cc0b0817f000a0084092827f03420edc12792990c861ebc3f482b70412049c04694df02c505fe002884b0065033e1db824f01321ebc3d687e9218a56a2019c03301a6008430e80cf002103be0a290a9251e2d32019c033012605840e8800d0a5a09fc091813903420edc31e940f020d00ce0b080d3003200840f18033298e021630e817e8067006404f827f0c3a0a6482095a6804303bc0c5808508a609fc01980208317021407780191c6103be07781d10316465c3dc90c5000a04e40d083b710c200320c5c0f90032114c0b78027130e0aba0b0c01901b503be00c808508a6497c08d827f00672aec43940198066087492f8018808303e429687c2807b14e42968160806700cc0088019043a00f4296804101de)))) (q (q (ReplayFast.packedGroup 6 0x1ccc2f6863080af058c012801901d101460108127283200ca027c0212a224fa2020c51509560102026d4190041010e43a8020808300b4550403f8016007a01dc08f004100c69eb8020804f1a1c05e94208027009c018400d801a004a01bc13b006500d650b8ad080534a7c05586db166204540ff80288047019405f400d80ee0082005c00d0016068409c8004801b004401080770002002c0d0800d004611e40198017004f053c06d40238042034c521801700710036008800108ca07a40118011000211e4296800c804700440008465004600cc23c81e88047004401080010016068400b8a4301a611e4092800d000211949b484ad0211006e0fb915b03b9002e008801b000211e4069813b0042119403b800b26ee001200dc02300a600ec010808f00b20004013847d08ea006c4d080cd01aa059200dc005004201dc00a801b001600cc006800108ca02643d6901b0a6600d4961802100b2023c849800108ca06ac0bc852d267a439486d84a904fa10e41fd80ce806b008403b80a28017002c00240278042034c00a8a428047008c0088027004200cc00b8a4301a606d40718020804f008401980171486034c03b81b5014a00cc00b81b500420d4c02c8e830306290c069803f0282016445d8ffd24260d2c34092b68047004409d80270042000423c80d314861104239847b00b2023c01d9093004648a426c8438805f023c9954027800211e4069802100ee524c1a9833f0492009a001c261011e1104b599401235500060178021006a000400180390342006c01b802f0042034c056800514864a643d690c5024e042402080c914c2191c05d4041804201dc009822f003d00e609e80328037006c0104037827600cc010802f006b005c52180d2806700040014031804e01d40ce402f800200bc0108559007e000c20e8403085e4dcc605402f887651ca015c6590c9605ca010c0010171006e03b80da803345bc3d690c50031005600080170005002e12780da800702e4006800b002a04e40d08123040e21d40a1902100ee006c001817b018218dc056401b8a5a030c0a892b3020d00560058005003600542968020802b005400f401b80ee004200cc52d220d005600a8131023a4f5c00281a100ee004401681cb10ea050c06480ad089e145400c95cd020d00660bd85e12092075200ac131023a006c150832727ae068405680c9089e042408b808f16d621d400a8143242e177c2f485e722ee4c5c3d391e50031006e06980770022461c40c901b234e4f5c0644019800a0364029400b80160032007c24f2169002e06d800b015a071c06d801b148e001400c801b003e00ac007852d005e523a015ca4703ae001200cc01b148e001400d801f005614b400c800f005d0066024808f00ca285c44593312b060062017c1c901321eb480d81f3011e119423a9369215212a40e28125242e06bc914402b8a5a291c0178197005603e42368031230e207441987a50902514c02680be805f14b44258153004303e48b787ad218a4e9a00dc0db004200bc019803500363a8401b4035805e008400f80330222034c01a92d3006d00d60d080350a5a00e43e59427002100e60e7806c806f02149e681b6806b55140a84033833a18f40cf402181b6068400f83b70a5a00bc010803b000a111404e81a90a8e01ec49f4021803e00bc0198039002203e40d094270f9a0e5c89a87cb218614b4069802104da0ab2010c1f30182160ca3f807308ea083401b80352452008201cc1a10a5a28dc0cb80230056509c07c81f30f961f348618397226a00942c18021263a51fa019c1a10022509c8789186805f036c0d0824f01321eb4862802f006600e401d801f00ca093c04c87ad218a14b48718143016209f4067841f083a04fc3218136807301fc29688750286438a019c1a1049e26da017c02d012a1eb4862802f023614b481a402f805a02543d690c5284e007a00dc11101a5002e098800a801f045c0c4400b801602b40e380da8017002c007902d0009003e006801300220684023808f142e222c0eb843d0b2247940f9846508ea48a490b84a901b6093c85a87ad20360144268400b8342004c007812d02e2048401c81a5041a03643d583970f5a406c3d38ff10f5e1f644258137049200bc5b581b3226a405c0058009037e047408284ad022644b2007c00f003500862c1947f22f2297200cc9990215005603293d7266221d44298b832a85003e006884b01a62dac06d86430181000e20d82bc8003008400b8003025e0002001c00f00820004001819d0032010c0b4801500260604016811d020e02543d6901b16f206ac2d4879b255e05e42d1805e8033000c0ce8001030e005400981730302085493840158006067400780410002010c0b4801523d2060200ac001009e00b408e8107012a1eac3d68397203601bc89681310de60684add803280070014020800f002a0064000809f00860184016841b0b52577c08e8003001a015c8b087ad20360424a8680ba80af03cc0338eee80071ce400191b48033005402b8040802b003c02e8015000a010c03180c10032192c7774063805a013c000815d00d203c40b1811900c64582034c02d009e000400c816f01e60254031c7ab0f5a0e5c80d81f100bf04c40d0401580860174002802d00c6017c00a816301c20464033c6f50a56251a00ac05d009e) (q (ReplayFast.packedGroup 5 0x6c0038010803700ec006928b01d2065491880d2800f06d40358007007623b409e801a807704ec00a800902f6193c06040298c9e05d2010c03701a5000e0018021007600a2011c00300460082015c0030055004e001801280ab00ec995405388d20082028c03b2b05013e00180a28097000c0e6404592ee008201ec88b004100e60019523004100de0108003022100be0018b4f0041009e0018ee4803f000c08d401b800609c2004c00301b5001e11f8003804200ec00394190012045c01982a1064e000cb7395828007034c00d8021000e506400481170066110401782a1064e014c93c926d0005006e0108007283200dc0198009036a006c0d081c301b21eb48628ba70042002401880770022007c07c80bb0a7236c200dc021283200e2004c02100da00840038027283200cc22082a1064e045c00484331982006c30840098076008400394190066110421c8021000e506408b803305420c9c00d92790011006e01080070192506401987150a96035c05d40098042001c2ef9419004e006c0648033088200dc2718513243a04f406981c307de026c004805f2a3e066a004c02100ee004401b80510012371a013c021283200cc0998026803b108c00e40278076008400394190066285c032803d00360a84193805101a645b423c81f3009215ec8a086c72416009c2438301061a0a1c02e403d804201dc1f88423000e506401980358882007200dc01b00690076010803b27621a2499888751706007200dc0210036001c1309419006616148908054806b030401080470036506403b85b510f1006e01d8021000e5064019844105420c9c8f296eb0b22456c1308065006a135c06f400981f2013a003c061000e00c40644007803e0024010817b006e024c00380ac8013008403b801101f200dc0bd814701a60a3c01680950f5a431404989770162050c00c818f031a144c1d7800900f200f402b80590e72019c99b90d92d120112004c021006e05ec03b8011005a018c04a87ad218a03e414780b10286063c289814701a625dc3d78855142e0a841938009003601bc024804a80df01840bd80eb00ce01c2025c03b087612c49958a870bbe022a00dc17b038200da004c021087600dc0bd8077002200b404a87ad218a03e40c683af031e144c14787ab072e1e9c7f887af10aa0a84193804b0036456c5029123221615fc00482092282043c214808b048e0b02030c061004201b6a0c8069826600ca030c06300c2007a033c021006e01dcaf5801080c30184010406380a20422030c03700ee085c008405f804200dc03b801101f2507a026d331004100de002804d006d0176b1f802080b3) (ReplayFast.packedGroup 3 0x110400e8017009a010c08b804908f200f40288002800f001c01d80010016013413e801b027a0684007864f0339003e1db81350256003a00dc00b004a061ca119160800f00ec000800b0086050c10a91a3004a001c0c39161027a1eb40d090c501f22bda003c00b00d6005c8fb84230071000600080370266001c07480d3042a0792000c03b00360034000928b032a034c01494928037001c008804b042a08348fb84230035001e01d8007026600a655d8194800f001c09980e8800f00d4003813300b647dc0144035807600d40068001032a524c0694035884600d4010401b81d204fc74d8031006e011c00b8052800f))) (q (ReplayFast.packedGroup 2 0xca000c03b0002000c0028007001200b402181430026025c3d583970016003402b400b8016007a006c64f042a442c0ba400b8032009a004c03f000f04c40d0803b0006004c0188001000a001c015804e800f0034008803102c6061c07586f90081001601d800480070054000c0090002060c005806b000e) (q (ReplayFast.packedGroup 1 0x34c01b80050882005c08b8127005e008c0508b8300aa13fc242927903b648a2002c00301a6005401b4001800201a400b80450041000e000804522ce) (ReplayFast.packedGroup 0 0x66400080430006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39692 : (runProg 6 (evenMask 217) (s39692,get4 s39692 0) p39692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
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
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h74 h78 h85 h99 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s39692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z977 91),(R Z5774 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1759 u97 97),Z6791,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R Z2778 u38 38),(R Z7374 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z191,Z3883,Z191,Z191⟩,⟨Z1167,Z6128,Z1167,Z1167⟩,⟨Z2170,Z6896,Z2170,Z2170⟩,⟨(R u121 Z2939 121),Z7481,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4799 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1380 91),(R (R Z6406 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2418,(R Z7011 u104 104),Z2418,Z2418⟩,⟨Z3182,(R (R (R Z7589 u21 21) u85 85) u104 104),Z3182,Z3182⟩⟩,⟨⟨Z776,Z5039,Z776,Z776⟩,⟨(R u78 Z1546 78),(R Z6625 u104 104),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2578,Z7113,Z2578,Z2578⟩,⟨Z3303,Z7754,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1021,Z5966,Z1021,Z1021⟩,⟨Z1860,(R (R Z6813 u21 21) u85 85),Z1860,Z1860⟩,⟨(R u56 Z2810 56),Z7399,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z318,(R (R Z4026 u8 8) u72 72),Z318,Z318⟩,⟨Z1201,Z6249,Z1201,Z1201⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6932,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2974 121),(R (R Z7500 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z701 78),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u27 Z1399 27),(R (R Z6437 u21 21) u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2442 44),Z7033,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3208,(R (R Z7621 u21 21) u85 85),Z3208,Z3208⟩⟩,⟨⟨Z813,Z5387,Z813,Z813⟩,⟨(R u91 Z1590 91),Z6681,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2616,(R Z7146 u104 104),Z2616,Z2616⟩,⟨Z3353,(R Z7805 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3750,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1039,Z6026,Z1039,Z1039⟩,⟨(R u101 Z1939 101),Z6837,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2865 56),(R (R Z7421 u21 21) u85 85),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4562 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1249 u120 120),Z6305,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2322 101),Z6955,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7540 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u78 Z721 78),(R (R Z4856 u8 8) u72 72),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R Z1469 u21 21),Z6476,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2471,Z7071,Z2471,Z2471⟩,⟨Z3252,Z7648,Z3252,Z3252⟩⟩,⟨⟨Z905,Z5457,Z905,Z905⟩,⟨Z1629,Z6713,Z1629,Z1629⟩,⟨(R u56 Z2660 56),Z7170,(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3443,Z7837,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3835,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1134,Z6086,Z1134,Z1134⟩,⟨(R u121 Z2109 121),Z6874,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2881 56),Z7448,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u27 Z518 27),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1344,Z6353,Z1344,Z1344⟩,⟨(R u78 Z2374 78),Z6976,(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨(R u121 Z3136 121),(R (R Z7568 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z757,(R (R Z4887 u8 8) u72 72),Z757,Z757⟩,⟨Z1511,Z6546,Z1511,Z1511⟩,⟨Z2547,Z7092,Z2547,Z2547⟩,⟨Z3274,Z7683,Z3274,Z3274⟩⟩,⟨⟨Z927,Z5636,Z927,Z927⟩,⟨Z1652,Z6742,Z1652,Z1652⟩,⟨(R u37 Z2703 37),(R (R Z7329 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,Z5793,Z989,Z989⟩,⟨(R Z1763 u97 97),(R Z6798 u104 104),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2796,Z7386,Z2796,Z2796⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z3982 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1181,Z6152,Z1181,Z1181⟩,⟨(R u99 Z2214 99),Z6900,(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u121 Z2943 121),Z7485,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1384 91),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2427,(R Z7015 u104 104),Z2427,Z2427⟩,⟨Z3188,(R (R Z7594 u21 21) u85 85),Z3188,Z3188⟩⟩,⟨⟨Z787,(R Z5353 u36 36),Z787,Z787⟩,⟨(R u27 Z1558 27),Z6658,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2582,Z7118,Z2582,Z2582⟩,⟨(R Z3312 u120 120),Z7759,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3690,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1027,Z5986,Z1027,Z1027⟩,⟨(R u37 Z1885 37),(R (R Z6817 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2845,Z7406,Z2845,Z2845⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4046 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1206,(R Z6262 u104 104),Z1206,Z1206⟩,⟨Z2276,(R Z6938 u104 104),Z2276,Z2276⟩,⟨(R u121 Z2978 121),Z7506,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u78 Z705 78),(R (R Z4837 u8 8) u72 72),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u27 Z1403 27),(R (R Z6441 u21 21) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2446 44),Z7054,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3219,(R (R Z7625 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨(R Z828 u72 72),Z5401,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1597 91),Z6693,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u99 Z2626 99),(R Z7151 u104 104),(R u99 Z2626 99),(R u99 Z2626 99)⟩,⟨Z3373,(R Z7810 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3776,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1106,Z6040,Z1106,Z1106⟩,⟨(R u37 Z1960 37),Z6844,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2869 56),Z7428,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u74 Z489 74),Z4722,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z6319 u104 104),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2341,(R (R Z6959 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3089,(R Z7544 u104 104),Z3089,Z3089⟩⟩,⟨⟨Z728,(R (R (R Z4861 u8 8) u36 36) u72 72),Z728,Z728⟩,⟨(R Z1494 u85 85),Z6486,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2485 u104 104),Z7078,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3260,(R Z7662 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z910,Z5493,Z910,Z910⟩,⟨Z1640,Z6720,Z1640,Z1640⟩,⟨Z2677,Z7296,Z2677,Z2677⟩,⟨Z3469,Z7841,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3861,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1138,Z6094,Z1138,Z1138⟩,⟨(R u44 Z2119 44),Z6880,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2925 57),(R Z7463 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4782 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u74 Z1349 74),(R Z6372 u104 104),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2388,Z6980,Z2388,Z2388⟩,⟨(R u121 Z3143 121),(R (R Z7574 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z761,(R (R Z4901 u8 8) u72 72),Z761,Z761⟩,⟨(R Z1521 u14 14),Z6562,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2558,(R (R Z7096 u21 21) u85 85),Z2558,Z2558⟩,⟨(R u56 Z3279 56),Z7693,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z931,(R Z5710 u36 36),Z931,Z931⟩,⟨Z1656,(R (R Z6766 u21 21) u85 85),Z1656,Z1656⟩,⟨(R u101 Z2734 101),Z7338,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1003,Z5851,Z1003,Z1003⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z6803,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R Z2800 u120 120),Z7391,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z3994 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1193,Z6162,Z1193,Z1193⟩,⟨(R u44 Z2227 44),Z6920,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2947 57),(R (R Z7490 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z642 u14 14),(R (R Z4810 u8 8) u72 72),(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u91 Z1389 91),(R (R Z6426 u21 21) u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2434 u103 103),Z7025,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3196,(R (R (R Z7607 u21 21) u85 85) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R Z5375 u36 36),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u27 Z1566 27),Z6666,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2586,Z7126,Z2586,Z2586⟩,⟨Z3317,Z7763,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1031,(R Z5999 u104 104),Z1031,Z1031⟩,⟨(R u101 Z1893 101),Z6824,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7411 u21 21) u85 85),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4250,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u56 Z1214 56),Z6282,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u101 Z2304 101),Z6943,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2998,Z7511,Z2998,Z2998⟩⟩,⟨⟨(R u78 (R u74 Z709 74) 78),(R (R Z4843 u8 8) u72 72),(R u78 (R u74 Z709 74) 78),(R u78 (R u74 Z709 74) 78)⟩,⟨(R u91 Z1425 91),(R (R Z6446 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2450,Z7063,Z2450,Z2450⟩,⟨Z3237,(R (R Z7630 u21 21) u85 85),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z872 65),Z5409,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1609,Z6697,Z1609,Z1609⟩,⟨(R u99 Z2639 99),Z7162,(R u99 Z2639 99),(R u99 Z2639 99)⟩,⟨Z3380,(R Z7814 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3811,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1110,(R (R Z6052 u21 21) u85 85),Z1110,Z1110⟩,⟨(R u37 Z1973 37),(R Z6859 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2873 56),Z7432,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u78 (R u74 Z496 74) 78),(R (R Z4740 u8 8) u72 72),(R u78 (R u74 Z496 74) 78),(R u78 (R u74 Z496 74) 78)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6335,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R Z6965 u21 21) u85 85),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨Z3100,Z7554,Z3100,Z3100⟩⟩,⟨⟨Z739,(R (R (R Z4866 u8 8) u36 36) u72 72),Z739,Z739⟩,⟨(R Z1499 u85 85),Z6510,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2516 121),(R (R Z7082 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3265,Z7673,Z3265,Z3265⟩⟩,⟨⟨Z916,Z5587,Z916,Z916⟩,⟨Z1644,Z6730,Z1644,Z1644⟩,⟨Z2688,(R Z7312 u104 104),Z2688,Z2688⟩,⟨Z3473,Z7845,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3873,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1142 u85 85),Z6106,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2148,Z6886,Z2148,Z2148⟩,⟨(R u121 Z2931 121),(R Z7467 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4786 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1355,Z6386,Z1355,Z1355⟩,⟨Z2403,Z6990,Z2403,Z2403⟩,⟨Z3155,(R (R Z7578 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z766,(R Z5013 u36 36),Z766,Z766⟩,⟨Z1530,(R Z6608 u104 104),Z1530,Z1530⟩,⟨Z2565,(R (R Z7102 u21 21) u85 85),Z2565,Z2565⟩,⟨Z3283,Z7728,Z3283,Z3283⟩⟩,⟨⟨Z935,Z5737,Z935,Z935⟩,⟨Z1712,Z6775,Z1712,Z1712⟩,⟨Z2753,Z7349,Z2753,Z2753⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1014,Z5954,Z1014,Z1014⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R Z6807 u21 21) u85 85),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨Z2804,Z7395,Z2804,Z2804⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z4010 u8 8) u36 36) u72 72),(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R Z1197 u85 85),Z6238,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2235 44),Z6928,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2953 57),(R (R Z7496 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z648 78),(R (R Z4819 u8 8) u72 72),(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u91 Z1393 91),(R (R Z6433 u21 21) u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2438,Z7029,Z2438,Z2438⟩,⟨Z3201,(R (R (R Z7611 u21 21) u85 85) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u78 Z806 78),(R Z5380 u36 36),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u91 Z1580 91),Z6673,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2590,Z7133,Z2590,Z2590⟩,⟨Z3339,Z7767,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3743,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1035,Z6014,Z1035,Z1035⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u103 103),Z6829,(R (R u101 (R Z1904 u97 97) 101) u103 103),(R (R u101 (R Z1904 u97 97) 101) u103 103)⟩,⟨(R u56 Z2861 56),(R (R Z7417 u21 21) u85 85),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4542,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1228,(R (R Z6297 u21 21) u85 85),Z1228,Z1228⟩,⟨(R u101 Z2313 101),Z6948,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7525,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u78 (R u74 Z714 74) 78),(R (R Z4848 u8 8) u72 72),(R u78 (R u74 Z714 74) 78),(R u78 (R u74 Z714 74) 78)⟩,⟨(R u91 Z1429 91),(R Z6464 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2454 44),Z7067,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3245,Z7640,Z3245,Z3245⟩⟩,⟨⟨Z896,Z5432,Z896,Z896⟩,⟨Z1621,Z6701,Z1621,Z1621⟩,⟨Z2649,Z7166,Z2649,Z2649⟩,⟨Z3386,Z7833,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,(R Z6072 u104 104),Z1114,Z1114⟩,⟨(R u121 Z2093 121),Z6869,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2877 56),Z7440,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4768 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6344,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u78 Z2362 78),(R (R Z6969 u21 21) u85 85),(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨(R u57 Z3106 57),Z7561,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z750,(R (R Z4882 u8 8) u72 72),Z750,Z750⟩,⟨Z1504,Z6522,Z1504,Z1504⟩,⟨(R u121 Z2529 121),(R Z7087 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3270,Z7678,Z3270,Z3270⟩⟩,⟨⟨Z922,Z5596,Z922,Z922⟩,⟨Z1648,(R (R Z6735 u21 21) u85 85),Z1648,Z1648⟩,⟨(R Z2696 u120 120),(R (R Z7322 u21 21) u85 85),(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3495,Z7849,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z187,Z3879,Z187,Z187⟩,⟨(R Z1146 u85 85),(R (R Z6119 u21 21) u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u74 Z2161 74),Z6890,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2935 121),Z7477,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4792 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1369 27),Z6398,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2411,Z6997,Z2411,Z2411⟩,⟨Z3178,(R (R Z7584 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z772,Z5022,Z772,Z772⟩,⟨(R u78 Z1540 78),(R Z6618 u104 104),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2571,(R (R Z7106 u21 21) u85 85),Z2571,Z2571⟩,⟨Z3294,(R Z7744 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u27 Z954 27),(R Z5765 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1737 u38 38),(R Z6785 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2760,Z7361,Z2760,Z2760⟩,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3602,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z979 91),(R Z5776 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1760 u97 97),Z6792,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2784,(R Z7375 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R Z192 u72 72),Z3884,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1170 u21 21),Z6130,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2196 u35 35),Z6897,(R Z2196 u35 35),(R Z2196 u35 35)⟩,⟨(R u121 Z2940 121),Z7482,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4800 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1381 91),(R (R Z6410 u21 21) u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2420,(R Z7012 u104 104),Z2420,Z2420⟩,⟨Z3184,(R (R Z7591 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z777,Z5261,Z777,Z777⟩,⟨Z1548,(R Z6627 u104 104),Z1548,Z1548⟩,⟨Z2579,Z7114,Z2579,Z2579⟩,⟨Z3306,Z7755,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3665,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1022,(R (R Z5977 u21 21) u85 85),Z1022,Z1022⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6814 u21 21) u85 85),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u56 Z2811 56),Z7401,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4030 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1202,Z6250,Z1202,Z1202⟩,⟨(R u44 Z2246 44),(R (R Z6933 u21 21) u85 85),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2975 121),Z7501,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u78 (R u74 Z702 74) 78),(R (R Z4831 u8 8) u72 72),(R u78 (R u74 Z702 74) 78),(R u78 (R u74 Z702 74) 78)⟩,⟨(R u27 Z1400 27),(R (R Z6438 u21 21) u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2443,Z7034,Z2443,Z2443⟩,⟨Z3209,(R (R Z7622 u21 21) u85 85),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z815 78),Z5390,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u91 Z1591 91),Z6682,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2619 u35 35),(R Z7148 u104 104),(R Z2619 u35 35),(R Z2619 u35 35)⟩,⟨Z3355,(R Z7806 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1040,Z6030,Z1040,Z1040⟩,⟨(R u101 Z1940 101),(R Z6840 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2866 56),(R (R Z7422 u21 21) u85 85),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4578 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z6307,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2325,Z6956,Z2325,Z2325⟩,⟨Z3052,(R Z7541 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z724,(R (R Z4857 u8 8) u72 72),Z724,Z724⟩,⟨Z1470,Z6478,Z1470,Z1470⟩,⟨Z2477,Z7072,Z2477,Z2477⟩,⟨Z3257,Z7649,Z3257,Z3257⟩⟩,⟨⟨Z906,Z5462,Z906,Z906⟩,⟨Z1631,Z6716,Z1631,Z1631⟩,⟨(R u56 Z2665 56),Z7171,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3446,Z7838,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1135,Z6087,Z1135,Z1135⟩,⟨(R Z2112 u97 97),Z6877,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2915 57),Z7449,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4776 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u74 Z1345 74),Z6356,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2376,Z6977,Z2376,Z2376⟩,⟨(R u121 Z3137 121),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z758,(R (R Z4888 u8 8) u72 72),Z758,Z758⟩,⟨Z1513,Z6550,Z1513,Z1513⟩,⟨Z2553,Z7093,Z2553,Z2553⟩,⟨(R u56 Z3275 56),Z7684,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z928,Z5656,Z928,Z928⟩,⟨Z1653,Z6743,Z1653,Z1653⟩,⟨(R u37 Z2708 37),(R (R Z7330 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3615,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z992,Z5799,Z992,Z992⟩,⟨(R u99 Z1799 99),Z6800,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2797,Z7387,Z2797,Z2797⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z3983 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1182,Z6156,Z1182,Z1182⟩,⟨(R Z2219 u108 108),Z6917,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2944 121),Z7486,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z618,(R (R Z4805 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1385 91),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2429 u103 103),Z7022,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3192,(R (R Z7595 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z796,(R Z5363 u36 36),Z796,Z796⟩,⟨(R u27 Z1559 27),Z6659,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2583,Z7122,Z2583,Z2583⟩,⟨(R Z3314 u120 120),Z7760,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z35,Z35⟩,⟨Z1028,Z5990,Z1028,Z1028⟩,⟨(R (R u37 Z1888 37) u38 38),Z6819,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2850,Z7408,Z2850,Z2850⟩⟩,⟨⟨Z343,(R Z4082 u36 36),Z343,Z343⟩,⟨(R u56 Z1208 56),(R Z6264 u104 104),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z2278 37),Z6940,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2979 121),Z7507,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z706 78),(R (R Z4838 u8 8) u72 72),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u91 Z1421 91),(R (R Z6442 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2447 44),(R (R Z7055 u21 21) u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3233,(R (R Z7627 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨Z830,Z5402,Z830,Z830⟩,⟨(R u91 Z1598 91),Z6694,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2627,Z7159,Z2627,Z2627⟩,⟨Z3375,(R Z7811 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,Z6044,Z1107,Z1107⟩,⟨(R u37 Z1961 37),Z6846,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2870 56),Z7429,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u78 (R u74 Z491 74) 78),Z4726,(R u78 (R u74 Z491 74) 78),(R u78 (R u74 Z491 74) 78)⟩,⟨Z1254,Z6325,Z1254,Z1254⟩,⟨(R Z2350 u38 38),(R (R Z6960 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3093,(R Z7545 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z729,(R (R (R Z4862 u8 8) u36 36) u72 72),Z729,Z729⟩,⟨(R Z1495 u85 85),Z6490,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7079,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3262,(R Z7663 u104 104),Z3262,Z3262⟩⟩,⟨⟨Z911,Z5507,Z911,Z911⟩,⟨Z1641,(R Z6723 u104 104),Z1641,Z1641⟩,⟨Z2681,(R (R Z7307 u21 21) u85 85),Z2681,Z2681⟩,⟨Z3470,Z7842,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨Z1139,Z6095,Z1139,Z1139⟩,⟨Z2122,Z6881,Z2122,Z2122⟩,⟨(R u57 Z2927 57),(R Z7464 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4783 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u74 Z1350 74),Z6379,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2389,Z6982,Z2389,Z2389⟩,⟨(R u121 Z3144 121),(R (R Z7575 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z763,(R (R Z4902 u8 8) u72 72),Z763,Z763⟩,⟨Z1522,Z6566,Z1522,Z1522⟩,⟨Z2560,(R (R Z7097 u21 21) u85 85),Z2560,Z2560⟩,⟨Z3280,Z7695,Z3280,Z3280⟩⟩,⟨⟨Z932,Z5732,Z932,Z932⟩,⟨Z1657,Z6767,Z1657,Z1657⟩,⟨(R u101 Z2738 101),Z7339,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1005,Z5852,Z1005,Z1005⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6804,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R Z2801 u120 120),Z7392,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z247,(R (R Z3998 u8 8) u72 72),Z247,Z247⟩,⟨Z1194,Z6164,Z1194,Z1194⟩,⟨(R u44 Z2229 44),Z6922,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2948 57),(R (R Z7491 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z643 u14 14),(R (R Z4811 u8 8) u72 72),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1390 91),(R (R Z6427 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2435,Z7026,Z2435,Z2435⟩,⟨Z3197,(R (R (R Z7608 u21 21) u85 85) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R Z802 u8 8),(R Z5376 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1570 27),Z6668,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2587,(R Z7129 u104 104),Z2587,Z2587⟩,⟨Z3319,Z7764,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3726,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,(R Z6000 u104 104),Z1032,Z1032⟩,⟨(R u101 Z1901 101),Z6825,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7412 u21 21) u85 85),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4254,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u56 Z1216 56),Z6284,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u101 Z2307 101),Z6944,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7516,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u78 (R u74 Z710 74) 78),(R (R Z4844 u8 8) u72 72),(R u78 (R u74 Z710 74) 78),(R u78 (R u74 Z710 74) 78)⟩,⟨(R u91 Z1426 91),(R (R Z6448 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2451,Z7064,Z2451,Z2451⟩,⟨Z3239,(R (R Z7631 u21 21) u85 85),Z3239,Z3239⟩⟩,⟨⟨(R Z878 u85 85),Z5415,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1615,Z6698,Z1615,Z1615⟩,⟨Z2642,Z7163,Z2642,Z2642⟩,⟨Z3382,(R Z7815 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,Z6054,Z1111,Z1111⟩,⟨(R u37 Z1974 37),(R Z6860 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2874 56),Z7434,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u78 (R u74 Z497 74) 78),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6337,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z6966 u21 21) u85 85),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨(R Z3101 u108 108),Z7555,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z742,(R (R (R Z4867 u8 8) u36 36) u72 72),Z742,Z742⟩,⟨Z1500,Z6517,Z1500,Z1500⟩,⟨(R u121 Z2519 121),Z7083,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u56 Z3266 56),Z7674,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z918,Z5591,Z918,Z918⟩,⟨Z1645,Z6732,Z1645,Z1645⟩,⟨Z2689,Z7317,Z2689,Z2689⟩,⟨Z3475,Z7846,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3874,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1143 u85 85),Z6112,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u74 Z2150 74),Z6887,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2932 121),Z7474,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4787 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1362 27),Z6389,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2404,(R Z6993 u104 104),Z2404,Z2404⟩,⟨Z3158,(R (R (R Z7580 u21 21) u85 85) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z768,(R Z5014 u36 36),Z768,Z768⟩,⟨(R u78 Z1534 78),(R Z6610 u104 104),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2567,(R (R Z7103 u21 21) u85 85),Z2567,Z2567⟩,⟨(R u56 Z3284 56),Z7730,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z936,Z5750,Z936,Z936⟩,⟨(R (R Z1733 u36 36) u38 38),Z6779,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2754 56),(R Z7354 u104 104),(R u56 Z2754 56),(R u56 Z2754 56)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,Z5956,Z1016,Z1016⟩,⟨(R u99 Z1847 99),(R (R Z6808 u21 21) u85 85),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2805 u120 120),Z7396,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R (R Z4014 u8 8) u72 72),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R Z1198 u85 85),(R (R Z6241 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2236 44),Z6929,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2955 57),(R (R Z7497 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z670,(R (R Z4824 u8 8) u72 72),Z670,Z670⟩,⟨Z1394,(R (R Z6434 u21 21) u85 85),Z1394,Z1394⟩,⟨Z2439,Z7030,Z2439,Z2439⟩,⟨Z3202,(R (R Z7618 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R u78 Z807 78),(R Z5381 u36 36),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u91 Z1584 91),Z6674,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2591,Z7134,Z2591,Z2591⟩,⟨Z3341,Z7768,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3745,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1036,Z6016,Z1036,Z1036⟩,⟨(R u101 Z1936 101),Z6833,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 Z2862 56),(R (R Z7418 u21 21) u85 85),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4546,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1229,(R (R Z6298 u21 21) u85 85),Z1229,Z1229⟩,⟨(R u101 Z2316 101),(R Z6951 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7526,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u78 (R u74 Z715 74) 78),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u78 (R u74 Z715 74) 78),(R u78 (R u74 Z715 74) 78)⟩,⟨(R u91 Z1430 91),Z6469,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2455,Z7068,Z2455,Z2455⟩,⟨Z3246,(R Z7644 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z898,Z5441,Z898,Z898⟩,⟨Z1622,Z6706,Z1622,Z1622⟩,⟨(R u56 Z2652 56),Z7167,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3390,Z7834,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1115,Z6078,Z1115,Z1115⟩,⟨(R u121 Z2096 121),Z6870,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2878 56),Z7442,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4769 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6349 u21 21) u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u78 Z2365 78),(R (R Z6970 u21 21) u85 85),(R u78 Z2365 78),(R u78 Z2365 78)⟩,⟨(R u57 Z3112 57),Z7564,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z752,(R (R Z4883 u8 8) u72 72),Z752,Z752⟩,⟨Z1505,Z6523,Z1505,Z1505⟩,⟨(R u121 Z2532 121),Z7089,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3271,Z7679,Z3271,Z3271⟩⟩,⟨⟨Z924,Z5601,Z924,Z924⟩,⟨Z1649,Z6736,Z1649,Z1649⟩,⟨(R Z2698 u120 120),(R (R (R Z7324 u21 21) u85 85) u104 104),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3508,Z7850,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3880,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1147,(R (R Z6120 u21 21) u85 85),Z1147,Z1147⟩,⟨(R u74 Z2162 74),Z6891,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2936 121),Z7478,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4793 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1377 27),(R (R Z6401 u21 21) u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2412,Z6999,Z2412,Z2412⟩,⟨Z3179,(R (R Z7585 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z773,Z5026,Z773,Z773⟩,⟨(R u78 Z1542 78),(R Z6620 u104 104),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2573,Z7108,Z2573,Z2573⟩,⟨Z3297,(R Z7745 u104 104),Z3297,Z3297⟩⟩,⟨⟨(R u91 Z967 91),(R Z5771 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1749,Z6787,Z1749,Z1749⟩,⟨(R u56 Z2764 56),(R Z7371 u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3603,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z980 91),(R Z5780 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1761 u97 97),(R (R Z6793 u21 21) u85 85),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2786,(R Z7376 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R Z193 u72 72),Z3886,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1173,Z6146,Z1173,Z1173⟩,⟨(R u99 Z2207 99),Z6898,(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u121 Z2941 121),Z7483,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4801 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1382 91),(R (R Z6412 u21 21) u85 85),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2421,(R Z7013 u104 104),Z2421,Z2421⟩,⟨Z3186,(R (R Z7592 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨Z783,Z5297,Z783,Z783⟩,⟨Z1553,(R Z6628 u104 104),Z1553,Z1553⟩,⟨Z2580,Z7115,Z2580,Z2580⟩,⟨Z3309,Z7757,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R (R Z5978 u21 21) u85 85),Z1025,Z1025⟩,⟨(R u37 Z1879 37),(R (R Z6815 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2813 56),(R Z7403 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4038 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1203,Z6254,Z1203,Z1203⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6934,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2976 121),Z7502,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 (R u74 Z703 74) 78),(R (R Z4833 u8 8) u72 72),(R u78 (R u74 Z703 74) 78),(R u78 (R u74 Z703 74) 78)⟩,⟨(R u27 Z1401 27),(R (R Z6439 u21 21) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2444,Z7035,Z2444,Z2444⟩,⟨Z3210,(R (R Z7623 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨(R u78 Z816 78),Z5394,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u91 Z1592 91),Z6689,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2621,(R Z7149 u104 104),Z2621,Z2621⟩,⟨Z3359,(R Z7807 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1041,Z6032,Z1041,Z1041⟩,⟨(R u101 Z1941 101),Z6842,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2867 56),Z7424,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z4662,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z6317 u104 104),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2329,Z6957,Z2329,Z2329⟩,⟨(R u44 Z3069 44),(R Z7542 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z726,(R (R Z4858 u8 8) u72 72),Z726,Z726⟩,⟨Z1477,Z6480,Z1477,Z1477⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7074 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3258,Z7650,Z3258,Z3258⟩⟩,⟨⟨Z908,(R Z5466 u36 36),Z908,Z908⟩,⟨Z1634,(R (R Z6718 u21 21) u85 85),Z1634,Z1634⟩,⟨Z2675,Z7172,Z2675,Z2675⟩,⟨Z3460,Z7839,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3859,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1136,Z6088,Z1136,Z1136⟩,⟨Z2117,Z6878,Z2117,Z2117⟩,⟨(R u57 Z2916 57),Z7451,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4777 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u74 Z1347 74),Z6359,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2382,Z6978,Z2382,Z2382⟩,⟨(R u121 Z3138 121),(R (R Z7572 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z759,(R (R Z4891 u8 8) u72 72),Z759,Z759⟩,⟨Z1515,Z6556,Z1515,Z1515⟩,⟨Z2554,Z7094,Z2554,Z2554⟩,⟨Z3277,Z7685,Z3277,Z3277⟩⟩,⟨⟨Z929,Z5661,Z929,Z929⟩,⟨Z1654,Z6744,Z1654,Z1654⟩,⟨(R u101 Z2729 101),Z7333,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3616,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1001,Z5820,Z1001,Z1001⟩,⟨(R u99 Z1801 99),Z6801,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2798,Z7388,Z2798,Z2798⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z3986 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1183,Z6158,Z1183,Z1183⟩,⟨(R u44 Z2224 44),Z6918,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2945 121),Z7488,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z639 u14 14),(R (R Z4806 u8 8) u72 72),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u91 Z1387 91),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2430 u103 103),Z7023,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3193,(R (R Z7596 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z5366,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u27 Z1560 27),Z6662,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2584,Z7124,Z2584,Z2584⟩,⟨(R Z3315 u120 120),Z7761,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3692,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1029,(R Z5997 u104 104),Z1029,Z1029⟩,⟨(R u101 Z1891 101),(R Z6821 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7409,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4242,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u56 Z1210 56),Z6269,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u37 Z2285 37),Z6941,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2980 121),Z7509,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u78 Z707 78),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u91 Z1422 91),(R (R Z6443 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2448 44),Z7056,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3234,(R (R Z7628 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R u65 Z859 65),Z5403,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1603,Z6695,Z1603,Z1603⟩,⟨(R u99 Z2630 99),Z7160,(R u99 Z2630 99),(R u99 Z2630 99)⟩,⟨Z3376,(R Z7812 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3786,Z88,Z88⟩,⟨Z1108,Z6048,Z1108,Z1108⟩,⟨(R u37 Z1962 37),(R Z6857 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2871 56),Z7430,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u78 (R u74 Z492 74) 78),Z4730,(R u78 (R u74 Z492 74) 78),(R u78 (R u74 Z492 74) 78)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6328,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R Z6961 u21 21) u85 85),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨Z3096,Z7552,Z3096,Z3096⟩⟩,⟨⟨Z733,(R (R (R Z4863 u8 8) u36 36) u72 72),Z733,Z733⟩,⟨Z1496,Z6494,Z1496,Z1496⟩,⟨(R (R Z2487 u104 104) u108 108),Z7080,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3263,(R Z7664 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z913,(R Z5544 u36 36),Z913,Z913⟩,⟨Z1642,Z6728,Z1642,Z1642⟩,⟨Z2682,Z7308,Z2682,Z2682⟩,⟨Z3471,Z7843,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3866,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1140,Z6096,Z1140,Z1140⟩,⟨(R u44 Z2128 44),Z6883,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2929 57),(R Z7465 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4784 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1351,Z6380,Z1351,Z1351⟩,⟨Z2392,Z6986,Z2392,Z2392⟩,⟨(R u121 Z3149 121),(R (R Z7576 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z764,(R (R Z4903 u8 8) u72 72),Z764,Z764⟩,⟨(R Z1525 u14 14),(R Z6605 u104 104),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2563,(R (R (R Z7099 u21 21) u85 85) u104 104),Z2563,Z2563⟩,⟨(R u56 Z3281 56),Z7719,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z933,Z5735,Z933,Z933⟩,⟨Z1658,Z6769,Z1658,Z1658⟩,⟨(R u101 Z2740 101),Z7340,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1008,Z5854,Z1008,Z1008⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6805,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R Z2802 u120 120),Z7393,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R (R Z4002 u8 8) u72 72),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R Z1195 u85 85),Z6166,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2230 44),(R Z6924 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2949 57),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z645 78),(R (R Z4815 u8 8) u72 72),(R u78 Z645 78),(R u78 Z645 78)⟩,⟨(R u91 Z1391 91),(R (R Z6429 u21 21) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2436 44),Z7027,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3198,(R (R (R Z7609 u21 21) u85 85) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z5377 u36 36),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u27 Z1571 27),Z6669,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2588,Z7131,Z2588,Z2588⟩,⟨Z3321,Z7765,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3727,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1033,Z6006,Z1033,Z1033⟩,⟨(R u101 Z1902 101),Z6826,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2858 u103 103),(R (R Z7413 u21 21) u85 85),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z406,Z4342,Z406,Z406⟩,⟨(R u56 Z1219 56),Z6285,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z2310 101),(R (R Z6946 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7519,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u78 Z712 78),(R (R Z4846 u8 8) u72 72),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u91 Z1427 91),Z6450,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2452 44),Z7065,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3240,(R (R Z7632 u21 21) u85 85),Z3240,Z3240⟩⟩,⟨⟨Z883,Z5417,Z883,Z883⟩,⟨Z1618,Z6699,Z1618,Z1618⟩,⟨Z2647,Z7164,Z2647,Z2647⟩,⟨Z3384,(R Z7816 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3816,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1112,Z6062,Z1112,Z1112⟩,⟨(R u56 Z2019 56),(R Z6861 u104 104),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u56 Z2875 56),Z7438,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u78 (R u74 Z498 74) 78),(R (R Z4743 u8 8) u72 72),(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6339,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2356,(R (R Z6967 u21 21) u85 85),Z2356,Z2356⟩,⟨(R Z3102 u108 108),Z7556,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z744,(R (R Z4869 u8 8) u72 72),Z744,Z744⟩,⟨Z1501,Z6519,Z1501,Z1501⟩,⟨(R u121 Z2523 121),Z7084,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3268,Z7675,Z3268,Z3268⟩⟩,⟨⟨Z920,Z5592,Z920,Z920⟩,⟨Z1646,Z6733,Z1646,Z1646⟩,⟨Z2693,Z7318,Z2693,Z2693⟩,⟨Z3489,Z7847,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3875,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1144 u85 85),(R (R Z6117 u21 21) u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u74 Z2152 74),(R (R Z6888 u21 21) u85 85),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2933 121),Z7475,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z560,(R (R Z4788 u8 8) u72 72),Z560,Z560⟩,⟨(R u27 Z1367 27),Z6391,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2406,Z6995,Z2406,Z2406⟩,⟨Z3172,(R (R Z7582 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨Z770,(R Z5018 u36 36),Z770,Z770⟩,⟨(R u78 Z1536 78),(R Z6614 u104 104),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2568,(R (R Z7104 u21 21) u85 85),Z2568,Z2568⟩,⟨Z3291,(R Z7742 u104 104),Z3291,Z3291⟩⟩,⟨⟨(R u27 Z941 27),Z5751,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6780 u21 21) u85 85),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u56 Z2755 56),Z7358,(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,Z5958,Z1018,Z1018⟩,⟨(R u99 Z1848 99),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2806,Z7397,Z2806,Z2806⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4018 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1199,(R (R Z6242 u21 21) u85 85),Z1199,Z1199⟩,⟨(R u44 Z2239 44),Z6930,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2956 57),(R (R Z7498 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 (R u74 Z698 74) 78),(R (R Z4826 u8 8) u72 72),(R u78 (R u74 Z698 74) 78),(R u78 (R u74 Z698 74) 78)⟩,⟨(R u27 Z1395 27),(R (R Z6435 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2440 44),Z7031,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3204,(R (R Z7619 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨Z809,Z5382,Z809,Z809⟩,⟨(R u91 Z1585 91),Z6675,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2593,Z7135,Z2593,Z2593⟩,⟨Z3351,(R Z7803 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3746,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1037,Z6018,Z1037,Z1037⟩,⟨(R u101 Z1937 101),Z6835,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u56 Z2863 56),(R (R Z7419 u21 21) u85 85),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4550,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1232,(R (R Z6300 u21 21) u85 85),Z1232,Z1232⟩,⟨(R u101 Z2317 101),Z6953,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7529,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 (R u74 Z716 74) 78),(R (R Z4851 u8 8) u72 72),(R u78 (R u74 Z716 74) 78),(R u78 (R u74 Z716 74) 78)⟩,⟨Z1446,Z6470,Z1446,Z1446⟩,⟨Z2464,(R (R Z7069 u21 21) u85 85),Z2464,Z2464⟩,⟨Z3247,Z7646,Z3247,Z3247⟩⟩,⟨⟨Z901,Z5443,Z901,Z901⟩,⟨Z1626,Z6710,Z1626,Z1626⟩,⟨(R u56 Z2654 56),Z7168,(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3403,Z7835,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1132,Z6082,Z1132,Z1132⟩,⟨(R u121 Z2102 121),Z6872,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2879 56),(R Z7445 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u78 (R u74 Z504 74) 78),(R (R Z4771 u8 8) u72 72),(R u78 (R u74 Z504 74) 78),(R u78 (R u74 Z504 74) 78)⟩,⟨Z1329,(R (R Z6350 u21 21) u85 85),Z1329,Z1329⟩,⟨(R u78 Z2368 78),Z6972,(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨(R u57 Z3118 57),Z7566,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z754,(R (R Z4884 u8 8) u72 72),Z754,Z754⟩,⟨Z1507,Z6526,Z1507,Z1507⟩,⟨(R Z2537 u97 97),Z7090,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨(R u56 Z3272 56),Z7680,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z925,Z5606,Z925,Z925⟩,⟨Z1650,Z6737,Z1650,Z1650⟩,⟨(R Z2699 u120 120),(R (R Z7326 u21 21) u85 85),(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3509,Z7851,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3881,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1148,Z6122,Z1148,Z1148⟩,⟨(R u74 Z2163 74),(R Z6893 u104 104),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2937 121),Z7479,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4796 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1378 91),(R (R Z6402 u21 21) u85 85),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2414,Z7000,Z2414,Z2414⟩,⟨Z3180,(R (R Z7586 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z774,Z5029,Z774,Z774⟩,⟨(R u78 Z1543 78),(R Z6621 u104 104),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2574,(R Z7110 u104 104),Z2574,Z2574⟩,⟨Z3300,(R Z7746 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u91 Z971 91),(R Z5772 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1750,Z6789,Z1750,Z1750⟩,⟨(R u56 Z2766 56),(R Z7372 u104 104),(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z985,Z5789,Z985,Z985⟩,⟨(R Z1762 u97 97),Z6795,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2788,Z7384,Z2788,Z2788⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z3974 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1180,Z6150,Z1180,Z1180⟩,⟨(R u99 Z2211 99),Z6899,(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u121 Z2942 121),Z7484,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z608,(R (R Z4802 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1383 91),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2424,(R Z7014 u104 104),Z2424,Z2424⟩,⟨Z3187,(R (R Z7593 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨Z784,(R Z5342 u36 36),Z784,Z784⟩,⟨(R u27 Z1554 27),Z6654,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2581,Z7116,Z2581,Z2581⟩,⟨(R Z3311 u120 120),Z7758,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1026,Z5982,Z1026,Z1026⟩,⟨(R u37 Z1882 37),(R (R Z6816 u21 21) u85 85),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u56 Z2815 56),Z7405,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4042 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u56 Z1205 56),(R Z6261 u104 104),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6936,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2977 121),(R Z7504 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 (R u74 Z704 74) 78),(R (R Z4836 u8 8) u72 72),(R u78 (R u74 Z704 74) 78),(R u78 (R u74 Z704 74) 78)⟩,⟨(R u27 Z1402 27),(R (R Z6440 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2445,Z7036,Z2445,Z2445⟩,⟨Z3211,(R (R Z7624 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z819 78),Z5400,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u91 Z1596 91),Z6691,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u99 Z2623 99),(R Z7150 u104 104),(R u99 Z2623 99),(R u99 Z2623 99)⟩,⟨Z3372,(R Z7808 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3757,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1095,Z6038,Z1095,Z1095⟩,⟨(R Z1957 u104 104),Z6843,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u56 Z2868 56),(R Z7426 u104 104),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u74 Z488 74),Z4670,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z6318 u104 104),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2330,Z6958,Z2330,Z2330⟩,⟨Z3074,(R Z7543 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z727,(R (R (R Z4859 u8 8) u36 36) u72 72),Z727,Z727⟩,⟨Z1489,Z6484,Z1489,Z1489⟩,⟨(R (R Z2483 u104 104) u108 108),Z7077,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3259,(R Z7661 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z909,Z5491,Z909,Z909⟩,⟨Z1636,Z6719,Z1636,Z1636⟩,⟨Z2676,(R (R Z7294 u21 21) u85 85),Z2676,Z2676⟩,⟨Z3467,Z7840,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3860,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1137,Z6092,Z1137,Z1137⟩,⟨(R u44 Z2118 44),Z6879,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u57 Z2918 57),(R Z7462 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4778 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1348,(R Z6370 u104 104),Z1348,Z1348⟩,⟨Z2386,Z6979,Z2386,Z2386⟩,⟨(R u121 Z3142 121),(R (R Z7573 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z760,(R (R Z4892 u8 8) u72 72),Z760,Z760⟩,⟨Z1518,Z6558,Z1518,Z1518⟩,⟨Z2557,(R (R Z7095 u21 21) u85 85),Z2557,Z2557⟩,⟨(R u56 Z3278 56),Z7691,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z930,Z5691,Z930,Z930⟩,⟨Z1655,Z6746,Z1655,Z1655⟩,⟨(R u101 Z2732 101),(R Z7335 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1002,Z5850,Z1002,Z1002⟩,⟨(R u99 Z1811 99),Z6802,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2799,Z7389,Z2799,Z2799⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z3990 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1184,Z6160,Z1184,Z1184⟩,⟨(R u44 Z2226 44),(R (R Z6919 u21 21) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2946,(R (R Z7489 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R Z640 u14 14),(R (R Z4807 u8 8) u72 72),(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u91 Z1388 91),(R (R Z6425 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2432 u103 103),Z7024,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3195,(R (R (R Z7606 u21 21) u85 85) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z5373 u36 36),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u27 Z1565 27),Z6665,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2585,Z7125,Z2585,Z2585⟩,⟨(R Z3316 u120 120),Z7762,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1030,(R Z5998 u104 104),Z1030,Z1030⟩,⟨(R u101 Z1892 101),Z6823,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7410,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4246,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1212,Z6270,Z1212,Z1212⟩,⟨(R u37 Z2291 37),Z6942,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2981 121),Z7510,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 (R u74 Z708 74) 78),(R (R Z4842 u8 8) u72 72),(R u78 (R u74 Z708 74) 78),(R u78 (R u74 Z708 74) 78)⟩,⟨(R u91 Z1424 91),(R (R Z6445 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2449,Z7057,Z2449,Z2449⟩,⟨Z3236,(R (R Z7629 u21 21) u85 85),Z3236,Z3236⟩⟩,⟨⟨(R u65 Z866 65),Z5405,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1606,Z6696,Z1606,Z1606⟩,⟨(R u99 Z2632 99),Z7161,(R u99 Z2632 99),(R u99 Z2632 99)⟩,⟨Z3378,(R Z7813 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3792,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1109,(R (R Z6050 u21 21) u85 85),Z1109,Z1109⟩,⟨(R u37 Z1972 37),(R Z6858 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2872 56),Z7431,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u74 Z495 74),(R (R Z4736 u8 8) u72 72),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6333,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R (R Z6963 u21 21) u85 85) u104 104),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R Z3099 u108 108),Z7553,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z735,(R (R (R Z4865 u8 8) u36 36) u72 72),Z735,Z735⟩,⟨(R Z1498 u85 85),Z6509,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 Z2490 57),Z7081,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3264,(R Z7665 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z914,(R Z5545 u36 36),Z914,Z914⟩,⟨Z1643,Z6729,Z1643,Z1643⟩,⟨Z2687,Z7310,Z2687,Z2687⟩,⟨Z3472,Z7844,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3868,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1141,Z6098,Z1141,Z1141⟩,⟨(R u44 Z2129 44),Z6885,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2930 121),(R Z7466 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4785 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u74 Z1353 74),Z6382,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2401,Z6988,Z2401,Z2401⟩,⟨(R u121 Z3150 121),(R (R Z7577 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z765,Z5005,Z765,Z765⟩,⟨(R u78 Z1529 78),(R Z6606 u104 104),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2564,(R (R Z7101 u21 21) u85 85),Z2564,Z2564⟩,⟨(R u56 Z3282 56),Z7721,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z934,Z5736,Z934,Z934⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6771 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2748 u85 85),Z7341,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1011,(R (R Z5902 u21 21) u85 85),Z1011,Z1011⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z6806 u21 21) u85 85),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2803 u120 120),Z7394,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4006 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1196 u85 85),Z6168,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2233 44),Z6927,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2950 57),(R (R Z7495 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z647 78),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u91 Z1392 91),(R (R Z6430 u21 21) u85 85),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2437,Z7028,Z2437,Z2437⟩,⟨Z3199,(R (R (R Z7610 u21 21) u85 85) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z804 78),(R Z5379 u36 36),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u27 Z1572 27),Z6670,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2589,Z7132,Z2589,Z2589⟩,⟨Z3322,Z7766,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3742,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1034,Z6010,Z1034,Z1034⟩,⟨(R u101 Z1903 101),Z6827,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2860 56),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R Z429 u10 10),Z4526,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1222 u8 8),Z6296,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2311 101),Z6947,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7523 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u78 Z713 78),(R (R Z4847 u8 8) u72 72),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u91 Z1428 91),(R Z6461 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2453 44),Z7066,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3241,Z7633,Z3241,Z3241⟩⟩,⟨⟨Z887,Z5431,Z887,Z887⟩,⟨Z1620,Z6700,Z1620,Z1620⟩,⟨(R u56 Z2648 56),Z7165,(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3385,(R Z7817 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1113,(R Z6070 u104 104),Z1113,Z1113⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6862 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2876 56),Z7439,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4744 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6340,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2361,(R (R Z6968 u21 21) u85 85),Z2361,Z2361⟩,⟨(R Z3103 u108 108),Z7560,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z749,(R (R Z4876 u8 8) u72 72),Z749,Z749⟩,⟨Z1502,Z6521,Z1502,Z1502⟩,⟨(R u121 Z2525 121),Z7085,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u56 Z3269 56),Z7676,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z921,Z5595,Z921,Z921⟩,⟨Z1647,Z6734,Z1647,Z1647⟩,⟨(R Z2695 u120 120),(R (R Z7320 u21 21) u85 85),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3491,Z7848,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z183,Z3876,Z183,Z183⟩,⟨(R Z1145 u85 85),(R (R Z6118 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2160,Z6889,Z2160,Z2160⟩,⟨(R u121 Z2934 121),Z7476,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z565,(R (R (R Z4789 u8 8) u36 36) u72 72),Z565,Z565⟩,⟨(R u27 Z1368 27),Z6394,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2409,Z6996,Z2409,Z2409⟩,⟨Z3174,(R (R Z7583 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨Z771,Z5021,Z771,Z771⟩,⟨Z1539,(R Z6616 u104 104),Z1539,Z1539⟩,⟨Z2570,(R (R Z7105 u21 21) u85 85),Z2570,Z2570⟩,⟨Z3293,(R Z7743 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u27 Z945 27),(R Z5761 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6782,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 Z2757 56),Z7360,(R u56 Z2757 56),(R u56 Z2757 56)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,Z5960,Z1019,Z1019⟩,⟨(R u99 Z1854 99),(R (R Z6812 u21 21) u85 85),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u56 Z2808 56),(R (R Z7398 u21 21) u85 85),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z300,(R (R Z4022 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1200 u85 85),Z6245,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2242 44),Z6931,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2973 121),(R (R Z7499 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4827 u8 8) u72 72),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u27 Z1398 27),(R (R Z6436 u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2441 44),Z7032,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3207,(R (R Z7620 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨Z810,Z5383,Z810,Z810⟩,⟨(R u91 Z1586 91),Z6676,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2615 u35 35),Z7136,(R Z2615 u35 35),(R Z2615 u35 35)⟩,⟨Z3352,(R Z7804 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3749,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1038,Z6022,Z1038,Z1038⟩,⟨(R u101 Z1938 101),Z6836,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 Z2864 56),(R (R Z7420 u21 21) u85 85),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4554 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1238,Z6301,Z1238,Z1238⟩,⟨(R u101 Z2320 101),Z6954,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7530,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u78 Z717 78),(R (R Z4852 u8 8) u72 72),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1457,Z6472,Z1457,Z1457⟩,⟨Z2465,Z7070,Z2465,Z2465⟩,⟨Z3251,Z7647,Z3251,Z3251⟩⟩,⟨⟨Z904,Z5452,Z904,Z904⟩,⟨Z1628,Z6712,Z1628,Z1628⟩,⟨(R u56 Z2658 56),Z7169,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3441,Z7836,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3830,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1133,Z6085,Z1133,Z1133⟩,⟨(R u121 Z2106 121),Z6873,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2880 56),Z7447,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4772 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1330 u10 10),(R (R Z6351 u21 21) u85 85),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u78 Z2371 78),(R Z6974 u104 104),(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨(R u121 Z3132 121),(R (R Z7567 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z755,(R (R Z4886 u8 8) u72 72),Z755,Z755⟩,⟨Z1509,(R Z6538 u104 104),Z1509,Z1509⟩,⟨Z2541,Z7091,Z2541,Z2541⟩,⟨(R u56 Z3273 56),Z7682,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z926,(R Z5610 u36 36),Z926,Z926⟩,⟨Z1651,Z6738,Z1651,Z1651⟩,⟨Z2700,(R (R Z7328 u21 21) u85 85),Z2700,Z2700⟩,⟨Z3510,Z7852,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3882,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1158,Z6124,Z1158,Z1158⟩,⟨(R Z2164 u108 108),Z6895,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2938 121),Z7480,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z596,(R (R Z4797 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1379 91),(R (R Z6405 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2415,(R Z7010 u104 104),Z2415,Z2415⟩,⟨Z3181,(R (R Z7587 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z775,Z5033,Z775,Z775⟩,⟨(R u78 Z1545 78),(R Z6622 u104 104),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2577,Z7112,Z2577,Z2577⟩,⟨Z3302,(R Z7747 u104 104),Z3302,Z3302⟩⟩,⟨⟨(R u91 Z973 91),(R Z5773 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1752,Z6790,Z1752,Z1752⟩,⟨(R u56 Z2768 56),(R Z7373 u104 104),(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39692 ok39692)
