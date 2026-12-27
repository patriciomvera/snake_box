import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s12387 : Store4 := (node (node (node (node (node (lf 155655) (lf 7449731087) (lf 3293461) (lf 990888681219326000)) (node (lf 6241361933) (lf 6510338081) (lf 6862963500321660567580) (lf 6241361933)) (node (lf 3288703013) (lf 1974385) (lf 9150666030031676768320) (lf 3288703013)) (node (lf 137451705688242) (lf 16846250171) (lf 9529753614) (lf 137451705688242))) (node (node (lf 2214715405) (lf 14765695186) (lf 3309885) (lf 122059079008326)) (node (lf 122606218076303) (lf 134706081112293) (lf 9298239962830412316700) (lf 122606218076303)) (node (lf 97318524477583) (lf 132507057856689) (lf 2023436) (lf 97318524477583)) (node (lf 12953575583) (lf 141304358985951) (lf 294932) (lf 12953575583))) (node (node (lf 12416458905) (lf 6376087579) (lf 3342685) (lf 12416458905)) (node (lf 303139) (lf 132506789404841) (lf 8264979106917989695528) (lf 303139)) (node (lf 864788446912544936) (lf 1859795) (lf 13289021510) (lf 864788446912544936)) (node (lf 1153027620231119024) (lf 70927023611969) (lf 10335322138) (lf 1153027620231119024))) (node (node (lf 18143888236565) (lf 8265136760400524181660) (lf 3375481) (lf 18143888236565)) (node (lf 15637881001) (lf 13429788193594314407980) (lf 9297969755648862617644) (lf 15637881001)) (node (lf 1466519) (lf 2039929) (lf 4563697676) (lf 1466519)) (node (lf 876635) (lf 141303419248833) (lf 120957017227296) (lf 876635)))) (node (node (node (lf 1161964990027153414) (lf 16040845519) (lf 3326235) (lf 127555160834096)) (node (lf 14765236378) (lf 141302345474209) (lf 8264916049926136627228) (lf 14765236378)) (node (lf 7315267629) (lf 70926084202601) (lf 9372062987713613070400) (lf 7315267629)) (node (lf 8389140539) (lf 8658067549) (lf 108861181181966) (lf 8389140539))) (node (node (lf 1812111379) (lf 122609976533143) (lf 3293509) (lf 140750776959046)) (node (lf 87046201075363972919820312) (lf 131407277777123) (lf 9297915704756752678942) (lf 87046201075363972919820312)) (node (lf 131403519221903) (lf 1153054011731837104) (lf 12013748250) (lf 131403519221903)) (node (lf 17114325179) (lf 9445881521099734106302) (lf 557076) (lf 17114325179))) (node (node (lf 10404368998033204142098) (lf 14832853147) (lf 3178861) (lf 10404368998033204142098)) (node (lf 10773348923201055662114) (lf 1925227) (lf 8265006128515753967656) (lf 10773348923201055662114)) (node (lf 1482931) (lf 8121131061) (lf 15839158380) (lf 1482931)) (node (lf 1459221260487139394) (lf 70926621089889) (lf 127553684439066) (lf 1459221260487139394))) (node (node (lf 51129237069845) (lf 9298167940976408625308) (lf 3359103) (lf 51129237069845)) (node (lf 1342130966965354530) (lf 139104127590573) (lf 7822230230848925761582) (lf 1342130966965354530)) (node (lf 9076653869361316282518) (lf 141303956185273) (lf 557068) (lf 9076653869361316282518)) (node (lf 1925325) (lf 9482761497348356702400) (lf 130852622024736) (lf 1925325)))) (node (node (node (lf 1171471) (lf 14698602707) (lf 3326245) (lf 13288128580)) (node (lf 52228882915343) (lf 15504023779) (lf 7822203199355556839452) (lf 52228882915343)) (node (lf 7315234829) (lf 62129722695729) (lf 9372026976508780085344) (lf 7315234829)) (node (lf 4362510365) (lf 139104664527069) (lf 129751902421006) (lf 4362510365))) (node (node (lf 10182981059645553156114) (lf 794709) (lf 3162443) (lf 140752253354076)) (node (lf 123705863954585) (lf 128108608413863) (lf 8486285992607378423848) (lf 123705863954585)) (node (lf 1071961176731410574) (lf 2056437) (lf 2023460) (lf 1071961176731410574)) (node (lf 4362477601) (lf 70927023841401) (lf 15570108436) (lf 4362477601))) (node (node (lf 120407194837147) (lf 12839366271999406669852) (lf 3162479) (lf 120407194837147)) (node (lf 126455515512999) (lf 909419) (lf 9298275998224501112872) (lf 126455515512999)) (node (lf 134152768102578) (lf 16443547829) (lf 84664140333068) (lf 134152768102578)) (node (lf 15436726471) (lf 141304358969537) (lf 10737713184) (lf 15436726471))) (node (node (lf 18143888187405) (lf 123710025162911) (lf 6641584554839210524696) (lf 18143888187405)) (node (lf 3288702989) (lf 8855504637150434525356) (lf 9372026949020989390894) (lf 3288702989)) (node (lf 12953526425) (lf 1153058410315186360) (lf 15570108428) (lf 12953526425)) (node (lf 128657491869900) (lf 3178765) (lf 13288128548) (lf 128657491869900)))) (node (node (node (lf 11678236815) (lf 6241820693) (lf 3309867) (lf 15838576708)) (node (lf 88521357582479) (lf 59930430971941) (lf 8855301932278463594524) (lf 88521357582479)) (node (lf 3288719375) (lf 141303419363561) (lf 9372063014101892137072) (lf 3288719375)) (node (lf 11658900736126092673052) (lf 1153060609204256988) (lf 10334978068) (lf 11658900736126092673052))) (node (node (lf 14429708439) (lf 1794139) (lf 3342667) (lf 140752387571806)) (node (lf 123708011454617) (lf 1908841) (lf 8264952085320225423400) (lf 123708011454617)) (node (lf 7583703081) (lf 2023603) (lf 557107) (lf 7583703081)) (node (lf 106115288670369) (lf 70927023808609) (lf 87971265249306) (lf 106115288670369))) (node (node (lf 981886983952629915) (lf 139103322218709) (lf 3309935) (lf 981886983952629915)) (node (lf 15637749927) (lf 1126030764565946594) (lf 9150368781461153497132) (lf 15637749927)) (node (lf 1515687) (lf 2040055) (lf 10334978060) (lf 1515687)) (node (lf 7047012421) (lf 141304224686305) (lf 10737975328) (lf 7047012421))) (node (node (lf 6241394717) (lf 6510338141) (lf 6862945485923151052828) (lf 6241394717)) (node (lf 7315234853) (lf 110621361578709332567638062) (lf 9372026952319524274228) (lf 7315234853)) (node (lf 1531963) (lf 16980599003) (lf 9529622542) (lf 1531963)) (node (lf 6375989319) (lf 3326221) (lf 15838576676) (lf 6375989319))))) (node (node (node (node (lf 286727) (lf 14966972615) (lf 3162395) (lf 108863462883376)) (node (lf 121506840682651) (lf 8657838173) (lf 7084324429206577840156) (lf 121506840682651)) (node (lf 26941055082509) (lf 62129856946281) (lf 9298239982621621616704) (lf 26941055082509)) (node (lf 1126004372998078618) (lf 16846119099) (lf 96766553096206) (lf 1126004372998078618))) (node (node (lf 3288457229) (lf 16376307922) (lf 3350935) (lf 127556637229126)) (node (lf 122606218043535) (lf 134155989721314) (lf 9372026939125384740892) (lf 122606218043535)) (node (lf 131403519221927) (lf 141303419347121) (lf 12013649934) (lf 131403519221927)) (node (lf 17114341567) (lf 141304358887647) (lf 96761587040276) (lf 17114341567))) (node (node (lf 101165808427158) (lf 14967087323) (lf 3162463) (lf 101165808427158)) (node (lf 55528357437477) (lf 1080992019110461608) (lf 9150422822457658785832) (lf 55528357437477)) (node (lf 1080961229026328744) (lf 1859763) (lf 16577511494) (lf 1080961229026328744)) (node (lf 1153027620231119008) (lf 70926889590897) (lf 108861986488346) (lf 1153027620231119008))) (node (node (lf 2214830107) (lf 9298167940976811344028) (lf 3187075) (lf 2214830107)) (node (lf 1342104577880981538) (lf 13429788191944845590572) (lf 7084387488397454164012) (lf 1342104577880981538)) (node (lf 1564839) (lf 8658034793) (lf 294924) (lf 1564839)) (node (lf 1486246157188972610) (lf 9482770506747171700960) (lf 122056528871456) (lf 1486246157188972610)))) (node (node (node (lf 4764852231) (lf 14966972559) (lf 3277089) (lf 129754184122416)) (node (lf 14765260957) (lf 140752589668572) (lf 8855211860285916020764) (lf 14765260957)) (node (lf 59926672416781) (lf 62129856913457) (lf 9372081002112122585152) (lf 59926672416781)) (node (lf 3959857181) (lf 141304224768237) (lf 120955809267726) (lf 3959857181))) (node (node (lf 5570207763) (lf 1108007568553951382) (lf 3342661) (lf 122060555403356)) (node (lf 106113677910173) (lf 128108608643271) (lf 6420241649148895789096) (lf 106113677910173)) (node (lf 131404458745999) (lf 1153054011731804336) (lf 12013797408) (lf 131404458745999)) (node (lf 12819226783) (lf 9445881518900173848766) (lf 13288128532) (lf 12819226783))) (node (node (lf 10404369013426501156891) (lf 14967070875) (lf 3244397) (lf 10404369013426501156891)) (node (lf 10773348927599370608674) (lf 7449976939) (lf 9150449844055423057960) (lf 10773348927599370608674)) (node (lf 1532083) (lf 16980582645) (lf 15973376110) (lf 1532083)) (node (lf 1630279) (lf 70926621089857) (lf 129752707727386) (lf 1630279))) (node (node (lf 1946378253) (lf 69825498701911) (lf 3383707) (lf 1946378253)) (node (lf 1417261) (lf 130307497500845) (lf 8855301942174068244526) (lf 1417261)) (node (lf 8120639541) (lf 9445854497302812360888) (lf 13288128524) (lf 8120639541)) (node (lf 1794255) (lf 3227907) (lf 8707908125872637149216) (lf 1794255)))) (node (node (node (lf 3154370575) (lf 119861130461395) (lf 3162411) (lf 14764703812)) (node (lf 88521357615247) (lf 1876069) (lf 7822230220953321111580) (lf 88521357615247)) (node (lf 1441965) (lf 70926084186161) (lf 9372063005305799114848) (lf 1441965)) (node (lf 8389140533) (lf 1153060609606975724) (lf 130851414065166) (lf 8389140533))) (node (node (lf 10182981059645553180693) (lf 8120967253) (lf 3195211) (lf 127558247841886)) (node (lf 106113677893785) (lf 131407143526599) (lf 9150368779262130241576) (lf 106113677893785)) (node (lf 1071961176664227982) (lf 2007267) (lf 98418102403120) (lf 1071961176664227982)) (node (lf 8657575985) (lf 70927023841393) (lf 15838576660) (lf 8657575985))) (node (node (lf 120409073901723) (lf 12839492374438441861148) (lf 3211631) (lf 120409073901723)) (node (lf 1384489) (lf 16040960235) (lf 9372080988917983051816) (lf 1384489)) (node (lf 16376045746) (lf 16443416757) (lf 163852) (lf 16376045746)) (node (lf 15436792007) (lf 141304358904001) (lf 792721499911225376) (lf 15436792007))) (node (node (lf 2214830101) (lf 122610245099679) (lf 6862945483724127797272) (lf 2214830101)) (node (lf 7315267629) (lf 9298240007368015970476) (lf 8265096207105371308084) (lf 7315267629)) (node (lf 16711688377) (lf 8523833403) (lf 15838576652) (lf 16711688377)) (node (lf 15906611405) (lf 3244301) (lf 14764703780) (lf 15906611405)))) (node (node (node (lf 13825720463) (lf 5704818709) (lf 3326251) (lf 15972810820)) (node (lf 105014166282383) (lf 57731139018789) (lf 8855392004271011168284) (lf 105014166282383)) (node (lf 7449485359) (lf 132507192074417) (lf 9372081028500401651824) (lf 7449485359)) (node (lf 8523341883) (lf 2089087) (lf 87965493886996) (lf 8523341883))) (node (node (lf 1253401) (lf 6376104027) (lf 3244381) (lf 129757942218856)) (node (lf 1008894837821505688) (lf 66527500755045) (lf 9150395800859894513704) (lf 1008894837821505688)) (node (lf 7583834161) (lf 2056419) (lf 1466436) (lf 7583834161)) (node (lf 141300197695649) (lf 70927023808577) (lf 8117288053041151606810) (lf 141300197695649))) (node (node (lf 119859250954395) (lf 139103053717661) (lf 3342703) (lf 119859250954395)) (node (lf 12416589993) (lf 1941613) (lf 9371729710346070769708) (lf 12416589993)) (node (lf 1515671) (lf 2089207) (lf 990876586591076364) (lf 1515671)) (node (lf 860231) (lf 141304224686273) (lf 1044923081460056096) (lf 860231))) (node (node (lf 1946329101) (lf 70925010329693) (lf 7084306414808068325404) (lf 1946329101)) (node (lf 368653) (lf 132507192058031) (lf 8855446067257749012544) (lf 368653)) (node (lf 483355) (lf 16980598971) (lf 84671925010446) (lf 483355)) (node (lf 7449731143) (lf 3162383) (lf 15972810788) (lf 7449731143))))) (node (node (node (node (lf 286739) (lf 16040714439) (lf 3244315) (lf 120958090969136)) (node (lf 10738704538) (lf 123710025212065) (lf 7822194192156302082076) (lf 10738704538)) (node (lf 59926672416805) (lf 70926084202605) (lf 9372026958916594040896) (lf 59926672416805)) (node (lf 4362559541) (lf 70926889492573) (lf 8560081961807954444302) (lf 4362559541))) (node (node (lf 3288604687) (lf 16376365269) (lf 3178821) (lf 129755660517446)) (node (lf 8191210140627843104918) (lf 1892455) (lf 9298275991627431346204) (lf 8191210140627843104918)) (node (lf 105015240155279) (lf 141303419314353) (lf 1466388) (lf 105015240155279)) (node (lf 12819325103) (lf 141304358756543) (lf 11811553300) (lf 12819325103))) (node (node (lf 50031738724379) (lf 14832853203) (lf 3277151) (lf 50031738724379)) (node (lf 55528894308389) (lf 1117024664621465768) (lf 9297996775047603634216) (lf 55528894308389)) (node (lf 1080969475564880040) (lf 1728691) (lf 14899634270) (lf 1080969475564880040)) (node (lf 565315) (lf 70926889590849) (lf 120956614574106) (lf 565315))) (node (node (lf 15944730714125) (lf 9298167940976811278492) (lf 3219847) (lf 15944730714125)) (node (lf 1342130966160048162) (lf 130307900350637) (lf 9297996777246626889772) (lf 1342130966160048162)) (node (lf 1564823) (lf 113643749955258445950943288) (lf 129749620129804) (lf 1564823)) (node (lf 1695949) (lf 9482770506746634698944) (lf 127554087092256) (lf 1695949)))) (node (node (node (lf 1376408) (lf 16040714383) (lf 3227941) (lf 130853695766576)) (node (lf 1302559) (lf 140752589668512) (lf 9297933718055750565916) (lf 1302559)) (node (lf 3020201997) (lf 70926084202545) (lf 8855446078252865290324) (lf 3020201997)) (node (lf 8389091381) (lf 141304224719085) (lf 122055320911886) (lf 8389091381))) (node (node (lf 10182836931263069331474) (lf 1108003719927611542) (lf 3162439) (lf 127558113624156)) (node (lf 123705863954589) (lf 131407277777095) (lf 7084333443002902364200) (lf 123705863954589)) (node (lf 1071961176731410598) (lf 1153054011597586608) (lf 98418102239268) (lf 1071961176731410598)) (node (lf 17114325167) (lf 9408965512754617893054) (lf 14764703764) (lf 17114325167))) (node (node (lf 10404369013426366930962) (lf 1810525) (lf 3309933) (lf 10404369013426366930962)) (node (lf 15503532199) (lf 893035) (lf 9298023796645367906344) (lf 15503532199)) (node (lf 3557072917) (lf 16712114389) (lf 17181335680) (lf 3557072917)) (node (lf 98531217821735768159698950) (lf 70926620958785) (lf 130852219371546) (lf 98531217821735768159698950))) (node (node (lf 51129237069837) (lf 69825498701855) (lf 7822122132363240767512) (lf 51129237069837)) (node (lf 3288703013) (lf 9298240007368016167116) (lf 8855392014166615818286) (lf 3288703013)) (node (lf 12416622761) (lf 1153058410315284664) (lf 14764703756) (lf 12416622761)) (node (lf 1925327) (lf 3293443) (lf 11811553316) (lf 1925327)))) (node (node (node (lf 9961593105864873598982) (lf 1744981) (lf 3195179) (lf 14898937924)) (node (lf 105014166282395) (lf 59930162520101) (lf 9371756723147742019612) (lf 105014166282395)) (node (lf 1933485) (lf 132507192107241) (lf 9372026978707803340900) (lf 1933485)) (node (lf 8389042205) (lf 1153060609606910172) (lf 140747018862606) (lf 8389042205))) (node (node (lf 10671562903) (lf 8120868889) (lf 3260747) (lf 129757271130206)) (node (lf 123705863938201) (lf 9076870068535266394278) (lf 6862999535715749363752) (lf 123705863938201)) (node (lf 1450033) (lf 2007251) (lf 12013928496) (lf 1450033)) (node (lf 106115691323553) (lf 70927023841345) (lf 15972810772) (lf 106115691323553))) (node (node (lf 102265185861787) (lf 12839492372788973043740) (lf 3260783) (lf 102265185861787)) (node (lf 57727649128485) (lf 15906726115) (lf 6862972516317008347180) (lf 57727649128485)) (node (lf 1515699) (lf 991351) (lf 120952453234700) (lf 1515699)) (node (lf 126458200178887) (lf 141304224751857) (lf 96767761055776) (lf 126458200178887))) (node (node (lf 51129505521685) (lf 8265145767599913156766) (lf 6346436651858344083484) (lf 51129505521685)) (node (lf 368677) (lf 9298240007367613317292) (lf 9371900851529957670964) (lf 368677)) (node (lf 16711622825) (lf 17114833147) (lf 15972810764) (lf 16711622825)) (node (lf 15839494349) (lf 3260685) (lf 14898937892) (lf 15839494349)))) (node (node (node (lf 13825851535) (lf 7852433429) (lf 3309873) (lf 17180917828)) (node (lf 122606352326799) (lf 59930162274341) (lf 8855446047466539712540) (lf 122606352326799)) (node (lf 61026184060943) (lf 141303419363505) (lf 9372081032898448162936) (lf 61026184060943)) (node (lf 12953575611) (lf 70927023726687) (lf 10737680404) (lf 12953575611))) (node (node (lf 2214797333) (lf 6241869851) (lf 3277149) (lf 130857453863016)) (node (lf 1008911880453079196) (lf 7047274597) (lf 9297969753449839362088) (lf 1008911880453079196)) (node (lf 91882494649641645491191848) (lf 2056403) (lf 974916) (lf 91882494649641645491191848)) (node (lf 141300197630113) (lf 70927023743073) (lf 10335059994) (lf 141300197630113))) (node (node (lf 119859250970779) (lf 139103053652125) (lf 3391859) (lf 119859250970779)) (node (lf 128105521225897) (lf 68726792478821) (lf 6862999537914772619308) (lf 128105521225897)) (node (lf 1564851) (lf 2023655) (lf 10737680396) (lf 1564851)) (node (lf 860229) (lf 141303956250817) (lf 1062937480237973536) (lf 860229))) (node (node (lf 51129237020685) (lf 53332690051105) (lf 9297915703657241051164) (lf 51129237020685)) (node (lf 892973) (lf 9372026984762366017742) (lf 9150593972437638709312) (lf 892973)) (node (lf 138001528610971) (lf 17114816747) (lf 87970459942926) (lf 138001528610971)) (node (lf 7449862223) (lf 3227925) (lf 17180917796) (lf 7449862223))))) (node (node (node (node (lf 548883) (lf 13893165199) (lf 3277083) (lf 122057602613296)) (node (lf 120957017759898) (lf 141302345490593) (lf 7895981168451274506268) (lf 120957017759898)) (node (lf 3288702989) (lf 62129856946225) (lf 9298276011418640646208) (lf 3288702989)) (node (lf 4362559517) (lf 8658067565) (lf 9530015758) (lf 4362559517))) (node (node (lf 3288604685) (lf 122609976631495) (lf 3227973) (lf 130855172161606)) (node (lf 1318945) (lf 61029942616135) (lf 9372080982320913285148) (lf 1318945)) (node (lf 131404458762415) (lf 1085498367919587504) (lf 2023444) (lf 131404458762415)) (node (lf 12819325087) (lf 9445881521099734106334) (lf 990888681219162132) (lf 12819325087))) (node (node (lf 10404224882845128286226) (lf 16846135515) (lf 3318163) (lf 10404224882845128286226)) (node (lf 10773132750418941878306) (lf 1117024664621449384) (lf 7822284270745919422504) (lf 10773132750418941878306)) (node (lf 1080969475564863656) (lf 9224480056518695862450) (lf 15570722920) (lf 1080969475564863656)) (node (lf 581699) (lf 70926889525313) (lf 122056126218266) (lf 581699))) (node (node (lf 1946378261) (lf 9298154428528259072156) (lf 3416479) (lf 1946378261)) (node (lf 1342130966965370924) (lf 132507057823917) (lf 9298023798844391161900) (lf 1342130966965370924)) (node (lf 1368215) (lf 141303956283625) (lf 11811553292) (lf 1368215)) (node (lf 1794253) (lf 9482770504547611443392) (lf 129753110380576) (lf 1794253)))) (node (node (node (lf 147337511141389) (lf 14430150867) (lf 3309861) (lf 140749300564016)) (node (lf 52229017165851) (lf 140752589652128) (lf 9371720694350722990108) (lf 52229017165851)) (node (lf 59926403915789) (lf 70926084186217) (lf 9150666047623862812768) (lf 59926403915789)) (node (lf 8389091357) (lf 141304224653533) (lf 127552879132686) (lf 8389091357))) (node (node (lf 10182981046451145187346) (lf 712789) (lf 3408201) (lf 130856648556636)) (node (lf 106113677910169) (lf 131407277777063) (lf 8412499016312405999656) (lf 106113677910169)) (node (lf 1071953480082833550) (lf 111830139851395718072385586) (lf 1466404) (lf 1071953480082833550)) (node (lf 1581121) (lf 2105473) (lf 14898937876) (lf 1581121))) (node (node (lf 102815008792731) (lf 68725718605853) (lf 3342701) (lf 102815008792731)) (node (lf 15503581351) (lf 8255299691) (lf 9298167911833444024360) (lf 15503581351)) (node (lf 12349513906) (lf 16980549813) (lf 9529573388) (lf 12349513906)) (node (lf 14362984647) (lf 70926084087873) (lf 140747824168986) (lf 14362984647))) (node (node (lf 6241361947) (lf 105785658228184424664121374) (lf 8855139800492854706200) (lf 6241361947)) (node (lf 401453) (lf 9298240007368016167084) (lf 9150611976940543574062) (lf 401453)) (node (lf 12416622745) (lf 1121531563521933496) (lf 14898937868) (lf 12416622745)) (node (lf 1925339) (lf 3318163) (lf 557092) (lf 1925339)))) (node (node (node (lf 113811198828687) (lf 6241820741) (lf 3244331) (lf 15570108484)) (node (lf 122606352326811) (lf 59930430971973) (lf 7822284264148849655836) (lf 122606352326811)) (node (lf 1433647) (lf 132507192107185) (lf 9298276037806919712880) (lf 1433647)) (node (lf 11658630516849915559964) (lf 1139548161054703836) (lf 84664811470868) (lf 11658630516849915559964))) (node (node (lf 14429659287) (lf 8120967193) (lf 3293515) (lf 130856782774366)) (node (lf 123708011454621) (lf 9076870067985174806694) (lf 7084360464600666636328) (lf 123708011454621)) (node (lf 3288719401) (lf 2007219) (lf 16577331248) (lf 3288719401)) (node (lf 141300197744801) (lf 70927023808625) (lf 17180917780) (lf 141300197744801))) (node (node (lf 119857371906203) (lf 12839492374438441811996) (lf 3285391) (lf 119857371906203)) (node (lf 11879653543) (lf 16846266603) (lf 8855220876281263800364) (lf 11879653543)) (node (lf 1564857) (lf 1040503) (lf 720660604922314764) (lf 1564857)) (node (lf 581701) (lf 141304224751809) (lf 8560081971703559094304) (lf 581701))) (node (node (lf 2214830093) (lf 9371954918371161129118) (lf 6641584557038233780252) (lf 2214830093)) (node (lf 3020201997) (lf 110620845065368920025317422) (lf 9371954894725486215220) (lf 3020201997)) (node (lf 16711622809) (lf 16980599019) (lf 17180917772) (lf 16711622809)) (node (lf 1695823) (lf 3293453) (lf 15570108452) (lf 1695823)))) (node (node (node (lf 113261375897743) (lf 51132995510293) (lf 3277117) (lf 120959567364166)) (node (lf 122608365609119) (lf 130307766132963) (lf 9150666010240467468316) (lf 122608365609119)) (node (lf 7449468943) (lf 141303419347177) (lf 1466380) (lf 7449468943)) (node (lf 12953575599) (lf 115457138711704186634616894) (lf 1044923081459761172) (lf 12953575599))) (node (node (lf 10805780631) (lf 8255168603) (lf 3293533) (lf 140753058660456)) (node (lf 1008911880453062808) (lf 8121032807) (lf 7084387486198430908456) (lf 1008911880453062808)) (node (lf 132504104607919) (lf 2056371) (lf 2023492) (lf 132504104607919)) (node (lf 869299194036617376) (lf 70927023743041) (lf 96767358402586) (lf 869299194036617376))) (node (node (lf 1286173) (lf 9298167940976811344076) (lf 3252619) (lf 1286173)) (node (lf 15637815465) (lf 13429734148749317144620) (lf 7084360466799689891884) (lf 15637815465)) (node (lf 1466535) (lf 2023639) (lf 990879885126008844) (lf 1466535)) (node (lf 180326886850628) (lf 141303956119745) (lf 108862389141536) (lf 180326886850628))) (node (node (lf 6241361941) (lf 8657838175) (lf 6641602571436743295004) (lf 6241361941)) (node (lf 7315234829) (lf 8855513644349823500462) (lf 9371954901322555981888) (lf 7315234829)) (node (lf 104466155454618) (lf 17114816699) (lf 8560009904213916385294) (lf 104466155454618)) (node (lf 6375989263) (lf 3277077) (lf 11811717168) (lf 6375989263))))))
set_option maxRecDepth 524288 in
private def p12387 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x136209864901ce038c0f0800500990d5e32280ca84db0dcc1368356883f107c1fa46b7859a191a04fc3a5013e09da0b3c16702591ad606086548d4f0b44353456582de053a28bc2f708b7106c22d44e787de1a3a272c3ef01d111160bd806f009905b60b6814e83df006c00e808d022e1112056c0ad06c9079e0f381ee833f067c09644e3807208aa26fc09306c9084e12582270425111e04e83648387081c0e7419982e2070a061c0c3018a0662116c22d088e08aa240c48109be11fc0c2848289bf12040c3818b09bd1386014804d0a2e003a240c48109ba064427140fd89c203f407d80f50ac903f607e84e18d6a139c270818509c91ad635a84e3031a137a35ac18903261372359c6af0a691ac6265800e8d5f147c0118522853f103c1fb800e848b0a7c12242b385660752356c5730b23182c01185908693008c2c342fd8c2a02442c3416b869205aa134c35d06b60bf2131c26303ce09a2137c39d04dd191e323800e8d57020c1cc42758496025c13a46a988321a021c1c23d07051a0610c865a88831024220437987e2003a17ac68100ad0bbe16680e885bb0b740e441e985de07a417a42fb85f6033c15a437784960162095c37706f207c200fc12b0136007a353c11b01cd0bc616982f284a708ec1294209848608240f841ef83de0bc2352c18100b91a8e10586a28d1b0e3c144826503de0bb2321c1bd028d1046208844e819303040644447840607421a8c351026110c622384308753041416586430ca10e060fd868c81470e04051801a86ff0a740e44355859a03920b5c16b06a90126014804883530dfc0d483a88d47028400d4651853a0a46165865081b303641484683848219f60fe83ec8703006c00e81ab0cf909f613e8682811f07c402d838103010126047824100911a8616880e48d3f00a401742ad840a0ab2123c2d3048d0ffe1ff83f48d3b03dc007469b871e0d2a34cc0910cc11a5e04e86958416006a349c28904c9108e10684228d230d440a9468f81ee118e16880c108c51a36168843286830ad41a0822a8d1707cc1768689872209140f8468787de1002342c20700390e361c68346899307cc1c782ec87470a8426441e38746078a341c23b04a1192e020864a8cb708ec32d440388060e0e01480690091060e1c181828d03025402d818105020cf4198822304cd0b7616e82548807100c228467f8182039232dc27904a1190e1f684488c83039420d843888cf04540a3446581be0512231c11f01c9117e11e804a88b301f400741bb849606ea228c21f0391073615281cc888f116417b444380520132211c12900390abe120866081a30abc068439f8596047417c42ad855a074206bc0d701b605a21b2c207003506ee10481ba839307140e4435586aa0d921abc357073d07360e381cc8503052c140441b8846106a208c42308211026211840888671194219432f88ce0cba210c44708410fae22f83ea87db118c1f6443788c6114221ac4630885078e21a81e2886710cc0f14431886e078a1f6c43103c500261f6800887d70fac004446b86b211aa112c3590449115e1ae865a874f0d6c1d343ad86b60eb21d4c35b07510dbe1ac836e86d70d641b543ab86b60eaa22ac35d0c850ad61ae82b4880f0d7c320422b86be08aa19cc339080d111617c826f08aa115c222466180ca00a4330800e848f08140f84245848e0912130c1e503d6098233ec12102d1116622384588ce30e7417c45bb836a049c0a2455f8cbe0b7a2abc0df001909161228346856f19c40fc81fb0c6d0a460708168834f0b1c1628291056d060e0a581a70305018e2ab807700c601e42ad45578abe020403785568abf157c03585ba8303052c0c0422d86be08b205dc0bd017605c40e0445d82f2039a197c45d065d19ee026800501d119e62a78677804e15f233ac165037d19ce01883fd88be0ff2201c40308c61092333c2430ccd19c631381fd0c4119be014802c86f715ac011858883770a1c0dd428186f60602054c2810151094e13d82528cdb104c224441f88ae107a1fcc42307f1102e22b840a8cd705ec073440782be0d0c15a43a388ae101a0ddc3a304ed06de0db81bb02d1191e32382e0883b111c20e46318cd618c413c86388cd709fc141862a8cd3003c32382de889b111c2264667850a099221cc43903c50db61ac836c86e30d641b8466582f616fa1a5c359069511ae0bb834a88d311ac23446638482024402446618092145e32483f089970fe4211842a89930a7c1a3437580fe156a0b1c35b06ea0e9a0a9c14902a505460918168826305240a8412f825e058c09843ff88ae0ffa1ccc24900ad053e0a4814e872b0e64198839488f711ec25b818b097d131e1af8037041e08aa0bfc14b02fd08ce26584c704661322288c4ff0a220f2c28943b58a02145c1da85188cbf112c213c45f084d19760b181c0844b05cc1b8417586b205d41b8422184420cd4112465b819e0a4415a465986221962209c4630825196614b82de887b0fd420cc45708790fbe1f784188caf0b4c0f8440f888e103a20ac46508291956168811b01c90d2e1a5836c8ca7035414d80c8885b118c2164651860e0b7a327c2cd05bd1936209846307e10fee23183fa8c9700fc0b4464988c6100a323c44d088e0fda322c3f3081b117c20640cd86ba03340b44643819e0ada320c0370455) (ReplayFast.packedGroup 6 0x48e0918126858b0d741ac82c4824f049c0b440cd86960db41a68266808b030417740038006104c34286f50006104c00c8093084607142ab80ff008a0b74057824d08ca033418082cb069e11241f882df001e116414e806d0b2d0b8e17186f48827000c0948117038a1a5c06e824f056e03fc022824d04760334165834f08720fc420d84590dd1100e1b2862887f7020403585c487f319f41bcc08106f10d562258528861f05dc0d342e3880e108c10386db0d0a06e40e881210672192a066c003084603fc06685fa85bb037434b824e808b000c34b80dd049e011416581d7038a16ac30f82970732100a127c1d70c41054623280af0031039e1c3824e817f11642658450800702fc00186eb01ae039c0ee863e81cf03fc073830f0b62109435c40e781fe039c00783f7089a193a073c1dd0db9000e001831b055a155c06f85bb007e01040eb85410a8605a40a880d0808b075c313401583ae18a2001c003086217ea001c1c5017e03fc16e8003059603fc05f8015008a0b7c1828463082e1bb42db404585c6112200ac2cb0b2a10ac182855e80070b2c2c085fd04020c1408f82df0892113c1fd8413086e0fb41fc835501ce19c4007800302f201142fa805f002a16f40468376886303fc2da84310d621ae216ec2cb01fe02fc14e85fd060a0b742d0442b8d7215e212ac41904a9109621583f90dba003a032c57b00ca15e218ec30505960b761c3807b0c8d093e1828270817f109405f810f01af07742fb40bf884a1bcc0ee80bf063a0c0437585f70c7a16c4165855f0d7102fe0ee81c50dd6093c0de80bf007e0f9c2fb85470b621ae421583f9001e0b7406b805f00ca02542e442dd8bee16c435c842907de06f42d940bf8dd6071405f824f850e0a242fb85b10c6618b4233821b03fe116403e82dd049d02fe0de80bf00be003c1f984270bee1ae42d846f583ba075c31146f3884a1bc60ee858e87cf0d641ad83e68dbb01ec2d846838c6606ec2e441518b7605422f3c2db0229119e1bf82170d7216b2066c62f0bce16d4066837e884b06f419280df05b6119a171c4130d1d093e2148425085611341f683f905c6093c00746598896100a312c1d70b11179e10b862e8b671b740a2444b82f601ac026837885bb07841fa841907e6109c16e42918522182c14886590bda043c2d286b9085210ac1f783f9001e01c403285d50b7e024c36e801885231964148844b0d2e075c3128365011a024c2d9429780ca1a0c1bc42918cb2042c2258697052e0a44106801b011a024c0eb81dd0bce0ab4377c5b10b920abc31945e78b56100c15786208523042c0eb869f0be2189c2d582910cbe1ae2218c07b0b690a5e2258697038a0a5c14e81d70be2179c2fa82070d0a0d940e885fb022e024c15282cb060e10c42de465180f6003a225c659004e112a2f3c5f7055a17c2225c5e70ba21b042f4865108961674376c4270d711b060ee85e5055a075c2ef4635873216fa02cc08300b117e604182490d81172e03e83850c8d16ce31a85b30bf2172c08182ae8dd70a7414b85f68dd319fc2d042cf8a5e14c406c423f859e08fc1f646e783ae180a201c1d70b8508f611e840288630904218469f840e0744067c685019e1a7a372c1d703ba15ac15685708dc70834353c093003511060bd86a680d301a422083828dc302341b24069847a087c03482508dbf046c16880c10c81026e10381d106ca0ac404d80990cdf0364325800c886710cc22943d7829a19ba017c02900ce00ba1d5c21b07ad09b6324826c8347068c1d542e187de1b743424183859a060a138c2cb05c1059e138828c82cb05940b346dd822e19fe16680f90cfd1b6e103835e81e703cc32746d983ae189236bc1d70a811b5616680c908220b8a368c0050061196632c866d83ae15aa0f1c105059a078a1d4c1c50751078e369866d0cfd012612081e3009109f603a821f04f9016612480588cb31b4432c46d3853a041416f46d1840e074415882ad0d3f0d9434f86848d9f07742b841d98ae207642b546598ac615cc2b8856701f2030416686590822194a17bc2f7086e1122366c21b0b411b2e10d85b480ef01dc03d859c8d9301dc04085e08d8f10f4007435f86ba0d7c0ea46c181260162223c06b02f61b040074407824a026c00c41b98072003206ec685024a04842238207007207440e7800d06ba101c1a2864a81b706e406e8146819b132c22c40398d0a04941b282070846037c06d81d1039e0ce401c80cc8d43030435046c583ca1b1234cc0f70bed1a3612083ec8cfb08ec168867c883f08f411d85c68147082c0514197801e107c0cb43998106024c1cc433b87ea1064030429f82060a7c3294331833a0a02151c33106760a8a338c1fd0ce113861208698888b0194270439f83e61a32159c307073d09b611e8444813f0a1c04f41a1834209b2102c2050565007e106801e8377025c0dd46c583da0bca361c2d101d11b061fb82d109c91afe124808304c91af605886aa8d77086c01841b581ee190204ac095036a02f2339c67307e5194608286508d73086c1bf469f835604b232dc6530c8b103420b443183fa10c2030c2170cb50126030804887af018434f4183838e08ec0fc83ec80a7014c0c1434f847619f2136c0af0331066e0cd826c82630d3c098437387ae05cc1a541ad83ba1862071c1ad0755)) (q (ReplayFast.packedGroup 6 0xed40a7c141029d050e0a883b50282050a0a8c3b7077e0ecc283414f878e14720a0c3cb077605020a1c3b70762140a0a0c3c50a3504fe0b083450455005e00b800e82630e3c349412b85460bb2094c0ed0dbd0496092812909fa0efc2894129877a0f3c284412587960f241db84fe824300740d5801a822b0d341b640fd8812106c33d40e7840e0742026c64906ba0132072c2d303e60822069c17b09b9032e00082908087052c02140c981e203dc29640a9832212d2051c0c1015d024e0f98246810b04a410682d3062e0bfa038c0fb001e111c1f8800504d9015e07d83f880ab0fa41f28369074a05a2028c69d087a095a01ac2a10489005e01a83f2800f03d40bd80068003000400b853e8003108c00b80010c35012e03e84590d520fd2000c001002e14ea021c093003607ac02e40018002005c2d440018002005c2f740018086000400b856905a21a5c06080f700f6003c1fb83ef01ca045c34280190c420234049804a8003076c000404f85a203040da40018002005c30b4043802e013c2b080f50085013e00b85ef01ee010a025c2af0b85010e00b80430bdd012616885170d41010e00b85690bb216a403880430d0a045c0284043802e0004308801703b6185a016c299009500ae039814d00590006000840700860b6c06f85570c96048408a80548003000400b85688003010c00b85ef000216a2003c0c10d85000600b85d9007a043c038800f07e60ff41f8842d002e14e429e80df063a053430e802d00660c940028001000e00a4015821d0072170414982950d4618540fe823f065e10bc15c822f03be07341614043802e010c30c80df0642155c203864b02420212021c0170c32005c2b4832101be005c2ec85ef0b5203dc038803d001e0fdc1fa83ef08161a8408b801d00320514105808d035e02a430a403980f605341ab800e806f03e40644017802e00dc2b14017802e00dc2a985730d72075c21482e10ad5005e01b80170072037c0ec401780860b8c00b4043802e0c840218121010a155a021c321002e101c01b8557058a147c3254017806e158c07a8016806b109c0e44017806e005c00e812100861b3a00bc037006a071421181f703d6081c105855d049e1bd42a985630aea028c16880c1022e005c32080490476156c0458056806b07cc21180350416090c00e8121008607c437a82d5056a074201ac423009e007400d812100861bd40dc81cf03a200d41a0404f83e600dc21181eb03da081c37a80df06420b14051800d022e04840d3804f071e0bb414985530ac615d406086a1082e1034057c14d0195028e06f832102860032047c5650019021600c80af0289016e1a8813103d1015600c80af0281010e06f8321058a0034211801b006a054402181cf061d014e069800c806f077401b404b821e0b2c1818668806f012c21180370dea1a1408b85b10bca17dc31e869900e20146007864d0d41013e0bb828d014500de06f800d0096015401b820706ca1a140e7811501f606ac01a804302e205bc0a38325009e022c0fa839500a60284139806300b5013e025803706ca081c0e7842301be003402a868501f6045401a804302e2051c192816f0356039c042804f00a2023c07e40e782ce00d4021816f02e2049405080e6824b08ac2638335067a0e4c131405b80b6039e0bf8480811f097409581f107260ccc16c405b88fe016c24182810326123201bc05501be003402580370032050c19281a1022a050201bc0550db2012c21181170242049407f8115006e023c03b800f07ee11341f7867f01cd028e235836d069a097a047c0df001a108c16281a7028e05dc1b9819900860f7c1b38035003607940f5825f04ca088c042833d0d4900de02a81150db203fc09280df001a012c045822103ea00dc192813f072a0a3c0a7815b02de028c00b80530d46018c24482310909014e08a80a5011e014c07e40a381160454051414f809600dc1928055072a04fc0458115024a037c006814f008600d4051c01b03d6015c0bf80fc806f012c0458055022a1b6407f81250242037c0068423058a069c0a381770332010c1ef83d102c200d401b80a30036093c0f5805700c6121c244826b091d015606f800d009601541038365039e054601a8321008605c40bb8147058e0b9417581f1042209cc115405580aa037c19082c5001a012c2118143024205440d380eb02ee010c34d80350d8a006a0a8c05503e6037c19082c5001a012c21181170242069c0bb80430d3600d400d81ed05da0a4c03b800f07ee0fcc1f7842703921b2c35086cc80ab03ec19080df001a012c02a81438032051401a80dd82e2010a02ac04b0116037c19082c5001a108c08b8121034e05dc0218035003607ac02b86588097000c02582e30aae0c840a8800300960b8c06f8321058a155c02080dd0286101c34b8423022e04840d3864b02960cdc19f834306da0eb422a81bd0586051c17483e5016202d402a8354828703ac001842300960b8c06f855701ba0c841628147028606f405781210036069c23586c48097037436c4013801e112c0bd83f707e2004c1f78649008f011c025800501d30784074435d8026117a1a7c00f06971934231415782b2055a177c0210bc9055e0ab813285bb0304223425381021b1c1c4825284df0e2412b412784020904048826e81cf0c942fd80e70bf9) (ReplayFast.packedGroup 6 0x95c10c85a8809b048c156816101f601340ee85f70c5a0304040869d07ee0fd42d883ef083201840318682809b17bc30980810d3a0fd420c804d037616a4340861482c315c40ee856880c301fc0304123803e048c0ae40b3829a01ec05941238246007c31181dd0c2105761bd86028277170430a8139855e16a2079c14d030a00e410883f281d307cc074401f803e072c0ed81ea81d3020c1194087818200e2031c17b01d2111200fc01f0002018a00fc01f010e031c35186e301e617542f685ff0ace18142d2860701ee116421e827c81e7007c04386e303ae0212063c1f3049203ca059c0c70061021e0e582670c4a06aa042c5d9004e15a2031c267048d007e00f8267062a0214052820d003a048408b811300c6021c05980e18b7e07642b340b381de122c09d8139090611d407081be814b19e42c14085803e02cc106808502c2057400d80e5014902ce13385830cee079a037c5ad0b8a0abc315401f84ce08fc037801f043e161a00fc06f01120c54169820d003e006c1348113013202cc10580fb046d082e110848b08ea121409c820a8167036416785290166149210fc54f0b0215ec2bc858b0d3a0534014821f0ce508fe13381d7047e161a0f3c51f010a153a004c0c102f603d40f38029001109ae0118562809b03ec30985ef0b820624040869d009a0fc2133c26703ae06d60da856884cf099c091c13501560c54068c0df0aae16ec162803f0082192c09180d0839b00940e64267802209960eb81aa84c7154c01185a484bb192c2ab425b821a1382128c1d70ad1091e0eb858682a707cc0a983530722099a122c07b00d6166211fc53b010908de077856680cf00a403380308067053403d80328467092417a4009801207842724231864a190a0f3c067005203040bd83eb080a110a042c20d05a60c54042826903cd02be22d8670800b0014057422f829a00ca116c11703b105b607a8462811f05b404741e7862a07cc07980350226079a08cc11903c5057e10f825081fb0ff401940c581fa0312042c2d30642083404282690552057a051c0f50145057e169820d03e6057c34540a1811a02841c185b884470e2c1c6421d829a158a108c3fd0da1082e10586010436169a105c2170432168a104c2090416008c2ec82910af9082e2ea82098042009c2c180cb0bfd056e0ad867483ef0dfc32f86d283eb0a442b441ef8d5a0a4430c4025804a008c2ae41cd8ace00842ea41c7823e046c2c1419b8bfe0a743054195839a163a0c9c367068d063e0778440818b071c062414f877e053a0c6c03d07550526108814880ab0f9c02a4039821a00e20a7c301029d01c60358070831703ec16e411182220c720acc1590cb906260bd85c0818f001406341878046165207cc0f90da9061603d869c82df0924049416b889210dc0b7415f806a03ca0aac131063e00d41cf415188a619c20a5c2cd01f20b7a024c0ed0091052613984e282670a9c024c11b009104b6107822c81a706640b182f2818b0b440fd84388167052c0a480f5029a034a055c53501560004291851f0a5e1a3c07b83ef07ee003c03d8524815714ec2a580ab03ba151a055c2ad0dad02a60a181510a15010e02180f50a5d010e02180010a3e148c05480b30a9102a605480ab0a46047c021815d03de057c099833702aa0c84191854706d615341b184d88153148c05583010086047c2978201009205740f7815f02660cdc0aa85e70a920c84191854706d602a2059c209008502ae0f7854a81530af415f84d905ce13ba021c6b303de152c05480ab01ce15040fd81c70a5e147c29a80270a561a5c02185450a52090409440ab85820ce2054c1ef015214d40ae854b0a4a057c096811b03de152c29d852f0182195420b840d0436030419b8345029202bc062822309d102a629a81ef0602152c0c98549059602ac059816b029605240c28187015106160a5814908ee061423c416b8a92017c323851e81670624055c1f5016602ac1ee83d5099902ae0fa819303de0c9c05982b9067e0cdc0a58149015611ec26683d9072e096c11940ab875e05740aa814b02920f4c1ed83e1037e134c26284bd09a2133c0c5816b08fa11840558469033612a2059c15d02aa07dc1ee83e1037e052c0a4818d096a12e425d818f08ee08dc0598470831b06340ca84c1098611e4059823708e507de0a58149096e063425f419383de152c0fa831f03ee151a0c4c14b029206240c984b483ef07bc18f8339066e057c0ae8155023604b425584b105ce12bc15d836f096507d60f7815f02ba05542a585350a9a04b408d81c1036612b20f7c1f70a9207bc0fa86b30a46147c104c0210a56000c29d41f5800207d20f7c1ef0d5d07de18b86b30a3e14d41068027003a14ac08b86a706a907d6148853283df032c29d41ed85221ab20efc56d03be17820f5c6f50c2d07960f28023004e15fa0f2c5d7004216120efc0270c09076607d844a837306e41e183b1094507361778570837b0d641ad83e28373128425283b7094d06d601085d880df0fec0da855100de15520dac06706e906be0ce8180835717fc0d3c3490ad106661be83a6821f0a7408740f3841a195a01bc037082203ca0c8c0f908c5043e08780168283050c1da81410a09050e1cd8142826307cc0984177838e0e020b7c201056505a607686b482cf07f40f741518282))) (q (q (ReplayFast.packedGroup 6 0xa4402686ac81a704bc27640bf843607da047c1dd0c590136026808f017d031e0118624817f0a440eb815c809b023c02685690c261844085818306f1023e026802b011e0a4405c85630a9e15b414e81ff04760ea42ba82ad0ae20c4406a80368173008c2c0829d0245023e2b481ab0412081c1b286a7011a04e42e040718ad602fc30f406b8c5a012c2d8406380f603ca027c0230b1500ae082810b0ac50016002802a809b1854148804e808f18cc0ee86148083044c0f4401f875e006c00f804d00c618dc0208607061a011c04185f90ade16bc0d481b300f612640ce81c102e605c40a180c7024a096424e40478ade171c00d86370c0e041c035800f07ee0fbc0c7401980d603ec0bd81d9001e045c1fb83f100320fbc324808d008d018e026801f00c6185426f824e80c701342e3856f0c56006c0388636809b023c031830d073a0ebc00d81b3026a046c02680e3017103362f780c58236014205cc50502b204d408d819f09e102d618681fd05a2046c06240b18162184418682d1023605dc0a840b1840e0c341ce80b880c701042b38041003e023c03185ff016202d2062c4330ce102e61688166816b180c1cc80fb05a216fc332824100d60312058c20703e607140fe82d101f602c41f883ed0d1a08e42df81f10bf20b5c0c081a50d0902c6007806b0c69018e00f80630002159a031c01f075e000407d806280d31b84034408f803e006c047861b0bf615d408081b3003603942da807b030a05341f9819707fa05e42fc85cd00521aea057c07d08b210f40af408f803e006c000860c8083000400fc01f0082013e2c68607004615ba026c4f1034613aa020c01f00820e740fe804d061a013c040c1c700a30b440da8168809f09ac2c0404d80820e7400f83af0ace17b402681f301ee006c089812f038e034c26d404d803e17b42b385ff038a01040fe86050476071c0274041803e006c06e860c80730b4408f80af02d9007e01c856f003615d41ce8569075e158c02881f30aa60534040815b043609fc1d78557011e010402684f709ea045405c801e8103158c2a9814d0ade006c2ba839d0ad20ebc2b880f505360c2428a869109f1013613f821b09ee096427a40098aa615a40e2800901d2156201cc01b00a207cc1d7812b0072020406f815b0aae023c01d8041028a0134122869d07e60ff405885c707ae16ba058c245073a049c2bc827f029a02d2026c3af0106092435580cd034202c40264127873a091434e83f1086a09fc09380b5029a16620a2c5b50123086c0c283ff006502062fa85810b4203ec27080e90b7900e6095803903ba18ca01cc12b010202442c7829b018200e42bc4091875e014400d812b010205141ce81f301ea053c08680910b62020c124814d00f6054c24a414f83fa0e740e54145803605060ee863c8103006c1d7805103e603d42fd85f50bee0e7418480808257006c1d786150b0e186c1ce812b04fe056c06f85ef0aae15942d4814d00f602d627b80b5092904ae30a801b0c360e7410085ef028206e207ac199074e058c095408186c61464112837102ea055c0a2405180a215a40e2856f003615d42b6823b0a9e03d42b14051875e053c30a862b0bea18c41c48081042e01420a7c3af029e06542f986310516023c2d68221029a086c27941cb861206e6168811f0d1e06d622d82f8832b03ec129414f8c26053c2f7401d810200720adc1a301c6119207ac20101820b4408f80f50c810396072862e829f0434129412588de127c11a849a809b0494026814f079a0f0428c414f809a049428283b90a01050e24f83b90945050630b83090c3504ce132815c81cb094c31b40c7818e127a06ec5750143008c2c9409d813a0282064c0ed061604ca063c361037102fe02585aa816b02d400640a98c1e024e0c3857680ff184c13d861480df056c06e406d80da15b403f855280db020403d85ac809b0494288850f077613ea00fc143015205040a783c30a11007621e869c803701b400d8027003a007c156804d000206fa036c01d003e0ab4367401d803615a4013804d000217fa00dc01d003e013407280c70002083400d8093011a147c06485290a8a0abc292401d809a000400e85d10bda158c2f986e30d2e16f42fa80f100da17ba00ec01f055a01340ca801d036a040c03785e50bc20a6c05f859c80df040c156820d0dc61a5c00d808d00de18b42e4863300db01b419d800e80df1a5c081806f02060a6c05f859900da030414f41b5841a15c42ae856d05361b8c00d8559011a08f42a9401d809a15a42ec820d0dc6007411685c0832b0ab4000860903ba17fa00fc01f009a0004301856b032a009c2ef4195841a1b8c00e822d0b85024e36d82ad0002083400d801d012605240f982d3040a075434482fb02260bc2052c1cd0149013602681cb055a06540ee804d0369079e10c80f2836b06d42c340538076014a0e5c04d003e16242b580210bbd06fe0ee86088377008c2c0416f8bda160c2b386070b4a096c2df41238b1602fc2bc40638c1e18141298606809b048c026816f055a039403186cf01f607742c780918c66172404886ee80c715a42e085a90c2a03ec17e82ae809b048c156804d00c3163c0ee8586809b048c02682ad02c201840ee85f70c5a18fc040821705060e2402840618bde184c30e808105060e2434e83f50832) (ReplayFast.packedGroup 6 0x37401181690cb6163a00ac0170602006c0dd80370b21002600b8009034e1a5c02b83010c2218540fc801500360c7c30d861d073a033200ac00900aa069a004c057002e0c0400a80090d2e0a4400d831f056e002e2b1856f0aea01342bb4009802a007400b83010a9e158c2b5800b023200242b9401580ae0164148801b002e0c7c180801503ae17c200ac697056e075c3108627023601441ce8014806f078c14e8137006d016602b801d002e0c0402c80dd0376018400f831f0126008c040818b073a15ec022858c80b30c0400d83190152008c356858103c60e1c14e813701f1015e37a81a70d2e184430b80550bde18540fc80c90036186a02ac01d0196038a014c6bd0019007e00b830101ba164401182cb01ca160200ec01f003a184c2b480550d2e01fc30a823b0052006c058861a8053005c2d483010c32042c0144055803a069a014c06300a9007600b801f075e00d40e2801d05221a5c00d80290ada15bc2ba823b016900a634b801b0086006418082b70052093a027c64d08b100a6014862f0be601361ce80c4805303c413d823b015e00a42da401d803a153c2b68017003e0c042b1804d0506085c00d8575023a15b40d98101071201b402c843f087610742108427027a030c0e4404d802e0ebc01a8329055a19b200ec04f003e008c2c08283042e007402c4035865a006c195401f803e15a430980350d2e01c430a4035834e007e00b8043006a007c1488019063e005200fc035003e15dc00b831f0ae60c6400b83010ada085c2ba82cb0099007e00b8035003e0c7c0c3403581aa00ae0358290803f1ab4065802b0171005e03480350036005c1d7801f0d2e015c306804500bd015e03485ed00d2159c01a8017003e181402b86970b06006c306808981ee0d3a034c035002e007c34b801b00d20c3409781c7022603bc26b4069806a005c00f801b0d2e037202cc06d04dd01161428083012e016405e80bb02fa06ba01ac0350bfe182c00b8045006a17b42d285ff0c16066c35c8429089a052a02ac07d070a11642e583f503c20952022c1dd060a182430682ad0dcd00d60f78055006a042c00b831300d2161c2d481110ca2186c1fb86e307de0112034c387019615e403d86b680ab005c1898109070e008c2b481dd0ae201542b782510ad60ab410181d10aea0a94100811d05960bdc13840558ad20c4c0ee857104a215ac156857504e20e740b5403583ea153a018c08f0c25005e00b8031006a0154307405f838e038202ac5ff050e14dc29a81d70c06080c0df81cf00aa074201ac031002e01a42bb803500be01b41218130806b005c0348577006200d40f98287071e1afc2ac8243003615d434b854f023a15a40eb856b0406027c097817f01de05ec08984d4806b005c0348577006215b400d85750d2e153c08e8569042e00d41108099011204bc248409984060a1c290851f0d2e092c04b821304ea027c13b8229074202642b880d90746074416382ab0325026600d85750a9e047418580d280d3005c34b8187002e00c414386970266080c1af80230a46161c0ee81d1039e163c02ac229044e0aac15881b704460152031c219042e16a2030c20103f6162202bc07d0b4900c601885670c1603fc2d285ff0ca20fcc213821b06fe17b2018c031008e15d42b982cb060e154c2b4821b009b07dc2b14047806a0ab40b0403584a215aa018c0170d2e1ab400b80230d2e00c434b85790b0e086c0878580806301ec2bc40298b5e16a42d081fd038a04a2007c103001d005e00b8567006a005c026851f0aee15bc2b48521008e055402f80830aa6156410d802900ae153a014c0290cc610141fe821d0061011e00d80470add015e00c866c808f15b42b4823b0aea07f40e281290ac500d600b816080331b6c04d4017809a015c00b860f0bfe181c01a860503e60a241c786bf003216fa01ac2790dce081c2d286a700d216fa00bc04d008e018401a8639002e185201ac04d00ae011c03080990c3a0a241c785a90a7e14ec0f985ef00820a4c01a825f042a018a04cc04d002e16dc1cc85cf01e20abc04681d70805005e14481f3071e1afc0de80410526041c1228017042a086c12f85250069018602b80610c2a18ac2d7824f040e0d94353808d0bea171c20f81030cc10186030861300e316a402581030bdd0186023805703ae018436d820706ca039c0e1812101320ac409f866e80c301c408185f0808f011c026805700360184050861d071e185c0ed8611017e1a12050c04d00d7006c34f86f480c3013402b806100d6185c309830b04f216a4110807d0432126c0ed850d015a1842035c06b0206035a035c1dd00d5018600d81410c35015e02680a900ae181c0308605051207cc1c786bf02dd01862f685a501ee012a02bc01b00c2015c14481f3071e06f435f80230b0e148c2c9858d0af607140aa805f0af2086c0838017052e0a4c16484c880af0284011858b0b0e16340e280568143006c05040618046018205fc0e708ae0102026c04d0bfe01342b385ed0b4a066c10d8062808b17bc2b4810b03120112026c0bf009a031c2c380e3041215a2071c569073200642e040c7802206ac05fc1ed0522038c063854f0ac6075c0ae82ad0aea0c1c16580bf04c5031e0118581018e0ab42c983070596039605f857881c70a4406ac6f100461b3a026c04d0c32)) (q (ReplayFast.packedGroup 5 0x1c00885e900221b042ec40118042001c2ba801100421b92008c0210ad1001e00380210029001e2b485630022005c10b824d000e004c2a98221007a01d400cc08b029a11b42b28492802b004400340138022029c003400b80fa079a003c00b0aba001c2f0859d003a1742005c0090032001c00985a10016008a009c019000e004c00e8007002a0064009800d0c25004e2f9807d01f6012c22c811f05a2004c2fa83f70b7a092c04b83ef08ba017200cc015000e00cc00b85530432158c06f80250ae601b4110814d005203ac231841707fa006401d855680530c8411880db028e016c2bb8493050600a2012c03f0aa500560038015008600c4012801d0b610096016801d0061008e036869c803b03dc027868e803301b411740158aa6158c2b8801d0ad1002e27383f6800f001c01580090049001e00a8007026a02ac00c80230b3a149c2d481d70b56002c0c58598801b037c006803b0121008e00c800700f6022200cc5a1002a001c09a80ab01be14c42e885ef0436075c00685f10076002c2de802f08020fbc01b4015800e005400481e5000e008c0ee85d2802b01140218007002a006401a85e48033043400c85b106960612016c1dd0b5100660418249026207cc0ee861d0612006401c8614802b001c024802d0bb6167c2f5821b002900b60ee85dd005a166a024c00303ba16a430c802d80f600b2022c043000e01142e486170b62061410d814d07e60ff4033404583ba062c2e040038c2e000c31d40438bee07742f7403781f6047c168866a802f00dc2a785630aa600f42b4821b00e6053400b816c807f15a435c842907de064201bc56d000f15740b0851f0a4200242ab8553007615a40eb821b0ad6002c2b18559000e00ba01ac1dd0bb100ce004855c805700242ea4029816e13ca00ec29b0039002e2ab803f01be020c014800b012a0ac412e401f80120292002c03d000900760b68645014500660418285012e0ddc33383310179001e3438006802f03f420b4009802e00242ff40178012159c2f685a501ee086c32883f707e6103c1fe80b300a600ca00ac07b021d002e0e881d3025a0982004c00b0ad2002c00480150d2e081c1b286a7011a03ec09d4015834e002e004801d002e006400a83010ac6153c06080ed023215cc00d85750402118c0248417054a10343298571063e0744101800a8033005c021869705221a1400c820706ca006c0f98165006a033c144838f03aa08ac0a4820f04bd005600480170086005400c802a802b007400b8015003e00dc18f80930376005c18080dd038e0b44011816907de10541fb8453001e19c42c6804500c900de07881bb0182) (q (ReplayFast.packedGroup 3 0x15dc1c7831f000615a40658001001215742a9804105260012006c30d0099000e00f80030b02000c2a78587000615e4048803b03ba155c2c7400b8006003c2a7800f0b1600442c385790b02002c14d800d0b1d004600f800f800200240ef8009001e159c0078011036201e40458553043200f4110846d00de125a008c55d001f003c2ea85a5007a08643648221003217b2007c107004e167422c804b07e2178c324809d0d29001e00783f707de05a2001c007000616d400380030022186c2fd81dd001215d4006863c8007006c0088009008e004c008800300220c6c09a80ab01a1004e0ee85a90bde06b414c80868023) (ReplayFast.packedGroup 2 0x30002001400d80cb0bfe002404240058006000400285ff03ae1a7c3014005800a000c000800900ee009c2f480070ba100162b1800b000615a42ba8001001215740b4841707fa00142b786a30ab206342a9400581da03042b48169082e1034329857107fa000c06581fd001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12387 : (runProg 5 (evenMask 217) (s12387,get4 s12387 0) p12387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h36 h38 h40 h44 h66 h68 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s12387 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u37 Z1974 37),Z3418,(R Z7646 u98 98)⟩,⟨(R u30 Z691 30),(R u44 Z2442 44),Z5090,(R u30 Z691 30)⟩,⟨(R u30 Z1106 30),Z2859,Z5747,(R u30 Z1106 30)⟩,⟨(R (R Z1495 u85 85) u94 94),(R u121 Z3149 121),(R (R (R Z7087 u40 40) u82 82) u104 104),(R (R Z1495 u85 85) u94 94)⟩⟩,⟨⟨(R u8 Z355 8),(R (R (R Z2165 u74 74) u98 98) u108 108),Z3603,(R (R Z7771 u40 40) u104 104)⟩,⟨Z765,Z2578,Z5188,Z765⟩,⟨Z1180,Z2898,(R (R (R Z6072 u40 40) u70 70) u104 104),Z1180⟩,⟨(R u91 Z1585 91),Z3240,(R (R (R (R Z7207 u40 40) u74 74) u82 82) u104 104),(R u91 Z1585 91)⟩⟩,⟨⟨(R u68 Z608 68),(R u37 Z2291 37),Z3749,(R u68 Z608 68)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2680,Z5356,(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1248 u72 72),(R u121 Z2942 121),(R (R Z6570 u40 40) u104 104),(R Z1248 u72 72)⟩,⟨(R Z1654 u94 94),Z3274,(R (R (R Z7354 u40 40) u98 98) u104 104),(R Z1654 u94 94)⟩⟩,⟨⟨Z672,Z2377,Z3858,Z672⟩,⟨(R u68 Z1035 68),(R Z2777 u38 38),Z5441,(R u68 Z1035 68)⟩,⟨(R u91 Z1385 91),Z3052,(R (R (R Z6949 u70 70) u82 82) u98 98),(R u91 Z1385 91)⟩,⟨(R u37 Z1885 37),Z3310,(R (R Z7462 u40 40) u104 104),(R u37 Z1885 37)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u101 Z1998 101),Z3449,(R (R Z7663 u40 40) u104 104)⟩,⟨(R (R (R Z722 u70 70) u74 74) u94 94),Z2477,Z5095,(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨(R u30 Z1110 30),Z2864,Z5751,(R u30 Z1110 30)⟩,⟨(R u30 Z1504 30),(R u30 Z3174 30),(R (R Z7137 u40 40) u104 104),(R u30 Z1504 30)⟩⟩,⟨⟨(R u1 Z411 1),Z2214,Z3639,(R (R Z7775 u40 40) u104 104)⟩,⟨Z800,Z2621,Z5206,Z800⟩,⟨Z1184,(R Z2909 u104 104),(R (R Z6262 u40 40) u104 104),Z1184⟩,⟨(R u91 Z1592 91),Z3259,(R (R (R (R Z7249 u40 40) u74 74) u98 98) u104 104),(R u91 Z1592 91)⟩⟩,⟨⟨(R Z640 u5 5),(R u101 Z2311 101),Z3810,(R Z640 u5 5)⟩,⟨(R Z906 u2 2),Z2700,Z5366,(R Z906 u2 2)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u57 Z2950 57),(R (R Z6618 u40 40) u104 104),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z1737 u2 2) u38 38),Z3281,(R (R Z7373 u40 40) u104 104),(R (R Z1737 u2 2) u38 38)⟩⟩,⟨⟨Z678,Z2381,Z3880,Z678⟩,⟨(R u21 (R Z1067 u5 5) 21),Z2797,Z5512,(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u91 Z1393 91),Z3096,(R (R (R (R Z6993 u40 40) u70 70) u98 98) u104 104),(R u91 Z1393 91)⟩,⟨(R u101 Z1892 101),Z3316,(R (R Z7466 u40 40) u104 104),(R u101 Z1892 101)⟩⟩⟩,⟨⟨⟨Z300,(R u121 Z2102 121),Z3496,(R (R (R Z7733 u40 40) u98 98) u104 104)⟩,⟨Z739,(R u121 Z2516 121),Z5106,Z739⟩,⟨(R u30 Z1115 30),Z2872,Z5849,(R u30 Z1115 30)⟩,⟨(R u30 Z1512 30),Z3201,(R (R Z7149 u40 40) u104 104),(R u30 Z1512 30)⟩⟩,⟨⟨(R Z484 u2 2),(R u44 (R u36 Z2234 36) 44),Z3661,(R (R Z7807 u40 40) u104 104)⟩,⟨Z810,Z2630,Z5335,Z810⟩,⟨(R Z1198 u85 85),(R u121 Z2931 121),(R (R (R Z6372 u40 40) u82 82) u104 104),(R Z1198 u85 85)⟩,⟨(R u30 Z1620 30),Z3265,(R (R (R Z7268 u40 40) u74 74) u104 104),(R u30 Z1620 30)⟩⟩,⟨⟨Z648,(R Z2351 u38 38),Z3818,Z648⟩,⟨(R (R Z985 u67 67) u81 81),(R u37 (R u21 Z2716 21) 37),Z5415,(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z1357 u74 74) u82 82),(R u121 Z2981 121),(R (R Z6901 u70 70) u74 74),(R (R Z1357 u74 74) u82 82)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z3297,(R (R (R Z7403 u40 40) u82 82) u104 104),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩⟩,⟨⟨Z682,Z2415,Z4939,Z682⟩,⟨(R u21 Z1098 21),Z2802,Z5583,(R u21 Z1098 21)⟩,⟨(R u91 Z1426 91),(R Z3103 u108 108),(R (R (R Z7012 u40 40) u70 70) u104 104),(R u91 Z1426 91)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3372,(R (R (R Z7531 u40 40) u82 82) u104 104),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R u44 Z2130 44),Z3524,(R (R (R Z7745 u40 40) u98 98) u104 104)⟩,⟨Z755,Z2554,Z5144,Z755⟩,⟨(R u21 Z1151 21),Z2890,Z5870,(R u21 Z1151 21)⟩,⟨(R u30 Z1526 30),(R Z3210 u94 94),(R (R (R Z7180 u40 40) u74 74) u104 104),(R u30 Z1526 30)⟩⟩,⟨⟨(R u91 Z557 91),Z2276,Z3670,(R (R Z7811 u40 40) u104 104)⟩,⟨Z822,Z2647,Z5345,Z822⟩,⟨(R u8 Z1220 8),(R u121 Z2938 121),(R (R (R Z6537 u40 40) u98 98) u104 104),(R u8 Z1220 8)⟩,⟨Z1649,Z3270,(R (R Z7299 u40 40) u104 104),Z1649⟩⟩,⟨⟨(R Z668 u69 69),Z2367,Z3824,(R Z668 u69 69)⟩,⟨(R u68 Z1025 68),(R Z2748 u85 85),Z5428,(R u68 Z1025 68)⟩,⟨(R u91 Z1380 91),(R u121 (R u91 Z3029 91) 121),(R (R (R Z6924 u40 40) u70 70) u104 104),(R u91 Z1380 91)⟩,⟨(R u36 Z1821 36),Z3304,(R (R (R Z7445 u40 40) u98 98) u104 104),(R u36 Z1821 36)⟩⟩,⟨⟨(R u30 Z687 30),(R u44 Z2436 44),Z5076,(R u30 Z687 30)⟩,⟨(R u21 Z1102 21),Z2830,Z5649,(R u21 Z1102 21)⟩,⟨Z1447,(R u121 Z3137 121),(R (R (R Z7045 u40 40) u74 74) u104 104),Z1447⟩,⟨(R u37 Z1969 37),Z3380,(R (R (R Z7543 u40 40) u82 82) u104 104),(R u37 Z1969 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u101 Z1995 101),Z3441,(R (R Z7652 u40 40) u104 104)⟩,⟨Z701,(R u44 Z2447 44),Z5091,Z701⟩,⟨Z1107,Z2860,Z5748,Z1107⟩,⟨(R Z1496 u94 94),(R u121 Z3150 121),(R (R Z7110 u40 40) u104 104),(R Z1496 u94 94)⟩⟩,⟨⟨(R u8 Z356 8),(R (R (R Z2167 u74 74) u98 98) u108 108),Z3613,(R (R Z7772 u40 40) u104 104)⟩,⟨Z768,(R (R Z2591 u82 82) u98 98),Z5189,Z768⟩,⟨Z1181,Z2900,(R (R Z6138 u40 40) u104 104),Z1181⟩,⟨(R u91 Z1586 91),Z3245,(R (R Z7228 u74 74) u98 98),(R u91 Z1586 91)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R u101 Z2304 101),Z3750,(R (R Z614 u74 74) u108 108)⟩,⟨Z896,(R Z2696 u100 100),Z5360,Z896⟩,⟨(R Z1250 u72 72),(R u121 Z2943 121),(R (R Z6572 u40 40) u104 104),(R Z1250 u72 72)⟩,⟨(R Z1655 u94 94),Z3275,(R (R Z7362 u40 40) u104 104),(R Z1655 u94 94)⟩⟩,⟨⟨(R u30 Z674 30),Z2378,Z3866,(R u30 Z674 30)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z2778 u38 38),Z5443,(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u91 Z1387 91),(R u44 Z3069 44),(R (R (R (R Z6951 u40 40) u70 70) u82 82) u104 104),(R u91 Z1387 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3311,(R (R Z7463 u40 40) u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u101 Z1999 101),Z3472,(R (R Z7664 u40 40) u104 104)⟩,⟨(R (R (R Z723 u70 70) u74 74) u94 94),(R (R Z2482 u104 104) u108 108),Z5098,(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨Z1111,Z2866,Z5752,Z1111⟩,⟨(R u30 Z1506 30),Z3186,(R (R Z7146 u40 40) u104 104),(R u30 Z1506 30)⟩⟩,⟨⟨(R u1 Z415 1),(R Z2219 u108 108),Z3641,(R (R Z7803 u40 40) u104 104)⟩,⟨Z806,Z2623,Z5313,Z806⟩,⟨Z1194,(R Z2910 u104 104),(R (R Z6318 u40 40) u104 104),Z1194⟩,⟨(R u91 Z1596 91),Z3262,(R (R (R Z7257 u40 40) u74 74) u104 104),(R u91 Z1596 91)⟩⟩,⟨⟨(R Z642 u5 5),(R u101 Z2317 101),Z3813,(R Z642 u5 5)⟩,⟨(R Z908 u2 2),(R u37 Z2703 37),Z5370,(R Z908 u2 2)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u121 Z2973 121),(R (R Z6622 u40 40) u104 104),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z1765,Z3282,(R (R Z7374 u40 40) u104 104),Z1765⟩⟩,⟨⟨(R u30 Z679 30),Z2388,Z3881,(R u30 Z679 30)⟩,⟨Z1095,Z2798,Z5538,Z1095⟩,⟨(R u27 Z1398 27),Z3100,(R (R (R Z7001 u40 40) u70 70) u104 104),(R u27 Z1398 27)⟩,⟨(R u101 Z1895 101),Z3321,Z7483,(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),(R (R Z2112 u73 73) u97 97),Z3517,(R (R (R Z7742 u40 40) u98 98) u104 104)⟩,⟨Z752,Z2541,Z5118,Z752⟩,⟨(R (R (R (R Z1142 u70 70) u82 82) u85 85) u94 94),Z2874,Z5851,(R (R (R (R Z1142 u70 70) u82 82) u85 85) u94 94)⟩,⟨(R u30 Z1513 30),(R Z3206 u94 94),(R (R Z7150 u40 40) u104 104),(R u30 Z1513 30)⟩⟩,⟨⟨(R Z485 u2 2),(R u44 Z2235 44),Z3663,(R (R Z7808 u40 40) u104 104)⟩,⟨Z815,Z2632,Z5337,Z815⟩,⟨(R Z1200 u85 85),(R u121 Z2932 121),(R Z6454 u98 98),(R Z1200 u85 85)⟩,⟨(R u30 Z1621 30),Z3266,(R (R (R Z7269 u40 40) u74 74) u104 104),(R u30 Z1621 30)⟩⟩,⟨⟨Z660,(R Z2353 u38 38),Z3820,Z660⟩,⟨Z989,(R u101 Z2729 101),Z5417,Z989⟩,⟨(R (R (R Z1358 u74 74) u82 82) u94 94),(R u121 Z2982 121),(R (R (R (R Z6909 u40 40) u70 70) u74 74) u104 104),(R (R (R Z1358 u74 74) u82 82) u94 94)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z3299,(R Z7424 u98 98),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩⟩,⟨⟨(R u30 Z683 30),Z2421,Z4940,(R u30 Z683 30)⟩,⟨(R u21 Z1099 21),Z2803,Z5618,(R u21 Z1099 21)⟩,⟨(R u91 Z1427 91),(R u57 Z3118 57),(R (R (R Z7013 u40 40) u70 70) u104 104),(R u91 Z1427 91)⟩,⟨(R u101 Z1939 101),Z3375,(R (R (R Z7540 u40 40) u82 82) u104 104),(R u101 Z1939 101)⟩⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),(R u44 Z2132 44),Z3525,(R (R (R Z7746 u40 40) u98 98) u104 104)⟩,⟨Z758,Z2557,Z5161,Z758⟩,⟨(R u21 Z1152 21),Z2892,Z5871,(R u21 Z1152 21)⟩,⟨(R u27 Z1566 27),Z3211,(R (R Z7192 u74 74) u98 98),(R u27 Z1566 27)⟩⟩,⟨⟨Z565,(R u37 Z2278 37),Z3745,(R (R Z7812 u40 40) u104 104)⟩,⟨(R Z825 u72 72),Z2649,Z5349,(R Z825 u72 72)⟩,⟨(R u8 Z1221 8),(R u121 Z2939 121),(R (R (R Z6538 u40 40) u98 98) u104 104),(R u8 Z1221 8)⟩,⟨Z1651,Z3271,Z7301,Z1651⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z2374,Z3825,(R (R Z669 u69 69) u73 73)⟩,⟨(R u68 Z1032 68),Z2753,Z5430,(R u68 Z1032 68)⟩,⟨(R u91 Z1381 91),(R u121 (R u91 Z3038 91) 121),(R Z6926 u70 70),(R u91 Z1381 91)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z3305,(R Z7449 u98 98),(R u44 (R u36 Z1826 36) 44)⟩⟩,⟨⟨(R u30 Z688 30),Z2438,Z5077,(R u30 Z688 30)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z2839,Z5734,(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u30 (R u21 Z1455 21) 30),(R u121 Z3138 121),(R (R Z7060 u40 40) u104 104),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R u37 Z1970 37),Z3382,(R (R (R Z7544 u40 40) u82 82) u104 104),(R u37 Z1970 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u101 Z1996 101),Z3445,(R (R Z7661 u40 40) u104 104)⟩,⟨(R (R (R Z718 u70 70) u74 74) u94 94),Z2465,Z5093,(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨Z1108,Z2861,Z5749,Z1108⟩,⟨(R u30 Z1501 30),Z3172,Z7114,(R u30 Z1501 30)⟩⟩,⟨⟨(R u8 Z361 8),(R (R (R Z2169 u74 74) u98 98) u108 108),Z3632,(R (R Z7773 u40 40) u104 104)⟩,⟨Z773,Z2594,Z5190,Z773⟩,⟨Z1182,Z2903,(R (R (R Z6202 u40 40) u74 74) u104 104),Z1182⟩,⟨(R u91 Z1590 91),Z3247,(R (R (R Z7230 u40 40) u74 74) u104 104),(R u91 Z1590 91)⟩⟩,⟨⟨Z628,(R u101 Z2307 101),Z3754,Z628⟩,⟨Z898,(R Z2698 u100 100),Z5361,Z898⟩,⟨(R Z1252 u72 72),(R u121 Z2944 121),(R (R Z6610 u40 40) u104 104),(R Z1252 u72 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3277,(R (R Z7371 u40 40) u104 104),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z676,Z2379,Z3868,Z676⟩,⟨(R u21 (R Z1065 u5 5) 21),Z2786,Z5452,(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u91 Z1388 91),Z3074,(R (R Z6956 u70 70) u82 82),(R u91 Z1388 91)⟩,⟨(R u101 Z1889 101),Z3314,(R (R Z7464 u40 40) u104 104),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u72 72) u100 100),(R u101 Z2000 101),Z3491,(R (R Z7665 u40 40) u104 104)⟩,⟨Z724,(R (R Z2486 u104 104) u108 108),Z5100,Z724⟩,⟨(R u30 Z1112 30),Z2868,Z5798,(R u30 Z1112 30)⟩,⟨(R u30 Z1507 30),Z3195,(R (R Z7147 u40 40) u104 104),(R u30 Z1507 30)⟩⟩,⟨⟨(R Z480 u2 2),(R Z2220 u108 108),Z3642,(R (R Z7804 u40 40) u104 104)⟩,⟨Z807,Z2626,Z5329,Z807⟩,⟨(R Z1196 u85 85),(R Z2911 u104 104),(R Z6354 u82 82),(R Z1196 u85 85)⟩,⟨(R u91 Z1597 91),Z3263,(R (R (R Z7266 u40 40) u74 74) u104 104),(R u91 Z1597 91)⟩⟩,⟨⟨(R Z643 u5 5),Z2329,Z3816,(R Z643 u5 5)⟩,⟨(R u91 Z971 91),(R u37 (R u21 Z2710 21) 37),Z5371,(R u91 Z971 91)⟩,⟨(R u30 Z1324 30),(R u121 Z2975 121),(R (R Z6626 u40 40) u104 104),(R u30 Z1324 30)⟩,⟨Z1791,Z3283,(R (R Z7375 u40 40) u104 104),Z1791⟩⟩,⟨⟨Z680,Z2392,Z4912,Z680⟩,⟨(R u21 Z1096 21),Z2800,Z5555,(R u21 Z1096 21)⟩,⟨(R u91 Z1422 91),(R Z3101 u108 108),(R (R (R Z7010 u40 40) u70 70) u104 104),(R u91 Z1422 91)⟩,⟨(R u101 Z1896 101),Z3325,(R (R (R Z7504 u40 40) u82 82) u104 104),(R u101 Z1896 101)⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z2117,Z3519,(R (R (R Z7743 u40 40) u98 98) u104 104)⟩,⟨Z753,Z2548,Z5126,Z753⟩,⟨(R (R (R (R Z1146 u70 70) u82 82) u85 85) u94 94),Z2886,Z5859,(R (R (R (R Z1146 u70 70) u82 82) u85 85) u94 94)⟩,⟨(R u30 Z1519 30),(R Z3208 u94 94),(R (R Z7151 u40 40) u104 104),(R u30 Z1519 30)⟩⟩,⟨⟨(R u91 Z544 91),(R u44 Z2239 44),Z3666,(R (R Z7809 u40 40) u104 104)⟩,⟨Z816,Z2642,Z5340,Z816⟩,⟨Z1201,(R u121 Z2933 121),(R (R Z6462 u40 40) u104 104),Z1201⟩,⟨Z1640,Z3268,(R (R (R Z7270 u40 40) u74 74) u104 104),Z1640⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z2354 u38 38),Z3822,(R (R Z665 u69 69) u73 73)⟩,⟨Z1002,(R u101 Z2732 101),Z5419,Z1002⟩,⟨(R u91 Z1378 91),(R u57 (R u27 Z3003 27) 57),(R (R Z6911 u70 70) u74 74),(R u91 Z1378 91)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3301,(R (R Z7426 u40 40) u104 104),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨Z684,Z2430,Z5073,Z684⟩,⟨(R u30 (R u21 Z1100 21) 30),Z2805,Z5624,(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u91 Z1429 91),(R u121 Z3132 121),(R (R (R Z7014 u40 40) u70 70) u104 104),(R u91 Z1429 91)⟩,⟨(R (R (R Z1957 u70 70) u98 98) u104 104),Z3376,(R (R (R Z7541 u40 40) u82 82) u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104)⟩⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),(R u44 Z2133 44),Z3550,(R (R (R Z7747 u40 40) u98 98) u104 104)⟩,⟨Z759,Z2560,Z5174,Z759⟩,⟨Z1158,Z2894,Z5872,Z1158⟩,⟨(R u91 Z1580 91),Z3219,(R (R (R Z7194 u40 40) u74 74) u104 104),(R u91 Z1580 91)⟩⟩,⟨⟨(R u44 Z578 44),(R u37 Z2285 37),Z3746,(R (R Z7813 u40 40) u104 104)⟩,⟨(R Z827 u72 72),(R u36 Z2650 36),Z5350,(R Z827 u72 72)⟩,⟨Z1223,(R u121 Z2940 121),(R (R (R Z6539 u40 40) u98 98) u104 104),Z1223⟩,⟨Z1652,Z3272,(R (R (R Z7312 u40 40) u82 82) u104 104),Z1652⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z2375,Z3835,(R (R Z670 u69 69) u73 73)⟩,⟨Z1033,Z2758,Z5431,Z1033⟩,⟨(R u91 Z1383 91),(R u121 (R u91 Z3040 91) 121),(R (R (R Z6938 u40 40) u70 70) u104 104),(R u91 Z1383 91)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z3308,(R Z7450 u98 98),(R u44 (R u36 Z1832 36) 44)⟩⟩,⟨⟨Z689,Z2439,Z5086,Z689⟩,⟨(R u30 (R u21 Z1104 21) 30),Z2853,Z5735,(R u30 (R u21 Z1104 21) 30)⟩,⟨Z1489,(R u121 Z3142 121),(R (R Z7074 u40 40) u104 104),Z1489⟩,⟨(R u37 Z1972 37),Z3415,(R (R (R Z7545 u40 40) u82 82) u104 104),(R u37 Z1972 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u101 Z1997 101),Z3446,(R (R Z7662 u40 40) u104 104)⟩,⟨(R (R Z721 u70 70) u94 94),Z2471,Z5094,(R (R Z721 u70 70) u94 94)⟩,⟨(R u30 Z1109 30),Z2863,Z5750,(R u30 Z1109 30)⟩,⟨(R u30 Z1503 30),(R u30 Z3173 30),(R (R (R Z7129 u40 40) u98 98) u104 104),(R u30 Z1503 30)⟩⟩,⟨⟨(R u8 Z367 8),Z2207,Z3635,(R (R Z7774 u40 40) u104 104)⟩,⟨Z777,Z2600,Z5192,Z777⟩,⟨Z1183,(R Z2908 u104 104),(R (R (R Z6204 u40 40) u74 74) u104 104),Z1183⟩,⟨(R u91 Z1591 91),Z3258,(R Z7232 u74 74),(R u91 Z1591 91)⟩⟩,⟨⟨(R Z639 u5 5),(R u101 Z2310 101),Z3756,(R Z639 u5 5)⟩,⟨(R Z904 u2 2),(R Z2699 u100 100),Z5364,(R Z904 u2 2)⟩,⟨(R Z1253 u72 72),(R u121 Z2945 121),(R (R Z6614 u40 40) u104 104),(R Z1253 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3279,(R (R Z7372 u40 40) u104 104),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u30 Z677 30),Z2380,Z3875,(R u30 Z677 30)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z2792,Z5462,(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u91 Z1390 91),Z3089,(R (R (R Z6974 u40 40) u70 70) u104 104),(R u91 Z1390 91)⟩,⟨(R u101 Z1891 101),Z3315,(R (R Z7465 u40 40) u104 104),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),(R u121 Z2093 121),Z3495,(R (R Z7666 u40 40) u104 104)⟩,⟨Z728,(R (R Z2487 u104 104) u108 108),Z5101,Z728⟩,⟨Z1114,Z2870,Z5847,Z1114⟩,⟨(R u30 Z1510 30),Z3198,(R (R Z7148 u40 40) u104 104),(R u30 Z1510 30)⟩⟩,⟨⟨(R Z481 u2 2),(R u44 (R u36 Z2225 36) 44),Z3653,(R (R Z7806 u40 40) u104 104)⟩,⟨Z809,Z2627,Z5334,Z809⟩,⟨(R Z1197 u85 85),(R u57 Z2929 57),(R (R (R Z6370 u40 40) u82 82) u104 104),(R Z1197 u85 85)⟩,⟨Z1606,Z3264,(R (R (R Z7267 u40 40) u74 74) u104 104),Z1606⟩⟩,⟨⟨Z647,Z2339,Z3817,Z647⟩,⟨(R u91 Z980 91),(R u37 Z2714 37),Z5401,(R u91 Z980 91)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u94 94),(R u121 Z2979 121),(R (R (R Z6893 u40 40) u70 70) u104 104),(R (R (R Z1354 u74 74) u82 82) u94 94)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z3284,(R (R Z7376 u40 40) u104 104),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩⟩,⟨⟨(R u30 Z681 30),Z2406,Z4917,(R u30 Z681 30)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z2801,Z5574,(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u91 Z1423 91),(R Z3102 u108 108),(R (R (R Z7011 u40 40) u70 70) u104 104),(R u91 Z1423 91)⟩,⟨(R u101 Z1901 101),Z3326,(R (R (R (R Z7523 u40 40) u82 82) u98 98) u104 104),(R u101 Z1901 101)⟩⟩⟩,⟨⟨⟨Z346,(R u44 Z2128 44),Z3521,(R (R (R Z7744 u40 40) u98 98) u104 104)⟩,⟨Z754,Z2553,Z5139,Z754⟩,⟨Z1148,Z2889,Z5869,Z1148⟩,⟨(R u30 Z1521 30),(R Z3209 u94 94),(R (R Z7174 u74 74) u82 82),(R u30 Z1521 30)⟩⟩,⟨⟨(R u91 Z548 91),(R u44 Z2242 44),Z3668,(R (R Z7810 u40 40) u104 104)⟩,⟨Z819,Z2646,Z5341,Z819⟩,⟨(R u8 Z1207 8),(R u121 Z2934 121),(R (R Z6464 u40 40) u104 104),(R u8 Z1207 8)⟩,⟨Z1642,Z3269,(R (R (R Z7271 u40 40) u74 74) u104 104),Z1642⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z2355 u38 38),Z3823,(R (R Z666 u69 69) u73 73)⟩,⟨(R u68 Z1021 68),(R u101 Z2734 101),Z5427,(R u68 Z1021 68)⟩,⟨(R u91 Z1379 91),(R u57 (R u27 Z3012 27) 57),(R Z6917 u70 70),(R u91 Z1379 91)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z3303,Z7430,(R u44 (R u36 Z1820 36) 44)⟩⟩,⟨⟨(R u30 Z685 30),Z2432,Z5075,(R u30 Z685 30)⟩,⟨(R u21 Z1101 21),Z2829,Z5637,(R u21 Z1101 21)⟩,⟨(R u91 Z1430 91),(R u121 Z3136 121),(R (R (R Z7015 u40 40) u70 70) u104 104),(R u91 Z1430 91)⟩,⟨Z1958,Z3378,(R (R (R Z7542 u40 40) u82 82) u104 104),Z1958⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z2135,Z3602,(R (R Z7770 u40 40) u104 104)⟩,⟨Z760,Z2568,Z5187,Z760⟩,⟨(R u21 Z1164 21),Z2896,(R (R (R Z6070 u40 40) u70 70) u104 104),(R u21 Z1164 21)⟩,⟨(R u91 Z1584 91),Z3234,(R Z7198 u74 74),(R u91 Z1584 91)⟩⟩,⟨⟨(R u68 Z596 68),(R u37 Z2290 37),Z3747,(R (R Z7814 u40 40) u104 104)⟩,⟨(R Z829 u72 72),(R u36 Z2655 36),Z5352,(R Z829 u72 72)⟩,⟨Z1236,(R u121 Z2941 121),(R (R (R Z6540 u40 40) u98 98) u104 104),Z1236⟩,⟨(R Z1653 u94 94),Z3273,(R (R Z7335 u40 40) u104 104),(R Z1653 u94 94)⟩⟩,⟨⟨Z671,Z2376,Z3854,Z671⟩,⟨(R u68 Z1034 68),(R Z2776 u38 38),Z5432,(R u68 Z1034 68)⟩,⟨(R u91 Z1384 91),(R u121 (R u91 Z3041 91) 121),(R Z6940 u70 70),(R u91 Z1384 91)⟩,⟨(R (R u36 (R Z1841 u4 4) 36) u40 40),Z3309,(R (R Z7453 u40 40) u104 104),(R (R u36 (R Z1841 u4 4) 36) u40 40)⟩⟩,⟨⟨(R u30 Z690 30),(R u44 Z2441 44),Z5089,(R u30 Z690 30)⟩,⟨(R u21 Z1105 21),Z2855,Z5737,(R u21 Z1105 21)⟩,⟨(R (R Z1494 u85 85) u94 94),(R u121 Z3144 121),Z7078,(R (R Z1494 u85 85) u94 94)⟩,⟨(R u37 Z1973 37),Z3417,(R (R (R Z7644 u40 40) u98 98) u104 104),(R u37 Z1973 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12387 ok12387)
