import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s24655 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116999921246863400) (lf 57349) (lf 57349)) (node (lf 12416524425) (lf 9297969753449839362088) (lf 12416524425) (lf 12416524425)) (node (lf 14430134419) (lf 84671522357256) (lf 14430134419) (lf 14430134419)) (lf 68727329366109)) (node (node (lf 92919001391241) (lf 1135024766928781398) (lf 92919001391241) (lf 92919001391241)) (node (lf 1098981675520925874) (lf 8265006135112823734324) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9224371956933029675162) (lf 999876090472939532) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490077)) (node (node (lf 10268893331) (lf 1026919680751468596) (lf 10268893331) (lf 10268893331)) (node (lf 33539064438813) (lf 12013600776) (lf 33539064438813) (lf 33539064438813)) (node (lf 59930162520101) (lf 122058407919676) (lf 59930162520101) (lf 59930162520101)) (lf 3539285)) (node (node (lf 122608365592719) (lf 9150341751067296202780) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953551032) (lf 14764703795) (lf 12953551032) (lf 12953551032)) (lf 2056403) (lf 3309953))) (node (node (node (lf 1597575) (lf 1008913530592428078) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 9371954888128416448552) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269653364932) (lf 738665114269679624) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140204511772894)) (node (node (lf 95117487743109) (lf 1144040762276560998) (lf 95117487743109) (lf 95117487743109)) (node (lf 1564823) (lf 9298167921729048674362) (lf 1564823) (lf 1564823)) (node (lf 139103053766813) (lf 738668411462385678) (lf 139103053766813) (lf 139103053766813)) (lf 3309873)) (node (node (lf 1269787) (lf 138548129792072) (lf 1269787) (lf 1269787)) (node (lf 103916399665309) (lf 882803942651101196) (lf 103916399665309) (lf 103916399665309)) (node (lf 13208400242012121219110) (lf 14764834908) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3514795)) (node (node (lf 29140078370853) (lf 9150368772665060474908) (lf 29140078370853) (lf 29140078370853)) (node (lf 116561454579844) (lf 98417296932900) (lf 116561454579844) (lf 116561454579844)) (lf 16980582645) (lf 126456924602470))) (node (node (node (lf 9463472261) (lf 954870335869190202) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060967) (lf 1144008871808401452) (lf 61026184060967) (lf 61026184060967)) (node (lf 16711950551) (lf 9395634188) (lf 16711950551) (lf 16711950551)) (lf 3162371)) (node (node (lf 96217938927759) (lf 1008892088102420508) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639513) (lf 9371972915721065496640) (lf 8120639513) (lf 8120639513)) (node (lf 69825364418591) (lf 108861986488346) (lf 69825364418591) (lf 69825364418591)) (lf 3506491)) (node (node (lf 981886983818403986) (lf 7084252369413516525592) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9298023808194401697948) (lf 738668407637180430) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1925227) (lf 8117450188125295378468) (lf 1925227) (lf 1925227)) (lf 3342701)) (node (node (lf 125906229502117) (lf 1116978477548503068) (lf 125906229502117) (lf 125906229502117)) (node (lf 180324806475844) (lf 12013371440) (lf 180324806475844) (lf 180324806475844)) (lf 2089207) (lf 1144021517937393688))) (node (node (node (lf 13355786375) (lf 117660831105096) (lf 13355786375) (lf 13355786375)) (node (lf 434227) (lf 1008901980485648430) (lf 434227) (lf 434227)) (node (lf 8255152219) (lf 882782497342357516) (lf 8255152219) (lf 8255152219)) (lf 3326221)) (node (node (lf 14161207443) (lf 954857688666898476) (lf 14161207443) (lf 14161207443)) (node (lf 11585104750433446281242) (lf 8412724220483030745172) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1843297) (lf 120957285662756) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 121508719730829) (lf 9298167903037351002136) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819325103) (lf 1112496870435356698) (lf 12819325103) (lf 12819325103)) (node (lf 13503584176538450182222) (lf 120953527566384) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3408249)) (node (node (lf 11745419399) (lf 1144001175227007006) (lf 11745419399) (lf 11745419399)) (node (lf 7449862223) (lf 12013387884) (lf 7449862223) (lf 7449862223)) (lf 16980599019) (lf 954870333990141982)))) (node (node (node (node (lf 286727) (lf 878297596391964716) (lf 286727) (lf 286727)) (node (lf 15772016813) (lf 8265006128515753967656) (lf 15772016813) (lf 15772016813)) (node (lf 5704933445) (lf 103363220307976) (lf 5704933445) (lf 5704933445)) (lf 139105067049149)) (node (node (lf 756688309476966532) (lf 1117015865977405536) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 516135) (lf 9371810779537410097204) (lf 516135) (lf 516135)) (node (lf 68725718605909) (lf 84671925010446) (lf 68725718605909) (lf 68725718605909)) (lf 3227941)) (node (node (lf 10671546515) (lf 1026922979286351930) (lf 10671546515) (lf 10671546515)) (node (lf 35738221977629) (lf 98415417884680) (lf 35738221977629) (lf 35738221977629)) (node (lf 13134604257418382426148) (lf 108864805060676) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3490139)) (node (node (lf 999903581552459918) (lf 6641602571436743295004) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 680003) (lf 14899142750) (lf 680003) (lf 680003)) (lf 1728691) (lf 107212585435160))) (node (node (node (lf 873787397950718084) (lf 1144021519413788718) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 59926672416781) (lf 9372080988917983051816) (lf 59926672416781) (lf 59926672416781)) (node (lf 12618104422856248573974) (lf 8191237149027105013768) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 70927023841401)) (node (node (lf 85771571798148) (lf 756688309945958424) (lf 85771571798148) (lf 85771571798148)) (node (lf 2023575) (lf 1008911876090298432) (lf 2023575) (lf 2023575)) (node (lf 139103053717661) (lf 8117414147233648443406) (lf 139103053717661) (lf 139103053717661)) (lf 3473717)) (node (node (lf 50031738740763) (lf 1117015862554853472) (lf 50031738740763) (lf 50031738740763)) (node (lf 139100906021021) (lf 1112510063635562508) (lf 139100906021021) (lf 139100906021021)) (node (lf 15503777959) (lf 14899069022) (lf 15503777959) (lf 15503777959)) (lf 3457381)) (node (node (lf 55528894341157) (lf 9297969746852769595420) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 891811143516471332) (lf 56630151028807) (lf 56630151028807)) (lf 16980549861) (lf 878287699444989976))) (node (node (node (lf 13221601413) (lf 1135014320964337722) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594819598) (lf 9298167914032467279916) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101239449) (lf 120955675049996) (lf 15101239449) (lf 15101239449)) (lf 3326211)) (node (node (lf 927837190414786694) (lf 1144000076923781148) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16711622837) (lf 9372062987713613070400) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862871) (lf 10335666202) (lf 140202833862871) (lf 140202833862871)) (lf 3350935)) (node (node (lf 4093878299) (lf 8264925054926368129048) (lf 4093878299) (lf 4093878299)) (node (lf 4362592315) (lf 882803942785318926) (lf 4362592315) (lf 4362592315)) (node (lf 7449960547) (lf 891802894763343908) (lf 7449960547) (lf 7449960547)) (lf 3285391)) (node (node (lf 8412526037914533249156) (lf 9371909845535072895004) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876635) (lf 882808889044140092) (lf 876635) (lf 876635)) (lf 1693423836756623476) (lf 878300893853155356))) (node (node (node (lf 13355901063) (lf 136352529055816) (lf 13355901063) (lf 13355901063)) (node (lf 1482931) (lf 8412724199592309817390) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 76973196312588) (lf 6376087579) (lf 6376087579)) (lf 3260687)) (node (node (lf 5704458259) (lf 1135001673762045996) (lf 5704458259) (lf 5704458259)) (node (lf 138001394393243) (lf 9150612004428334268512) (lf 138001394393243) (lf 138001394393243)) (node (lf 193522637217884) (lf 11006902308) (lf 193522637217884) (lf 193522637217884)) (lf 3424585)) (node (node (lf 120958896808076) (lf 9372080980121890029592) (lf 120958896808076) (lf 120958896808076)) (node (lf 17114325167) (lf 974896) (lf 17114325167) (lf 17114325167)) (node (lf 13503584176538181550126) (lf 882808889648119868) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539321)) (node (node (lf 1384489) (lf 6641602578033813061672) (lf 1384489) (lf 1384489)) (node (lf 1827023) (lf 76974940848136) (lf 1827023) (lf 1827023)) (lf 17114816731) (lf 1116999920575774750)))) (node (node (node (node (lf 548899) (lf 107213927022636) (lf 548899) (lf 548899)) (node (lf 15772115107) (lf 9371810772940340330536) (lf 15772115107) (lf 15772115107)) (node (lf 12544308438262509879364) (lf 122054918258696) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 139104999932092)) (node (node (lf 122891) (lf 1144037459110920259) (lf 122891) (lf 122891)) (node (lf 1564857) (lf 9371954894725486215220) (lf 1564857) (lf 1564857)) (node (lf 68725718556701) (lf 107761669537806) (lf 68725718556701) (lf 68725718556701)) (lf 3408169)) (node (node (lf 7895918115861830975622) (lf 963875883037933632) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661785629) (lf 98415418376200) (lf 33538661785629) (lf 33538661785629)) (node (lf 125909316706469) (lf 13154238532) (lf 125909316706469) (lf 125909316706469)) (lf 3293533)) (node (node (lf 1351843) (lf 7822194192156302082076) (lf 1351843) (lf 1351843)) (node (lf 1859779) (lf 974956) (lf 1859779) (lf 1859779)) (lf 8121131093) (lf 95667175841838))) (node (node (node (lf 2483101701) (lf 954870335466537012) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723149) (lf 9150395803058917769260) (lf 59927477723149) (lf 59927477723149)) (node (lf 14967038151) (lf 990866693402886152) (lf 14967038151) (lf 14967038151)) (lf 70927023808577)) (node (node (lf 1171471) (lf 864774701003046936) (lf 1171471) (lf 1171471)) (node (lf 3825639465) (lf 8265096213702441074752) (lf 3825639465) (lf 3825639465)) (node (lf 1135028616763703452) (lf 990869990729809934) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3424567)) (node (node (lf 102815008792731) (lf 1117018061578109028) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557073053) (lf 98415686828044) (lf 106115557073053) (lf 106115557073053)) (node (lf 2040039) (lf 1048686) (lf 2040039) (lf 2040039)) (lf 3424615)) (node (node (lf 88255274378863047984037892) (lf 7822284264148849655836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 1112511164757819428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16443547829) (lf 878300893584719896))) (node (node (node (lf 1006706695) (lf 963877535526600768) (lf 1006706695) (lf 1006706695)) (node (lf 26941189365801) (lf 9297969756748374245422) (lf 26941189365801) (lf 26941189365801)) (node (lf 123159665344664) (lf 9396289548) (lf 123159665344664) (lf 123159665344664)) (lf 3211529)) (node (node (lf 9731956877) (lf 864783497096069160) (lf 9731956877) (lf 9731956877)) (node (lf 12416524441) (lf 1117015860944044104) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612319) (lf 846761399589240858) (lf 140202699612319) (lf 140202699612319)) (lf 3473729)) (node (node (lf 4093878285) (lf 8264952076524132401176) (lf 4093878285) (lf 4093878285)) (node (lf 4228341791) (lf 98415821029390) (lf 4228341791) (lf 4228341791)) (node (lf 68726792478821) (lf 90168544296996) (lf 68726792478821) (lf 68726792478821)) (lf 3359091)) (node (node (lf 3154452519) (lf 9150611967044938924060) (lf 3154452519) (lf 3154452519)) (node (lf 1925327) (lf 891820490371940420) (lf 1925327) (lf 1925327)) (lf 2039993) (lf 1008913529384468508))) (node (node (node (lf 40134926082057) (lf 1008922877850550356) (lf 40134926082057) (lf 40134926082057)) (node (lf 1482805) (lf 9298185929530488422446) (lf 1482805) (lf 1482805)) (node (lf 14832853203) (lf 7305793435686459179020) (lf 14832853203) (lf 14832853203)) (lf 3227925)) (node (node (lf 5704687645) (lf 864786795630952494) (lf 5704687645) (lf 5704687645)) (node (lf 1548349) (lf 9372081019704308629600) (lf 1548349) (lf 1548349)) (node (lf 1843421) (lf 14764703792) (lf 1843421) (lf 1843421)) (lf 3244363)) (node (node (lf 52228882915343) (lf 9371657643955939688476) (lf 52228882915343) (lf 52228882915343)) (node (lf 70922862567473) (lf 12617441340) (lf 70922862567473) (lf 70922862567473)) (node (lf 2056437) (lf 990899677409542212) (lf 2056437) (lf 2056437)) (lf 3391869)) (node (node (lf 10920724719606218145828) (lf 7084333443002902364200) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14966972559) (lf 8117197971152999383048) (lf 14966972559) (lf 14966972559)) (lf 9372081034554964132026) (lf 878300894658461736)))) (node (node (node (node (lf 1335429) (lf 1144021519279570988) (lf 1335429) (lf 1335429)) (node (lf 128655344107682) (lf 9298113868637915480104) (lf 128655344107682) (lf 128655344107682)) (node (lf 14832804037) (lf 6936714436824497684488) (lf 14832804037) (lf 14832804037)) (lf 70927023726687)) (node (node (lf 1206988890263601156) (lf 1135032463510175844) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1564851) (lf 9298023806540972556346) (lf 1564851) (lf 1564851)) (node (lf 12839492372788973043740) (lf 9530343438) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3440943)) (node (node (lf 1261038683667218440) (lf 1116998270368809024) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115557187765) (lf 12013633548) (lf 106115557187765) (lf 106115557187765)) (node (lf 134705543946405) (lf 13288439878) (lf 134705543946405) (lf 134705543946405)) (lf 3318163)) (node (node (lf 1351717) (lf 9371720694350722990108) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 974958) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8389566517) (lf 13087408200))) (node (node (node (lf 4630618117) (lf 1135014320561684532) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 864785691287486508) (lf 103915460010125) (lf 103915460010125)) (node (lf 9076798001593970114710) (lf 84671790792716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889394241)) (node (node (lf 9961593105863866925062) (lf 774704907478728732) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362543129) (lf 9150593972437638709312) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 90170288537626) (lf 69825498701911) (lf 69825498701911)) (lf 3359035)) (node (node (lf 120409073901723) (lf 1135043455203901560) (lf 120409073901723) (lf 120409073901723)) (node (lf 139100905971885) (lf 806229005224329230) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876137) (lf 90167201628196) (lf 1876137) (lf 1876137)) (lf 3195245)) (node (node (lf 95119098552453) (lf 9150449837458353291292) (lf 95119098552453) (lf 95119098552453)) (node (lf 963883583311200390) (lf 103366105989168) (lf 963883583311200390) (lf 963883583311200390)) (lf 1040503) (lf 1008913529116033048))) (node (node (node (lf 1543626759) (lf 1116999922857476160) (lf 1543626759) (lf 1543626759)) (node (lf 1369129474381430828) (lf 9297996778346138517550) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 136354475966616) (lf 8117306059743079727116) (lf 136354475966616) (lf 136354475966616)) (lf 3195149)) (node (node (lf 1204243) (lf 1144006673993547816) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 1144040757645852744) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194654) (lf 11006246948) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3227973)) (node (node (lf 10478164998020038606860) (lf 9298023787849274884120) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575611) (lf 10335182874) (lf 12953575611) (lf 12953575611)) (node (lf 1639378441399517228) (lf 107759387836464) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3506547)) (node (node (lf 11342766243) (lf 9372080982320913285148) (lf 11342766243) (lf 11342766243)) (node (lf 128657491869890) (lf 120958292426844) (lf 128657491869890) (lf 128657491869890)) (lf 8389615675) (lf 1144021518205829148))) (node (node (node (lf 84122371432583) (lf 1135023667417153620) (lf 84122371432583) (lf 84122371432583)) (node (lf 134702591025317) (lf 7084387492795500675124) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846151899) (lf 882782501369053196) (lf 16846151899) (lf 16846151899)) (lf 3162395)) (node (node (lf 2080579607) (lf 1035923581471342638) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311931) (lf 9372081032898448162936) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772475619) (lf 1048624) (lf 15772475619) (lf 15772475619)) (lf 3227987)) (node (node (lf 87421577519247) (lf 7084306414808068325404) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115624304824) (lf 16577495108) (lf 106115624304824) (lf 106115624304824)) (lf 2056439) (lf 3383707)) (node (node (lf 11342766217) (lf 9371729708147047514152) (lf 11342766217) (lf 11342766217)) (node (lf 6107619411) (lf 78074452492296) (lf 6107619411) (lf 6107619411)) (lf 70926889558125) (lf 963877533915988008))))) (node (node (node (node (node (lf 286725) (lf 1134999473395925003) (lf 286725) (lf 286725)) (node (lf 828755251310133384) (lf 7084387486198430908456) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8043744303020015894674) (lf 693629117995892744) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 68726792364093)) (node (node (lf 6198790635083801870468) (lf 1144031966183538774) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1098979476296319140) (lf 8412580087702768582708) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810525) (lf 999876091680899084) (lf 1810525) (lf 1810525)) (lf 3440927)) (node (node (lf 10671562903) (lf 1135006071808557108) (lf 10671562903) (lf 10671562903)) (node (lf 68723570860077) (lf 9127780360) (lf 68723570860077) (lf 68723570860077)) (node (lf 64328745918533) (lf 12617351228) (lf 64328745918533) (lf 64328745918533)) (lf 3408215)) (node (node (lf 855771350710796430) (lf 9297915703657241051164) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1597507) (lf 14765416540) (lf 1597507) (lf 1597507)) (lf 2056371) (lf 107215269134347))) (node (node (node (lf 1335443) (lf 1035935128356700206) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 9298185926231953539112) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761367) (lf 891787497708060680) (lf 1761367) (lf 1761367)) (lf 140204511772862)) (node (node (lf 95118293082253) (lf 1135043458626453624) (lf 95118293082253) (lf 95118293082253)) (node (lf 2023615) (lf 9150611983537613340730) (lf 2023615) (lf 2023615)) (node (lf 139103322218709) (lf 738668411596603406) (lf 139103322218709) (lf 139103322218709)) (lf 3326257)) (node (node (lf 32437673631771) (lf 139647641436232) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100906021045) (lf 1112496869495832588) (lf 139100906021045) (lf 139100906021045)) (node (lf 13208400238163494748198) (lf 14764851292) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375461)) (node (node (lf 55528357437477) (lf 9297942725255005323292) (lf 55528357437477) (lf 55528357437477)) (node (lf 125357547602052) (lf 846775147242684452) (lf 125357547602052) (lf 125357547602052)) (lf 16712114405) (lf 136352529252472))) (node (node (node (lf 11074084997) (lf 1008913531397734458) (lf 11074084997) (lf 11074084997)) (node (lf 34637904994319) (lf 8265096202707324796972) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101255833) (lf 103363488743436) (lf 15101255833) (lf 15101255833)) (lf 3195139)) (node (node (lf 113810124972175) (lf 1026906486611935260) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953526453) (lf 9298194946625347829824) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664186958) (lf 120956614574106) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3277117)) (node (node (lf 981886983952621714) (lf 8264916047727113371672) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9298023808194401632412) (lf 806234502782550030) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7449976939) (lf 8191237164420267802660) (lf 7449976939) (lf 7449976939)) (lf 3162479)) (node (node (lf 6641602578041397330052) (lf 1144000075715379228) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 745551) (lf 12013387824) (lf 745551) (lf 745551)) (lf 2023655) (lf 878294296783290396))) (node (node (node (lf 10134610055) (lf 123158389325896) (lf 10134610055) (lf 10134610055)) (node (lf 483379) (lf 1135002771931070510) (lf 483379) (lf 483379)) (node (lf 6241869851) (lf 891789696731316236) (lf 6241869851) (lf 6241869851)) (lf 3162383)) (node (node (lf 14161240211) (lf 1008900884195442732) (lf 14161240211) (lf 14161240211)) (node (lf 12819341499) (lf 9150611997831264501844) (lf 12819341499) (lf 12819341499)) (node (lf 70925010329693) (lf 122056797306916) (lf 70925010329693) (lf 70925010329693)) (lf 3211591)) (node (node (lf 103364630364300) (lf 9371954879332323426328) (lf 103364630364300) (lf 103364630364300)) (node (lf 12819325087) (lf 12013830180) (lf 12819325087) (lf 12819325087)) (node (lf 13503584176538450182190) (lf 120953661784112) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3424633)) (node (node (lf 15503581351) (lf 9150593953745941037086) (lf 15503581351) (lf 15503581351)) (node (lf 6375989263) (lf 16576790636) (lf 6375989263) (lf 6375989263)) (lf 16980599003) (lf 963877533244899358)))) (node (node (node (node (lf 548871) (lf 878300894926897196) (lf 548871) (lf 548871)) (node (lf 15772115117) (lf 8486367057400671240232) (lf 15772115117) (lf 15772115117)) (node (lf 64327672045637) (lf 107761266884616) (lf 64327672045637) (lf 64327672045637)) (lf 139104664395965)) (node (node (lf 756688309946753158) (lf 1135030259721961539) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 516119) (lf 1144013269854912564) (lf 516119) (lf 516119)) (node (lf 68725987057749) (lf 90169483231246) (lf 68725987057749) (lf 68725987057749)) (lf 3309861)) (node (node (lf 14429642899) (lf 1135009370343440442) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311925) (lf 846775145363636232) (lf 68723839311925) (lf 68723839311925)) (node (lf 13134604253569890156580) (lf 120959433146436) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3178845)) (node (node (lf 1335331) (lf 6862963500321660567580) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 16577708126) (lf 1614019) (lf 1614019)) (lf 9224480056518695862450) (lf 107212853870620))) (node (node (node (lf 1089541) (lf 878304193998700596) (lf 1089541) (lf 1089541)) (node (lf 33538124849165) (lf 6862999537914772619308) (lf 33538124849165) (lf 33538124849165)) (node (lf 14967038163) (lf 8191246156226359771144) (lf 14967038163) (lf 14967038163)) (lf 70927023841377)) (node (node (lf 94567664820356) (lf 774702708455473176) (lf 94567664820356) (lf 94567664820356)) (node (lf 9076653869361316282518) (lf 1116998268757803072) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135030266232520916) (lf 846754802519474190) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3522869)) (node (node (lf 85232590831888008332066826) (lf 1135030261064368224) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557138605) (lf 999876089398845452) (lf 106115557138605) (lf 106115557138605)) (node (lf 1108012517094375590) (lf 14899216478) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539301)) (node (node (lf 55528894275589) (lf 7084387479601361141788) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687899719) (lf 990890335318802468) (lf 56630687899719) (lf 56630687899719)) (lf 16980549845) (lf 878294296514854936))) (node (node (node (lf 13221798021) (lf 1144021520219095098) (lf 13221798021) (lf 13221798021)) (node (lf 11745419407) (lf 6862999539014284247086) (lf 11745419407) (lf 11745419407)) (node (lf 16711852185) (lf 122055186694156) (lf 16711852185) (lf 16711852185)) (lf 3547567)) (node (node (lf 927837191354318991) (lf 864777999537930270) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12953526441) (lf 9372081002112122585152) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862815) (lf 10335813658) (lf 140202833862815) (lf 140202833862815)) (lf 3375425)) (node (node (lf 6241361947) (lf 9150368770466037219352) (lf 6241361947) (lf 6241361947)) (node (lf 4362592303) (lf 891811142040076302) (lf 4362592303) (lf 4362592303)) (node (lf 8255299691) (lf 8191345250811324891172) (lf 8255299691) (lf 8255299691)) (lf 3309935)) (node (node (lf 8412526040113556504708) (lf 9150593952646429409308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12175328519692063621130) (lf 990895284127760444) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 13872528070710259515448) (lf 878304192388087836))) (node (node (node (lf 13356032135) (lf 138551552344136) (lf 13356032135) (lf 13356032135)) (node (lf 1532083) (lf 9150593962542034059310) (lf 1532083) (lf 1532083)) (node (lf 6107586587) (lf 7231970430594467725324) (lf 6107586587) (lf 6107586587)) (lf 3293455)) (node (node (lf 3557007385) (lf 1144008873016803372) (lf 3557007385) (lf 3557007385)) (node (lf 12819325083) (lf 9298185957018279116896) (lf 12819325083) (lf 12819325083)) (node (lf 15101321437) (lf 12616958000) (lf 15101321437) (lf 15101321437)) (lf 3457353)) (node (node (lf 1302559) (lf 6198817663272125448220) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 2023472) (lf 17114325151) (lf 17114325151)) (node (lf 811091) (lf 891816087694917692) (lf 811091) (lf 811091)) (lf 3187075)) (node (node (lf 26940786663433) (lf 8412490009113151242280) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695887) (lf 630578717843881992) (lf 1695887) (lf 1695887)) (lf 17114816699) (lf 1144021518340046878)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026927928967725100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102266259734690) (lf 1026913080728682536) (lf 102266259734690) (lf 102266259734690)) (node (lf 14832804051) (lf 9127690248) (lf 14832804051) (lf 14832804051)) (lf 1139548161054572732)) (node (node (lf 221195) (lf 1144037463741677664) (lf 221195) (lf 221195)) (node (lf 1515687) (lf 9298185932829023305780) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861204) (lf 108861181181966) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3424553)) (node (node (lf 1253401) (lf 1008911879311720512) (lf 1253401) (lf 1253401)) (node (lf 68723570810925) (lf 98415418392584) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443547845) (lf 13154385988) (lf 16443547845) (lf 16443547845)) (lf 3342685)) (node (node (lf 15235063971) (lf 8264916049926136627228) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 2023532) (lf 1613893) (lf 1613893)) (lf 8121131061) (lf 107214061830190))) (node (node (node (lf 4630585349) (lf 1008913530995081268) (lf 4630585349) (lf 4630585349)) (node (lf 12684992677) (lf 9297969755648862617644) (lf 12684992677) (lf 12684992677)) (node (lf 14967038103) (lf 78074720927756) (lf 14967038103) (lf 14967038103)) (lf 70927023611969)) (node (node (lf 25840603750407) (lf 1116976280136253464) (lf 25840603750407) (lf 25840603750407)) (node (lf 3825639449) (lf 9298113881832055013440) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232471708) (lf 990869991937769486) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3473719)) (node (node (lf 120407194837147) (lf 1135032460087623780) (lf 120407194837147) (lf 120407194837147)) (node (lf 139101174472877) (lf 76973800800268) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892521) (lf 846766893926055972) (lf 1892521) (lf 1892521)) (lf 3457383)) (node (node (lf 88255274414894044227608580) (lf 8265006121918684200988) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217785703672605851654) (lf 98417297424420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16443416757) (lf 878307490654584856))) (node (node (node (lf 1543577607) (lf 1008913531800387648) (lf 1543577607) (lf 1543577607)) (node (lf 35737416622121) (lf 7084387489496965791790) (lf 35737416622121) (lf 35737416622121)) (node (lf 1117015867253227672) (lf 738667307924226060) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3227913)) (node (node (lf 9731956873) (lf 92368640999464) (lf 9731956873) (lf 9731956873)) (node (lf 16711622825) (lf 1135030259721961544) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579551) (lf 8117450182627737239578) (lf 140202699579551) (lf 140202699579551)) (lf 3547567)) (node (node (lf 6241361933) (lf 9150395792063801491480) (lf 6241361933) (lf 6241361933)) (node (lf 8523341883) (lf 98415821045774) (lf 8523341883) (lf 8523341883)) (node (lf 68726792429613) (lf 90168544313380) (lf 68726792429613) (lf 68726792429613)) (lf 3391859)) (node (node (lf 6912548903) (lf 9298185919634883772444) (lf 6912548903) (lf 6912548903)) (node (lf 1794243) (lf 107764152909892) (lf 1794243) (lf 1794243)) (lf 2056315) (lf 1026927927893983260))) (node (node (node (lf 9740061028098481635332) (lf 1026937276360065108) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4094074917) (lf 9150620984139798331438) (lf 4094074917) (lf 4094074917)) (node (lf 16846135515) (lf 8117450174931155845132) (lf 16846135515) (lf 16846135515)) (lf 3277077)) (node (node (lf 10182981046451145162756) (lf 95667175882798) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 35738222026805) (lf 9298276031209849946212) (lf 35738222026805) (lf 35738222026805)) (node (lf 6913040483) (lf 14898937904) (lf 6913040483) (lf 6913040483)) (lf 3260747)) (node (node (lf 52228882882575) (lf 6346436651858344083484) (lf 52228882882575) (lf 52228882882575)) (node (lf 11806208975238779568176) (lf 13153894451) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 2007267) (lf 990900778263347270) (lf 2007267) (lf 2007267)) (lf 3416479)) (node (node (lf 10920724715757726105608) (lf 8264925063722461151272) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1843345) (lf 8190984947447971807240) (lf 1843345) (lf 1843345)) (lf 2072701) (lf 878307491728326696)))) (node (node (node (node (lf 1597573) (lf 878300895061114926) (lf 1597573) (lf 1597573)) (node (lf 128655344124066) (lf 8412724196293774934056) (lf 128655344124066) (lf 128655344124066)) (node (lf 16443482325) (lf 7305649318299359805448) (lf 16443482325) (lf 16443482325)) (lf 70927023726655)) (node (node (lf 1206988891270258698) (lf 1144039662764933220) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1466535) (lf 9371810782835944980538) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441811996) (lf 9530359822) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3457327)) (node (node (lf 10268893321) (lf 1135012668878323776) (lf 10268893321) (lf 10268893321)) (node (lf 106115557187757) (lf 16577036300) (lf 106115557187757) (lf 106115557187757)) (node (lf 1099004218327990436) (lf 13288456262) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375457)) (node (node (lf 29139809902627) (lf 6862972507520915324956) (lf 29139809902627) (lf 29139809902627)) (node (lf 97926681115941660810297348) (lf 2023534) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852564565) (lf 116561319952468))) (node (node (node (lf 303109) (lf 1144021519816441908) (lf 303109) (lf 303109)) (node (lf 103365704188044) (lf 7822284272944942678060) (lf 103365704188044) (lf 103365704188044)) (node (lf 15101255893) (lf 7231817308207136849932) (lf 15101255893) (lf 15101255893)) (lf 70926620958785)) (node (node (lf 9961593105864873598986) (lf 864776900026302492) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120705081) (lf 9298167925027583557696) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 10335158298) (lf 53332690001951) (lf 53332690001951)) (lf 3391803)) (node (node (lf 837756402579759250) (lf 1144050654458658936) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139100905971869) (lf 12013649934) (lf 139100905971869) (lf 139100905971869)) (node (lf 16711983273) (lf 7231970443788607258660) (lf 16711983273) (lf 16711983273)) (lf 3244397)) (node (node (lf 125905692598437) (lf 9298023790048298139676) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035941177349128326) (lf 107764152565808) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974951) (lf 1026927927625547800))) (node (node (node (lf 2617368583) (lf 1135014321366990912) (lf 2617368583) (lf 2617368583)) (node (lf 1369129474381430824) (lf 864786790799114286) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1794139) (lf 738667311950757900) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 221203) (lf 837764098355052588) (lf 221203) (lf 221203)) (node (lf 11584834534455804051482) (lf 1135043453861691464) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9371954918371161129118) (lf 103365099356196) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260741)) (node (node (lf 103914386186381) (lf 9371810764144247308312) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575599) (lf 12013748250) (lf 12953575599) (lf 12953575599)) (node (lf 13429788191944845590572) (lf 990900775847247920) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3539315)) (node (node (lf 11745435815) (lf 6346436652957855711262) (lf 11745435815) (lf 11745435815)) (node (lf 6375989319) (lf 135804450865244) (lf 6375989319) (lf 6375989319)) (lf 8523833435) (lf 878294296917508126))) (node (node (node (lf 92918464454791) (lf 1144030866671910996) (lf 92918464454791) (lf 92918464454791)) (node (lf 134702859460773) (lf 8264979113515059462196) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967070875) (lf 891789699415851020) (lf 14967070875) (lf 14967070875)) (lf 3195163)) (node (node (lf 5838675991) (lf 1144009972528431150) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504365) (lf 806221308240166920) (lf 33539064504365) (lf 33539064504365)) (node (lf 8634112179769926238370) (lf 107764756545596) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342675)) (node (node (lf 105014032031887) (lf 7822176177757792567324) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115624304824) (lf 13288128563) (lf 106115624304824) (lf 106115624304824)) (lf 2023651) (lf 3408255)) (node (node (lf 101716168319113) (lf 6862999535715749363752) (lf 101716168319113) (lf 101716168319113)) (node (lf 102157552558725185994768402) (lf 6051171642093026263048) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 70926889492573) (lf 1008913530189774888))))) (node (node (node (node (node (lf 548869) (lf 1135014319756378152) (lf 548869) (lf 548869)) (node (lf 11745468579) (lf 8412553059507934543912) (lf 11745468579) (lf 11745468579)) (node (lf 1744981) (lf 90169080578056) (lf 1744981) (lf 1744981)) (lf 114852675792889672658419772)) (node (node (lf 684626317392527492) (lf 1026943873429831776) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1098981675319574692) (lf 9150449850652492824628) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332555817045) (lf 76974404763660) (lf 53332555817045) (lf 53332555817045)) (lf 3359011)) (node (node (lf 10268893319) (lf 864793392700719162) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860061) (lf 16577003528) (lf 68723570860061) (lf 68723570860061)) (node (lf 59930162274341) (lf 12617367612) (lf 59930162274341) (lf 59930162274341)) (lf 3490135)) (node (node (lf 999886538786652302) (lf 9371702679952213475356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 565315) (lf 14764925020) (lf 565315) (lf 565315)) (lf 1859795) (lf 13086818315))) (node (node (node (lf 1597587) (lf 1116999921649516590) (lf 1597587) (lf 1597587)) (node (lf 33538393350157) (lf 9298275998224501112872) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232641470535) (lf 7305757404690416893960) (lf 52232641470535) (lf 52232641470535)) (lf 1148555360443547838)) (node (node (lf 95118293049477) (lf 1144050657881211000) (lf 95118293049477) (lf 95118293049477)) (node (lf 1368215) (lf 9298185936127558189114) (lf 1368215) (lf 1368215)) (node (lf 123709890928797) (lf 738668412804562958) (lf 123709890928797) (lf 123709890928797)) (lf 3375413)) (node (node (lf 50031738724379) (lf 1135023663994601556) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399599773) (lf 891811141905858572) (lf 103916399599773) (lf 103916399599773)) (node (lf 13208400242012120989734) (lf 14764998748) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3391845)) (node (node (lf 29139809902597) (lf 6862999529118679597084) (lf 29139809902597) (lf 29139809902597)) (node (lf 1026937276495052932) (lf 882803944261713956) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16712114389) (lf 138551552508028))) (node (node (node (lf 13221568645) (lf 1026927929907249210) (lf 13221568645) (lf 13221568645)) (node (lf 61027123601455) (lf 9298113870836938735660) (lf 61027123601455) (lf 61027123601455)) (node (lf 16711868569) (lf 107761535320076) (lf 16711868569) (lf 16711868569)) (lf 3227907)) (node (node (lf 96217938911367) (lf 1116978479159509020) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416622761) (lf 9371981922920320254016) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664121374) (lf 122056126218266) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309885)) (node (node (lf 1286173) (lf 9150359763266782461976) (lf 1286173) (lf 1286173)) (node (lf 9298010295745849426076) (lf 846754799298174990) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7315742819) (lf 882795694166409252) (lf 7315742819) (lf 7315742819)) (lf 3211631)) (node (node (lf 8412526040113757855906) (lf 9150539909450900865052) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 876623) (lf 882808885621522483) (lf 876623) (lf 876623)) (lf 2023639) (lf 878296495806578716))) (node (node (node (lf 11208351879) (lf 125357412614216) (lf 11208351879) (lf 11208351879)) (node (lf 417827) (lf 1144009971320029230) (lf 417827) (lf 417827)) (node (lf 6376087635) (lf 999876089398820876) (lf 6376087635) (lf 6376087635)) (lf 3211535)) (node (node (lf 945853788618670227) (lf 1026915282704957484) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12685107355) (lf 9298185950421209350228) (lf 12685107355) (lf 12685107355)) (node (lf 193520556818524) (lf 11006738468) (lf 193520556818524) (lf 193520556818524)) (lf 3227975)) (node (node (lf 120956816408716) (lf 9298275989428408090648) (lf 120956816408716) (lf 120956816408716)) (node (lf 17114325179) (lf 417840) (lf 17114325179) (lf 17114325179)) (node (lf 13503516619794991923246) (lf 7305793462074738245692) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3449251)) (node (node (lf 15503515783) (lf 9298167906335885885470) (lf 15503515783) (lf 15503515783)) (node (lf 7449731087) (lf 12013535340) (lf 7449731087) (lf 7449731087)) (lf 16980598971) (lf 1008913529518686238)))) (node (node (node (node (lf 286731) (lf 878304193461829676) (lf 286731) (lf 286731)) (node (lf 12550791331) (lf 9150449844055423057960) (lf 12550791331) (lf 12550791331)) (node (lf 6241820741) (lf 108860778528776) (lf 6241820741) (lf 6241820741)) (lf 139105000128732)) (node (node (lf 756688309946753156) (lf 1135030264486920288) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 93696104730989123072213014) (lf 9150593965840568942644) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332555767837) (lf 9529851918) (lf 53332555767837) (lf 53332555767837)) (lf 3326245)) (node (node (lf 10671546503) (lf 1144016569598197818) (lf 10671546503) (lf 10671546503)) (node (lf 35738221912093) (lf 882803942382665736) (lf 35738221912093) (lf 35738221912093)) (node (lf 15369789637) (lf 122058944790596) (lf 15369789637) (lf 15369789637)) (lf 3195229)) (node (node (lf 2617548835) (lf 7084324429206577840156) (lf 2617548835) (lf 2617548835)) (node (lf 1630403) (lf 884787) (lf 1630403) (lf 1630403)) (lf 8389599349) (lf 107213659177000))) (node (node (node (lf 872488965) (lf 878307492533633076) (lf 872488965) (lf 872488965)) (node (lf 59927477723173) (lf 7084360466799689891884) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430134471) (lf 891787500258377736) (lf 14430134471) (lf 14430134471)) (lf 70927023841345)) (node (node (lf 94568470151309) (lf 783709907710230552) (lf 94568470151309) (lf 94568470151309)) (node (lf 1515577) (lf 1135012667535720512) (lf 1515577) (lf 1515577)) (node (lf 1008927827197329564) (lf 8117450176030667472910) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3359031)) (node (node (lf 85232590957988797898440714) (lf 1144037460319125600) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557138589) (lf 999897532962947084) (lf 106115557138589) (lf 106115557138589)) (node (lf 1892581) (lf 901228) (lf 1892581) (lf 1892581)) (lf 3359079)) (node (node (lf 88253503491431971867082756) (lf 9297996768450533867548) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56629748359175) (lf 1112510065246175268) (lf 56629748359175) (lf 56629748359175)) (lf 16980549813) (lf 878296495538143256))) (node (node (node (lf 882795696314450053) (lf 107215269199936) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12819226767) (lf 7084360467899201519662) (lf 12819226767) (lf 12819226767)) (node (lf 16711950489) (lf 9396125708) (lf 16711950489) (lf 16711950489)) (lf 3383707)) (node (node (lf 927837191354310790) (lf 774711504548495400) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12953526425) (lf 1144030862041055304) (lf 12953526425) (lf 12953526425)) (node (lf 140202699612375) (lf 738675009874329626) (lf 140202699612375) (lf 140202699612375)) (lf 3408193)) (node (node (lf 51129237069837) (lf 9371729699350954491928) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362592287) (lf 990890333842407438) (lf 4362592287) (lf 4362592287)) (node (lf 1925347) (lf 990882085223497764) (lf 1925347) (lf 1925347)) (lf 3342703)) (node (node (lf 8412526040113757855876) (lf 9298167905236374257692) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1695939) (lf 1112510066856788028) (lf 1695939) (lf 1695939)) (lf 1693419988264583224) (lf 878307490923020316))) (node (node (node (lf 7305658333200028598407) (lf 139651063988296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466531) (lf 9298167915131978907694) (lf 1466531) (lf 1466531)) (node (lf 104576584825608357357961242) (lf 8117414146134136815628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326223)) (node (node (lf 5704491033) (lf 810743600102408238) (lf 5704491033) (lf 5704491033)) (node (lf 16845856923) (lf 9298276029010826690656) (lf 16845856923) (lf 16845856923)) (node (lf 15101321437) (lf 13153894448) (lf 15101321437) (lf 15101321437)) (lf 3162443)) (node (node (lf 17044242358287) (lf 7895918118056491204636) (lf 17044242358287) (lf 17044242358287)) (node (lf 9371810785588751483038) (lf 12616958003) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 111830139851395718072385586) (lf 8117459212916736180292) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3219847)) (node (node (lf 26940786647049) (lf 9371720700947792756776) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 7231754255613330292744) (lf 14966972615) (lf 14966972615)) (lf 16846250171) (lf 774711499381112872)))) (node (node (node (node (lf 1106053) (lf 1116999921515298860) (lf 1106053) (lf 1106053)) (node (lf 128654538801314) (lf 1144006672785145896) (lf 128654538801314) (lf 128654538801314)) (node (lf 14295916741) (lf 9127706632) (lf 14295916741) (lf 14295916741)) (lf 139104597278908)) (node (node (lf 1155085) (lf 1035953271707844708) (lf 1155085) (lf 1155085)) (node (lf 1515671) (lf 8265006138411358617658) (lf 1515671) (lf 1515671)) (node (lf 12839366271999406669852) (lf 120955809267726) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3457321)) (node (node (lf 1677910025) (lf 1026926277821235264) (lf 1677910025) (lf 1677910025)) (node (lf 95509714830349899919622172) (lf 98415418540040) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16443547813) (lf 120959567364166) (lf 16443547813) (lf 16443547813)) (lf 3162463)) (node (node (lf 1368227) (lf 9150359765465805717532) (lf 1368227) (lf 1368227)) (node (lf 55531042054213) (lf 901171) (lf 55531042054213) (lf 55531042054213)) (lf 8389566565) (lf 107214464483380))) (node (node (node (lf 106501) (lf 1026927929504596020) (lf 106501) (lf 106501)) (node (lf 11611185293) (lf 7084387488397454164012) (lf 11611185293) (lf 11611185293)) (node (lf 14430036119) (lf 8117206980551277395980) (lf 14430036119) (lf 14430036119)) (lf 70926889590881)) (node (node (lf 9961448981879698046982) (lf 1134990678645768216) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8120639541) (lf 9371900858127027437632) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 78072708431886) (lf 1826911) (lf 1826911)) (lf 3506487)) (node (node (lf 102814874558611) (lf 1144039659342381156) (lf 102814874558611) (lf 102814874558611)) (node (lf 139101174472861) (lf 98415686975500) (lf 139101174472861) (lf 139101174472861)) (node (lf 16711999657) (lf 882795691481890852) (lf 16711999657) (lf 16711999657)) (lf 3539303)) (node (node (lf 95119098552483) (lf 8412580074508629049372) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217821735768159698950) (lf 98417297440804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9298276040562678857908) (lf 107212584845336))) (node (node (node (lf 2617319431) (lf 1026927930309902400) (lf 2617319431) (lf 2617319431)) (node (lf 35737416605737) (lf 8412553062806469427246) (lf 35737416605737) (lf 35737416605737)) (node (lf 136353804877976) (lf 6936714439023520940044) (lf 136353804877976) (lf 136353804877976)) (lf 3326217)) (node (node (lf 9731940489) (lf 1116985076229275688) (lf 9731940489) (lf 9731940489)) (node (lf 16711622809) (lf 1144037459110920264) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194702) (lf 891797395863027738) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3178821)) (node (node (lf 6241624093) (lf 7822284261949826400280) (lf 6241624093) (lf 6241624093)) (node (lf 4228243487) (lf 98415821193230) (lf 4228243487) (lf 4228243487)) (node (lf 1639378441399517284) (lf 103361341259824) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3424627)) (node (node (lf 6912532515) (lf 9298275991627431346204) (lf 6912532515) (lf 6912532515)) (node (lf 1925315) (lf 107764153057348) (lf 1925315) (lf 1925315)) (lf 8523849851) (lf 1116999920441557020))) (node (node (node (lf 9740205143286557491204) (lf 1035944475614822484) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 93091568025198314593337380) (lf 9298194936729743179822) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853147) (lf 8191237151226128269324) (lf 14832853147) (lf 14832853147)) (lf 3326229)) (node (node (lf 10182981059645553131524) (lf 963865987433283630) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 35738222026797) (lf 9372063007504822370404) (lf 35738222026797) (lf 35738222026797)) (node (lf 6778806307) (lf 884784) (lf 6778806307) (lf 6778806307)) (lf 3293515)) (node (node (lf 52231030431759) (lf 6641584557038233780252) (lf 52231030431759) (lf 52231030431759)) (node (lf 11806492703664705601592) (lf 13154803780) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 2007251) (lf 999907976175927366) (lf 2007251) (lf 2007251)) (lf 3441021)) (node (node (lf 10920724719606218145800) (lf 9150368779262130241576) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 15034073232) (lf 630578722004631560) (lf 15034073232) (lf 15034073232)) (lf 70926889607277) (lf 107213658587176)))) (node (node (node (node (lf 1204359) (lf 878307492130979886) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 9150593959243499175976) (lf 1417261) (lf 1417261)) (node (lf 16443416773) (lf 8117306057544056471560) (lf 16443416773) (lf 16443416773)) (lf 70927023595583)) (node (node (lf 9887652997285959254020) (lf 1117019164512288870) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466519) (lf 1144016568389795898) (lf 1466519) (lf 1466519)) (node (lf 139103053766869) (lf 9530507278) (lf 139103053766869) (lf 139103053766869)) (lf 3178801)) (node (node (lf 12416393353) (lf 1144019868133081152) (lf 12416393353) (lf 12416393353)) (node (lf 106115557187741) (lf 806234502648332300) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892455) (lf 13288603718) (lf 1892455) (lf 1892455)) (lf 3440993)) (node (node (lf 55528357404707) (lf 8264925057125391384604) (lf 55528357404707) (lf 55528357404707)) (node (lf 11953940565910645915652) (lf 1466496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7852564533) (lf 123158389719136))) (node (node (node (lf 565253) (lf 878307492936286266) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 8412580083304722071596) (lf 1433647) (lf 1433647)) (node (lf 16711868629) (lf 693631315811188748) (lf 16711868629) (lf 16711868629)) (lf 14167680482238421270592)) (node (node (lf 81605370723245044522893318) (lf 85771571232796) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3825541145) (lf 9371954901322555981888) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701855) (lf 103364428267546) (lf 69825498701855) (lf 69825498701855)) (lf 3440955)) (node (node (lf 981871590655615122) (lf 1144052853481914492) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 139100905906333) (lf 9530433550) (lf 139100905906333) (lf 139100905906333)) (node (lf 2039977) (lf 7305757420083579682852) (lf 2039977) (lf 2039977)) (lf 3260781)) (node (node (lf 125906229469349) (lf 9371810766343270563868) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 108863664209968) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 974935) (lf 1116999920173121560))) (node (node (node (lf 4764852231) (lf 1144021520621748288) (lf 4764852231) (lf 4764852231)) (node (lf 1369129474381414440) (lf 8486367060699206123566) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6376104027) (lf 738667313292935180) (lf 6376104027) (lf 6376104027)) (lf 3260685)) (node (node (lf 679955) (lf 864785696119324716) (lf 679955) (lf 679955)) (node (lf 11585104751533025091634) (lf 1144050653250650184) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9371954918370892693662) (lf 107763145932836) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3293509)) (node (node (lf 121506572230797) (lf 1143997876692123672) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575583) (lf 10335739930) (lf 12953575583) (lf 12953575583)) (node (lf 1639378441399468076) (lf 999907975236206640) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3252619)) (node (node (lf 15503532199) (lf 7084324430306089467934) (lf 15503532199) (lf 15503532199)) (node (lf 7449731143) (lf 120958292443228) (lf 7449731143) (lf 7449731143)) (lf 8523833403) (lf 878300893987373086))) (node (node (node (lf 84122371432581) (lf 1008923977362178134) (lf 84122371432581) (lf 84122371432581)) (node (lf 846777897163571364) (lf 864790089333997620) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14698569883) (lf 891789700623810572) (lf 14698569883) (lf 14698569883)) (lf 3244315)) (node (node (lf 5838659603) (lf 837768496401563700) (lf 5838659603) (lf 5838659603)) (node (lf 33539064504349) (lf 806222407751811080) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 108864268189756) (lf 1876069) (lf 1876069)) (lf 3375445)) (node (node (lf 122606218076303) (lf 8264898035527627112476) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953567420) (lf 13289021510) (lf 12953567420) (lf 12953567420)) (lf 2023635) (lf 3441023)) (node (node (lf 12416524453) (lf 7084360464600666636328) (lf 12416524453) (lf 12416524453)) (node (lf 14430150867) (lf 8117206978352254140424) (lf 14430150867) (lf 14430150867)) (lf 70926889492541) (lf 1026927928699289640))))) (node (node (node (node (node (lf 155655) (lf 1144021519011135528) (lf 155655) (lf 155655)) (node (lf 12550791341) (lf 9297996775047603634216) (lf 12550791341) (lf 12550791341)) (node (lf 51132995625029) (lf 9127198728) (lf 51132995625029) (lf 51132995625029)) (lf 114852675792889672658288700)) (node (node (lf 756683911430455428) (lf 1035951072684589152) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 466967) (lf 9298023803242437673012) (lf 466967) (lf 466967)) (node (lf 68725987057755) (lf 76974404780044) (lf 68725987057755) (lf 68725987057755)) (lf 3457315)) (node (node (lf 14429659287) (lf 102264245649466) (lf 14429659287) (lf 14429659287)) (node (lf 35738221977645) (lf 806234502379896840) (lf 35738221977645) (lf 35738221977645)) (node (lf 13134604257418382426180) (lf 12617515068) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3539287)) (node (node (lf 999903581552459926) (lf 6420241642551826022428) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 581699) (lf 14898937907) (lf 581699) (lf 581699)) (lf 1859763) (lf 125357412614155))) (node (node (node (lf 1597603) (lf 1135014320159031342) (lf 1597603) (lf 1597603)) (node (lf 59927477755949) (lf 9372062974519473537064) (lf 59927477755949) (lf 59927477755949)) (node (lf 12618104422856248672278) (lf 7305793433487435923464) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140204243140798)) (node (node (lf 774704907479523460) (lf 1144052856904466556) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 2023591) (lf 954868679756546112) (lf 2023591) (lf 2023591)) (node (lf 139103322218653) (lf 78072573722638) (lf 139103322218653) (lf 139103322218653)) (lf 3391797)) (node (node (lf 32437673615379) (lf 1135024763506229334) (lf 32437673615379) (lf 32437673615379)) (node (lf 139100906021037) (lf 990890333708189708) (lf 139100906021037) (lf 139100906021037)) (node (lf 15504007367) (lf 14899052638) (lf 15504007367) (lf 15504007367)) (lf 3424613)) (node (node (lf 55528894308389) (lf 7084360458003596869660) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 1112496871106445348) (lf 1630279) (lf 1630279)) (lf 16712114357) (lf 139651064135806))) (node (node (node (lf 11074117765) (lf 1116999922454822970) (lf 11074117765) (lf 11074117765)) (node (lf 61026184060943) (lf 9150593961442522431532) (lf 61026184060943) (lf 61026184060943)) (node (lf 16711950549) (lf 108861046964236) (lf 16711950549) (lf 16711950549)) (lf 3252619)) (node (node (lf 927828394321764486) (lf 1134992877669023772) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416622745) (lf 9298276011418640646208) (lf 12416622745) (lf 12416622745)) (node (lf 105785658223678075989245982) (lf 10335649818) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3326269)) (node (node (lf 1946378253) (lf 7084333434206809341976) (lf 1946378253) (lf 1946378253)) (node (lf 9298023808193998979228) (lf 846775145766289422) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8255283307) (lf 891802893555384356) (lf 8255283307) (lf 8255283307)) (lf 3260783)) (node (node (lf 8412490009117514285188) (lf 8265105201110486532124) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 876611) (lf 882808893070671932) (lf 876611) (lf 876611)) (lf 2039929) (lf 878297595318222876))) (node (node (node (lf 13355835527) (lf 126456924258376) (lf 13355835527) (lf 13355835527)) (node (lf 417811) (lf 9298113871936450363438) (lf 417811) (lf 417811)) (node (lf 8255168603) (lf 76973062094860) (lf 8255168603) (lf 8255168603)) (lf 3244303)) (node (node (lf 1946361875) (lf 1116987275252531244) (lf 1946361875) (lf 1946361875)) (node (lf 16845873339) (lf 9298276022413756923988) (lf 16845873339) (lf 16845873339)) (node (lf 193522637217886) (lf 11006754852) (lf 193522637217886) (lf 193522637217886)) (lf 3342663)) (node (node (lf 120958896808090) (lf 9372062965723380514840) (lf 120958896808090) (lf 120958896808090)) (node (lf 12819226783) (lf 1466416) (lf 12819226783) (lf 12819226783)) (node (lf 13503584176538449985582) (lf 8117450201319434911804) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3473785)) (node (node (lf 8486285992611741450374) (lf 9371954882630858309662) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695943) (lf 12013535342) (lf 1695943) (lf 1695943)) (lf 17114816747) (lf 1026927928028200990)))) (node (node (node (node (lf 286739) (lf 878307491996762156) (lf 286739) (lf 286739)) (node (lf 15772115119) (lf 9298023796645367906344) (lf 15772115119) (lf 15772115119)) (node (lf 7852433477) (lf 120955406614536) (lf 7852433477) (lf 7852433477)) (lf 139105000128700)) (node (node (lf 106507) (lf 1144037459110920203) (lf 106507) (lf 106507)) (node (lf 1515699) (lf 9298167918430513791028) (lf 1515699) (lf 1515699)) (node (lf 68725987057693) (lf 103363622961166) (lf 68725987057693) (lf 68725987057693)) (lf 3375401)) (node (node (lf 14429708439) (lf 105562780532800) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311901) (lf 891787497708085256) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369789605) (lf 13154222148) (lf 15369789605) (lf 15369789605)) (lf 3277149)) (node (node (lf 10699552943005363372067) (lf 774704902646890524) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1728707) (lf 1466476) (lf 1728707) (lf 1728707)) (lf 8121131109) (lf 107213927612460))) (node (node (node (lf 73733) (lf 107214463893556) (lf 73733) (lf 73733)) (node (lf 59926403915789) (lf 8264952087519248678956) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134423) (lf 990866692060708872) (lf 14430134423) (lf 14430134423)) (lf 70927023808609)) (node (node (lf 94568470126724) (lf 810731505474502680) (lf 94568470126724) (lf 94568470126724)) (node (lf 4362543157) (lf 1144019866924679232) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520860) (lf 990869990595592206) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3408183)) (node (node (lf 87421711769747) (lf 1035953268285292644) (lf 87421711769747) (lf 87421711769747)) (node (lf 139101174472885) (lf 98415686811660) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504023721) (lf 1048684) (lf 15504023721) (lf 15504023721)) (lf 3408231)) (node (node (lf 88255274414894044227608610) (lf 864776895194464284) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217821735768226848834) (lf 999897534573559844) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16443547861) (lf 878297595049787416))) (node (node (node (lf 1105927) (lf 954870336271843392) (lf 1105927) (lf 1105927)) (node (lf 104465350049934) (lf 9150395804158429397038) (lf 104465350049934) (lf 104465350049934)) (node (lf 136354475983060) (lf 9396142092) (lf 136354475983060) (lf 136354475983060)) (lf 3178761)) (node (node (lf 79724190736521) (lf 783718703803252776) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711688377) (lf 1144031961552699464) (lf 16711688377) (lf 16711688377)) (node (lf 122610245099679) (lf 7231970438291049119770) (lf 122610245099679) (lf 122610245099679)) (lf 3440961)) (node (node (lf 51131384569883) (lf 7084360455804573614104) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523358271) (lf 999897533097164814) (lf 8523358271) (lf 8523358271)) (node (lf 2056427) (lf 990882086565675044) (lf 2056427) (lf 2056427)) (lf 3482023)) (node (node (lf 2751782947) (lf 9371954881531346681884) (lf 2751782947) (lf 2751782947)) (node (lf 1794255) (lf 103366106398780) (lf 1794255) (lf 1794255)) (lf 2040053) (lf 954870333855924252))) (node (node (node (lf 1122313) (lf 963886881576763476) (lf 1122313) (lf 1122313)) (node (lf 1466515) (lf 9371954891426951331886) (lf 1466515) (lf 1466515)) (node (lf 14967087323) (lf 846753703007846412) (lf 14967087323) (lf 14967087323)) (lf 3195157)) (node (node (lf 5704687641) (lf 837765197866680366) (lf 5704687641) (lf 5704687641)) (node (lf 9224227824150620029082) (lf 9372063005305799114848) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 13288128560) (lf 1843423) (lf 1843423)) (lf 3195211)) (node (node (lf 34636696870927) (lf 8264852999531353325596) (lf 34636696870927) (lf 34636696870927)) (node (lf 1581121) (lf 12617932860) (lf 1581121) (lf 1581121)) (node (lf 2023669) (lf 891820485607211076) (lf 2023669) (lf 2023669)) (lf 3375485)) (node (node (lf 31339370061833) (lf 6641611585233067819048) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893165199) (lf 7305541231908302716936) (lf 13893165199) (lf 13893165199)) (lf 16846119099) (lf 878297596123529256)))) (node (node (node (node (lf 1204357) (lf 1135014320024813612) (lf 1204357) (lf 1204357)) (node (lf 128655344124076) (lf 8265096200508301541416) (lf 128655344124076) (lf 128655344124076)) (node (lf 121510330785989) (lf 9127854088) (lf 121510330785989) (lf 121510330785989)) (lf 2089087)) (node (node (lf 1206980094170578948) (lf 1117018065000661092) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 2023609) (lf 9150449853951027707962) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441861148) (lf 122055320911886) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3522857)) (node (node (lf 3825410057) (lf 1035933477075992640) (lf 3825410057) (lf 3825410057)) (node (lf 95509714830349899516968988) (lf 806222408020246540) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15369543845) (lf 122059079008326) (lf 15369543845) (lf 15369543845)) (lf 3277151)) (node (node (lf 1859747) (lf 9297933718055750565916) (lf 1859747) (lf 1859747)) (node (lf 11953868501719538221060) (lf 1466478) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8389566549) (lf 107215269789760))) (node (node (node (lf 2483134469) (lf 1116999922052169780) (lf 2483134469) (lf 2483134469)) (node (lf 12684992653) (lf 9297996777246626889772) (lf 12684992653) (lf 12684992653)) (node (lf 122609976533143) (lf 639588120148426764) (lf 122609976533143) (lf 122609976533143)) (lf 70926889590849)) (node (node (lf 9961593097067773902854) (lf 1143997877900525592) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362543145) (lf 8412724209487914467392) (lf 4362543145) (lf 4362543145)) (node (lf 53332690034775) (lf 78073916391438) (lf 53332690034775) (lf 53332690034775)) (lf 3522871)) (node (node (lf 120409073885339) (lf 1135033559599251558) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996946589) (lf 693632411363393550) (lf 103915996946589) (lf 103915996946589)) (node (lf 2040037) (lf 990882084149395492) (lf 2040037) (lf 2040037)) (lf 3178861)) (node (node (lf 99517413531813) (lf 8486367050803601473564) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575865442498) (lf 98417297588260) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 991351) (lf 954870333587488792))) (node (node (node (lf 4764803079) (lf 1035935129564659776) (lf 4764803079) (lf 4764803079)) (node (lf 1369121227842879528) (lf 9150422825756193669166) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 136354475983000) (lf 7231862344203410636812) (lf 136354475983000) (lf 136354475983000)) (lf 3178765)) (node (node (lf 79724123619464) (lf 1134999474738790440) (lf 79724123619464) (lf 79724123619464)) (node (lf 9150449853405299277976) (lf 1144039658134208584) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8265145767599913156766) (lf 891797397205205018) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195205)) (node (node (lf 51131384569869) (lf 8265006119719660945432) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523341855) (lf 78073916481550) (lf 8523341855) (lf 8523341855)) (node (lf 1639370194860933164) (lf 990899676335603760) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3473779)) (node (node (lf 6912598055) (lf 9372062967922403770396) (lf 6912598055) (lf 6912598055)) (node (lf 1925339) (lf 108863664521286) (lf 1925339) (lf 1925339)) (lf 8389615707) (lf 1135014318951071772))) (node (node (node (lf 9740205152082650513412) (lf 1117009268907638868) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103916265447589) (lf 9298276001523035996206) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070931) (lf 882782500161093644) (lf 14967070931) (lf 14967070931)) (lf 3375385)) (node (node (lf 10182981059645553180676) (lf 1026916382216585262) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 35738222026781) (lf 9372081021903331885156) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772459235) (lf 901168) (lf 15772459235) (lf 15772459235)) (lf 3342667)) (node (node (lf 10551960982613777399830) (lf 6862945485923151052828) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115624304824) (lf 13154312260) (lf 106115624304824) (lf 106115624304824)) (node (lf 2007219) (lf 108859034009670) (lf 2007219) (lf 2007219)) (lf 3359103)) (node (node (lf 11342766245) (lf 9297942731852075089960) (lf 11342766245) (lf 11342766245)) (node (lf 5839167571) (lf 630578723212591112) (lf 5839167571) (lf 5839167571)) (lf 68727732019293) (lf 954870334661230632)))) (node (node (node (node (lf 1335431) (lf 107214061240366) (lf 1335431) (lf 1335431)) (node (lf 33538393350181) (lf 9298167911833444024360) (lf 33538393350181) (lf 33538393350181)) (node (lf 134705007206597) (lf 8191093033839028895752) (lf 134705007206597) (lf 134705007206597)) (lf 115457138711704186634616894)) (node (node (lf 86321394720901) (lf 1135033563021803622) (lf 86321394720901) (lf 86321394720901)) (node (lf 1564839) (lf 9150593969139103825978) (lf 1564839) (lf 1564839)) (node (lf 121510733455517) (lf 8117306060842591354894) (lf 121510733455517) (lf 121510733455517)) (lf 3211569)) (node (node (lf 101165338640520) (lf 136349106503752) (lf 101165338640520) (lf 101165338640520)) (node (lf 139101174472891) (lf 98415686320140) (lf 139101174472891) (lf 139101174472891)) (node (lf 61029808365639) (lf 122060555403356) (lf 61029808365639) (lf 61029808365639)) (lf 3490145)) (node (node (lf 55528894275619) (lf 8412499009715336232988) (lf 55528894275619) (lf 55528894275619)) (node (lf 125358554259650) (lf 2023552) (lf 125358554259650) (lf 125358554259650)) (lf 7852433461) (lf 125357412974692))) (node (node (node (lf 4630814725) (lf 107214866546746) (lf 4630814725) (lf 4630814725)) (node (lf 26941189316623) (lf 9298023798844391161900) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150809) (lf 90169349013516) (lf 14430150809) (lf 14430150809)) (lf 14167680481138641207360)) (node (node (lf 96216999387271) (lf 954848892573876252) (lf 96216999387271) (lf 96216999387271)) (node (lf 8120639529) (lf 9298185939426093072448) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451359) (lf 107762474844186) (lf 69825364451359) (lf 69825364451359)) (lf 3473723)) (node (node (lf 981886983952629915) (lf 6346382606463792283672) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9298023808194401697964) (lf 16577052686) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 136354878750888) (lf 846766897147379748) (lf 136354878750888) (lf 136354878750888)) (lf 3309933)) (node (node (lf 125905424130181) (lf 1008892084880998428) (lf 125905424130181) (lf 125905424130181)) (node (lf 40136939708425) (lf 120958292295728) (lf 40136939708425) (lf 40136939708425)) (lf 2040055) (lf 1135014318682636312))) (node (node (node (lf 9597689991) (lf 116561319460936) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 9298023799943902789678) (lf 1466419) (lf 1466419)) (node (lf 6241869907) (lf 846753699786522636) (lf 6241869907) (lf 6241869907)) (lf 3293453)) (node (node (lf 10403111059) (lf 94567664255020) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 1144052852273938504) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371950412022486253726) (lf 108862657576996) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3342661)) (node (node (lf 121508719730843) (lf 9150593950447406153752) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114341567) (lf 16577151002) (lf 17114341567) (lf 17114341567)) (node (lf 69826438291503) (lf 108858899480624) (lf 69826438291503) (lf 69826438291503)) (lf 3375481)) (node (node (lf 15503515811) (lf 9150449838557864919070) (lf 15503515811) (lf 15503515811)) (node (lf 5302181903) (lf 122057804071006) (lf 5302181903) (lf 5302181903)) (lf 17114833147) (lf 878307491057238046))) (node (node (node (lf 92918464454789) (lf 1026938375871692886) (lf 92918464454789) (lf 92918464454789)) (node (lf 9002857885867424759972) (lf 7822284277342989189172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846119067) (lf 990868891083964428) (lf 16846119067) (lf 16846119067)) (lf 3326235)) (node (node (lf 5838725143) (lf 864790094165835828) (lf 5838725143) (lf 5838725143)) (node (lf 68723570860085) (lf 9127223304) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930162520133) (lf 120958896275516) (lf 59930162520133) (lf 59930162520133)) (lf 3391829)) (node (node (lf 122606218043535) (lf 8412471988117571960860) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953567416) (lf 13288529990) (lf 12953567416) (lf 12953567416)) (lf 2056419) (lf 3211649)) (node (node (lf 11342749833) (lf 8412526037910170271784) (lf 11342749833) (lf 11342749833)) (node (lf 14698602707) (lf 639585922467348488) (lf 14698602707) (lf 14698602707)) (lf 70926889361469) (lf 1035935127954047016))))))
set_option maxRecDepth 524288 in
private def p24655 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38561c58e149ba317046e84dcb8b82372a1dec38d07790ede1c683b68c43170431046238b82188a201c38f0805189e2e0862681cb09bc072428184d20a026bfc5c31afd14ae2e1852a9af316746bc43b9871a0ee227dc39109f50e7e1c5839e874b0e2c1d243a387160e8a21cc5c5087139be1f58e6e9b870e2c6e14749880a12b23a3c567098a1d1c38bc7490e2d38260478e089d871b5c3284ead88e63ab2719c0431c6537ee1f68dfa9d830f3c256474b8e321d2a75fc50d0a26162a75ec6190acd02e602e8091070e194433286e300ea01dc05b80b9076203ec1aa81d10d553aee2f282189d73150c2b346ab9c6201d415e86aa9d6f17cc22d84aa9d6b37142ab4eb3808202a232ac6c90ca90236211811308a1022e045801501190e861c5841900960e82758c0571c61368e146856d1b461aba0e6c1fd055507160e6801903893abe0bc82aa9d5b11c42c546b7851a1b4c35b467b8eda19ea730c54d1cc13aae2d0860e9c0b0e2c0228e049d530e2c1d04e9f88f605f474f4ea78ca219663b6865897972f2c5e682aa9d4b101422c4d698716012c1d14d679ace17ec6b44d8384d6360a751c85310ba18bc42c470f8e1e1d2436d4ea188de12b274fc13d1d3b00740634e9b8bd2189274cc6030ab13a5e5128a1f0c5e28a274ac24d055539e61668e79023d0bbe135836305dd3a4e48e89130c5e2462748c26b05dd3a3e2fe860319653a362fe86031a493a2e39b85590bfa34c2744c54f0b153a1e11a8e8583220862398c7650e611a8e36486a29d070ff42c547538ea615b2740c01d028539fe00f81c69cfb39c42c54e7b89fa155a337c76d0cdd39e615083769cef03541fa46e98eca1ba2338c75d0ce11c763b1871c8cf319e43b586d49ceb162c27c84f70a7d39ce0c881c89ce30e442a683d89cdb153c7364e6f80be034c0634e6d8a9a162a735c2d9043539a61c580450745399e01283d89ccb0b6410c4e6388f604fa730c1970435390e0238e429cbf0e442c54e5d8322084a72dc1910385280650382f31401396616683769caf138c24b4e55802e0502729c3d70435394611a8dc69c9f011c720c1911c8139360688dc69c97017c0698d8a9c931cf418a86c38e921b0a330c6c90cc1391e20c84ac9c8b007c0644e43846a02ba716c21b1c5a085a386c76d0e19390611a81c29c7f16ac3074e3d8716012428b83a29c7728fc051891a9c7300b404c4e378b8a170426a4e3583020da40664e33832200a2704c0990cae1dac33c81471c1138c601680769c5f0b9409f4e2d832208ea715c2331c5306440e34e278452389670e80989c47180c11881570ab2363c04d4e2189ba1c4270fc26f04da00a270ecd8f0ab1386e0f681ac8d431c643504e038072380a0dcc1d303711cfe01a809d1b1e155a26ec7190e7d136626e83cf09b138661e883d709ad376e2e083651bb518962e086249c2f0c9c2f2860e9c2b01141d24df184d20b1c14046638cc61dac32746f78dee0f2a329c75d0ca51dde6f887769c27199439cc76d0e71384629e845685bf098c09182de9c1f1de43bb4e0d88d205c40954e0b85420dfa704c0db0255381e70080988daf1db436b4e0588320e82701c097072e380633086c90dbd37fe15281829bfb16ec0dc46b98ef21ae2264c5c10992189415084389bf710c426b4df98826162a6fbc5a90c19379e1ae837e9b8316dc15a8de69b4316a430746ab83e20a346d0868e8d0716b4141417782ee0a346e086828c97192c3554df58b82177c31046ff8ee61bfa6f9c269065e0b0c2d682809be31de43af4ded857e16dc6f646958e9e1a523b1c7650ec50a1613482849bdf177c3074ded83ea17346f5c6950e9e1d9a6f4c2bf0b6e09842c981a11bcf173413a8de58d4e1d820c4c36b030506160c282a10311378e0a58c389bc315fc3064ddf86be0dfa6eec33b09551d4627884aa8e671d3c399464d8c9a1d442b646a78ee61a9a6edc5eb0c491ab632686ad05191a4e3b286928e5b1de43964677851a368433b4dd98bbe162a6ebc5b10505375613585c10bd6162a13fc26904fd0a0e134828285bb098c16e4c278756309a6e9c1a303e137462ef86228ce7064410a46158e9219ca13ec26904f9184630a85710c210e064bc89fd05fa280a1bec38105220df26e7ca11141218bc5064dcd809202a26e5c35f0c49372621883b89b8f011c0554dc58e761b663ae86d8885316f42144dc380920e8a6e0c7650d610eee1c683ba9b7f0124055469b8e9e1a6a6dec037044202646ddc2570cb21db434f46478132196c32386d9073136e624b8db78cba36d63a4870e9b670e14282803f073136c60cb858a9b5f1b74345c7190d1536b61238da89b1b00dc6c68099811e02626d5c03f03da0efc02b80769b53024405c4da7859a0dfa6d2c4270ada1c0c6d1c7730ea51b863b586e09b431de43564d9f804e00641d14d9d80ba02e26cdc1ff010d36661b585df1b09365e32b8d958ed6198a6c9c76b0cf1364633d876d0cc9363e39f87190cbd36360d8865b0d131d743444d8b87d60322145c3d107e90a1e143828b06e91c7e390871e9b130d2413182f505b9361e1fb84269b0b170426586249b070d942f582ee9b0317046bfc1e30a5535f621c810708b135ee051823a9af30abc13081a9060e09d20dcc4f30a4106d61ea81b5037200a22e4c5b70b91) (q (ReplayFast.packedGroup 6 0x5ac26b4fd982a63f146dbcdb709293f5e06880a89fab0f5c09c821a9fa7021404381db1e853f461f583f4898b18642624e1d9c3a02727e7c05d07613f36301849885df118c1774fcb8e1e1262389c67f0e253f261cb8fc78e1e1252355c02d00a2361c05b8e3100ea0d5407c825103a21aaa7e2c03502a6025a7e1c05707613f0601c80968417005400e847502ba0f640a0820b015d3efe17281409f7b074c0f94fbb8b1e17227dcc0711bd9178e2f085e307b13ede00a801f03953ed62ef860c9f67164c2e64fb180ce0fbc0644faf9a1617ec6874fad80c20ee422180849f570da46e84fa98c5a3e9e1a783749f4b177c3124fa387ce0e7c754852d002a0eea72bc45d1cad3e8601b8f9f845e02627cececb0a41334623a8cd09f3712b4259845b0be63e6635887370ab13e5e1e88e199c3213541b586229f2b09940094da580ae11746d24f938d2a1aa27c8c47509593e3e1eb84ac9f1b17cc2574f8b87963e266da84929f0f191432d468d8d1a1d027c2c3f109ad3e0e01685571f03363c04c4eed81b63bb27bfcd950d393df600480769d870efc0198ec29d2317947484f7b8446150c7b98f4a9ef336bc0d84f778caa01da761cdab0a0a3b0a7bac6d707313d5623c8f549ee713743594f7188f20f627b7c03f0a0a0e727b6c05d07be02da7b5c43507713696230845f00660efc1d8807501f60e5c1cc83b10766102c2798da48177091c05d4f6980c23d726d6c3e51b593d9e15a85ca9ecb047474a4f638df21c2a7b0c4af095a16ac2f0858a9ebf019c7aec38d0e4d3d6e2f583650c451c7e38f86f49dc300f47704f598a9e3baa7abc6650e723d127aac54f07b13d4e2b28f518e9619aa7a7c51703913d3602484191d513d2e2828f449e9313ac2554f478a86116c3584f458a86155a7a1c11d02360aaa7a0c3e10d6119d633a87129e7f0e5442a411182223a561258e949e7b05fc0c082aa9e770a440c34f3980c601941554eaf82f63aba79bc01f03913cd6356868f03e93cce17582ed0c453cc603582aa9e5f10ac2014f2d816e365c04b4f2b80a201d2794cf11012d3c9e10a821903b60d841274f2589c6124a791ce011d913c8630a865c9e3f088404c4f1d8a82086a78dc19709f53c660b887529e1f3c3c6ce4f1787c605c405d4f1586b60de2789c2c504fd3c4670083989e1f199432c80989e1b036c0a387429e070efc7814f0b87160f62784c405085a100a77ec3851df9064e0c9852709f53c1e16482809e0b11f42c54f03870e3bf2780c6571d893bfe1108dab1d4e38e277ec153081a1d5a77dc42308a13be62d982809def195c04e4ef58a121ca43784ef38e661aba778c23d04ad3b361f28ecc9ddf0e1402b83bf0c921b7c1cb4eed88d21bdc33f812a9dd7105420e858a9dd3118c0964ee78dbe198404b4ee587620e5c37086d49b630d847484137826e11f423f8db104313b8e32c80969dc310341cb4ecf8a0a00f476742ef81b6052c095410d8bde0bba084c2ab021204340144edf8be6156a76ec5fb0ab91dc627f87709db71b5423186b09db30e8c75484150b5e14342c54ed7822a01ca1d2c03b036603d427e840507493b5603080289ccb17ec2ac467b88620eda0c5c0db08c6024476a823d1b52199433d80131d3e062c7324ed5842a085c0c582d90c8a19f40964e6b831639aa769c6490ded3b0e76183989da3199433d80db02553b3e2ab8dc51d913b360288dac9d971c94397451988ba1bda288c5110a32162a764c40d07393b1e3a585649d8b054c04d4e9f88c638ce06d812c9c1b00b404b4e0988d21d4a701c051016d37261148e389b8308a43bc4d8780a236a26bec3ef00ce03323c0c6590ef300d404c477383fe02223b8c18f0d5d1db61238d9c8ed705c43a18007016d1d962a182470acd1d761f78067018d1d6e02886571b2a36a23acc061071a38ca355c02d0d551d5e0478e028e7f023c39f46478072191a3aac5c51af91d4e01a8e088e9f164c6e04743812638320dcc5bb03711c9e1f68dc88a4716ec29145258b761492290c5bb0a410e5e1c2839687370e141cd439d870a0e721ccc38507310b6e13182da884f16f421347218b7a361a2e5c5b70b9517362db85cc8c3f16e430f43b5870e0ed2170c26305c104b6049812c875f0e1c1d743b3870e0eca095c093025502ee04880ba84eb098413a40b5812202d205ec091017902de04880b687630e1c1d84097811e025a04dc08f01350276047809c8da70fc474f46978da61a5a379c7650de51a1e3b286868d931d9439346498d921922363c6c90d8d1a36364868c8cff1b2433f46758d9219d2336c6c90cd91ad63b686b480271db4009446d8e4211b2382c7210e091a063908680831f1d3c0c747298e9e1ca2375c74f0dd51c963b987528e331dcc3b847158ee61c9235dc7730d75190e3bc86428e131c643c046c58e321b12377c75d0ddd19163ae86448dcb1d7437246b18ed61ac2320c76b0c811bee3b587428df31dac38a456d8eb615b237ac7590ad91bce3aa856c8de31d5c2b6446d8e1211b21fdc6fb07f51bbe37c83fa87971bcc1e546ed8de20f2a35ac6ef07951ace37a83ca8d631bb41e5428d8d6a0a32357c6b305191a1e358828c8d0b1abc146418f8d0e063a321c685031d004e32180128c93192400946458c8a004a320c641002536761ef80911b39) (ReplayFast.packedGroup 6 0x418e21d83b6a0c30e1c22e83db0d61417e27e839e9ff3117424c410d827204327bccf7907313f3e1df8fce8cf714b433d4f779eee1b7a7a0c45d1e813f4e06a8d549ecf017c7378fd31ff11d0e06d87429bcb414c6f28f66a0bb10cc26b45d98bb2181a302c5950c091c8625d8720a0b716cc6f85059857e172a82bc1a904e918162a985d9060618120fac07103e941560e881f0a0a7164c13a505186d2189a827c62d209b175430f504b8e321d822b3c3e50acd3e7e01c8f9f1c023dba824c3691f49411e2ee861e80b7016402d868684ff0b242d3827ea08b194c03946ed8db21bb2821c79d00513f4e1b38fd29fdf03547f7474382e21d0c6c88fe8a0830cc41be4f7f9efe096231ec3710bfe18f20fdc04304ee07ec0e1503f84ae0adc12c503d846e0c3281dc161203140e60ae80ae9e3f00dc78f503788ea3efa81ac60b0b15409e23783e9204d38be23a815f1c5d40ce2788fd0a0630aac74a82e3042540be0f6822104b93ff60b488c682770b9409d405580a60152283cffd0a0d40b60338028a057072c29c81c2a05309dc0fe81c2a04f13b426d50259d9a091c8114a2b87c628aa811cf7f04ad408611b80aca033011c80c501f846e02ba80ec0d11ca1406e02382390155405e2789016a03308e4057501781a23f4280ac2d1040509f6163827c9d8f1474763501387da19ea2b3c5671b5140461ea8028a01f18644914e7f802a39fa2b3c66b0e96159a806c3dd0765402e1f28da8a0130f9c803c0610775401601181409ff3017c6c54fef808202aa7d6c4230ac214741db4f918046084a799c15d1d651d1e06380c902d608f43a34f318c06150c70e4ef584c60d4435b4ecb83a6148e27985229cef0ccc3084e6785ca085a558c47f05d2399a1d8c3df1561023632d86530cae1b8402b83dd00ea02341d84db78a86152c77a4d5589de3fe269fc04101aa0f9c7d68e769a73010411b80aa995700e41cb4c6f88320e7a61bc4f30a8e3b2c6fe4ab18dc2365402e8fcf016e108c7ed4aab83220b9410c4aa787ce2a0e27883f48767015c1d94a7f89da0fd253ec22901311d260a28748947b179c3114a3b8dba13742aa4a2f9b6e0272516cdb701351c8607f8720936301a479843159a5e182c4aa860b06fa0c542d085a90b5616b469784f1073e343c2b88a2d06fa2aa45558a7d154e113c51c862f01e2041c55789b113be12840518ab50c46058c00b8f3306d6050a516ca2f1a06087410f8a2c946305747c84a2f9aaa28bc4ef8107089d28be10e81c51a7209cc8028a82862b168430585a90b5616b469784f1073e343c4aa8315043a11642278107145e35541be89df038a34e41398fef14fd28be3058d030c1634bc4aa8315043e13c42d585a10c1616a42d68d2f12aa0c5410e8459145b113c08389df038a33924efc08105a2047a4aac95506e2340a4aac9551aa90c5667a860b0b5216ac1cf8d0f007a0df44ef8a2d1362028c18a869f0cb20274626431584b2097418a8d2c945b28ec1ca8a3c93bf182c2d485ab1a5e13c41cf89df1a1d0c560f4860b0b5216ac2d68d2f09e20e7c687823d048e0c5451689df828a12b423784750b5616a41be8ab113be340a516ca2d18de03446554a2d86fa26c45178c37014607145168273194128be0688c4c862b07a42f985a10c1616a42d585ad1a5e13c42b985770aea15bc04a87790cbe1d2c3628a31145e08ec55a81911fe6005c681831505b2086c2a083d71ec2058c06b814302fa14fc693851d19a30f8430c8560946305140a88cd0945f07a42d485ad038a182c5168a2f1a7e069c1be8a3c945f197c36284f11a5e16b42d085f319ca09cc18b8a310c7628ba802c1a313f92ade3b485cc95632adc1ca8ab0945b0df45164cd1828e3344256500388de0fb426a47558eaa113a800c057077e01d202ac0550d5939ce1ee83b0958307c46f585cc956b39cc11d49df8b5a168455a89df06fa255454249df86120bf41be8a97021a376c4ef8ac9097a349a55ac5ab0b5218ec317837d1bea28fe55a8ac1072a2aba4aac37119e9253e51f894f01da03ac53f494f9282253c07889549b4713cc6d14fff80ce0fbc1dc49b1935e26c41ca89b49ffb173438a87609ccf399c0a04ff987d20fd27f7c3951505319e2d585a108b129e621183df1f9d28fe4a089a701de26c2515c1711c0522fe11a80aa917b22f445f83951185263625185ab0c190c46265836b0c4d0c360b080ae86030c34188830114f126265158a3513120bcc4c64a3594560bdc17e8a2c9457262c5158309146928de7fc8fee94673fc463346d18da228fc51982f3146d1b463688a3505fe28b2368c2f9061628aa34dc69b0da10406082810100513fee01c80989ff308a47f8476b9b2636541f1876a9b5f0e646d781b288a717142df84529fef014402e8bee9e5300e47944ff584da065c7564ff38322010c0e44c5f8b660a0a629cc5318bd34ce118822f1a653fc67f88d55045634e27f8c225044234fa7f7cc5518de316e10f8c5a816b014405a4fed88363ab27f5ce0f0e353fa602e83df017931561148223044e31527b3c5931ecd3f9e01c8e07072d308e02e805118453f9602880769fc70f5c05780190431314e1168c529fc301a41dd47818f021a7a323c3850c8d3f7e06d8f179e2e36443a14727871a3da4393806701ad3f7611485589fb7))) (q (ReplayFast.packedGroup 6 0x25a072c401021603928a9c35f06b217c26dbc0671b6d40b6136826f071a40b24f4c27313d1454613582691542269a8a7c30913f5453611a914b85360a64136826b049e084a482c26b04d223fe47f890505fe246a8a4cb1303da2ed28a3c8d1034e23fa8a2c3c90931450e1c580491c3d394e72981429dab010476a4f4f84da09a47a74a81828a054c0a38b8315022d6a76ac26d04de0e3476a513b82ba2a0274ec47b1d39424602f913a954326ec17f89aa952b057c540c475212129ee1358269150229ec55082f3151d29ee135826905f20c2c53d4a8184d609a45408a9505fe2aea8a0c231223144fe216840284f309e428a81c49c33153c70c440381c6100a89ec17d01993e161e884eb08563862797c47b02fa3e12733c0171e5d39161728e6704260f4472251018bf64402346c68d0aad44ee1c580451c3d44e640581a7102544de2c0860e97c7185c26a4be197c22f8c1555111971e2e4c15550358206061a7a1cf4303d2022a304c609206915ee2df85c30ade15ec8885135834e1d3a3a4d0fb09da195c36a87488807104c201506d80c241b2899c0e3028110be2178402a2633aec84450fb87d213b487d512f8bfe395a896c3d7096144ae2778dfa9d4313b47504f759a42053466346ab9eea1aaa894c26904da070a81bc15f206d449e18c837aa24b0f9c1dd500585ca399c10983d72009448e1c884f907b1438e13490e2a243108c7394de58c52379288fc1471911447628e90129253185c74986310c6624a288dc26b04da086a84dc5f3213544662fe90c295830afc5604e019d8a380476451178a861c8a7c0cf810ab944561f186b0a22717ec86150bda17a197a888c51b0a7d443e1e5910d9b6a1262885c23d215544267a08f8b0e6e0e5488051078b021832760c50f22090ee6304860b1d5a162c209842d1d82100c00e83b8a20b149c78d4edb9db63b82881c0db025944062a18554a1ff17f42ae50fd87ae153485184131ec11aae32886650d5543ee23783b0a1f3150c87bc5fd1c493e0601c8f80a1eb3c140a14eef82ae3bba879c6590dae1d22878c50f0b1543be2558df9883637e284dc039095612bc20281452135403602f80d31b353a2610d8e611d113f360ff8e2a9def051c8708ef69c3b3b2c82785628eaf103422e8fcc8e47054c2fd8e1c81d30efc758407581d201d2321c3db212513d602b8039011e0e140a380db1e52025c3ab859b0cae1b84320900d03aa13d432187230a1143b67a290eb8e82198453e50e98e82198478f454b88721152233c54b08ce1ac2873c5a90a350ff61fe84389b7736ec53e446d81ba036c23650e58a9e0852871c2c30555366e0218d9aa1c30f8484950df87c23dea70bc41b1c2d43762a18ee11b8a3a62389c4950e260bba86dce210ab9436677086db1b6a1256231840d0296125286bc2270c06157224bc5f3080a12ca0a7c603029e125a6dbc3ef077515262a48db6a1ab16c414050d38b7e115a868cdc50ab5433e2a18f40a19b17cc259412d85b204b2865c54307ba1ac27bec54307ba1ad2798c0331b66141411181ed0dbe3cc432a8f7ca193089c3018f98a18f0d7c31346c78d8e0c5a236c46d0de94316215858a9c930dc472450c38a861562714c047046a38a2074c0e90c8109de0c8823304ee072a85bc543216d430619b81c88ee7010c3b950bf8dba42f626e855c9ddb024c77650bb86ba0cc41bb50b98616379285bc03f0a0a088c75a50b584d209b40e450b382060aaa74cc2271d313a761f8817d1d3a050a858c5a91bc2146a7ccc5431f31392611385fd1c921562363c6c70e813dee1c28f7aa157064485550af89d611bc0b084ac839b07dc0e650ad807e14147a5868d036142ae1728233042542a620684949fc713742ad4e55846e0b940ad8fe31caa02ba09fc15d08ea04fa849c0932125429e28282230aad42962b286fb0e6d428e7f684ad0c163ab27f6c4af1fda12ca850c05f0086387a84fc14702a6330a84ec15302a233fa7e3c40d1f8e3b8284dc09d1c020e5a84ccee10cf20bba1dec5c30779425e1eb84aaa12b0f747e1509388d21ac2848c26f04d60502847c45b0c2e05ac846c4ef09b5422e2d88df09e0b11fc7825089843236c410a4f798036009c0e14347867e04c41a34ebd87c23af2798c03f1ef13bbe1188f30946b00cc777413787ae04da180c30114693c662348f189c47023c7114e1b8062386a7e7c3df1f9d379615a8de4a10f163c2e64d33845234ca0c7c265031d190e132864287f70e241fd46ef87121bba764c03d1d911d3e130874ea0a70ad4829504f869e413a823c353208d2aae1198aaa9a73035469c4fb3856a3eca797c4771e5d3a7e0a58e9e9d6b3ad41cc4e3587e238d2842c0491d513c6e2a68f1a98bf0b1c62f50839276247431b893ca1030a040e2507f86b6093a7c3c2c306fd131627184c49dd3053413382631dd13c8e133826500723e1c7e04cab80723c8c7e2474999561d247e0507d870a1d5a83dc40d1edd41e620680f4a0ef01240574e1b84ca098470d4f4b84463d2a7a4c46f1e9141d623a815f09613d9e0698f66a0e711747ec507189c23f42837c169117141b61f383b8a0d71d8c35e5069804e0852759c0d51d65181e2d38f0688cb1194326876f0c0d397e1c78e5ea0cf0fa41c6820b1eb93d661c583d91ce23d62832c5171ad1) (q (ReplayFast.packedGroup 6 0xb1c08f807d13be0df40f185a71c560a0a0f1c2c7023e01f403789c713be03dc73f837d06560cb418c832f05e214fc0f18ddf07e61244302830515c2122c2a981a30b92163c4cd8a488b932bb42468ae6860b1d8c45e830512de2b8c5518af50b2e1dba182c58d060a286c50289c90b92412c2ec43058b1a0afc2e687610e321bfc5348a5513920c1245ecae515e6288c53885910dfd1d8e2a9876315b6289453b8ae704a20e546ab47638b1e1d8c74b8a0714521724786875e8ec7163c0d182bf133617345338a63072a15aa302c763138a154c4e689d513b2260c31781a30c091d8e4bf89d113a6267c2c686ff83a209446f6449186560cb4197897b015e312207bce7f06fa0cac1968319065e0bc41638d37092203dc4ef86ff023d1c760a98d0a8dff0dbc6ef898b02a633c43bc80d30cbe348c64a86a122b503de37f849106fa0b1c089827113be047c4e3807d0e3a38ac01a8763044203dc6ac4763806a03dc6a2471d858e047c03e837d13be044c1388229045e38ac01a8d3501ef103407b46ff892239fc1be82c713be047c03e8095143238ac62c4491858e047c1be832f065a0cac37f84911c2a054c46388c3117a154c687449191d222e424888e08dff34dc73f837d06560c6419782f1058e1bfc6cd822919e11bfe47388e511d21d8c3148ddf11d513a67dd871d09d115ae3b387610e521bfc285856b0821366e73f8d209a6f3c842d3837d058e0a0c0218d37010238aa69bc5a706fa0cac499c2c71b360a0a3bac29f06fd1d8e47488e7126616543ba87630b912926536848d14cd290e037811e943335841178e2b1a6d285e826819503c2084a4bdd1a712f6411c524497b8922123c521448b9432285c247848b12f5286650c8a1f091a260a62cd16918fe088c62c504d832a404410c4a17942e25f2823c48d148924ce47488db11ce16342ec4925924a24cc1ca89209cff0df41958e7f06320cbc1968449225a0b1c1bf835b042d39fe1be832d065e12cc62f832d065e0c6425783d71d09366e0ff8e7f1b353c86163811e9ae335c44be43518c6a231207bc1531f8a3c8407b42df86a20b7a6f5c4bd06ae4132182c3050bb11dbe786876f0bb127162c7859b138935c64c284bd12d5265e16385a70501264646388c90c5223124c5c997132226644c5899512e6165c3148f0d0ebe41624e0ce0f208d268e6f589a1857e07440f9499b84a235c24c3c6350c56275a302c605138227144e889d5134226541ca855304a23562302c5c9057e1d9c3b086950e3207cc0e8899f1336268c3028986a35b008c10d4aeb88ea12aa570cae1091a123c5724ae195c212445754a17942e124450f51ab86ba061a8d4c62f13b1438e4e589cd0c52273a6b8c1d115812bde57b8d671a052bde2ff85fd1ae12ba626c896d1a012726317863515ed078e1ad85c303c6438a4e3ce15023d25c63148a2092df2bd4579862b15d125b64b6896f138e13044e7496f897a12ec4e4496d92de25b425c8970a34f264c4cb848b132146961eb8ff109bd468e68391a18bf6395a8cfc4791d7d43ee30c84e315a93f6e1df90fa816f02446ca86b1016e116c7ed474988de1d22788c475232929860198f111c71296e52d8a610c6629928cec041019e02aa801c5e70c4137ee2068fd88367076c12741898b66072a034c4eb08de10c47ae8dfb200601a40c441af806201ca001c1b3000606ba8cdc5ef211112062c2857f09014666886873ca32f15c42bf851aa32b0e341f383d8a3270d241a588eea3230a7c14882029e1b1ae416e4d919e1a3644515518f802a3aa28c6c0451d511a0e16281b70d053dc61c58f711db1462e23f847d1d7d462626b84d908f23fc26e9c1d104a2374a8c3c269058a0aaa8c2c2ed1d113d3e14982a5023d0186022806101112aee3188aba8c870e1c321476587ca1d921a9c04b1e9d0b761a982dc880711c4201427983fa09e289fc47d227d062e0a5818a81730f7c05c474787c21d1a61bc503186d3d861eb8f60a307179c1ec51818cae3f028bfc0db02963c5a865c52d1b6d41160f6802d1e3e363432d800920893dce2a183e10ac936ae1c390ca82ef0d5415e81d1022a05da6d2c5431ee63d122a4c2351fdd102e1c38033077e0e5c1cc8dab1b4a101c20585490ded45f621d8ffe9fbb150c7ee517b9cd2011427e8ea90ab610148a25179882a3aa28bbc405073d445e1179116a263064489840bb87ca02ea8bac0d51e6545ce2788475083212ac1cf85a90716178c30751718bf6180c6834e8584663a128b7c40d02a628b26dcc1531b723b128b6c037013145ae18e8218a18343040e34ff186d2188a699cd331fe145a611082291a9945968b28d0ea2cf0d8410c4abb8c5218bc55d5165845e08a469a4ee780723b9c1ce51639a1e31841118c56a047408c6d4420b871a057423a84f1227e0f641058f6109f20eea8b0c17105de36447b6515f81a640ca3abc1550ead45760178074a2b7091c12c51599b2a36b2085c039070a023c23186b10cae042a810c161204142e62a18e9894ff0fa453f4ef582fa136a046c40501192ade0ad9018935703e477a8ab6931318dc85c430784ea3e4c0f9430193120c0418389a505ea269a183c30705f626aa082c103020a031a8abc62912354556494892c9e6f03241b380c68bbb010c79b808885bb177416e410b829a) (ReplayFast.packedGroup 6 0x9640f680a080ff2d445aa85830aee0a64147914b229a08dc5a183790c1e2d1c0f6893680b701fc02d828f053a047a0d2c543126a0692050cecd0cca19ac32c87390e9638e45b180a10a861d940da8b351cf624ca0dac62d218502865f28b2f06e2011c6818239225101fe02d80a100fe091c5cb407f84d609b414d8299049e086c2a0914b00f601fc5898b15162203f411b823315f6069658380371c4a45b432f86a10e960964316876481fb2c4458a85830aee0a641478b0b06f2183c497407f8532160c31180b504b2095c1b781ed172e3b3433286590e7203f41f981b517ca2edc7a289cd00fd03f60d288f2816b014414c85830c460a6c147829d0d3e1a7439c8d951d9a02d46d48be117ce05ac1e283e31cca2f7c8138bdc81430a64147837f01420f9c1dd801504be2d4c14d8299049e160c2bb826d04d6452c10d828b01fa2d0c119890881fb452c57e803101f9097e57e8b550532160c311807b07e6452c12f8b4303da09bc11b80d684df09ac134823b168e028c1b8838084bf42d41198537126106d652d81b500e225344a38633129106d64fc89f10c6627ca050c2990536093c14e806d0142446a0d2c071115902865a9826d04de40448a5802b01420a2c07ecb510b0615dc07e8b17046e242207ec54316aa09ac1348e25013217cc2fd865f124a2d3426e8233068228147a284a520bd028605080d680b701ec14d8299049e160c136826b201206d43b486230436016c5a98b5116aa2d0c5a580fd0116035458b916d0cbe1374502897f1e8903f6136826f01fa0a2c03c807d202103f62c385830aee0fcc226853f0a360114754843f131a24442ec862d2105016e14c85830c460a6c1278b97048e0244804806f0b0e15dc12f826b04d22454478808b11da23e447788fb119e1e4415b919305e616ec0e982dd0d7a1a4c02d868703e636b40d381a50336199447b80130a3603f40228ea9087e23d248ac0d5122a1db45be49158cca19645b1916d163124462c3857704d2022c8a38917121e24541d5851b1222011421f8ea88ed30a64147837e836b01bc03d8a01036a1da2472c8ed05e623ba3b4c19905360a6412785830aee0a3c13582690a6e0de4307876911ca27c45268a5314ba297c158859912dd2396135826913920adc4c48a5114b229dc53a82f30b2623924c4c2b704d609a44c48a7314ae293c0e982f90b320c1a4c4c26b04d218dc4c48d0705f2292a4e4c9ef13ea26244fb47698ed2094c4e38bcf048e2d1a3b4c2990b06188c13582690ed22b245448acb15362b1450882bf0b1a25be17f88e583a60c1a3b4c8e50ed2246c5618ac707e6157c55d8be68ed3074413582690ed22a1454b82b10b320bfc18347698b1a268431486970ed24162472c26b04d227f45018a0d141e0bfc6f241b580f6010c119912880f714cc2c1857705360a64147829d0a7214f4311807b036a2f845e18be7126a0de43078bcf11ca0dc42fe83f315962aec56349358466452a497c3710bfa297a0dac5330a7214f403d81ff20ca09a40da83e707763edc4978bbb161200cc1198bc10a8633e45dc85fd1c4a453458f492f8a6614e429e807b04d206d41f383bb1f6e013c14c85830c4607a41478901125e0fcc119837912632d545a885830aee183c5a383710bfa29ec565862f158d24be48082990b0615dc147823306f2242630789249203091c1f29022836b14cc29c853d00f607fc14d8299049e0a74036826d04d609bc8a581b504351d8e314862b14d501fe59a8e39162901ee14c829b049e0a3c136826f04061d8c03f807b2022446a3b1c29b051e080c8048e690532160c31181e9049e0a741358269125e27245f08be7176a2f4c2828909120224c449a896f056a164c3b182dc939323dc50d8a230a0a2d0c4e48ba894472d244e48bd094372d444e48bd6925f2f0c5d08bbb1782141447bc92f11ee157c49a4a199a063b3c5e347798ef23a9c0744a0797422eec7678bbe940b2d0c7a58b489403010c85a49fb86e209624eccd951d99274e5d181ed161527465d085051775273627e893292eb09ac134897505ee453a4bac26b04d225d41798976939301741ef82472045271e1358269140209ac13482f9061627ea17ec5fd22a22a6417e8a86938b0dc45b7499f962a2394585499b8f4e262e31887a292ff13f4734497b94fa45b401c8ba492df160c2bb8299051e09ac13482f10bfa0de43078abf15260bcc55249378bfa0dc45074933808e42d2493cb4906a62d0a485cd9d06e23dfa481c90305e6242a492cb55168e23961b8890491c3197c38c84dd080a43342ae48c389a60dac08786250b0210e21aac35501f21ab245ec2a306fd1dbe2668e9a8ec741ac2e644f789ee086238ec3191d091c6601c8e0707391bfe1c7838b095e1082302c5f11cbd176649089370756249a053c2c706fa0cac0538dd70632124472e45c98c522362248c35b06fd122e15f85cc860b1c7462241e3a13e378c62440f79876052c63940a7858e047c1be832b014e03dc2d9893281ef029c62f837d058e277c08f807d1c55029e1be832d0656078c163811f014e39fc07b8c49058e078c08f837d065a0cac05389c7060a03dc197848b124a3112245c5fb18a10c160f180f706fa0cac19682c7023e3134053c041014d078e0f182c7023e01f407b837d189a0cac19680ae83c7)))) (q (q (ReplayFast.packedGroup 6 0x370c024838b16be2d6c1f48f4d1db213bc7b88cc30bc6179c29c8537199617ec74b435399760e0460081ed067e30e41e28d5506a633121e2ccbb01a232248128cc886a70d4c1c08c01077e33041c28cbb03da2a9c6648cc30a863d2c85683e108ba137400686b287030cfc61c804119762d7c5ad8d3f1ece33046448cc9048e1db43358d390d4232f412c837119950d4e1a98cbf0a0a36cc36e84dd1e8a33221a9c35319820e046008cbb03da0cfc61c804907460f1429c88d2878b015c65d81ed0062034403b8c890c9e36541d9cecd19910e06664833f187201245af8b5b07023d9c6444381867e30e473484fd06a6330465d82470eda199433587390d4234e406a8fef0aba096465e88f3040e0be44834353867e30e41a98d3f18010d4e19f8c391b8632ec0f68cc921964094644433f999232ec19f8c011c72195c32f86a109ba07b40478f4b1fba3d148178cbf09fa365465d8ecd19122d7c5ad83eb073e0d4c6608dab08b63d621a9cfff1b6e10ec2998531199618e431b8a1c867f332401b833f197e011465d83a309fa43b219fc037197643ac7a5432d8122445217ec59107ee1c92084c36702110b761b390b2853b16641858274823303ec08c426f814605a2136c5a705920a0a12fc32d132d06d61948e90834b0efc1d9407b8a860f9437b405b96ce069403d805b043a097c1118227163a2e8c8a5805b043a160c2bb8299051e09ac13481b484bf069403d805b043a160c2bb8299051e09ac1348bb3165e087c681914b036b034405681610c1a0dfc19f41a580f6016c1148221176501ee02d81a5045201ea0d2c1a500b60874136829d04d206d40f485390a6614f40e5802b008e012c57d8b21229636dc5928057077e097c1cb8ee1080a2c9c81984f113be116212fcf7715f506d60d2805b043a09b41358269038607141a9802b008e13f429b852d16422cbc57d914b042608645988db7047a15045928b3507ba0efc1cc86dd09ba1d2c88085551d723af459386290c562cb42768ad0834b016c10e804303fe44a207ec75b1c7102d656a83f3124502962438daa8143373c74b862d0c6e18e4577405b80b601ee14c829d05360a3c888405b80f6016c0508b9d172e029432f8e39160242445ba8039016902962a1828f05320dfc135826909ba444c7ee91411e8a2e0c2f98b6f09fa0cfc1198b63214e31bc5ba408d805a0efc0468fe681432c6402d80d107d60a6414e80a1046e39540558015018e35540c340a18536016c03d80a1051e034472882030b0e15dc0528dbf0a3603f40d289d317462f1c28289ea834b0a3c2bb8583053209ac134860f06f21b4207ec26916222ecc68181ed13d1029614d805b00f6028414780d11ca2080c14c8269014a03f45888bb31a0607b4139897506f227f207ec07b00b6028414d828f040603446e680fd05320a742a181a5174628648198bca834b15dc14d828f0406160c14c826b04d206943078379036a0dc417e41b584be2c520d2c299051e09ac134897506f20e0207ec5870aee146c14d8299051e0a74134914917c22ed45e78bd304e614144ff40a580b601ec14780d11ca20fac14c80fd00420294065820907b20de40da829b00b601ec050828f040603440d2826f13a62342137c05b01a224120d2c1b50536016c03d80a1051e080c06881a506e2271c4cf825f83da2eda0dac5830aee128430941a584be01ea052c05b00f6034472880fd0536161c052902d0a56028414782030b0615dc14c80c52176188c30781a5036a271c12fc9c51a0d06d6135826904a623944e941a5834a24144e941a584d609a44f88a03141627f45088a0f0abe0bfc5e740fd814a0a6c050828f040603441f585870aee450c0638e1f0a3642ec3cf80fd036a14145888d03034a2f920dacbd5161a2f1c0d2c37103da1fca07ec5770b06183c5d98ba3176e0dc42fe885a814303441f585870b0615dc14c828f1cde424402f919d00823acc85d8e1f046a08dc28d879f01fa02143118bb70c1e0fd422680a081fb160c2bb8299010a188c30783f5089a02845f2850517a902864e2885910b618a442e407b80b6028403d8b1f01a22f0480e80fd2066281a07ec05b014201ec58f8bc101a22f0c1f58dcd028a33e484283f5080a13842528bbf0bf6444c710849a81432f0c2a18bc080f7016c03d80a101fa155c5e040fda1222eec01c87410cc202d6540809c814301ec5848f83178101ee5e0805b00f6424480689d080f733e427e8b09005a01ec0508ba10a0a2eec3918c6f177d028613481c521ee08cc675407b9612016c14d828f03d214cc1018db71ad22ef43bc8bba80b72d9c03d805a80ff38e46c78f4480f701ec14d82990b0e160c29585310a5a188c0508b5316aa2d4405a8afd00fe2d4c2a1826d04d22c5c0168e391c4a197c32b85fb0bfa1a845a68b47152a2ce407e8b43124e07241c2801521c23d745a740fd83da40bc3168637144d02d676a8a011cd22c5c5a190e91409028614d85870a5614b428e807b0532093c147829d01423b545008e69222209b413580b516622ed45e9897b0a0a197c26e8f1d0aad02d612383e50a8615943a286590e7225ec58e8f4b16410286296851d00f60a6c14c824f01422c4c58a8b11048e0f942a180fd0aca06943a28afb0e7224cc6e18b071e962c32050c07b172e01441238901016a) (q (ReplayFast.packedGroup 6 0x88c173c1ed204909de1f483d8825b08740748c4d017e340c10f812d19c906760e581fd1df104b62018fef182600bc6e380d11932014409680471a5a3b3433286670dae194c7708f2b00ee348408981e909e238a472084fd0c0e3a941cd412d9fde304c8328d0f077e3464697895506fa011c05781911a0604b471481cb058a0a042b885ad0b6606740ae8d210bfe1034559419d82ce42242789096825b0f9c697838d1b8e034464c8091008e02bc0a28fef1826145433d8d2707c604b419f8a2b02e211a4768412d870a2e3c5c9815d026e34841ec845d0bfe138c20685411f1502fe0748c4d017e339410e8e55067e04b464c82771a1e0b9c609819d077e34641f38d2f09ea349c515817108d219ac334874b0e2e34b41f186190766131c28e851788460eda27ac05103da13bc80984311a5a14c476684570cce044c32981ae833b03a462680bf19ca087472a833f025a326413b8d0f05ce304c02881ed007e0e140498fe50ca21b5c1cc819d01b6004a173c21d01d23fbc626418b80ba062a13bce55067e04b483b81611a4242140248c99171e2e4c76c854f04ee08f48bf8d2707d23dc2096ce55025a0cfa13bc215042e065c1738eea825b0fac06880ab015a36fc00a81611a1e031c690816b20e21c4a05fc0e9189a08740c88047025a40a405f412d8aee06440238e55067e0a9414f812d0432084c50b83d1047a092c06c80af1932060c0a28f1701ca4694693412da07634840c880471caa0cfc27a812d039502fe05f827709eb0b6427e903b1a42395419f85171a1e0f0e74f86791d9109de05f903b1a4206440238e55067e2e3c5c9821904260f441ea83d7047a04240578d2d028a036c80e8c99049e3c5c1b48d2709be136c07284e10052013c6d686650e1a125428b8d0e817f40ec69085770322011c72a833f171e2e4c71481cb04e209ec06d814b1cbe04b410c88bf0a9a34b42c5821303fe304c01780bf19323b3483286651a1e19bc83c40bfa06202fc2b4412d8296036c13882d906423a7c83b867d1a1e19c4206803d01e903a61108229044a340c672812d01d2010c7e640e984520894681822119ca04b410e8c13078634642c38d0f077e03a411e90ab04ed03a667283bf1dfa34840748017206e09de19f84f51a5903a61df8efd1a422e3c5c982771c5607a40fb80e90ca2193c32c8d951f8236740a38c99067e3abc71745878452088427bd06519c90f0e60984f71d0a2aac33982d9067e08f40a383c31ad2343a1e1cfc10cae36546c98e33078611a46c38d271ebe326227bcc130a820f5c6968d691a1e13dc00b85871f8205140a38fbf067d161e32f86570e9636547668c991b6e3d7c28e8d2719a234ba27bcd691a1e34b41eb9105182615dc0c88b8f172609dc71581cb03ee09ec2c585871f82195c6ca8ecd1932184c81880e10b0e3c2483e412d84520884672812d08074194687412d880608a41128d03044233942bb8b8f172604b42d790f0825b087411482251a0608846728403025a15dc5c78b9309ee0cfc555854d02a6162c69085a920e913de0a3812d89fa00e47e0865b0db20e7420286571b262e3c5c98cab1a4213c409684ad1f1e116c23a8e8522060cfa096c19102be0cfc06d84f709560f5c22d812d1d0913de304832909ed100e01c84fd045208846728191044a340c10e8403008607fc0e18cab1a4211c42c38fc10cb61b641ce840509e237742564587828a051c19f82e52265100e01c84fd0452304c2c38d2d0c260e6479486d50dc2176402b8e730846054c0a38d2108060cfa309c3bf0bb334642168ffe8b0f08a460984fd04422e345c880951932035c2c38d19154e32ac690458780720f7c1df86aa8aef153c1738e8488ef0fa423b83d88ad30384014440b881626e44de862f1365102e20589d70c66272a205c6310c76273a1e2c5ad05010cfe2b483c5067e08747f743c5867e32ec1e28cb90446331a1e2c56919760cfc10e8cc7044e32f41e28047032230045af8b5b1c8615dc2a08cc90b0e072c1908213047a102c76c8cbe881732ec19f821d0ad2331c1138cbd2076330c5ac8b5d070a3934644809107ca3b34332866b0cce19b436b86b50e96194c372840b08ba1594660911d1989161e2b48cbb067e08746638227197a40ec66184fd0a2e32fc7268ec91912276436a45778ad232ec19f821d198e089c65e8e43008e06447438321039614e47204569867e32ec61c8229198d0f162a782e71d0d0ece1f182470c3215a21c0cf37030d0cfe19f8cb90b0e0f146008033076630e41c08cc1077e026432d86d90aee3b846614577876630e41e28c01006602641c08cc109e2023466443b3867e32e42bb8cc707660f1619f8cb90a920cfc65c8c39078a161e8328cbe878b332401c838119820cfc65c8cbb0132195c6ca900d0eda32221c0c33f19720e0483680e50eb10e061c0833f19720f142bbd01d19110f1666383b3980233240288cbb0a863b3412385670cca19ac39c86a10ab209643168cca870330e46008cc71976372432f874b07663d7c6db8cc9198a14742a183e1070215821d9cc391802331c65d8dc90cae36541d98c88867f0cfc66343818c32332a1a9c0511fca198c6d6433f99760cfc61c8381180207b41a98cbf078a33146e184fd210a10147a68cc31996121e22e8edd0bf6138c7c4873c878b) (ReplayFast.packedGroup 6 0x11bc1c5841f082e1e42483c575226d2416013821891f7009409e8325028523e67e58ec891ef16fc2274751a35a0502000c2291202091c0008dba8e430b443a847078bbe3aaa348c2cb1bbd07ee0c8823303f5142684e850902aa312205fc0bf19e9142684e8c42896711ec1f88ef486b70d741ad80ca84bf16442e641078966041c4ae837d06620cac12f44b38a7a0b3c1be8a41020e257450a82bd0a6e12442988ad714ca2b640d18dd3096613cc3488adf0e2a16542a98508891b16640d0848d04e912ce19a832f04bf097c4e1448d9f2623da183c2f106f9097e0758a8a820f113456a83071516097c05389c30206041c4f084d9159e12ec2258acd1be612342598d1e860f112c56680f113860c1c2cfc33506f90c1e1678adf060e0ac450a89231c16277a183c3070a6e2b5a183cacd060e14f450a43078b3e069c383806f060e074c2988ad88e0f167c1678445023e1134567810315aa39e44f082f10e4209d43258706860f069c18382f105fe2a741ac8e58836b04c41b181b486ef0b2c1bb48f784a2415247ac0e91a62344c2a1824707ca00e47878a7d1a3a197c763900691e711bc257428d8b7a0a34382842891e3460c31141598e3a0562477c2c1210d23b679c80cc91cb01c445647cf81de1f3a469c0f101da1ec23e9d0c706be0df419883331b4e0dfc16787d3099a0fcc22b47d3947a1f4c2b886228fa70fcc3e98276919f1c7462248bf8f7a03ac3ea48ad8b3a069c1834813859e377a3e9c6ff08b11e467aa8e7c8f0f0d2c0e882b71e691e162d7853e88a3116422885cf21891dce766824707ca3d4a339c1bb0ce51c6e4e0871a8eb7171486943cf879e0fd2034cf5f00d11d460ed82dc8e4b00e453e400b9b2a150c358800b1b591c760a3833e8d573fb485184130c1119f61dc8fec8cf717142e183b68c8f29f46cb8dac861b3afc63742218442411208dcaef15e218dc55e407785a20b4c22b40758716324403b811b09fa323403a8c3301d2191a03ac30d046e0c3403a83d5004e006c337d16b015d0c361be8074824b09cc0f68dae823701d4092811b191619bc647830d06ee0b0c13988348cdf323464c811b1916049403a83d3004a088c4098331063608dc3e98141223e30ca08dc66f0466046a337c01b004e01d4337830d06ed19be16182cb03910c3603a83d5004e0c32092cc9900ea0e2c64883d5004e006c2828c8b024a071c0e4832b0586103a092c07507aa009c1658125081f0ddc186c35906b6086a092cc99071632442828c8b0236087411c867d1865046e03a83d5004e006c38e81ca80ef326403a838b19220e346498027003600841df8bf900ee04942828c8b0ee607fc08d80a70391049603b8c99191a0e34649838b19220efc5fc840f00ea0df41e98383004a1e1c40990410636326c3e98141108a0f742a18f45067e1cdc09286b080ef0e34649838b192232341df8bf9081e01d41be84fd061901d603b8c9900ea322c1c58c91191a36cc36e84dd1e96326a03bc07519160e2c648838d19260efc5fc8c8d081e01dc2828c98881f08740748fef186501de646867b193a0dc4647838d19260e2c64883bf17f20c3420780771865103e1c68c93071632441df8bf901aa1e7a186c01b004201dc61980d5039f14e40434077871632441e98391071e2cfc59d807680eb19ec1c58c9107a60e441c78b3f167619bc27e8075043a323411a8c33193a0dc4647807799561c6464a84050c121d4203ac66f09fa0e2c6488075186600e403b83990dbe198464680e9013101de337838b19220e346498391004e006c1c78021167e2cec1df8bf903fe022428a81c30d5637c203ac38b19220e346498075077e01da03ac07500ef3fbc5fc4075871e006c28a838b19223264057814509fa06641c68c93004e00cc02b83990db61b7c30a865500ee07a40e1827100ea101421080f52072036c19f40758716324401984fd07321b7c32a86d5071632441c68c9300ae006c0198077015e0e0c408878510be1c9403a840f081a073c64a8ac1061a181c434466f8cf619bc619875b046a0e2c648838d1926009c00d81c703fe2fe41df88108eb719bc61980270036087405781cb19323234392c21d07aa009c1138c8f0da30c8410c466f8cde03a4646466f804e006c368867d039209ec2d6866e8da30e441c78b3f1676162c2bb8c8f191a0dc464e467d871632441c68725192519ee1c8838f167e2cec33d867d18661e44368875b04f61aaa368c6d10f2319f46198c99071632441e983911916141411788551c02146c64a85af0b521d423adc38b19220e3464980270036072c0e4821d0e4b07a40ff877917f11b4633d8391071e2cfc59d85150d5715dc2c5467d99320e2c648867d1916141442a83910a3616c441685af109e19ec078840d0f9a058464a467d8cf60e2c648802700360e3c81d8239192a10344278189884214540c4467b8716324433e8c3300723264647867b043a327487c8c9a8cfb0e2c648838d19260f3442683bf17f2035454186110cdd19ee64c880f044e323233cc395109919be6478c9d0cde17f464c466f993a323c646837d06e2216a334c45d0bf63c92331c1ed00620d4a309c5e31c7d17660eb855f1bf9161e83380688ad317ec86d91a089eb101482f44c784523d1439b87411b2a19846d6800114f9100e1118cea8737))) (q (ReplayFast.packedGroup 6 0x67e42d803f07aa009c00d81c30a762164314885d13f219ca0c5c3d506523a12093c78b0f520f5433781270316216a093c38b007e281c5008af70cde049c2d188550a7a1fcc0d381a31431049e1c5803f140e28044ff8af70cde1e0c1c1838d10b218a4687885d0bf6288c299853910ae213442a83ab07520eb42a9855110a2203c4618337064a202c3ef882d107a334c0d5819f024e04a47694a238cde00fc42c863510a618a442e838b1a1e227450d8855109a14b450b88569437154c0d38a19901e0cdc4164a178cde0e2c1c7838d0a3a0eac29f8851232e1322503c03f0cde281c50ac859141718d45058852941b1f7c4d587b294170fcc3cb4a07871600fc57b8a05804e006c29b853d21811b4619b86d08f531ea4501c03f07163eba500cd450bf635024ffc38b071a35bc2fd8d6c8f530f543d4878b0317184419e802703151ea63d489f48d2700fc4518631114e0dce1ea802713f90bd640b8199007e228c31888a7057619bc1c8802700360e3c40281c7038609542d88dd50a5a21241e1834905ea074c0f886930d9e0dca4fec21513f30f540138ff10bd608624f5c38b138627aa4fbc021079a0c4406349f5807e26264c4888d07e61e924ebc33710330e2c4ae47a98f161ea440c89d713ea0cdc13f49f593ae14f441c85a3113227ce40289f1834e0e2c66e49ef8b4a10822d1c3910716168a4ebc537004e006c4eb89e18a7a07224ebc3370c0d2066013801b103214dc4e7c53d038d20663c583910716273c40c85a38b46146a4e7c3d5004e1b4413f48198f52226440b83d5004e20e42ce8d7903521aa439482151386227c3ecc4f30a151ea63c583d5004e18442d0860d0bca0cf410c478b8cde00fc3e688190f161f543d486390c661f5c3ec87cf8b423ed23d4c7a90f921e2c3ea86070b7e09a42d38e5f0aee09b23d4c7d10f161f5440c838b071e273c3d489d70fae168421087ce93af09c43c587d5103219bc3e6803f07220e2c1c785f30c5a2bdc3ec83411baa16943e749cf8f1611343ea478b8cde1f3401f863b0fa20fcc3c548198cde1f3401f83d307220e2c1c780251032273c3ea863b0c621f443ec85c11b32177c02d813d0c12397c6c185ad0f961f241798cfa939f19bc3e68819007e0e441c785bf09e21f4431987d9126b016c3048706903300fc1e984af0fae12c431b84470fa91bfe1e985a50dfd1f161ea8027063d19be1ea802700361f141be866f0f8a08dc1be47c5926a0e2c01f83d3004a0df43e2904106360ccc0a088cf0fae1f5431487d90fa6275a3e2c9e109220b2c14b89c3126a0df402d803f0716009c00d89cf205220543e288170c5220644f5cff1232e14fa3e2c39107160e3c19a8609060a1f124f4c31b0435278649a837d007e0f4c01289e120820c6c199814113ae1f4c1f989cc926b0b3c24883d5004e24d41bf4925924a0df24e7c38b07aa009c00d89cf1d0a0c6481549e187aa41a24ecc7d70faa18d43e849d78716233c3c549d38996376a4e8c38b119d273e8b2916281ef1c7407b49cd939a273c44986291119273e3178635114d273645188a50c5622224e4c0eb0f15271e2d58420938b1f7c461885093870e441c68d7e9383048c66749bda27206840d18834935b3c5410d499f87561104428407580ea21aa4cbc98d114e18cc446498d8c7218b444949898c7218ec4514947928e228c31d888c92ff18cc7d588068a0f163c279850692f7229431688a292eb0dac6e8496f807e216c42c86290c6a2174188885292bb33ec1b88cec863f0c7c4a6c3330431251e31b8639111124de3de86370f65103e1ea8027081d24d61ac821a926720143168806926317042ef8e5e853b0abc14e492790d221ac314886c91f7227440243c38786227a44ec7f30c6e20021e1c89d0c6e215a1bdc84d10d218dc435430387aa0f4c167915306f502364198633107501d603887be807f34bc01f8c510716344c0468303078633e41148075102102361c68d1d011a0e2c47d8d1307aa009c03a8215047a33e401c80e91e1e327247dc3d500ea009c10c826b00362e7c7b348f589e243ba405c3d311f50f0e1df8c16811b00fc628407599f200fc628838b1a26016c181821d00363fec32b8d9507862e7c03a87991ece0fcc60b808d1a6101d603a876d1a610f0e02d83030716006c1e683bf173e305c7b3807511ea34ba181c38d1a39062e1948218824b03c4427403f9a5e00fc0928d0704722adc81d8e4d10160c0c1e983cd071a347460b833f1a4a01d41df91611dc2436469586d509c20ec2092ccf9044e0e3468e880b182e0c0c1df8235102100fe4058303071a33e401f8d07024a089c697403f99f2202c18183d50706009c00d838d046e395481e80ab0432034416c8d2f124e0f0c1df8c21180630c45ff803f07be062a1e1cd491ae60f0c66b49279016305c6748f310605049667c8d1d1a5e305c6748033077e1414092480b90163fbc11a8926925f3cfc4274927860633a413982f101aa006c0108085010e09f429c88350a0a34ba405cd391a0d0c0e1c58d1285eb0c0c17a82f9102d0c0e407830310b50bee405880f05f620b2405c2f505e6202a482c3d512092036493880d06262122493c2fb05fe205a492c01b01560cc4054400f801e06b248bc0ef0f750f0e28283c2922b0a54705491195420bcc18589ac9213) (q (ReplayFast.packedGroup 6 0xf4c0dd814113a1068e2e085df00b6397a092c1270cde0e2c1c781a3105a049407889c7109d049601f866f024e016c0f8885d0c5e214c251812483e3177c2e08e5f0b5604920d1c03f07220e2c1c78631034616ac21084a3066e17042ef805b1bf1068e0d180f78c22049c0a2838b003603dc3088127028a0f4c0128fbe81ef407c07b41a3824e05141e984ad034605141e9838b004a067c6cc813d1b0607c413f882b01e2210213fc2f7138107c63ee80f10fc1068e1c8838f033e17041c1419f90f603c441d418b824e19bc01f88590346067c2518877031600fc093866f10b2068c2518877028a0f4c01281bb028207c407687bc83e316b4134814507220e2c1c782c71be20a0c304901916c2051c59141bb8b5a1794191860e833f0e2c1c789c70c22049c1ea8027037617940cf81bd867208620ddc877024e18342d6818a83470cdc2e085df00b6397c2d585ad033f21dc0c5c0f1106d049e337803f07220e2c1c7878b024e062c0d1819f037a06ec25383370b82016c304895c83770664013801b128e12940f888fb039214b41e181d3037618dc43c88390b222b041b8874e83e314e429983c303e21cac38a864b0ec209fc41b829d114509fe31b8fb3107107c60f8863710f2226427985910a1507c644b88a30b2a1f620dec38b007e062c0d181bd03e209ec4ae41bd871600fc0cf878b024e062c17e8d0f034606f40db86930c6e225c2a9881483e30e2c01f819f0cde1e2c093818b05fa343c0d1819907220e3c47d82b704fe070429682f5078618dc2fa81d312f620546ea8255108e07c434786b91b1109fe013801b218220620cfc1a3004e006c13f853d0a6e067a13fc1a3140a1e2a0d1c1a304da068c0c581270f1600fc1ea802704fe18dc31882fd13ae27f445342fd807e129c19d836484ff068c0c581270f1600fc17e827f094e0d962d68def066d0bf61ea80270da109fe01f818b035706ec4a341a38316049c3c5866f007e0e441c781ab09fa09fc1b28947094a16d40d188a3106e25ec6ea83f313ee0e2c1d482fd11390ea61ea80270751068e13f8365007e068c0c543a9875a086a1b2c18b04fe1e2c09384a7007e0cdc7d583d5004e37441b2821a866f0cdc449863111110cde31d8633114909fe0c581270f1600fc13f84a7066e0ea4383853d0ff618cc40343a98b7e049c1c8838f0707016c304433784fe16843c58127094e06ac27e818b007e0e2c0468583174a183c19e89bc811b16842df839107160e3c3048e5f0e0e179404681a71a760bcc4218633109509fe0d5827f107214f44f9427f8356062c01f863904fe0cdc4f88832866f06ac4f883f30f290bf60d38cdc84ff06ac2ca818b007e18e409384830f160e2c68785f50a7a1fc43fd8261094a11043fb87f90b7a0fdc20886fd0e0219343258501053906ae0c581270f1600fc13f81aa85f7245c439427f87220e2c253827d21ce221431d889684fb0e441c785bf0b4622143198935113506ae0c5803f0356226431c888507e61e7a0d5c12707a60e441c5851b0b4616bc25581ab03770fcc3d141ab807e062c2d181a38c6e27d20c5c1270cde00fc1e983910716062c0d1851b0b4616a42d885af109a216442d882d095618a429c852d1f66217442b8767142e06a637583c08347062c09384830f1619bc01f8391071e215402d81a310b6129c2548853109e166c0d587f30a7a2164317885d0b82182413e882d1f6615ac0d4880f1ba237d411d8fd3232106ae33788550346216c1c58d0f00b6062c093878b07220e3c0d5833d037618244de8ba6835719bc3c581270346216c254884f0b36129c429818b090609f441681a704fe06ac42c427f8716062c33781a310b61e2c09384a710a609f441681a71a76168430785e5107a0e0c17d427d8cde00fc2d6827f0c1e21642ef862f10b9068e1c58d0f0316049c3c5866f007e0e342ca85fd0bea154c407833710b216dc314863510ba214c252884f07521fcc4f582bf103a07440d18d3b178a14040d3882d04fa1ecc2e6875f0ec20d5417e89c487531e2c1ea802707520c941f9821b13ee0eb61b481b28753062c3c5866f070735ec3cb43378cde0e2c687803f0bfa062c3c583370a7a1fca19bc1a3071634ec13f81a71059068e1c58d0f143633720c5c78b0316068c178866f10aa0e2c68781bb105a16741c18a0510b106ee19d833710b6154c40741a38cde062c42a8199024e120c3c5803f0716068c42d85951a1e17f42a9880f0376216431a8853094a213c1c181b70fe615ac245438390aa0664013801b105a072482985330d52215c39487d88377068c0c5812707a6009c00d81bb0956169478389e083770e2c1c6803f0cde068c42d8d0f0bfa35942988857133e21320d1c18b024e120c3c5866f094e12a442981a3109d06ae2b58fb2834719bc42a859b033200fc0d188590c5e21742b585df1f66183c2d6882c8347009c00d853d033f181c0e4418b824e1e2c337803f0316067c25385a90c1e214c2ef885d0c5e14dc42c419f8cde216c01f839107160e3c1c68d0f0bfa17e46b28bc90a2a213429c85370a5a1fcc42c88570c5218d415f81d30756217442988511baa230c2218a0d1079062e0cc878b0cde0bc40c5833d066e06ec42d882d0fe6166415882750d4e1d84502848b10b1062e3c5866f07aa062c0cf83211d09) (ReplayFast.packedGroup 6 0x164c15a90870ec21a9c0c5407580ea21e407b88a31072164c15a8261007e185c4e6852d113e249c0e985b9089210ec2e687bf11021d7c07d83ab0e5a1ab430d852480eb03dc45188390b260ad4057885b007e185c0468127113e17343af872d033e20140e98927024a0efc03a8525059a12442af8826833f00fc07b8617011a14e444c8395124d049e046852d11320e54435412581ee228c2c9848b0ece1a5415a8fbd0342205c057885b01e241043eb40f78a6e03dc44c8617011a0f4c00d8021079a0e34435839510f206ac298853d089610f4446889f100a022403a888109aa12e41d58c2a81ef14dc02d80f70c2e00fc3158125110a049c2268537106a111c17d4125807e18ac30b85b907a6006c01083cd071a04940cf81ab10e2112c21e87b90a7a21f426a85310ff6022407d888700e20af41d581d31d962c3c61587350c3a1ada0d5c05b01ee185c093844d088e20c40d581a7037906ae223844110de14dc0d581bd8a7a1fda0d5c7b7004e006c010838d03d201c40e4808918360eac2988874833f218c223885e824b00fc315805b01ee0b3c30b808d072a218c298853d10ce1fd4093882f024a11044304125834e0ac404683950b2a17541fb81250c96062e1838274824f16fc1ea83d30b4e397c2f883190c0d049627985b90e6a15b42ec826104c6207c417883f06323c5207bc617015e023401f80f7088e213c29b867910a902be046803f06de02bc30b862d01ee049422381198a6e21ac43c8395113102be01f8119015e262208cc537015e229c298889f113202341c8838f0a7a2014435839510f216946ea884903a616ec1a4826308961efc15c8071087a220407d8677023103e62d281aa815f00fc1c8838d0c7202bc0c580f9033e1f444cb8d811fe214dc44385710bd6221429e88430ff60be415b81d310c6049c22587b900e222b441981ab85920a045028282833f03e40c5808d088e14dc4e181bb08820da47f883110c4e174c2f584b5089a14f40d5819f069a07043fb88750f6e21bc0de884083830e543fe88950f7621fc42281bd856e074c07d83ab04c60a320d5c7f510be21943da8861107e219c15b81d30b2e03ec2de83f704c60d246d140f98316023407c81ab088e0c4429b81bb90da226c1ca887a835700fc31c838d132e2084461887d0a7a1fec15b81d104a614c429b8887110a218c09383ab0896148c3dc87350d2e07d207cc18b007e18e40d588210fca14f43fd8253007e265c1c8838f0a62221c43185bb024e112c2d287b91baa03e4038884304c61e1a0d5c18b03560fcc3cc41ab888e02341f9879b072a14dc3cf419f8fce0e543f0418b807e18dc0d5803e827b0dac6c24127811a21c429b80ed872a2212057c14507aa0f34057826901da16fc14e85a70c0e070472f8ab103c503b60a2803f0c6e0dbc0468947024a04f4093818b10ee03b449b819f0b62225c1ca837a833f0b1c0a28df1050640640f1418b87160e3c2d98420824f00fc2788946815f051401f8639031602bc093844d106603c4438418b8c6e0dbc4a3883701d603c449b844910ed049e469883101d61eda057c4470dfd023601f866f024e02bc0f8818b011a03dc0dd8447033d06ee01f808d0376049c0c5862d107206f407587be837b02bc01f81f1011a19bc22680f68377049c057818b0cde20b407580f10f66112c42740f7932e217442d862b10a502360c580af0b7e049c0a2866f007e0f541e980270036168407b81bd095a06ec225805b1cbe179429e85370392086c12f827d011a25fa12fc82d01d61eca0dec0f7015e16fc1c8838f070603dc25180af089a062c09381450cde00fc1c5895d129d06ee07b818b015e049c0a283d3095a20cc22580eb0f71062e1ea8027031606ec12f81bd0c21097e0c580af04d216fc1c8838f0c12181a0c5c0af03e2049c0a2803f07a6097c13f898d050a062a13fc03f03e2097c057853d126614c41c5801b00420e34453886b113e18cc446844d0882022403a8c271101062e1c581f104be343c1ea83d3015e16fc13485a71cbe17c4093830f1ace0ba40c5425f815e16fc13485a71cbe07c409381450cde00fc1ea83d307160f3442e885b0c56214c0c584471a1e2ac425885fd1acd07c60f880af0b42068a0f8c0af024e05141e9838b04be112c258827f024e07c4057825f089620e4078887884bf097c0938145015e0a74501427f84fe343a14ec3d3095e0a1622384b084ff00fc2fd838b1a15097e09381f10f7e03ac41c41f1815e049c0a283d307220e3c01285a71baa05040c541c184da4064303418b815e049c0a2826d0c0e40644e84159866e3a8a057c127028a19bc01f83d5004e02bc0c5885910b618a431a885d10a604f40ac85eb1fe208540e089d082b3049c0a2866f031600fc057885b10b218d4429862910ba04f41c58d0f0bf617d42fe815912de1f7a0acc83d02460b7c360868102b1062e01f80af024e051400d894703160fcc05441c1846e360a0c5c127028a00fc0578947024a274409ec3d3004a05044e9813c824b25ec31b8631114d02be0938145007e0f4c1c58025031604940dd81410382233c0a2838b003602bc19c895c838309a42d68931024e0514337803f00362174317885303e202bc34183390fe6184414282bf0906128c0cc81c1109e215412f85910ad507c60128127028a))))) (q (q (q (ReplayFast.packedGroup 6 0x49e040901481ef016c0f98089024e0bd445180f710720b0c6ef40f78042016c17a87d307aa009c16085eb01ed0b0601087d30112205c40686911bd22012093c1f3011200841af8da70fa60bec40b87bf1146226416088ef0b1e1d84353812710720c1c82b412780421f4c1ea8027024e086217dc02103e61f4c1ea80271f5608520f9c02107e607ca142cf6f1b8a429a0f9c05b03e60bd405741f3850a05c402d8855072a07cc427428f8206115a142c05b02e20a14147803f128e0bd62d48930851f016c442839510e207ce0f980ae850b016c01f89470c7624c42d585a901d5068e02d828482e3016c0d1817105ea0a3c142c285015d0a3e0b881a3109a218c147886885eb2134431886d0c6600fa0d1c17103460bd41af8da700b6319c49842f5834605c44318391071e21b402d803f0c5e21a42df85a10b1617941ea8027129a0df20d1c08910d505c61f9802081d7068c43b402180420bec0b8879b00b603ac2d5893105ea266c01f42fb888e0bea0d1c869072a225a0b8c405011a0084181844d034605c2181c0210606110418781a3080a0bd4046803f0f3e06ec1ca863110d10c3e01080eb071e0e342ef84c883470bd401f898b01d616a40d14303880a0bec22a42ff8a0a3362147c63b007d0086010803e83430e441c5851a80430084147879703421e72147c0eb0b420a3c3ce42fd844e04b217ac0210f2d0a3e010879701d618cc0d1c1a30f4d068631d87a280430bf407581a10f3616ac00d80270042009417a84a320860a3c148840e851f0bf407581a10f3616ac01f8379051e0b3c49887a30c5e1e9a17ec7c501d50bd61c5838f08410afe18f837c850b168449841f38b5624c20d0c0eb04fe1e9c202808d05ea03ac1c8838b05f61e8c15f81a10b52146c29681990f321e8414281d30ebe1d9c396869503e60efc03885250f12157c16684910f25068620281a085f7023429b817085eb10143c6853903410ba66818d3318b628ca057c0af0112216a03ac08900ea229a164c4bb110507d623881f4856f0f5c7cb41f1846207c2092c35f02490ac60199000853b0e3c23b41ab806a06aa146c62b1bd5064e2878192850b1644245427f86be3742044c5f3011102e601680b884fb00d477b426984ce11b2130c543186d07d62c08f8483e300d487b41c1806a1c8a0dec3851e4506ae11890f883170f84233413d870e3df2083c223215903ae3d28089811200fc08380eb06e62732044c089007e041c07589cd07a6009482087d306fa27642578925063605040f140eb820e022403a808d00b603ac16586910a6612441bf88a5114220a41ae8359024a16dc2c681d70fd6212c29c81bb0b6620ec15a89ab03e103ae0838089031606ac29681c110021ffc2c685b706be0e2c1c78ddf122a0df40de82ad059a0b0c3f787ab0fe2075c13085cd0ebe0d543ed80ef099604f407587f7030e15c43e1815f084107060e08869057e1e643e98ddf06fa06f440882c305e2207c246882e838307041668dde838307043de82bd07aa009c6ef837d037a0b0c1788825106e12344f488148383163415f81c103a2377c1be82c303ea3ee412883f30f2a1e3c19889c883eb0bc416187b1091a1eb43e987888383377c1be82c305e206f440d87af1bd2202419880eb0f8d06f66ef829307aa009c7f885eb20fe08643e989f6835701d41f987a68317016c083808900ea023401f81ab114a06ec44d8927100e06f42488829038220ec2d9818a8383069c0e081f188921f020e0c8ef00e2268a0dec89b114a201c16682c30f8220ec4778071034e1d9c29f86951386268441441ab8112041c1f9837d05e2377c16187a30f1a1e7c89a8794834305c40464107811201d404682cf020e111c29b81a082e31e7c3cc83950f3503b60768870820f022403a81711026041a0b8c089059e05c40d5853700b616fc0448075011a0f541e981bb1076169409386048357377c044417181120b3c29b8075011a05c422581a19bbe06ea0cfc2b1091905c604482cf00ea067c0b88ddf0f81067e29b805b0b7e02341c885710b4a06ec2288dca82e3022416784910a6e016c2df80750a7a397c298830305e2067c0b88ddf1135067e6ef880682e30acc03888ad03a2074c411408980ea02bc0468391071e2174044882d02e214dc29881a110aa215c3d982b3033e0e5442785a51baa14f441e87f305fe074c472419f815e21320b8c03f015e285207cc171067d0226057808910b2282c01f4089815e0224046853701f2067c42a4089815e213405787cd011a0f4c00d80210a6e068429e88550f661fcc044839500e2213c2238853095e123c60741a18a6e2154046844b033f19e4427412387160e3c4f740f79fe2085203ac0af007e03dc03a862910b2067c01f862902460d6441b837d06fe0c7416688be824700fc314883707a60094423837d120a0cc43ea814103420dfc1ae87e902460cfa0d0c2cd01d61ef20cfc0f7015e00fc03a862910b20f5401382c30922086c093c2c306b2449a03ac12710f202bc42d8075058600fc07b861700b602344938395113216c40c5c12506fd049e30b805b015e216c03a85b31f0e04961ea83d305460d64302407581ee228c057885b10720ad403a82cb0a66227c29c8899210e1d7c39685d90922209a03ac80501ee20e4057885b00ea201444c81a71146) (q (ReplayFast.packedGroup 6 0x159c33386170dca29e426a45ed895e37d456a45eb981240ec60245e59cda46522ecc97509a9167e675859f19f1169e23a85d8845b158430c8c5083f708b420681550b4d04260218191049607ec08445e398aa314a2eec2fd0446336a2ecc15d095d125e2aa849707391676116859c8ba706041268d7c8a37365428d45cd8472416a186c3090619172e23d83068a5f3d4475c403f807e141429745c9846233d22e2d0e1067d137e21884de84f306442bb823304f240c2186c4191db2399c18645bd8ae637822d9c5ed0b6516e62848ffc832f065c10a45b787de019c21a8431070109e613c858a8887110c7ff45b38bde0c1a2d8cf4b1c2602ea2d3c6030a0a3dbc2d386dd07923f8a2d3cfcb1edd16962fd8db88b470004681459f8bfa17fc6b0453b845e14ea112c2250452340a2cec50521fd066e1b88619155d04ae11487188167036c04980f50256066c05986488b2f174429f4001800237022c9c2290132000632f80010cad16463c082588b1f28ec764458d82a617ec76281c10cba0f248864587848e150c85290c28a77141429d458383fe17722b6c6170acd15ae1c383fe8aa3462c882453b91c23fea000c6a10e96365400042858a860a12297d0bf1edd100627e8f1a80f70e1403d8ecc87ff01ec3b6414187fe10040a0451b8a36002a196c6570cba0cb46da85511ff1146e3b284bf0175132e35a87450ac10d5e6d58f0083a73c9c72740599cda3c2a000c2290a86091c1f284c7000236b43b2876d017640fc2b281d31d9601641ab8ef2893303d433a849880f719b403d44c9807208a485e8a7c897b400c31085e9060d114e87a802308a511de386877e877b0ef423b44bb885a0eda076c46f01d9114e2c084bc8807024c25d43138b82100a15fc3d7057d00963188024833f0c4c0cf41bd811e06f2228c45308a1002e048800a84170f9c10544c19ebe161a25ec579230912ee1c28eda84c316ec130407b812201ea25cc3d12349071616181c4881f103c49044b195aa2b4c3148ad0894f279c4f2862913c5123e74b862b0c6a289a246ce931252455431d893a8917231c460863911750d461a888c688ef26c47b582aa88db26644ca862f1325119e45d88c50c62232217cc911134a26a417c89a682e3420c0b891571231115646b85c911a910ee536876314dd108674b897114390dae1b581228823438c4c391a913a9103e48f86291245046e08d8abb15da18b455c43bd8b8a0ef2185c8ff12060be418588fc880716ac6ec43d587aa28221fbc1551f8d0f661b58fa487ab287c3168a2087a73c6c78243818702031a1e6cec90e1e42a21e3c40d11f10f0e22e8dfa876b1a84778400f84e6054400743af88c60534517400f801e03d21d6c9dd0146232a1d5c4e319f10ea62c0857108410e961df80331eee0e62118c231045233aa092c1250a550e4628a8e6c871f17fc681414f88c6053a1c6c5bd07690e2e39c870d0c063a640aa914486f73bac2284379826a00a21b9c1b3049e393c714829321a9087e01d8155043e09cc007821f04e60e921b2c3f122790d361728e9c869315d420d87548677106c736433788de0fc418343319d1e32a2197c5bb0b7a0eba191c21f04e617fc18b414982920cfa00dc01b0f210c7e00d88f0863b006c3094277803609da084c01b0211040600d81008633006c85043118036387a187c01b0bc50c2600d8f54860f006c1ec4029803600a2052ce25014a195a17bc14d067d085e171824d042d0bce3a1833e85930dc451c401180220f1c34681b085830d9c6ff824e857f466c10c42bb80923b62151c4bb1f8509ae81d8d0484cf38ac6214265805a00cc62241a388b2068c22b425f88c60cfa0f9c26504ce19020f2c5b3058a0a0a0ddc0e91ff5068e2d78e8280c341b48048e69231a14bc21f8060834308dc6df41718c5a18c449c41598a861dca092c01b03be0794014412380363a6c8c1862482330fc44844111830e23b207bc4fd22ee1262076c01b07d213b41ec8e711c6e3d82075c4d11d3502be750808d87d22422044c0d7154d01d60608110807f08b420140258b1a0092010c5c511ed006e046801b004202ba012c2bb0b961ddc82740218112006c01288a3003600842d280f7004f0b3c1bf40258b8e03aa010c01b01120464075401b81d60f541c88027071e16fc0d0801b059e016c01086091359008600d81a107aa009c73b82188037068c01f801b0b7e00841c8838f00b60fcc29b8609024603b40b8401b8c221c1c0d0802107a613c429e85370c0e006c0688075095a112c21e83d3004a05041e684d5030a07cc6808159024901d625480748037009c00d83d5156a08620d0c26b0bca16fc2d08e5e82b305643e482f71055056618482f30f95049612f87cc81db03b4092892e80eb01d401f8171037603b4319859f125d049631981ba81ef0a6409240eb81d603dc03a85a90a72068402d803f00420fcc0ac82c9057e0a5c151837906660b02164c6111cee0b061978f7881d703dc1c5838f01d60b241604303848e0bee01c8f0e859303dc07582c900b600fc15f815905eb0a5c45e42c9894601d215fc0f7007e056403a8391071e0afa160c9c700e90afe304837c83e707cc44982c90fd507ce0f987e509721f8a0f9c4bd098221f2075c0f700ea05c407b81bb01d60f5401381f3057e24ba0f9c631007d) (ReplayFast.packedGroup 6 0x34c2008c5fb1a61000601a80210002054c33a4001804202240008d0f1a4e348422e8dfb09c634ba000c089000200d404b86570cbe1d2c115802101120cb400840218112003c1f3867b012a02c455384f100b6004406b906d201210b429380b90cae03f407f800100421dac123833f19ea151c67c400197122e1c693800119e503fe00783e70cf613c407e8f610d563c4419f876b1a5615c469340fd828a1c747b08f10817306ec7fd8fc119ea08c40a286aa81130f94007809501623da407b8089017103de0078f5d009e13bc7b48035012a02c40a980d70aba3cb205cc0350ce9008628e83e5001e00d40108f110a8213e47b08565028a3b8c3a24021867e036c2294011806a143a007c0211a36008405c8d1107be00848328ce7172a2e645cd8b97002201440378035012a02c406b8cf71aaa03a40f68d291b220cfc07e8f1f047a08fc121865f0cae196c3508d950ca6380c039816b02e6045c1aa82ed0d0a1b2c76c86210d76005c696800f1a0a0b6c817903705ca243469184bf1f52054c07b40b98042004467b80ff1a5900860108011017204ac66c8cf10cde33d2095c3e50d06004205cc02120ca00440288035012a1a3c33a81531dfa06f41df851080430f9400880210332419434180b8804300440108cf519ca03a417340218022014401a86470042066483280b9802201bc04a80b116d22d9467780d719da13c41df83cf01710086008803500a2191c1f2806f012a02c406b8cd909e2355411783cf051633e467980fd0356364411e8ceb0d2a0cfa008c011182a00d433940118042004468d8e691a2233dc0dd865f0d8a03a4696812b0a0a339c02181ff1fe634c471582711a0a05442c6412b9a2232ac0954011804200d40088b7b0a21004673480350c9639a41818cf50022131c02181ff19f238ac30e4011860633d401a80910a0a3e7c1178cab0022101427884c88a232dfc67785931a31131e66e830319b10086263851109fa00d40108cab0a1f192c68840218a2213f401a809502561a3c33a830316ce33d40108b6b080a104c20d8ee70e323e7c73685c90e3a2aac31b4021806a13f4288812b012a1a3c1818cf516ce19d427880910042132410e822f046218dc02181ff0a2a143c72d8ead1bba1aaa264c5430132197c32b84dd1b563adc2ad430381d20c0a095ccf71a22348c69680e9037613c40958657080a13246ca8d291eda03e457585f31f01144601a918d1c0a16bc28886751a4514468c6841500ba0f7c1c380350122054c7e28f2d0cbe195c32d865d02d613746ca8d931b6a367411e86a70eda2d9c5b58cf50a8639b42888f41067e172c67946a782a6463420a805d070e00d40488b9719ee2e6c69680e922f639b42888603067e341417682e51cc23baa263c4fd1a3633bc2638d188d2f13c4723430d89da0fa42378e37061915c60d58d008a8f057c30e438d8b760e322a2c5450a8e3e72264c4051e921d242f983950991114e38e8f17067d0bb62b8857f05da114a007cdc90cb619c432f868b045207b4139800e8bff39942fd85fe8c8b0efc7704615a3463402288c0db1d3e39ac322404b809645e428845ff879203da2aec16b079e44aa00dc41b0826006a186c05b07d20c32007c00f09ea000a28cce710d550ec612c904f1d710cbe1928e9d02c903de762865f0cba13746da80f70ab90ba61be8cf5025a184468189550bfe38ea0e8ce0509e2035c1fa417782b63aca0b7c71b09cd05b62f182e882970e1428c403b877e3b8436a86e11f9e108c1ef832f0dbe195436d861500660144048838503e6364c6ca840d096a0ec47b68d9d05623f940bb80b708b605bc0b681d1022e036c0a5854500761abc0c78a348b1b0dc42fe831682ef3db46ce8f2b02ee3f92212c2290b190bee11389fa817343cc05c40ff806629f432d86530cae1b846ca822900a202441ef82fb1eda3f3c121823f01fe00cc1c281f30dc208a41df8eff0ef229847f3832f22ba07bc3b84261877e0f7c019838500a2024451885a7080a17cc1cb86dd0daa1b7c26e8d950dc207cc32a8da9034a3f3c7f2823f04a210942ac82610ab90cb61c28cf119e6054c2068cab1f8a1174196469582be0b943a845758aea441a17cc2f915d11a4e5cb8b9b1e2215047b08e2502be17f4682437988ea0c1a108c21106f11a461f989b3133a094c4be438fa2e20e3a2d1cc4316e22db42d1468f988a00d4325441193220fcc208468d9a72340a2e5c3e90b951a0e12380e901f917961f3867b1e0a1792340c8b307e6257a288c5111ad1184e28291008bdf0fa418440b3a172180c8cc403b807602ca28dc3e90c2508ae1f2851a801f08ac0074037806e445a191c3710645082e89d820a83471d6c0d1400f806a003a191c1550645002e1f2800a87ff0e1c1ff845b0bdd19e61188e388cef0c3c30645e99bea18842f484aa833b06740e3467597022e14690859319e119be01b839b0cdd19ce5818aff1826164c60340119a42131c6784005800a0042337d11719f1192e5bb8b731a1e164c676464989ba3b7a31bccd9098e339230ec1ab19d50eee1f383bb20c6463a046c08d2319186e27688f28c2713b4750831d11e518166058d0f073633722fcc2fd223117c61238c0b1a2633ec766895d05fa3dfa2ecc12d2049129684284a51b99135e2ec84d68bdf150c123805d0eda))) (q (ReplayFast.packedGroup 6 0x4ac673840d070a0244058817309fa00ec69483e308ba08d47218191002238a40a28f270a82443a01dc17309fa039c688804f182a004c0958ce7008e0fa4277803b1a363d742189013003e14cc29881c70392113c2e6845682e7039c68880130256339c721814500220f1c1e4858e825733dc69680e71a2241ec11185050dba137476e8d3081cf33dc00980491d5210141d184fd172e2e6c71e8ed91a5a339c11185ef00d734a42438d30809f013c6968013009e3acc0a28fd31a72340c67a8d271a5e1864271912f08ee18f2027c0131a7e013c27e8dc300d60e141c38d0880d7004c02784fd1b863f4c048806b07ca039c68685050a92338a073c4fd1b863f4c7f7821d0a863d0439b91130e161174759814501aa344c2828ce9203633e4864861480d7004c02784fd1b863444282854919cd013e0098fd31a7e004c75981451fde0874035804f070e345c2b48d1c80d73acc0a28fef043a34a42b48d30809f004c7f7821d01220f94027845d1b49013e1f280131fde087406a80911a5617ec8808cf31f321cf423186c3067e05dc68083231ca2338a01bc3550df200da009c04f002600046268b19189e2c6c62280451cd2463476c84fd080a3144880873d1b6a19a42f78c4a809f00040278c4b002600047b48c47189e3134620822b002600046278c41048e313462885fb1ed2311c02e84ef07d2150c206858f050a13f461f804303fe01ac0b58fe90cca0e2c133406b88f604aa027c45d07c60e140008091189a313c2a186b50e8a3104123825f18a10086219828f20b9004e01083e708a60004058801317ea2fac2a1824700d62fcc2778f5d0862035c02783cf17c6159a035c00105b62fb41c2845317ea150c1f2809108ba0f2c35987170e960ecc5fb40138042114c16d8001002631dc630854302b21474809820d18e9004e229801305ce056425f401380420f9c33d83a708a6000428e9013224a3f8400e801f00d6004c640845d01ce19943868c870bf6138c17640e787c600045988b950b7601447018a2b1b5205ac0ba8173187a08f40eb85250e6a1adc15682ab05d6394a009c51d07ce0edc2119013070a0144000809107ca150c0098c6508ba052c1e5866d0e2e402c2af83ab0985004e2a1851d202616ec019838500a20e9c00080911d9a091c03d80fd0cca19ac333845d08be118438686d70d42194c595840d1d92140c27f86f10de61ccc3be85231d960a240ea902504b601cc30f80130aa618cc073849a8043114c00081b9004214740d28bf517de2fac1f28543048e15943a6866d0ed906960dc80210a3a114c0d2800118f6056463141a58372008428e83df034a1b8c37386d70cda12fc6ce8247092506e60008ff708a60b6c0588c7717da3184638839b0ad636b462b846308ba199461d8c750e7213bc85c80d705162aac635402180023fdc229802109fa06e40f9823f0dba1b5426e8d95090a12246348c871dba09446ce423f8066000411f41b988a60004121402180023fdc22981b903d200840f98243898e090c39b41f388a6000401981f30daa08fe0a884c518c507ce0008ff71b2a0e94242402183d20e140008ff708a6024428184ff057a00cc1a98d950dc207cc24283df077e0e340d2848918d23f946ce8651047e1b5c29083970e66101c01085450d6112266ca8ecd097d12160008c7b1d9a318a1a9c001090a0efc63d8c6306a631f2242c64f00663f921a9c5430daa1a74123835301fa18c412d42bd80022fdc121870b08a60004058840d0cd200d45f9424380022fd48ac8bea837300047fb853f0b8e12fc24486dd0daa1b7c26e8d950caa132424286e11b2a0e14000809100663b340f98b3318f60f7c1df8fcf034a0ac46ce8fe501f606e415e8243047e3bca264c4530002131c7668c7b190e0efc6ce8edd04a2284a263cbf522022fda244c4bf08a6122424284c5800200cc0a88c7b18fa3b347099100897f000462044898912124e0008bf50c8a31ea244c45306a612160008be886a700040198353072e0efc62343539d9a19ac38486650e7201ec22e803300020e54244848506a6430c12a863f190631f41f484ef07fd0ece22e83e707ca18641d984e30a3a145c26144538002313216dc001189a0b6c17343ed87ce3e8c20a841d1eb215442f242db816200d42a183e500020b6c22e83ed07ce314430c84e306aa1be437d8fad09850fb616d854300020244623906118a20d563858737220213d4334432d912237d444543039eae3b32106c00118f22fb430c80fc81130bac106808885db103424942e78002313a16dc0011895097e2a18ebc84633884889422b84be15aa0e9c40d050906f619081d2832f39b40cb858a82a30efc1cc412b8ada136a07fc5370a62367c27d40bd87ca14bc05e40fd80a2091c2b340f787da137a04dc09b1b1e3f7205ccf63006d025e0748cf6811300a40f0824e806f1174262403581ae3552010c45f08c21bc2007c2710b05000601083e5001e0f9c0009065006a025405881d10cea054c7e280f70cae19740308d951b6a19cc7668cf519f200dc8d08ce28043003c000906519ce34b47d0865f09ba08bc1f38d31012a02c40e88d2302a617fa000c0011a5a003c01a8095016233dc07480211a462a9c278872701ae34c4694906d20123c6421685270d260cfa010c00119ee3444696840d084a) (q (ReplayFast.packedGroup 6 0xe6c332851d17622ebc39c86d71e9a13c46a186ab0066100424b401b803600fc679401b96ce027c5b380bd07d211bc2758e370035039670c8306813f0fa405e84bf14fe130423784eb1e923a848578a3109ae0c3c04f860f01ca10cc6d085730b9e114409289df0a7d02f60058cf0811314148688f6e80db33ec81d8604807f01b401e8031070a05cc05e83e3007e150c2788089025603e419f81511dda438467581450e6e1b5481d82ff092d04ae01f808919f218640b984f10062150c036803d017a12d40ae917508ea013c5188c07184633bc20283bf026217b2044c031007e150c036838502e602f41f18091048e022430c8ebd01fa1d1439c86b51e9617e4234833f22ea17aa044c031007e150c036838502e602f41f180891a0e04ac07c8150825700c40b984f100da02f48ba804f182e098468e4089806240ec0b08eb3011100fe095806d02e602f425a8031016233dc5cd8d31172e339c11184f1007e058481e86ab1a72395411b80190a9a30540c280f91e4e07b44ed403f806233dc1118d0506e2167413985fd0e7a00fc3618405062e28c40a4412b82e602f4023903b06fa33dc278812b02d603e409f8a310b4e385c81c412b806234c40b980bd207634141b882271c8605cc05e84b5016204aa036c19902e602f47a6818919ba40ec0368ced1d6645d40a2819c833305cc05e81891e9a066405e81a51d66181405e81731e9a33b20d2c0bd02e63d340a2816102ba33b40cec0bd048e01b469f833f0e8634220c4c173017a05de7a68d1082eb00c4282838501223e6c20285571b8a3dba0b9c0bd096a00c400580f719e234942a182470c323af407e874d02e6303c3368d151fde3acc7f4904101f2056c3088cff1d1a0dc4565905114bd05ce69f8c0e82a30cfc0a48eec817b00c400080e702a20b9c0b984bf048e311c628805d0c32097c05e874502d61ce471785f90b4505ce0008c4101f200c40008247188e314402e86190179054607380b1154e035c83682e702a203943ac80e701620f9c0e882e702a203e4018800118821a3c2d88c3e82a302c40738aa701ae41b421690090a3a0f9c02d867b09e23c4427c8f610a66057c23a80b101ae016c1f18031000239b42a7841b095617cc6d085ad1fe6178c6208587006104c61c283e3012204c209ac63915a904c67728397096e1bb2095c15d030a0eb207bc00b1a4500c60058d2108a603dc69f8c1319ea00c40f685d91a5903de67a80f7025634b42298247182603547598fd31e6605141798d26825703dc2298d77185a091c06a8eb31fa63ccc0a28d751fbe335207bcd1919ea00c42298f4d1a1e0efc3318d2c81cf002c0008c4881c70aa414b811f0eb500c60188ce481c307d414e40b781c210ba018c453008e02c405b82350322453401884f120720afc05d80d91c52393c28a908b0c0e0a040d1829106e6439206cc4f1032207f429c81cb033a0f1425540bb8afe153484440b788a6002c81d8d20809f082c01dc3e70cf500c60058d20802711e42f383068023186427188d907e62882005c011009e00ec07180d90076004402780130062002c6028ce31d9a05641f484ef0cca147439c90130112440466f84fd07fe370c1df8604801700c406c803b0022013c1cd822318220fa404491130e6e365437d800b0176423c3b2403181b200ec008804f00262d9c5b58cf319b202242f78031057633b2018c4ef07d2013c603803100a200442a183e5070a141430987370e7602dc36c843102a233ba06cc03b0022013c009845d01b213f46e180e701ee33642828cec81ef0f9404886051ef601ec60240e78076004402780e281b300ec008804f01b2038e6098cf519ca01440f6812d12010366008854308ba12d401d83e5009e024404485fb0c32138c88087370df636ac7a0800b0ac20e141968ced19de14741dd408999f233a41cd8c168077004c05882351c86064401d8e5501120f2422d845d01b20dcc8b38013046a390c01d8e550162011c04483c908b6117406c837306ce0da40c890650022013c24183d1041e18440368143211a038c6938d010312180c2068a4505fa33ca06cc145032208548728e5d07a20b6409882eb0c4642346938cf31a02392469540898026390c11a803b1caa05140c8906500220f9402784830122022410a854101b2091c036859f070a10348874089807606440098e43046a011c058823d01b2086409a808881b3004c721803b1caa4194008804f09061504036838501b20ba469740d987ca024435a86b10cca1cdc6d48051180e30242fc8c1680db17c4676403b8026390c0a28191046a02c48a69065008e00440278483067e118c0b380e707ae04ac0fb803b2022036472e823d058206cc150836900da03dc06d817281b3004c7218235064214e47db403b8aee419401d81450322036407281751cba0b8c19081cd039603841c84175867e02c411e82c102e905ce78b8172825702c40098e430906013c0089065067e118c0b380e70aee05140c88235008e393c1908e5d047a0b04095802901b203940bacf17097205ce6938d0d19e601ec608412b802608d472184830162013c0089065067e118c01d81671c9e0c8472e914d01ce09ec7368191008e071c1e881e1049e0a84036852d0975039e0c88235037a3a1201dcb79160a2dac03d8b92802334b40738d110026) (ReplayFast.packedGroup 6 0x150c047802d0149028e1f580a3025502960528dc881470fa427183eb01f101b61b4812280d30da4065404f8a621d52024c33f213233b2023ca110c56283a002c047000a41940674005800a395400d8047009203ec01f8131009e07b485c873b0ce21a2410f4047825200fc0988005009e103402380cf156e006c07d815521ba02cc1df845b08ba03dc07c83e709de10c407240478252013c20682850035001600d8047009e00fc0348131025201f40678091067e01246e18ed9044607b4049846309fa17bc0028da507c203e2034c047009e150c06782231d9d011e027803f0a8601a4098833f005e036c23190650252103480c8145008e064409585fb0b1e126427e827100d901a6027848302ce390a027c031003602ec0b0815d0162013c0bb838501f6033c19f8227008e024c03480f907c211a46d284fd046a064415f80d91c5101a60b080fb02ba3554034837d014603dc09583bf059102ee721804f019d02c6027803f027e390c278803f009e04fc81d815d0202011c058823503220afc05d80d91c52070c28a86070502068c1498291049e4392080c03f008e08d4080404f809e00c40bbcf4d0251013e0188385007e150c098801b1d86429c07b87370982013c2e280f8807f00fc7e98eb3028a3fbc10e8177046204aa01fc06f00163acc0b080fb1d6601bc01f81450a92060c13980ce8307060c09541279e9e049a0c4c5ab0ced061625683350955060e11385fd06e21b1c88c40f1890e03c42b4417781f2047e8d0812a820306440808f21023e0b4472d41758be60172000c001166d05ce0008c3282b3000412441518002329a0a4c001193104fe0008bfa826300045fc412b80023272094c001192104260008c9a81fb000465840fb8002323a07cc001192d03de0008c9281db000465a40e78002328a070c0011941033e0008c8a817b000465240b180022bf204fc0011679026e0008b568123000459f408980022d12040c001168101f60008b3a80f716dc7ff407985c2236a036c23903950176114809a80a3000465b403f8016457c00dc0011919002e6788c0f0036002c01f900d000200fc02185430a9230d40ff9065195a00e47fd8e250cbe13747a284fd1c560cc201fc03f00a2392c1258ce100be0fac069805d1c9608f479b85431a16429c3a086610d461c9412b8b2716523d0a02ec045039e39a2028c0010a86327c61a8f1f0cbe13747a290a709fa39a4656403f800200fc06a8d39195201443088e8f06fa246a028c00106e232ca01fc04100be033c18883eb1c963fbc69c8f37040e3d9c043861106ee15bc5e68f130615006e00d80318002325200dcc0f01a639bc725900d047a2f645ed8f671a9a010463f8dbd03d2022c0818f648017000410e800b00363fbc61a8229195d006e10e8fef1cde392c62c8319003608941148bdb0211006e10e8fef18b20c647258e6f18fe2ca4113810918d9002e617800117fa0874114822317e2393460e40018036002c0368001181d006e00080f700360174000803f0062002c1cd805100f2352c6a08bab175a01242f78ed880f30144000800b20ca342a028c01b0062056428e8001007e002c02890131a3d0146028800100163452028c0310a86006c07e807b0bb600cc1c28ecd0cce1b9432986650dae05642dd8051007e002c04882b11f9e0efc28f83f901f6109c1cc87050a0609a47ca86f480db0174000803f00163f4c68f405d81ce000602e806d000202c406b8a7e80db00041f4805b09d611bc71b8d551ed201742f78e7101c209dc7b08df90b1612ac22885cf0b5216b4305807d010201e429f8163024a2ad46bf82111f21000601f80011896017600d809f0112017405e8f4d1fa601b205ec0bd00ba027c7a68fd3181502f6178805d003602240378f4d0be1017600d8089048e00c42a183e5013e11bc275803f07d2017411380bd1d9a056407e90250606199433586670c2e1ce4350874b0dca13542ac842307623f3c3be87311d9502f6044805d003600c4113809f1fa6091c2608c0d1216305a02ec09f00623f4c00d80890a860f94275805d017a088c1cd8f4b02ea1cdc0ae81611b2a01a43b68c2480bb027c01883e9003602242a1846f09d640ec02e8ecd02b203f4333851d0c2e1b9480984d508463f3c67e405da076027c0188fd307d2006c04482470a8611bc27580b10982309402e85670c2e29fc81384d50a3610cc0ae80a30582060c1b18e5c817b027c275846f07d238dc7e980bd160e04a460c40bd813e00c41f4801b0112150c23784eb1d9a03f4333861709821b9426a805b01c2108c7e78d3d02c203b2044c09f017a130404440bd825602f2044c09f08de0fa4183854102ee03e400d80311ad6058481d90af0c36351c20285f304460222095c17701f2006c0188ec304d6339a094c1610a3103e60bb80310036089c04f846f07d20c1c2a080bd0982346c7ed8e8a817b027c7e98c14813f00fc694809f003600fc01883e50a863d3427880bd1a02058481d8eb3183e30a41118174817b3d3401f8d0d013e00fc60880d5003600c4113809f007e30448ba833f070a091c2a183e501222a9c68b81491a5617e472485fd0e6e3e646ca81291fd1027e00d80bd048e00c401f809f1a023b3433586a105f600fc69540bd807e34a204fc03f1a5240ec0b0801b007e00c42a18ecd02b2)))) (q (q (ReplayFast.packedGroup 6 0x1c42998978814725040388978813f33b40748c448137343c1df8d1880f701ec000409182220002046c4430001022614a8f3a810345f4000407f800211ec0be8f5b02ea374203ec49b1c42155203cc00100c605e4063406187c202e472b405582320002029c96312c218b44ab403f9a6605b2018c001202e000402d833707e211bc2768e370a9e15346fc8ea10037058c007c00108de0fc42768e3700b60cdc2a7854d11ea07d43044007845201fa000c001000e003c00d806f00a5006e0a481a302e600c401f8129081a006c095403fa31a04ac202801b884a006a018c0070003003c0008030800b10140898efb2129000607c80550252000422e806102e603547598073028a42a41e687110d8a01e400281511ca21a340708323007d01e600080ed0a0a15240734061881a054c0a4814b0211015607c800f00620154000806101ed01ce27080a307e901560399065011e003c06780310212052422e822f06ad003e084800f012201f427883a11e9a10640678173073e13f4289850d02923ab42a1822f1f4212ac324865e801f04a400d8055001e01cc0a4838501f204242a1827d067e13c423a810901f201f40488039015e1d1409581ab04be03ec11e815f0d56153434a4073834605ca02ac01b00aa05cc0a482fd044603ec81d80ce80ab03a400d403d8d0e1a640ac400f801e04a403e83e909da11bc71b808d000d003e02a8173000e052401e8109003606ec32d86710cbe137432b80e91ed203dc1f4808f013e13b423784b50906150c01a8557214e430c6d5839509fa140c27f80cf0be6175c13484ab0c36051407280f5087e003a02acfd3000d014e00580fc806b150c07940078292042400280348003006c08481490a86068c0b98059005a37241148e231c4a197c32d85fb0d421a2c32981210002386c81781ed04ae091404d8007035a00246e4865f0d4240bc0f6865b0ca600b403982b91c6208a412b82450a8613742ab85010d163d2c71285fb0bee180432b8e23011e0dd40d286cf08be1ba46d583c0800f00b415783750d9e1b2c04f868700aa3b5a000c1490212068c0b982290a8601646e4865f09ba155c32b8d930e961a840168e250bf6388c08f809f000213cc05e819101f608cc003823d2156084c16c833f08c6053471940078a8640fc12c80810ac61b2c7d340018212068c0b98059029208a42a18e231b92197c32b8d9300021a84090802d011e02241c4800704ba09640f7824501ba01e4320805301ae1a1203cc059034605cc0a481090452372432f86a10242063c35f807881031cb47078080800f068c0b9808f029201646e486570212022422f8dab0452197c350854309ba155c3a5800706960d3c12b85631d96035c3974121848207ac12b40078112001c06bc6bb00f1001e08f81090292150c0d1817300b2388c6e48657011e117c6d582290cbe13742ab865b0ca61d2c350802d1c4a17ec30086610ef61cbc366870301020dd41438253057201cc003807908521af41fd86c9080e142a044c109034605cc02c81490452150c7118dc90cae364c000802d1c4a17dc30086f30d7a01e60d18173029204242a18e2301f601e406740818a860ec412c825707ba387203cc1490212068c0b982290a8601640168e250bee388c11981730906035c03c816505ee22e203cc12105ca01e2000c17304c63ba40408089000208cc17280d711b506960168e1b205e07b4326807304ae1b2c15c824506e9047e02c81a302e6052408f81531c19047e32e8db502e6054c08f41a3821200140a441a18e7a36d43ab419d88e23fd474a8e88833311d48b9815f0d2d052e22e83e10a86023c1c280390296433c88786610daa02742a9839c80ef0a541fe807683070d8c09c818682ef064403281f70496079a0bac143003a38d20aec62912c105568678d2a827f0fcc56a413187d60c1a08cc0d11aa903ce114909b1c49036e315828d1fd6139a06cc5a10c1901460d48766807f00fc0284047808e18e43198a2881770c1c14e919e815f08a432c8739013a3f740a28f8c80b330540578c1300b2150c608813107d60364607845d01762fa47e884e1182e12f430c85fb0e8e24f400a861101560cf47eb40d9982630540578059027d02be60a813107d62bfc58180d901a2301c5f480e90176303c19b846f09da15040578c0b00723fec32f865b09ba19c46098e251e963d142f9859509fe3d2430d8405028a305c07291190bea108c604815f067e036c07a80f3056609d4352864d08d61bba057cc13182a04c406c80d117d202ec6078c07160a2c0408c80af1e9205140ba40d9982a03645f480bb181e04fe819813081b330547288c07180a036481081a1181e302c0e98c1281b304c4603813f067e024c60a8c09182629fc607846321721cdc6d580d8827f0fac0be8e9d0b96083c065410181a2406a034c623030201a205dcc07182e02ec6094059826203445f480590202303a02ccc17027e302c0988c0701a22fa460883e10c3203a42a1813107d62c145809065180a3e8432f84dd0e96155c2b084fd0a3a0e7c78d841f082e3ab402c413f8262301c0688be901d230441f08543070a00e43928e250cbe195c26e874b21263d2c19f8c05182e17f412f910b1811040660b80bb180d03667af8c0c8177150c07481c081670fac25e40b188ba36ac1aa40a58452) (q (ReplayFast.packedGroup 6 0x196032800080c7018c00040bf8496000205dc0c5000102e612680008163034c000405f80be0002052c0cb0001028e0638000813b362c000409982fa000203ec181000101ae0bf800080cf0304000404b81860002022c0d1000100f61f88000805f0fbc000402587d60002008c06700010026458890f00e22342001c001002203440228059007a000c62483a109e20c3420c8001008a016401e801101a231346208c3f044607b462580250a72313c58c8b1b18a217a430c850d0a2614dc4f68a21144e3ab411d863b030a373a001d06500020044068804500b200f4627802509fa313462891010e761a243298c41005e2c6458d8c3f03da088c0d88003001203c40d78c4b022613bc2f7809c802300040228059007a00941f590650a2614e42968db7002230fc6208c47189a313c62881ed2066355433b8c49189617ec40180b0802300047e883eb004a14dc83280450a72144c02c9085094a012c6aa84bd002233c467080b91a490046000906507d6009427e8fd109c242142028dcd028a355425e8dbf008a14e402c806b19ea33946968d27002234ba035c21d00d6150c03e823722e1012e2518676807b028c000804b01d200f471c865f09ba01bc27780e300b6009427e83eb013213da051c001009601bc01e84ef01c6016c01284fd07d60c241108113013b14341bd40998132155a025c00100de00f427780e3061a016c01284fd07d633d467881530612012c66c822f0e7e02662a080ba807b00b401284fd20ca00f466c8cf5045e026432f84dd0aae150c67b403da0ca009427e80e9007a38e432f84dd0d4202740038edd21ae028c0f68dbd014a40ba051c02509fa419401e848301d2028a052c34b0442363408b818d06ea1a6c0ac409d81d238e432f868b0d422e445c68d2719ca054c22e81ed044236346de902f0006045c08a818d069609cc0778687145a1b3c2718374807b00040749065005a0fac01e8d211a4e33940cc841903da0cfc38e8ea91c12027400a816b0cbe0ed4066403d81d2419401284fd1b92001c32f86a1172a2e6467381ed044236348178dbd022e04540c6834b0079028e6728ce919c2338c0a98568802307b400840a1843a0d1c01f405380a602844b4863912b50286315863312b1025e4b1815d0d0101de74a800080eb0b5416e406d800201940ed8d8a80a30a4c3ba403780020dac03680ca804b000401b839f082a10741d180151b3e35a402d8e6907d60fcc0718e6d1eb2009409385331c2236dc78d80511dd6033418481db00ee080a012c001073e367c1d18017002a00dc73483f301c601d420c83eb083a19dc6e1809702ca016c7ac845b082a39b405f8405005635a402c8025087e0144066824d0ede104467c80a3096a3d740508207019e316406b81ed1aa631746a88d49014a3f6206bc98512fa260c06d896a814333e410c821d014207b44c2897d02de25da050ccf9199a354c6a78c5d1aa202846a440a39a56035c6b840518002030408784cf0306086a012c001073e367c1d18017002a00dc73483f301c601d429f841907d6107433b8dc3012e059402d8f5908b6105473680bf1ad201647ff84571e9e14ac2bf8481096a028c0668197043605ac268821d04760c6c208805119f200940f68ccd0ea63172012c985130200944c140a3800203048c440758002016c20e84151cda0fac21e844b0ba203fc77585b300ea3a22050c0a5075d025e000839f1cd200dc1f980e307d6016c7ac841d082a39b405f8419074600ac00a80171b3e35a46e180590146172c07080dd087a000402d8e6d0b9611fc1f580e1049a189406e823d0a3a0fcc1f685330cee10e448a80af19f234ac050821d146e04dc04b40dd80020934060823d0a3a0fcc02d83eb0a6614c422b86271b4e19dc0578d2b12da028410e8136815f046c05786350c5e18ec56540af815e18cc31c8af8815f2b1c3158ac88143028406b811b01ba18d43158639159102860508cf9015e095a070c0011faa033206ec4e319e2348c624805d1a41035e67c81ed19d1033e4b9898f00e224fa05fc001073e10646e1850903c60514734803707e6038c20a841d0746005400b8d9f00b60fac05180978002020406680971d1102f61a18f870689025e2d981392246162a040c001018204ea01bc001073e10641d180151b860fac7e880c71aaa02040b5803700020fac7e8839f0102111c1d180151b16106420e84051ad219dc0008fd109c2355404b8d2b20e6349204bc001011e3554059823d019e02f469980e9012e02fc6788cef016233ca05ec8e9017a33c406ac5fb19e9033e0008fd109c208f410e82090262116c05e8cf10b4a33d205ec17106de164205cc1ed08a900de6288c471892312c6268c4f07b600da057c69f0d3a196437d809d190a3dcc64340a3883a0f4c7ac4051873e39a402c89af00a226e4225894100e214f44bc4051935e0e7c6b48e6900b20e4c05189a7015e01447d940a3814626ba057c9af073e35a47348059015e269c051c0b903ca028a057c00107d639a402c89b5073e106420e8d691b860e4c15a80bd128202bc45d89b70a0e0fcc4d98677137618d42748cf918a2029469840bd80020fac20c841d08923f444d981270cee25e44dd81a70c6a33a2057c9af015e016205ccc5f058e375c1cf40458002011402f80d3231a3f442248084815f) (ReplayFast.packedGroup 6 0x13e42a781270706170c1eb84f90a9e049c2a7860f07a20c742a085a10be605cc09d80d1008a116418a817f005a389a0bfc039027505ce034813a82531d3c54840fb8c562aa200dc46f09d6015407d8129003612ba094c5f308de04642a0813b00aa000c01c82650062343c04f8e24806b000c689812909e2016c1c2813b00d200c4002808f01d206ec32f865709ba34bc5cf8d2b1a62150c01a90c307c21ac487083bf0be6116c19f8d1d0956046489f833a809f13c4027410d821a030205fc52701e1024615282a705260a7c05f8090821b0c1c0868e2c806b05cc01a417d85e2018404080f7059e0cac19988a9116622bc45a81ed1bc9058e4678163060211b4683413b89e204ea0bdc22f19b105e607480c8827302c409c808a82ef0db407c4137826e04e41554175916e22cc31488b48073000c0028c44806b02542788035006204ea01acd2719e603a45c584f10072023c02d80251a5242dc2a18ce31d6a031427e8e391fce389401a8657080a17cc1eb845b1b56345c0c980f11d5a14c469584bd0b6a02bc13d837c82e706ec32b84f10072023c1c2803507c23d1a07bc0f706fd05be24e80ae810303dc040407380e61c4a09ec1b5067a084a05ac5fb09c611741c283e121f618642a1888f22110016626803102e6311c1df80051892312c6278025097a314430c84e3016900166278031189605cc0128069188e0efc002833f08ea0de4738854f08ea2c6c02d84f11bf212b40af816e800b150c1df8033070a024c23490e1027a193c36a86e305620e5c278800482e731340188c4b00d2313c1f0854301e214740b98c3f214e1cdc37d822c82e7313c07885270a520394626803118962c6c034805b004a10b421a8109188605cc27885310a5a12f4628837d0c320dc4057831d147d05ce62185431892068474c416f9886313c6258025097a31441be819a806313bc0b7803101c2311a018c0fb067e05bc6268031189e0efc2a183dd080500c60188c4882df05bc07dc0fb08f60264012831f1eb63a04069416f81c201a407480310376197c26e84b5000605b47f38a610b363bf4204871d02ca2e145c08d231a42349402e89bf09fe17d438f84e482db0efc04d8d151a36444c68e415d80ca02fc04e4159832a038a0a8c2a9052e290c3ad414d922a052e1668a428293002446c862d0c62235c46a8147861e03620a0c02500be02c4037804300b2028a09dc0b1019d04b616281b70109031602180b1025a021a037c02500be02c40624059810e1c8402c404d80de0132042c06f040501660428058810f021c02c408381060162045c08b00b104e61008058826f07e402c412d83fe016208ec11d00b101060208058816302c402c40438086016202fc05f00b104ae1f9892081af35c406b403b80760ee2093c05b11e9045608a8168805f00bc1de4021807a0082087c5dd01e9015e02b84bc80eb16fc03a410b807a423203fc07f1be903d60968cf481c701940f3408580be0212043c05f010d020e02f8082802700f400940df8132398a06ec045015503560288915019503266208c4d044630fa040c2cb06fd01a60308cf900d233ac67b8045188206ac67a4069801e0184078851d19ee049c0228c41011e33d42a18069067e020408583e101c233ca040c33f19ea150c093838519e233e40188cf308d20f8430c84ca80d333dc67a854300d201840078cf7024e0114620808f070a05140af8fc119e2038432b8f4119e501a6030805b001e0394078852905ca149c0228c410076049c0a0806900ce020471780df19e204242068f9f19b101a6007806101e2149c0228c41024e42ac8028cd9043a01a42828e0119e101ee27c8f6080d300ec02d84f10cf901860078aa700d2049c03d80611caa33ac6788cd903f633d2030c00f154e33dc678800f01c201840a98c4080c3003c064816b19e633e406a8060819b0df40b84069801e2a9c02d80cd017e0324072810f1d8200ec21681090c2239440078aa70b3e16e202bc01300d1012606e85ca801f049c02480e3001e0efc02b8cf101a201146208cf309da11bc87980310dc603d48908cf6801f01246ad80d10092356c0718d5d08de04642a0804518c6357c67c81f1001e33aa071ccef19f204ac0248cf100de13c407184f1004a049c02d8c4119ee33d40d5854319d604c419f837902be43f2098c1470c864602095c127077e012402284b5004a04a467c8037201e358a094c04501a10126093812b096a33bc1df8129009104ae67781271e06310402a8cf28253049c019845d0756049c2068fc907ee054c6758e55188101260938ee10db636d436a86e1072633cc0248cef067e0f6c1518494824f000c67640dd813200f406e820f014902ce07384d8808f011c1ea400181660002034c069000104861a68000823f05dc000411b833a000208cc1310001045e80e8000820304040004115865e0002089c5d3000104461b28000821309e400041058702000207fce4d000103f610b800081f712cc00040f991da000207bc35b000103d6797800081e7041400040f19b6e0002077cf37000103b6722800081cf3cf400040e59ffe0002070cf5f0001037674e800081b73abc00040d39c6a0002068d0330001033e7e88000819b3ec400040cba0620002064c75d0001031e3698000818b032400040c382f60002060c0cd0001))) (q (q (ReplayFast.packedGroup 6 0x942df85311e36047c15580630206030401f85770b1602dc23e81e302ca25b402683bf1a2d01360018d0c807f006c840826f0a12181c10382f8807700bc00480b100b600942df82a1053e0a4429b84bd0a62173c01f804306fa00ea021c1910466032a01fc01b001202c4078800f1e3602e4148802f008a016c00180250b7e00fc6f383590182007400f90f5042641040f180d703da00e466f8ce11e06337201fc00901620a44150802f0077011c01580711486014a01bc01b001202c4001809b19c2337467380b519c500be1f98008805b01c42228052805700ac55680fb155d00ae0158ad30c662b7a015c62d026900a609180130c4500260158043043a00a406e80ad00820184004815b021d002600d802b0086087401480ad004a037400a80a300aa00ec020806101de00b40ae8089206a02140044029803600ac021803f005201ec10e806d004a05940f180370062017c07780bd1eb600ba01bc06d004a00dc017c991009e015a014c15d005608740218025007e03b41728121017200dc03c821907ae00a474080a2805300ac021803f05ca08740ae80ed01720094090803700da02f403c8003017604bc03a8029009a00ba03cc02b008601b4012801f0032028c03a807901ee0b34041817900c101e6015806d00860284136808680eb01e404080a1058a461c2b782828087022c015821d00da0094021802d02e203dc04081c48087022c015821d008606444e74043804a013c00a8043013a028c02d815d005a01d400d80610056009429e8009801209540a4408b80da00b4045853702e1022e012808b01020094015821d1cb60b0c07b408b805a01b402181bf01160b3c1668455081e01c40ba408b804a03da043c17100db021c015821d00da03fc02d803916360502043c02b010e01b4015805b01d22dac0a0406d803600ac10e8003004a01b406e80150082184405180611caa05ac19f80f5044633740398ce0810f03a4030406d80da00ac043817b01e9021e074802a80f700ac001809e80db0324015405d891e108201ac33306f900be012805f014601bc02d8003011604742bd82dc805700ac012803700ba00bc012817101ee0204166808b005e017401281710102115407b82cd010e00d4207807102fa22da02ec01b005e00d40438237004a16fc02785d100ba01ec02b832502ca01b406180b906d901b600d8025046e059403c805b02ba0aaa02ec02b004a00dc00d8025006a021c11b81e300f2013c2df802f00b60174226806d00be022c077813680db006c0128035010e08dc0f18079028a174402785bf005e016c046806d025a036c155834106c20292046c01b00c20094027802f00ba1104072844d000600d40438237060a002401c81bb0cbe13740b689210c5a248a03dc025005600da027c2cf01ed00ae00d802f006a021c11b802509de00ac06381e3017e230407b82cf06a100be00d8035010e08dc199833d005e13bc06381e311762304319863b11921f3c462402f803600941878035010e08dc199807b01b2024419e805b091a119c0f18079005e013c037402f80360094187860d0ae6062406c8df7003615d419c833300b600940ae8233019a0044078808d01de00bc29982d6819b14ac29f808501a20a542a54087803618440128087019a015401b40cd8036021c1be80250a1205a401b80bf89de122a043c01b06fa021c284816900ad021e00d8003017e033429e8087022e14c406780f101fa04ac1df80f281fb006c1c78cff1d1a3482079cd1519fa337c0fd809a817f0df405f817081a303cc1688a42817f000c4ae837d0a7a021c02e844d0011021e02080868123006c2b785790c1901ee82483d90149017602e891d123618ac489405d80ba24f431c892c80bb18b4319892a80af232445d862d118d013e03b811d027100ee1be891502b646aa01ac02d11d600ec46e86330c62238c473853d089a00d201dc02501ee020416680359156233446f8071011500b601280568057045400dc4f10036000409d8151005a00ac078805b004a006c01a8fed0d560c3c483860f00760d2201ac02b005a013c01a80f1004a006c2c28e71007605bc3aa404f81e2016c012801b06fa245417a86ab0b0a15cc73884390076115c6d382cd06b2046a016c02d06fa013a016c02d005603c402d8025003604ec0af804f122a41048d5843901fa16fc16780d50922007c060404f805a00ac078801b006a04ec0a8803b0eaa12a4057403b80b614dc2e78f1b1cda3ab408c402d828a00ac2be85810b0a11c409381190be6241c2a0816102be0cf409d817301e2006c01a802d0076186401c805d1a4d00ee07880030076013c09d402d8276000c016803b009f344419f8d1b026200e201dc01b1a5100b609d8173000600e4074805d01362902015c01b0b8600ac2c085850b1211c42098127095a241c0af8025012214ac21680e4805700b42e18173003600d409d805b0a5a14c403d802502320344299837908e6011405f80af0be6127402784590022441401d858b021a16b418a823d1b62052c10e8ab50056058c17d869f0cb219e401c416382fe38942a18d04829700d4057800322620c0401f817f02c614ec66d40bf8a62016c2e1801b02760df448a86ab017e10e407ec14b08ad00b601a802d0232128424f8531015e11641be904101fa369a016c5c307ae) (ReplayFast.packedGroup 6 0xf840c584650d61002e00080031a260004697800b018a0004674400b801a002407485051c02002a006c0b1001d00260008cf8800b000467c8001002200240028013001a00c4695801b0002004400480050026003401c84e107863492006c117001a006400e801b0002005c692401d800234c200cc0011a5d005e000804509c242e439e8db5029e0cfc0248d2a801b006c00083851a4a34c46978ce908ba0f8486481ed001a041a009c0010006344a002c01b000200440018d13006634940048d311a5e3bbc0028045019d00460048011012a004c062823a8027006c00480110016055c04a80b105fa41ba005c01b0015004600d80110017002c6914011802231340018c451636016c0fd8141187d004600d80b1008202a40b380b100be0094051806f008202ac054820902660c1a007c00100be009402d806f01462e7c628804100b10026683800180360004308800f0466006c0078001001216b400c400980360074009800f000200247db8577032203640e58017003e00bc0088aab21560b941eb80670285007e0008df501a6374200ec01b001e00042d480198aee1832009c01b005200040488575001e016c02889150211003e00480b1001e01a40048045000600042f9803902f200ac71c865f0cb6197426e86d91b6a004c8618d2702a6395a009cd2d1a2241ec673401180360024022816503c6102a007c01b0006000400e8011001e42c40708029052614ac2cb401181220002007c01b007a00040a3800100260c9c19e80df006a002402d803d001e007400c802100ee05dc10d80e70a82004407140198026016c01e801f032a039c10280c08027006c02d8003001e007400080132162008401380290a7e0064011812503be044c1554029803616f40004027803600f40a380008027003c00e80130043006c0358001004e008406c40278036000c00090b100b613bc00d803d00d6018c06082a5000202cc33b84370a7e15cc6bf402188f2042a009c01b004200040098ebb01b1004e00d802100060004858857500b600f400e80090a7e0fcc13b8677031215cc07080290a5635fc00940218036016c007801d000215042f080d90196035403b821300ca04440718329001200462948026801f00042ef8f5b1fe2398400d8009000237d46e882a105320a4406980450022003c2ef8ff104fe01fc00e8021067a15d43e783131486078c34884e108b100860008dd1053e37d406985c105420a64148801f01950076000801d1bea3744069829f0522021402f401d803a0b4c16880208057006c6908d0b19c2348c28280068043006c0008009004a0fcc0c48458803b00b400e808503b207740ed80208053113c26787548043006c153829f0536009407c8009000204f401483270aea3a2410d85ab0b421504078800f07e6102c01080990ea900a600d8001054e0a7c14d802501f204f40049005042a43942a080d901e2009e00783f30816008600d8009008a000c00085f3007203a41328e251ee900761658051010a00b2000c01d05ea01441be8001059624543b4802d0086021200ec021001202c400e800f008a000c00081e9007203a471c865b0ca6009c6848eb10006002405880450072003c0748e390cbe137468891130135009e010801d001202c40228039001e03a400081e90ef200c468b84e308ba45ba010c01b001202c400e800f008a000c00081e9007203a468a87791a15007601280010022007401b84bd01a600a200ec53501e1004e14f80f880030024058802b004e00ec01b85c1004a00040708013007e046418f8021056e0a44069842b003a00540238573024a1e145218458808f016c73a403f804e00ac01b803b0002004c7f8802509a21334060845700c600a41488a42807713bc0158027000200de00483f3015d00ae01d802d00560384007402b801200ac01683f3004e00dc012835f005100ee0168069218e0024015802d004e0fcc01bc05d006e00fc038803b008e25a431a8966808f18ac3178964807705340164037805a07b40f7800907e60df41788915094e12c40388097059a029c6d3849106b210ec128803b006e04a4577403b95da1d3c547403786fa0bc431485d5151a291c54f859904ea410435289cb0d720b7a016c0b1001100ae004806700de00241f98de7059a0b0c013802b005a01c401d835d0012012c01b803f807e18ac31a8adc807f2b6c3178ade8077379c16182cd005a01c45698de705860b34016807115a2379c16182cd005a01c40048629027e0d74004804b006d00b60048067005a25844a4895112be067c31489430fa6258a016c35d0012012c033802d12ca18bc4b4803781d60c7a016c0090c5618d44a5896712a61f4c0cf89448057009c02e801b06ba379c1668915000600ac04c862507521162015c45709a6061a013c02f00b600dc01582cf1026009c6f3849106b2136473085ef005900ae01d8037005e016c01285ef005600a47f88f5b01a6398400f821b056e00b621e844508a100ae01780090162011c015802d09b100ee01b802f001202c402d80250b7e01f40148047005601c402982d50a62013201bc0090076009c01780b10c4e011c015807100a61114072800f03da00fc01b404d80ce040c0ac82aa807f00ec31385cf00360024058802f0076009c023802b00e2014c22280e505aa14dc225804500b6)) (q (ReplayFast.packedGroup 2 0x28c14a816b010a001c00680731a3d003600d809308d201cc6908ce121be348a003c01b0126342c6878cdd1a1a3444231854305de07b411183e10cfe1fb437b40018026002c0048005000234c400080e91ff6197c26e8657012a00c41c2808f05e200642a180071fba140c27f8155003600045c08b851a3e) (ReplayFast.packedGroup 1 0x1b0012001401280030016000401c8045046e040402a80ab1caa057400a833f020a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24655 : (runProg 6 (evenMask 217) (s24655,get4 s24655 0) p24655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h38 h74 h80 h85 h102 h104 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u116 (R u104 Z2891 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2897 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2904 104) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s24655 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4304,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u116 Z1035 116),Z5350,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u121 Z2106 121),(R (R Z6764 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3175⟩,⟨⟨Z184,Z4644,Z184,Z184⟩,⟨(R Z1356 u74 74),Z5601,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2325,(R Z7029 u119 119),Z2325,Z2325⟩,Z3456⟩,⟨⟨(R u91 Z541 91),(R Z4832 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1508,(R (R Z5970 u16 16) u80 80),Z1508,Z1508⟩,⟨Z2548,(R (R Z7439 u16 16) u80 80),Z2548,Z2548⟩,Z3715⟩,⟨⟨Z770,Z5085,Z770,Z770⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z6325 u16 16) u80 80),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,(R u121 Z2940 121),Z3891⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4396,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,Z5402,Z1107,Z1107⟩,⟨(R Z2168 u74 74),(R Z6805 u128 128),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨Z285,Z4708,Z285,Z285⟩,⟨(R u91 Z1388 91),Z5691,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2365,(R Z7092 u118 118),Z2365,Z2365⟩,Z3550⟩,⟨⟨Z618,(R (R Z4866 u8 8) u100 100),Z618,Z618⟩,⟨Z1532,Z6062,Z1532,Z1532⟩,⟨(R Z2616 u52 52),(R (R (R Z7476 u16 16) u80 80) u118 118),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3763⟩,⟨⟨Z894,Z5112,Z894,Z894⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6354 u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u121 Z2973 121),(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4480,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1155,(R Z5472 u100 100),Z1155,Z1155⟩,⟨(R u108 Z2255 108),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3317⟩,⟨⟨Z334,(R Z4761 u8 8),Z334,Z334⟩,⟨(R u27 Z1404 27),Z5742,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2401,(R (R Z7298 u16 16) u80 80),Z2401,Z2401⟩,Z3595⟩,⟨⟨(R Z669 u69 69),Z4910,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1549,Z6113,Z1549,Z1549⟩,⟨Z2700,Z7525,Z2700,Z2700⟩,Z3817⟩,⟨⟨Z927,(R Z5154 u100 100),Z927,Z927⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R Z6482 u88 88) u118 118),(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,(R u121 (R u91 Z3038 91) 121),Z4120⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4560 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5544 u100 100),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2284 37),(R Z6972 u88 88),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3380⟩,⟨⟨(R u65 Z447 65),(R Z4804 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1472 u21 21),Z5796,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2435,(R (R Z7405 u16 16) u80 80),Z2435,Z2435⟩,Z3642⟩,⟨⟨Z717,Z5040,Z717,Z717⟩,⟨(R u91 Z1590 91),Z6256,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2827 u56 56),(R (R Z7675 u88 88) u118 118),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3859⟩,⟨⟨(R u91 Z979 91),(R Z5276 u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1972 37),(R (R Z6702 u118 118) u119 119),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z3136 121),Z4220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4316,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1072 85),Z5366,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u10 Z2126 10),(R (R Z6782 u16 16) u80 80),(R u10 Z2126 10),(R u10 Z2126 10)⟩,Z3194⟩,⟨⟨(R Z191 u100 100),Z4664,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u27 Z1371 27),Z5607,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2335,(R (R Z7053 u16 16) u80 80),Z2335,Z2335⟩,Z3491⟩,⟨⟨(R u91 Z550 91),(R Z4843 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1512,(R Z5982 u88 88),Z1512,Z1512⟩,⟨(R Z2563 u52 52),(R (R Z7444 u16 16) u80 80),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3739⟩,⟨⟨(R Z774 u80 80),Z5089,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6331 u16 16) u80 80),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 Z2944 121),(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4420,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1111,Z5417,Z1111,Z1111⟩,⟨(R Z2195 u44 44),Z6843,(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3265⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z4735 u8 8),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u91 Z1392 91),(R Z5710 u100 100),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2374,Z7122,Z2374,Z2374⟩,Z3568⟩,⟨⟨Z634,(R Z4886 u8 8),Z634,Z634⟩,⟨Z1536,Z6080,Z1536,Z1536⟩,⟨(R u116 Z2630 116),(R (R (R Z7481 u16 16) u80 80) u119 119),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3780⟩,⟨⟨Z901,Z5125,Z901,Z901⟩,⟨Z1771,Z6366,Z1771,Z1771⟩,(R u121 Z2977 121),Z4052⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4508,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1174 u21 21),Z5492,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 Z2262 108),(R (R Z6940 u16 16) u80 80),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3327⟩,⟨⟨(R Z349 u69 69),(R Z4767 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u91 Z1424 91),Z5751,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2414,(R (R (R Z7305 u16 16) u80 80) u119 119),Z2414,Z2414⟩,Z3613⟩,⟨⟨(R u10 Z677 10),Z4972,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1554 27),Z6130,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2712 37),(R Z7538 u128 128),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3823⟩,⟨⟨Z933,Z5171,Z933,Z933⟩,⟨(R u37 Z1885 37),Z6495,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R Z3073 u44 44) u52 52),Z4140⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4580 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5566,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),(R (R Z6980 u88 88) u119 119),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3386⟩,⟨⟨(R u10 Z463 10),(R Z4811 u8 8),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1483,Z5840,Z1483,Z1483⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z7410 u16 16) u80 80) u128 128),(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,Z3654⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5056,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u91 Z1597 91),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2831 u56 56),(R Z7696 u128 128),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3864⟩,⟨⟨Z989,Z5314,Z989,Z989⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6716 u16 16) u80 80),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 Z3143 121),Z4244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4332 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 Z1086 85),Z5372,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R Z2138 u44 44),(R (R Z6788 u16 16) u80 80),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4671,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1379 91),Z5637,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2348,(R (R Z7072 u16 16) u80 80),Z2348,Z2348⟩,Z3509⟩,⟨⟨Z560,(R Z4851 u8 8),Z560,Z560⟩,⟨Z1517,(R Z6018 u118 118),Z1517,Z1517⟩,⟨Z2577,(R (R (R Z7451 u16 16) u80 80) u119 119),Z2577,Z2577⟩,Z3747⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5093,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6339 u16 16) u80 80) u118 118),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2949 57),(R Z3995 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4436,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1115,Z5440,Z1115,Z1115⟩,⟨(R u108 Z2201 108),(R Z6873 u128 128),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3271⟩,⟨⟨Z300,(R Z4740 u8 8),Z300,Z300⟩,⟨(R u27 Z1396 27),Z5718,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2380 u102 102),(R Z7161 u119 119),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3575⟩,⟨⟨Z647,(R Z4891 u8 8),Z647,Z647⟩,⟨Z1540,(R Z6094 u119 119),Z1540,Z1540⟩,⟨(R u120 (R u116 Z2678 116) 120),(R (R (R (R Z7488 u16 16) u80 80) u119 119) u128 128),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩,Z3787⟩,⟨⟨Z906,Z5139,Z906,Z906⟩,⟨Z1787,Z6384,Z1787,Z1787⟩,(R u121 Z2981 121),Z4072⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4524,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1202,Z5519,Z1202,Z1202⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3352⟩,⟨⟨(R u104 Z383 104),(R Z4788 u8 8),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u91 Z1428 91),(R Z5771 u100 100),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2424,(R Z7350 u118 118),Z2424,Z2424⟩,Z3617⟩,⟨⟨(R u10 Z688 10),Z4984,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1565 27),(R Z6158 u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2758,(R (R Z7565 u118 118) u128 128),Z2758,Z2758⟩,Z3833⟩,⟨⟨(R u27 Z941 27),Z5180,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1896 101),Z6534,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u116 (R u108 Z3098 108) 116),Z4164⟩⟩,⟨⟨⟨Z161,Z4596,Z161,Z161⟩,⟨Z1307,Z5575,Z1307,Z1307⟩,⟨(R u101 Z2307 101),Z6992,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3415⟩,⟨⟨(R u10 Z478 10),(R Z4815 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1500,Z5852,Z1500,Z1500⟩,⟨(R u108 (R u104 Z2472 104) 108),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3665⟩,⟨⟨Z739,Z5072,Z739,Z739⟩,⟨Z1621,(R (R Z6307 u16 16) u80 80),Z1621,Z1621⟩,⟨(R u121 Z2931 121),(R Z7756 u118 118),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3874⟩,⟨⟨(R Z1011 u52 52),Z5329,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1999 101),Z6725,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z3155,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4368,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5388,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 Z2154 108),Z6795,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3219⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4688,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1383 91),Z5661,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2354 u38 38),(R (R (R Z7079 u16 16) u80 80) u118 118),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3539⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4856 u8 8),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1527,(R (R Z6042 u16 16) u80 80),Z1527,Z1527⟩,⟨Z2587,(R (R (R Z7458 u16 16) u80 80) u118 118),Z2587,Z2587⟩,Z3756⟩,⟨⟨Z883,Z5101,Z883,Z883⟩,⟨(R Z1735 u38 38),(R (R (R Z6343 u16 16) u80 80) u119 119),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z2953 57),(R (R Z4012 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4464,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1138,(R Z5454 u100 100),Z1138,Z1138⟩,⟨Z2222,(R (R Z6917 u16 16) u80 80),Z2222,Z2222⟩,Z3280⟩,⟨⟨(R Z323 u8 8),(R Z4753 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1400 27),Z5735,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,(R (R Z7293 u16 16) u80 80),Z2388,Z2388⟩,Z3589⟩,⟨⟨Z660,(R Z4901 u8 8),Z660,Z660⟩,⟨Z1544,Z6106,Z1544,Z1544⟩,⟨(R u120 (R u116 Z2686 116) 120),(R (R Z7509 u88 88) u118 118),(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩,Z3811⟩,⟨⟨Z921,Z5145,Z921,Z921⟩,⟨(R Z1813 u100 100),(R Z6450 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 (R u27 Z3012 27) 57),Z4096⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4544,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5530,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 (R Z2275 u100 100) 108),Z6953,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3373⟩,⟨⟨Z406,(R Z4798 u8 8),Z406,Z406⟩,⟨Z1447,(R Z5782 u100 100),Z1447,Z1447⟩,⟨Z2431,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2431,Z2431⟩,Z3635⟩,⟨⟨(R Z695 u16 16),Z5010,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u91 Z1580 91),(R (R Z6233 u16 16) u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7649 u88 88) u118 118),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3840⟩,⟨⟨(R u91 Z964 91),Z5192,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R Z6662 u118 118),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,(R u57 Z3112 57),Z4188⟩⟩,⟨⟨⟨Z172,Z4616,Z172,Z172⟩,⟨Z1348,Z5587,Z1348,Z1348⟩,⟨(R u101 Z2316 101),(R Z7000 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3441⟩,⟨⟨(R u27 Z518 27),(R Z4821 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1504,Z5872,Z1504,Z1504⟩,⟨(R u121 Z2525 121),(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3701⟩,⟨⟨Z761,Z5077,Z761,Z761⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z6312 u16 16) u80 80),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u121 Z2935 121),Z3881⟩,⟨⟨(R u116 Z1025 116),Z5339,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u57 Z2076 57),(R (R Z6733 u16 16) u80 80),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3169,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4305,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1036 u88 88),Z5352,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2112,(R Z6778 u128 128),Z2112,Z2112⟩,Z3178⟩,⟨⟨Z188,Z4648,Z188,Z188⟩,⟨(R Z1357 u74 74),Z5602,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2329,(R Z7030 u128 128),Z2329,Z2329⟩,Z3463⟩,⟨⟨(R u91 Z544 91),(R Z4836 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1509,(R (R Z5971 u16 16) u80 80),Z1509,Z1509⟩,⟨Z2558,(R (R (R Z7441 u16 16) u80 80) u118 118),Z2558,Z2558⟩,Z3718⟩,⟨⟨(R Z771 u80 80),Z5086,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1659,(R (R Z6326 u16 16) u80 80),Z1659,Z1659⟩,(R u121 Z2941 121),Z3930⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4404,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z5406,Z1108,Z1108⟩,⟨Z2170,(R Z6820 u88 88),Z2170,Z2170⟩,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨Z287,Z4724,Z287,Z287⟩,⟨(R u91 Z1389 91),Z5695,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2367,(R Z7093 u119 119),Z2367,Z2367⟩,Z3551⟩,⟨⟨Z621,(R (R Z4867 u8 8) u100 100),Z621,Z621⟩,⟨Z1533,Z6064,Z1533,Z1533⟩,⟨(R Z2618 u52 52),(R (R (R Z7477 u16 16) u80 80) u119 119),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3775⟩,⟨⟨Z896,Z5113,Z896,Z896⟩,⟨(R (R Z1761 u100 100) u102 102),Z6358,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u121 Z2974 121),(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4488,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1156,Z5474,Z1156,Z1156⟩,⟨(R u108 Z2256 108),(R (R Z6935 u16 16) u80 80),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3319⟩,⟨⟨Z335,(R Z4762 u8 8),Z335,Z335⟩,⟨(R u91 Z1421 91),Z5745,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2403,(R (R Z7301 u16 16) u80 80),Z2403,Z2403⟩,Z3602⟩,⟨⟨(R Z670 u69 69),Z4959,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1550,Z6114,Z1550,Z1550⟩,⟨(R u37 Z2703 37),Z7526,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3818⟩,⟨⟨Z930,(R Z5156 u100 100),Z930,Z930⟩,⟨(R u37 Z1879 37),(R (R Z6486 u88 88) u119 119),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 (R u91 Z3040 91) 121),Z4128⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4564 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5549 u100 100),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2285 37),(R Z6973 u88 88),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3382⟩,⟨⟨(R u65 Z450 65),(R Z4806 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1475 85),Z5804,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2438,(R (R Z7406 u16 16) u80 80),Z2438,Z2438⟩,Z3644⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z5041,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u91 Z1591 91),(R (R Z6294 u16 16) u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2828 u56 56),(R (R Z7676 u88 88) u119 119),(R Z2828 u56 56),(R Z2828 u56 56)⟩,Z3860⟩,⟨⟨(R u91 Z980 91),Z5295,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1973 37),(R (R Z6704 u118 118) u119 119),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z3137 121),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4320,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1077 85),Z5368,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z2134,(R (R Z6783 u16 16) u80 80),Z2134,Z2134⟩,Z3203⟩,⟨⟨(R Z192 u100 100),Z4667,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u27 Z1372 27),(R Z5616 u100 100),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2341,(R (R Z7068 u16 16) u80 80),Z2341,Z2341⟩,Z3495⟩,⟨⟨(R u91 Z554 91),(R Z4847 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1513,Z5986,Z1513,Z1513⟩,⟨(R Z2565 u52 52),(R (R Z7447 u16 16) u80 80),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3742⟩,⟨⟨Z830,Z5090,Z830,Z830⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6332 u16 16) u80 80),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u121 Z2945 121),(R Z3980 u8 8)⟩⟩,⟨⟨⟨Z35,Z4424,Z35,Z35⟩,⟨Z1112,Z5431,Z1112,Z1112⟩,⟨(R u108 Z2197 108),Z6851,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3267⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z4736 u8 8),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u91 Z1393 91),(R Z5714 u100 100),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2376 u102 102),(R Z7125 u118 118),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3570⟩,⟨⟨Z640,(R Z4887 u8 8),Z640,Z640⟩,⟨Z1537,Z6081,Z1537,Z1537⟩,⟨(R Z2646 u119 119),(R (R (R Z7482 u16 16) u80 80) u128 128),(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3783⟩,⟨⟨Z903,Z5127,Z903,Z903⟩,⟨Z1773,Z6378,Z1773,Z1773⟩,(R u121 Z2978 121),Z4060⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4512,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1186 85),Z5509,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2265 108),(R (R Z6941 u16 16) u80 80),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3339⟩,⟨⟨(R Z350 u69 69),(R Z4773 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u91 Z1425 91),Z5752,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2418,(R (R (R Z7306 u16 16) u80 80) u128 128),Z2418,Z2418⟩,Z3614⟩,⟨⟨(R u10 Z678 10),Z4976,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1558 27),Z6134,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2714 37),Z7552,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3824⟩,⟨⟨Z934,Z5175,Z934,Z934⟩,⟨(R (R u37 Z1888 37) u38 38),Z6510,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R Z3074 u52 52),Z4144⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4584 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5569,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2294 37),Z6982,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3388⟩,⟨⟨(R u10 Z471 10),(R Z4812 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u85 Z1487 85),Z5841,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u108 Z2462 108),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3656⟩,⟨⟨Z724,Z5057,Z724,Z724⟩,⟨(R u91 Z1598 91),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2926 57),(R Z7703 u119 119),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3866⟩,⟨⟨Z995,Z5321,Z995,Z995⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z6719 u88 88),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u121 Z3144 121),Z4252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4348,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5376 u100 100),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u108 Z2144 108),(R (R (R Z6790 u16 16) u80 80) u118 118),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R Z3209 u118 118)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4672,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1380 91),Z5641,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2350 u38 38),(R (R Z7073 u16 16) u80 80),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3510⟩,⟨⟨Z565,(R Z4852 u8 8),Z565,Z565⟩,⟨Z1518,(R Z6022 u119 119),Z1518,Z1518⟩,⟨(R u116 Z2581 116),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3749⟩,⟨⟨(R u65 Z866 65),Z5095,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1712,(R (R (R Z6340 u16 16) u80 80) u118 118),Z1712,Z1712⟩,(R u57 Z2950 57),(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4444,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1126 85),Z5441,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u108 Z2203 108),(R (R Z6886 u16 16) u80 80),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3274⟩,⟨⟨Z317,(R Z4748 u8 8),Z317,Z317⟩,⟨(R u27 Z1397 27),Z5723,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2381 u102 102),(R Z7162 u128 128),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3577⟩,⟨⟨Z648,(R Z4892 u8 8),Z648,Z648⟩,⟨Z1541,(R Z6095 u119 119),Z1541,Z1541⟩,⟨(R u120 (R u116 Z2680 116) 120),(R Z7501 u88 88),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩,Z3789⟩,⟨⟨Z909,Z5141,Z909,Z909⟩,⟨Z1788,(R Z6390 u118 118),Z1788,Z1788⟩,(R u121 Z2982 121),Z4080⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4528,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1206,Z5521,Z1206,Z1206⟩,⟨(R u108 Z2272 108),(R Z6947 u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3353⟩,⟨⟨(R u104 Z386 104),(R (R Z4789 u8 8) u100 100),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u91 Z1429 91),(R Z5772 u100 100),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2427,Z7356,Z2427,Z2427⟩,Z3620⟩,⟨⟨(R u10 Z689 10),Z4988,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1566 27),(R Z6162 u119 119),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2771,(R (R Z7566 u119 119) u128 128),Z2771,Z2771⟩,Z3835⟩,⟨⟨(R u27 Z945 27),Z5181,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1898 101),(R Z6562 u119 119),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3105,Z4168⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4600,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u10 Z1324 10),Z5578,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2310 101),Z6995,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3417⟩,⟨⟨(R u10 Z481 10),(R (R Z4816 u8 8) u100 100),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1501,Z5860,Z1501,Z1501⟩,⟨(R u57 Z2490 57),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3666⟩,⟨⟨Z742,Z5073,Z742,Z742⟩,⟨(R Z1627 u16 16),(R (R Z6309 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u121 Z2932 121),(R Z7786 u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3875⟩,⟨⟨(R Z1013 u52 52),Z5333,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u120 (R u104 Z2057 104) 120),Z6726,(R u120 (R u104 Z2057 104) 120),(R u120 (R u104 Z2057 104) 120)⟩,Z3158,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5397,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z2155 108),Z6797,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3220⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4692,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1384 91),Z5662,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2355 u38 38),(R (R (R Z7080 u16 16) u80 80) u119 119),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3540⟩,⟨⟨(R u108 Z600 108),(R Z4857 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1528,(R (R Z6044 u16 16) u80 80),Z1528,Z1528⟩,⟨(R Z2592 u118 118),(R (R (R Z7459 u16 16) u80 80) u119 119),(R Z2592 u118 118),(R Z2592 u118 118)⟩,Z3758⟩,⟨⟨Z885,Z5103,Z885,Z885⟩,⟨Z1736,(R (R (R Z6344 u16 16) u80 80) u119 119),Z1736,Z1736⟩,(R u57 Z2954 57),(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4468,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R (R Z1147 u88 88) u118 118),Z5455,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨(R u108 Z2250 108),Z6922,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3283⟩,⟨⟨(R Z324 u8 8),(R Z4757 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1401 27),Z5736,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2389,Z2389⟩,Z3591⟩,⟨⟨(R Z665 u69 69),(R Z4902 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1545,(R (R Z6110 u16 16) u80 80),Z1545,Z1545⟩,⟨(R u116 Z2688 116),Z7512,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3813⟩,⟨⟨Z922,Z5146,Z922,Z922⟩,⟨(R Z1814 u100 100),(R Z6454 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 (R u27 Z3014 27) 57),Z4100⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4548,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5532 u100 100),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2276,(R Z6956 u118 118),Z2276,Z2276⟩,Z3375⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4801 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1468 u21 21),(R Z5786 u100 100),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2432,(R (R Z7400 u16 16) u80 80),Z2432,Z2432⟩,Z3637⟩,⟨⟨Z705,Z5011,Z705,Z705⟩,⟨(R u91 Z1584 91),(R (R Z6234 u16 16) u80 80),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2778 u38 38),(R Z7654 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3841⟩,⟨⟨(R u91 Z967 91),Z5193,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1969 37),(R Z6664 u118 118),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z3117 57),Z4192⟩⟩,⟨⟨⟨Z173,Z4620,Z173,Z173⟩,⟨Z1351,Z5591,Z1351,Z1351⟩,⟨(R u101 Z2317 101),(R Z7007 u119 119),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3443⟩,⟨⟨(R u27 Z522 27),(R Z4825 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1505,Z5954,Z1505,Z1505⟩,⟨Z2537,(R (R Z7434 u16 16) u80 80),Z2537,Z2537⟩,Z3706⟩,⟨⟨Z764,Z5079,Z764,Z764⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6313 u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u121 Z2936 121),Z3882⟩,⟨⟨Z1029,Z5340,Z1029,Z1029⟩,⟨Z2086,Z6734,Z2086,Z2086⟩,Z3172,Z4288⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4308,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1069 85),Z5357,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z2117,(R (R Z6779 u16 16) u80 80),Z2117,Z2117⟩,Z3180⟩,⟨⟨(R Z189 u100 100),Z4652,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1358 u74 74),Z5605,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2330,(R (R Z7035 u118 118) u128 128),Z2330,Z2330⟩,Z3477⟩,⟨⟨(R u91 Z546 91),(R Z4838 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1510,(R (R Z5972 u16 16) u80 80),Z1510,Z1510⟩,⟨Z2560,(R (R (R Z7442 u16 16) u80 80) u119 119),Z2560,Z2560⟩,Z3722⟩,⟨⟨(R Z772 u80 80),Z5087,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6327 u16 16) u80 80),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2942 121),(R Z3934 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4412,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1109,Z5415,Z1109,Z1109⟩,⟨Z2181,Z6830,Z2181,Z2181⟩,(R Z3260 u128 128)⟩,⟨⟨Z290,Z4728,Z290,Z290⟩,⟨(R u91 Z1390 91),Z5696,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2368,(R Z7094 u128 128),Z2368,Z2368⟩,Z3563⟩,⟨⟨Z628,(R Z4874 u8 8),Z628,Z628⟩,⟨Z1534,Z6066,Z1534,Z1534⟩,⟨(R Z2619 u52 52),(R (R (R Z7478 u16 16) u80 80) u128 128),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3776⟩,⟨⟨Z897,Z5115,Z897,Z897⟩,⟨(R Z1762 u100 100),Z6362,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2975 121),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4492,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1157,Z5479,Z1157,Z1157⟩,⟨(R u108 Z2259 108),(R (R Z6936 u16 16) u80 80),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3321⟩,⟨⟨Z343,(R Z4765 u8 8),Z343,Z343⟩,⟨(R u91 Z1422 91),Z5746,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2406,(R (R Z7302 u16 16) u80 80),Z2406,Z2406⟩,Z3603⟩,⟨⟨Z671,Z4963,Z671,Z671⟩,⟨Z1551,Z6125,Z1551,Z1551⟩,⟨(R u37 Z2706 37),(R Z7528 u118 118),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3820⟩,⟨⟨Z931,Z5162,Z931,Z931⟩,⟨(R u37 Z1880 37),Z6493,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 (R u91 Z3041 91) 121),Z4132⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4568 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5550 u100 100),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2287 37),(R Z6977 u88 88),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3384⟩,⟨⟨(R Z455 u74 74),(R Z4807 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1481 85),Z5805,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z7408 u16 16) u80 80) u118 118),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,Z3645⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5054,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u91 Z1592 91),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2829 u56 56),Z7688,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3861⟩,⟨⟨(R u91 Z982 91),Z5296,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1974 37),(R (R Z6706 u118 118) u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z3138 121),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4324,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1079 85),Z5370,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u10 Z2135 10),(R (R Z6784 u16 16) u80 80),(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R Z193 u100 100),Z4668,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u27 Z1377 27),Z5635,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2342,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2342,Z2342⟩,Z3496⟩,⟨⟨(R u91 Z555 91),(R Z4848 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1514,Z5990,Z1514,Z1514⟩,⟨(R u116 Z2570 116),(R (R Z7448 u16 16) u80 80),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3743⟩,⟨⟨(R u1 Z833 1),Z5091,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6337 u16 16) u80 80) u118 118),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2947 57),(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4428,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1113,Z5432,Z1113,Z1113⟩,⟨(R u108 Z2198 108),(R Z6853 u118 118),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3268⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z4737 u8 8),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1394,(R Z5715 u100 100),Z1394,Z1394⟩,⟨(R Z2377 u102 102),Z7131,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3572⟩,⟨⟨Z643,(R Z4888 u8 8),Z643,Z643⟩,⟨Z1538,Z6082,Z1538,Z1538⟩,⟨(R u120 (R u116 Z2674 116) 120),(R (R (R (R Z7486 u16 16) u80 80) u118 118) u119 119),(R u120 (R u116 Z2674 116) 120),(R u120 (R u116 Z2674 116) 120)⟩,Z3784⟩,⟨⟨Z904,Z5136,Z904,Z904⟩,⟨Z1775,Z6380,Z1775,Z1775⟩,(R u121 Z2979 121),Z4064⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4516 u100 100),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 Z1188 85),Z5510,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2268 108),(R (R (R Z6943 u16 16) u80 80) u118 118),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3341⟩,⟨⟨(R Z352 u69 69),(R Z4784 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1426 91),(R Z5760 u100 100),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2420,(R Z7319 u128 128),Z2420,Z2420⟩,Z3615⟩,⟨⟨Z680,Z4978,Z680,Z680⟩,⟨(R u27 Z1559 27),Z6146,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7554 u118 118),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3825⟩,⟨⟨Z935,Z5176,Z935,Z935⟩,⟨(R u101 Z1894 101),Z6512,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R (R Z3076 u44 44) u52 52),Z4148⟩⟩,⟨⟨⟨Z139,(R Z4588 u100 100),Z139,Z139⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5570,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2299,Z6986,Z2299,Z2299⟩,Z3390⟩,⟨⟨(R u10 Z472 10),(R Z4813 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u85 Z1493 85),Z5850,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u104 Z2463 104),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3661⟩,⟨⟨Z735,Z5065,Z735,Z735⟩,⟨Z1603,(R (R Z6305 u16 16) u80 80),Z1603,Z1603⟩,⟨(R u57 Z2929 57),Z7735,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3868⟩,⟨⟨Z1001,Z5326,Z1001,Z1001⟩,⟨(R u101 Z1995 101),Z6721,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z3149 121),Z4255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4360,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5381 u100 100),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u108 Z2145 108),(R (R (R Z6791 u16 16) u80 80) u119 119),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨Z247,Z4676,Z247,Z247⟩,⟨(R u91 Z1381 91),Z5656,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2351 u38 38),(R (R Z7076 u16 16) u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3512⟩,⟨⟨(R u10 Z567 10),(R Z4853 u8 8),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1524,(R Z6026 u128 128),Z1524,Z1524⟩,⟨(R u116 Z2582 116),(R (R Z7455 u16 16) u80 80),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3750⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5099,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1726,(R (R (R Z6341 u16 16) u80 80) u119 119),Z1726,Z1726⟩,(R u57 Z2951 57),(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4448,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u85 Z1127 85),Z5443,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u108 Z2205 108),Z6895,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3276⟩,⟨⟨(R Z321 u8 8),(R Z4749 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u27 Z1398 27),Z5724,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,(R (R Z7170 u118 118) u119 119),Z2382,Z2382⟩,Z3578⟩,⟨⟨Z650,(R Z4893 u8 8),Z650,Z650⟩,⟨Z1542,(R Z6098 u128 128),Z1542,Z1542⟩,⟨(R u116 Z2682 116),(R Z7502 u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3792⟩,⟨⟨Z910,Z5142,Z910,Z910⟩,⟨Z1791,(R Z6394 u119 119),Z1791,Z1791⟩,Z2998,(R Z4084 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4532,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1212,Z5526,Z1212,Z1212⟩,⟨(R u108 (R Z2273 u100 100) 108),Z6948,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,Z3359⟩,⟨⟨(R u104 Z392 104),(R Z4796 u8 8),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u91 Z1430 91),(R Z5773 u100 100),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2429,(R Z7367 u118 118),Z2429,Z2429⟩,Z3632⟩,⟨⟨(R u10 Z690 10),Z5003,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1570 27),(R Z6166 u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7640 u88 88) u118 118),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3837⟩,⟨⟨(R u27 Z951 27),Z5190,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 Z1899 101),(R Z6566 u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z3106 57),Z4180⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4604,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1329,Z5579,Z1329,Z1329⟩,⟨(R u101 Z2311 101),Z6996,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3420⟩,⟨⟨(R u10 Z484 10),(R Z4818 u8 8),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1502,Z5861,Z1502,Z1502⟩,⟨(R u57 Z2497 57),(R (R (R (R Z7431 u16 16) u80 80) u88 88) u118 118),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3668⟩,⟨⟨Z744,Z5075,Z744,Z744⟩,⟨(R Z1629 u16 16),(R (R Z6310 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u121 Z2933 121),(R Z7788 u118 118),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3876⟩,⟨⟨(R Z1014 u52 52),Z5337,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u104 (R (R Z2059 u100 100) u102 102) 104),(R Z6729 u119 119),(R u104 (R (R Z2059 u100 100) u102 102) 104),(R u104 (R (R Z2059 u100 100) u102 102) 104)⟩,Z3160,(R Z4276 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4380,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,Z5400,Z1095,Z1095⟩,⟨(R u108 Z2157 108),Z6800,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3221⟩,⟨⟨(R Z272 u38 38),Z4700,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1385 91),(R Z5671 u100 100),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2361,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2361,Z2361⟩,Z3545⟩,⟨⟨(R u108 Z611 108),(R Z4858 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1529,Z6046,Z1529,Z1529⟩,⟨Z2594,(R (R (R Z7460 u16 16) u80 80) u128 128),Z2594,Z2594⟩,Z3760⟩,⟨⟨Z890,Z5108,Z890,Z890⟩,⟨(R Z1737 u38 38),(R (R (R Z6346 u16 16) u80 80) u128 128),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 Z2955 57),(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4472,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1148,Z5458,Z1148,Z1148⟩,⟨(R u108 Z2252 108),(R Z6930 u119 119),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3288 u56 56)⟩,⟨⟨Z326,(R (R Z4758 u8 8) u100 100),Z326,Z326⟩,⟨(R u27 Z1402 27),Z5737,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2392,(R (R Z7296 u16 16) u80 80),Z2392,Z2392⟩,Z3593⟩,⟨⟨(R Z666 u69 69),(R Z4903 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1546,(R (R Z6111 u16 16) u80 80),Z1546,Z1546⟩,⟨(R u120 (R u116 Z2691 116) 120),Z7513,(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩,Z3814⟩,⟨⟨Z924,Z5147,Z924,Z924⟩,⟨Z1817,(R Z6458 u88 88),Z1817,Z1817⟩,(R u57 (R u27 Z3015 27) 57),Z4112⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4552,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5537,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z2278 37),(R Z6958 u128 128),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3376⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4802 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1469 u21 21),(R Z5787 u100 100),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2433,(R (R Z7401 u16 16) u80 80),Z2433,Z2433⟩,Z3639⟩,⟨⟨Z706,(R Z5020 u100 100),Z706,Z706⟩,⟨(R u91 Z1585 91),(R (R Z6235 u16 16) u80 80),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7655 u88 88),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3854⟩,⟨⟨(R u91 Z971 91),Z5211,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1970 37),(R Z6666 u119 119),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z3118 57),Z4204⟩⟩,⟨⟨⟨Z178,Z4624,Z178,Z178⟩,⟨(R Z1354 u74 74),(R Z5598 u100 100),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2320 101),(R Z7008 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3445⟩,⟨⟨(R u27 Z528 27),(R Z4826 u8 8),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1506,Z5958,Z1506,Z1506⟩,⟨Z2541,(R (R Z7435 u16 16) u80 80),Z2541,Z2541⟩,Z3707⟩,⟨⟨Z765,Z5081,Z765,Z765⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z6314 u16 16) u80 80),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R u121 Z2937 121),Z3883⟩,⟨⟨(R u116 Z1030 116),Z5341,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u121 Z2093 121),Z6742,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3173,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4312,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1070 85),Z5361,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2122,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2122,Z2122⟩,Z3181⟩,⟨⟨(R Z190 u100 100),Z4656,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u27 Z1365 27),Z5606,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2332,(R (R Z7036 u119 119) u128 128),Z2332,Z2332⟩,Z3483⟩,⟨⟨(R u91 Z548 91),(R (R Z4839 u8 8) u100 100),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1511,Z5974,Z1511,Z1511⟩,⟨(R Z2562 u52 52),(R (R (R Z7443 u16 16) u80 80) u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3724⟩,⟨⟨(R Z773 u80 80),Z5088,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6329 u16 16) u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2943 121),Z3950⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4416,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1110,Z5416,Z1110,Z1110⟩,⟨(R Z2193 u44 44),Z6839,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨(R Z294 u69 69),Z4732,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z1391 91),(R Z5708 u100 100),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2371,(R (R Z7115 u88 88) u118 118),Z2371,Z2371⟩,Z3564⟩,⟨⟨Z630,(R Z4881 u8 8),Z630,Z630⟩,⟨Z1535,Z6078,Z1535,Z1535⟩,⟨(R u116 Z2623 116),(R (R (R Z7480 u16 16) u80 80) u118 118),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3778⟩,⟨⟨Z898,Z5116,Z898,Z898⟩,⟨Z1765,Z6364,Z1765,Z1765⟩,(R u121 Z2976 121),(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4504,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1158,Z5491,Z1158,Z1158⟩,⟨(R u108 Z2261 108),(R (R Z6937 u16 16) u80 80),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3322⟩,⟨⟨(R Z348 u69 69),(R Z4766 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u91 Z1423 91),Z5750,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2408,(R (R (R Z7304 u16 16) u80 80) u118 118),Z2408,Z2408⟩,Z3604⟩,⟨⟨(R u10 Z676 10),Z4968,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1552,Z6126,Z1552,Z1552⟩,⟨(R u37 Z2708 37),(R Z7537 u119 119),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3822⟩,⟨⟨Z932,Z5165,Z932,Z932⟩,⟨(R u37 Z1883 37),Z6494,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z3052,Z4136⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4572 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5557,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2290 37),(R (R Z6979 u88 88) u118 118),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3385⟩,⟨⟨(R u10 Z460 10),(R Z4810 u8 8),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u85 Z1482 85),Z5814,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z7409 u16 16) u80 80) u119 119),(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,Z3651⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z5055,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u91 Z1596 91),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2830 u56 56),Z7691,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3862⟩,⟨⟨Z985,Z5297,Z985,Z985⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z6710 u119 119) u128 128),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u121 Z3142 121),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4328,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 Z1083 85),Z5371,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u10 Z2137 10),(R (R Z6787 u16 16) u80 80),(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4669,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1378 91),Z5636,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2345,(R (R Z7071 u16 16) u80 80),Z2345,Z2345⟩,Z3508⟩,⟨⟨(R u91 Z557 91),(R (R Z4849 u8 8) u100 100),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1516,Z5993,Z1516,Z1516⟩,⟨(R u116 Z2571 116),(R (R (R Z7450 u16 16) u80 80) u118 118),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3746⟩,⟨⟨(R Z852 u21 21),(R Z5092 u100 100),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6338 u16 16) u80 80) u118 118),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2948 57),(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4432 u100 100),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1114,Z5436,Z1114,Z1114⟩,⟨(R u108 Z2200 108),(R Z6871 u118 118),(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3270⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4738 u8 8),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u27 Z1395 27),(R Z5716 u100 100),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2379 u102 102),(R Z7160 u118 118),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3574⟩,⟨⟨Z645,(R Z4889 u8 8),Z645,Z645⟩,⟨Z1539,(R Z6090 u118 118),Z1539,Z1539⟩,⟨(R u116 Z2677 116),(R (R (R (R Z7487 u16 16) u80 80) u118 118) u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3786⟩,⟨⟨Z905,(R Z5138 u100 100),Z905,Z905⟩,⟨Z1786,Z6382,Z1786,Z1786⟩,(R u121 Z2980 121),Z4068⟩⟩,⟨⟨⟨Z88,Z4520,Z88,Z88⟩,⟨(R (R Z1199 u88 88) u119 119),Z5518,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R (R (R Z6944 u16 16) u80 80) u119 119),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3351⟩,⟨⟨Z380,(R Z4785 u8 8),Z380,Z380⟩,⟨(R u91 Z1427 91),(R Z5767 u100 100),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2421,Z7343,Z2421,Z2421⟩,Z3616⟩,⟨⟨Z681,Z4980,Z681,Z681⟩,⟨(R u27 Z1560 27),Z6150,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7556 u128 128),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3830⟩,⟨⟨(R u27 Z938 27),Z5177,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 Z1895 101),(R Z6526 u119 119),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u116 (R u108 Z3092 108) 116),Z4156⟩⟩,⟨⟨⟨Z141,Z4592,Z141,Z141⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5571,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2304 101),(R Z6989 u118 118),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3413⟩,⟨⟨(R u10 Z475 10),(R Z4814 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1496,Z5851,Z1496,Z1496⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3663⟩,⟨⟨Z738,Z5066,Z738,Z738⟩,⟨Z1606,(R (R Z6306 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u121 Z2930 121),(R Z7738 u118 118),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3873⟩,⟨⟨Z1006,Z5327,Z1006,Z1006⟩,⟨(R u101 Z1997 101),Z6722,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z3150 121),Z4260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4364,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5383,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2148,(R (R (R Z6792 u16 16) u80 80) u128 128),Z2148,Z2148⟩,Z3211⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4684,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1382 91),Z5660,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2353 u38 38),(R (R Z7077 u16 16) u80 80),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3515⟩,⟨⟨(R u10 Z579 10),(R Z4854 u8 8),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1526,Z6030,Z1526,Z1526⟩,⟨(R u116 Z2583 116),(R (R Z7456 u16 16) u80 80),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3754⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5100,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1734 u38 38),(R (R (R Z6342 u16 16) u80 80) u119 119),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 Z2952 57),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4460,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1129 85),Z5452,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2214,(R Z6898 u118 118),Z2214,Z2214⟩,Z3277⟩,⟨⟨(R Z322 u8 8),(R Z4750 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1399 27),Z5732,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2383,(R (R Z7171 u118 118) u128 128),Z2383,Z2383⟩,Z3579⟩,⟨⟨Z654,(R Z4896 u8 8),Z654,Z654⟩,⟨Z1543,Z6105,Z1543,Z1543⟩,⟨(R u120 (R u116 Z2684 116) 120),(R Z7506 u88 88),(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩,Z3810⟩,⟨⟨Z920,Z5143,Z920,Z920⟩,⟨(R Z1812 u100 100),(R Z6398 u128 128),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u57 (R u27 Z3003 27) 57),Z4088⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4536,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5529,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z6949,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3372⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4797 u8 8),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1446,(R Z5778 u100 100),Z1446,Z1446⟩,⟨Z2430,(R Z7369 u128 128),Z2430,Z2430⟩,Z3633⟩,⟨⟨Z691,Z5005,Z691,Z691⟩,⟨(R u27 Z1572 27),(R Z6167 u128 128),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7646 u88 88),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3839⟩,⟨⟨(R u27 Z954 27),Z5191,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1901 101),(R Z6590 u118 118),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z3111 57),Z4184⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4612,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1344,Z5584,Z1344,Z1344⟩,⟨(R u101 Z2313 101),(R Z6999 u119 119),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3432⟩,⟨⟨(R u10 Z485 10),(R Z4820 u8 8),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1503,Z5862,Z1503,Z1503⟩,⟨(R u121 Z2519 121),(R (R (R (R Z7432 u16 16) u80 80) u88 88) u119 119),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3670⟩,⟨⟨(R Z747 u16 16),Z5076,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6311 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u121 Z2934 121),(R (R Z7794 u118 118) u119 119),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3880⟩,⟨⟨(R u116 Z1019 116),Z5338,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u57 Z2067 57),(R Z6730 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3166,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4384 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1106,Z5401,Z1106,Z1106⟩,⟨Z2160,Z6801,Z2160,Z2160⟩,Z3234⟩,⟨⟨Z284,Z4704,Z284,Z284⟩,⟨(R u91 Z1387 91),Z5690,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2362,Z7089,Z2362,Z2362⟩,Z3546⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R Z4865 u8 8) u100 100),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1530,(R Z6054 u88 88),Z1530,Z1530⟩,⟨Z2606,(R (R Z7474 u16 16) u80 80),Z2606,Z2606⟩,Z3762⟩,⟨⟨Z892,Z5109,Z892,Z892⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z6348 u16 16) u80 80) u128 128),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u57 Z2956 57),(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4476 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1154,Z5462,Z1154,Z1154⟩,⟨(R u108 Z2253 108),(R (R Z6932 u16 16) u80 80),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3290 u56 56)⟩,⟨⟨Z332,(R Z4759 u8 8),Z332,Z332⟩,⟨(R u27 Z1403 27),Z5741,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2398,(R (R Z7297 u16 16) u80 80),Z2398,Z2398⟩,Z3594⟩,⟨⟨(R Z668 u69 69),Z4906,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1548,(R (R Z6112 u16 16) u80 80),Z1548,Z1548⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z7519 u118 118),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3816⟩,⟨⟨Z925,(R Z5150 u100 100),Z925,Z925⟩,⟨Z1822,(R Z6470 u88 88),Z1822,Z1822⟩,(R u121 (R u91 Z3029 91) 121),Z4116⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4556 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,Z5540,Z1254,Z1254⟩,⟨(R u37 Z2281 37),(R Z6971 u88 88),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3378⟩,⟨⟨(R u65 Z443 65),(R (R Z4803 u8 8) u100 100),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1470,(R Z5788 u100 100),Z1470,Z1470⟩,⟨Z2434,(R (R Z7402 u16 16) u80 80),Z2434,Z2434⟩,Z3641⟩,⟨⟨Z707,Z5039,Z707,Z707⟩,⟨(R u91 Z1586 91),(R (R Z6236 u16 16) u80 80),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2824,(R (R Z7657 u88 88) u118 118),Z2824,Z2824⟩,Z3858⟩,⟨⟨(R u91 Z977 91),Z5265,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1971 37),(R Z6682 u119 119),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z3132 121),Z4212⟩⟩,⟨⟨⟨Z179,Z4628,Z179,Z179⟩,⟨Z1355,Z5599,Z1355,Z1355⟩,⟨(R u101 Z2322 101),(R Z7024 u118 118),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3449⟩,⟨⟨(R u27 Z531 27),(R Z4827 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1507,(R (R Z5969 u16 16) u80 80),Z1507,Z1507⟩,⟨Z2547,(R (R Z7438 u16 16) u80 80),Z2547,Z2547⟩,Z3708⟩,⟨⟨Z768,Z5082,Z768,Z768⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z6315 u16 16) u80 80),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,(R u121 Z2939 121),Z3888⟩,⟨⟨(R u116 Z1031 116),Z5346,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u121 Z2102 121),(R Z6747 u128 128),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3174,Z4296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24655 ok24655)
