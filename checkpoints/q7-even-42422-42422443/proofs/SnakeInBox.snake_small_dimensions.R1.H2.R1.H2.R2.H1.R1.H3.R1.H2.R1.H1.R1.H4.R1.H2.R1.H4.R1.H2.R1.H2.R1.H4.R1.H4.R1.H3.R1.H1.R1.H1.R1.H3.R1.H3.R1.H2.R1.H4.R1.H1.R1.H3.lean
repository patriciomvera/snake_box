import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s28778 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 15503515811) (lf 9371909854331165917228) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614601) (lf 7305631306099873546252) (lf 114912455614601) (lf 114912455614601)) (lf 70926083956785)) (node (node (lf 221195) (lf 1035920282936459304) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 9150548947436481200212) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510272537) (lf 108864268189756) (lf 6510272537) (lf 6510272537)) (lf 1153058410315284712)) (node (node (lf 101715631349897) (lf 8264898033328603856920) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023591) (lf 16577593424) (lf 2023591) (lf 2023591)) (node (lf 6510223393) (lf 8707908125872637149216) (lf 6510223393) (lf 6510223393)) (lf 70926889590849)) (node (node (lf 18144022470681) (lf 7084360459103108497438) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592287) (lf 90169080578056) (lf 4362592287) (lf 4362592287)) (lf 136904835915977) (lf 3457327))) (node (node (node (lf 73733) (lf 3408255) (lf 73733) (lf 73733)) (node (lf 128104984289445) (lf 1008916279774150708) (lf 128104984289445) (lf 128104984289445)) (node (lf 663631) (lf 8560136003903971360780) (lf 663631) (lf 663631)) (lf 132507057660081)) (node (node (lf 114908697043081) (lf 109963243552820) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737416622121) (lf 9298240000213807661152) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832853147) (lf 129757136912476) (lf 14832853147) (lf 14832853147)) (lf 16846119099)) (node (node (lf 120409073868947) (lf 8265105198911463276568) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622809) (lf 1112510064575086618) (lf 16711622809) (lf 16711622809)) (node (lf 126459139874978) (lf 8707709976285125509168) (lf 126459139874978) (lf 126459139874978)) (lf 141304224751857)) (node (node (lf 123705863938201) (lf 8412526037910170271784) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738221944865) (lf 8707556831907562078216) (lf 35738221944865) (lf 35738221944865)) (lf 8255283307) (lf 3350935))) (node (node (node (lf 4765048839) (lf 109961364504600) (lf 4765048839) (lf 4765048839)) (node (lf 102266259734690) (lf 1117002671636545600) (lf 102266259734690) (lf 102266259734690)) (node (lf 1080987069898670280) (lf 96767358402586) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2056403)) (node (node (lf 10403111059) (lf 1135012668878323776) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320616) (lf 846775145363636232) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103322218709) (lf 8560081968405024210970) (lf 139103322218709) (lf 139103322218709)) (lf 141304224719069)) (node (node (lf 2214830093) (lf 9150341751067296202780) (lf 2214830093) (lf 2214830093)) (node (lf 33539064504365) (lf 1112503468981616688) (lf 33539064504365) (lf 33539064504365)) (node (lf 134706081079461) (lf 9445669823322025230406) (lf 134706081079461) (lf 134706081079461)) (lf 3227913)) (node (node (lf 15235063971) (lf 8265096200508301541416) (lf 15235063971) (lf 15235063971)) (node (lf 7121298999747529801888) (lf 7674638242969750470664) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 132507057823917) (lf 3244369))) (node (node (node (lf 110510650499207) (lf 1080949682140479516) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879686309) (lf 1117010368754810966) (lf 11879686309) (lf 11879686309)) (node (lf 761941) (lf 140748226822176) (lf 761941) (lf 761941)) (lf 16443547829)) (node (node (lf 10671562903) (lf 1144037460319125600) (lf 10671562903) (lf 10671562903)) (node (lf 1098981675520925874) (lf 936847138179645452) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 794717) (lf 7305649331493499338784) (lf 794717) (lf 794717)) (lf 17249067259)) (node (node (lf 103914654638221) (lf 8412724189696705167388) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021037) (lf 1062977067421630568) (lf 139100906021037) (lf 139100906021037)) (lf 62129454243941) (lf 3195163)) (node (node (lf 125905692598437) (lf 7084360466799689891884) (lf 125905692598437) (lf 125905692598437)) (node (lf 15302557828) (lf 8707908112678497615880) (lf 15302557828) (lf 15302557828)) (lf 17114456239) (lf 3277151)))) (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 9150611975841031946284) (lf 1384489) (lf 1384489)) (node (lf 15638012041) (lf 6493992581253686394892) (lf 15638012041) (lf 15638012041)) (lf 16175177905)) (node (node (lf 1206988891270258698) (lf 810742500590780460) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8707709976289488437388) (lf 8412724221582542372950) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8120868889) (lf 129754989428796) (lf 8120868889) (lf 8120868889)) (lf 1153058410315186360)) (node (node (lf 101165338640520) (lf 8264916047727113371672) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362543145) (lf 16577790056) (lf 4362543145) (lf 4362543145)) (node (lf 123709890896033) (lf 8117360116132747804708) (lf 123709890896033) (lf 123709890896033)) (lf 70926621089889)) (node (node (lf 10625756950164884652056) (lf 1080973872335814686) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575611) (lf 114358336749576) (lf 12953575611) (lf 12953575611)) (lf 136904835899593) (lf 3309873))) (node (node (node (lf 303109) (lf 131951059927051) (lf 303109) (lf 303109)) (node (lf 128104984289417) (lf 9298122882434240004148) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695943) (lf 8560181039900245147660) (lf 1695943) (lf 1695943)) (lf 141303419117745)) (node (node (lf 97317584773257) (lf 1116991673299042356) (lf 97317584773257) (lf 97317584773257)) (node (lf 62126769446957) (lf 9150666049822886068324) (lf 62126769446957) (lf 62126769446957)) (node (lf 1810525) (lf 140753327095916) (lf 1810525) (lf 1810525)) (lf 70926889492573)) (node (node (lf 981886983952621714) (lf 8855446045267516456984) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819341499) (lf 1112503467907874848) (lf 12819341499) (lf 12819341499)) (node (lf 15638241507) (lf 8707755012281399296048) (lf 15638241507) (lf 15638241507)) (lf 141304224555201)) (node (node (lf 106113677861009) (lf 8412553059507934543912) (lf 106113677861009) (lf 106113677861009)) (node (lf 70922862469153) (lf 7674566185375712411656) (lf 70922862469153) (lf 70922862469153)) (lf 68726792478821) (lf 3473729))) (node (node (node (lf 13355901063) (lf 1026904287588679704) (lf 13355901063) (lf 13355901063)) (node (lf 12483674274) (lf 9298167925027583557696) (lf 12483674274) (lf 12483674274)) (node (lf 1080987069898621072) (lf 120956614574106) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 1728691)) (node (node (lf 3557007385) (lf 126457260146790) (lf 3557007385) (lf 3557007385)) (node (lf 483379) (lf 1112503466297262088) (lf 483379) (lf 483379)) (node (lf 1135030266232520916) (lf 7674737332057157451802) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 139104664527069)) (node (node (lf 51129505521677) (lf 7896017197248293535772) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738221977645) (lf 1112518862144634928) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892455) (lf 8560280156475442823248) (lf 1892455) (lf 1892455)) (lf 3178765)) (node (node (lf 55528357437477) (lf 8412679160297501147176) (lf 55528357437477) (lf 55528357437477)) (node (lf 9445602264933327044768) (lf 8560136001704948105224) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 131957302001836) (lf 3195219))) (node (node (node (lf 110511187370117) (lf 1008893187614048286) (lf 110511187370117) (lf 110511187370117)) (node (lf 12684992677) (lf 1135030264822464608) (lf 12684992677) (lf 12684992677)) (node (lf 134155184283858) (lf 114360215797796) (lf 134155184283858) (lf 134155184283858)) (lf 1040503)) (node (node (lf 14429642899) (lf 1144046256412147824) (lf 14429642899) (lf 14429642899)) (node (lf 1515699) (lf 1062947927746248716) (lf 1515699) (lf 1515699)) (node (lf 794705) (lf 7674638256163890004000) (lf 794705) (lf 794705)) (lf 2105473)) (node (node (lf 990895282853224602) (lf 9150611967044938924060) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115557073053) (lf 5903588682303826657288) (lf 106115557073053) (lf 106115557073053)) (lf 62129454243881) (lf 3326235)) (node (node (lf 125905692565637) (lf 7084387488397454164012) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 87970325725196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 139654084542638) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 57728185999397) (lf 9298276000423524368428) (lf 57728185999397) (lf 57728185999397)) (node (lf 876623) (lf 8117306059743079727116) (lf 876623) (lf 876623)) (lf 17248952529)) (node (node (lf 95118293082253) (lf 954857688666898476) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 9150611998930776129622) (lf 11879702695) (lf 11879702695)) (node (lf 1549304248956272664) (lf 127556637229126) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 8523833451)) (node (node (lf 32437673631771) (lf 963880281621315608) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622761) (lf 806232304564568090) (lf 12416622761) (lf 12416622761)) (node (lf 123709823778976) (lf 7674737337554715590692) (lf 123709823778976) (lf 123709823778976)) (lf 116061638501487749844697152)) (node (node (lf 88521357631633) (lf 7084324435803647606824) (lf 88521357631633) (lf 88521357631633)) (node (lf 12819325103) (lf 140746616209416) (lf 12819325103) (lf 12819325103)) (lf 136905372803241) (lf 3424567))) (node (node (node (lf 11074117765) (lf 1008923970718318603) (lf 11074117765) (lf 11074117765)) (node (lf 8560081976655523119240) (lf 1008916280176803898) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 184725470322766) (lf 8560226075896518934540) (lf 184725470322766) (lf 184725470322766)) (lf 2056437)) (node (node (lf 792721505079361672) (lf 1008908580776837178) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11216124835161333678124) (lf 9372081028500401651824) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12839492372788973043740) (lf 7305649328194964455450) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 68726792364093)) (node (node (lf 33537319477275) (lf 9298239960631389061144) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819325083) (lf 806241101328810020) (lf 12819325083) (lf 12819325083)) (node (lf 15369789605) (lf 8560280138883256778800) (lf 15369789605) (lf 15369789605)) (lf 9482770506747171569856)) (node (node (lf 7084274890716363292816) (lf 9298023796645367906344) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115691323553) (lf 9445453616455050592264) (lf 106115691323553) (lf 106115691323553)) (lf 62129722662957) (lf 3227975))) (node (node (node (lf 22541666164743) (lf 756690508969213980) (lf 22541666164743) (lf 22541666164743)) (node (lf 59926672416805) (lf 9298276011418640646208) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 90170691190816) (lf 14295916691) (lf 14295916691)) (lf 16980582645)) (node (node (lf 10182836931263069306884) (lf 1080980468466057300) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1466531) (lf 1153019920025387016) (lf 1466531) (lf 1466531)) (node (lf 1135030266232471708) (lf 9445624763136495632410) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 9445872513900345131228)) (node (node (lf 6241624093) (lf 8855301932278463594524) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311917) (lf 1112503470458011718) (lf 68723839311917) (lf 68723839311917)) (node (lf 13208400238163494748198) (lf 8707908158857985982556) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3293453)) (node (node (lf 88255274378863047984037892) (lf 9150593959243499175976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369674953) (lf 8560181037701221892104) (lf 15369674953) (lf 15369674953)) (lf 17114734823) (lf 3195229))) (node (node (node (lf 110512261243017) (lf 810740301567524904) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906349229) (lf 1080990367828803686) (lf 15906349229) (lf 15906349229)) (node (lf 135254360342726) (lf 140748495257636) (lf 135254360342726) (lf 135254360342726)) (lf 2023655)) (node (node (lf 7895918115861830975622) (lf 6641530511643681980440) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023609) (lf 12013830180) (lf 2023609) (lf 2023609)) (node (lf 6510223393) (lf 7674737335355692335136) (lf 6510223393) (lf 6510223393)) (lf 70927023841345)) (node (node (lf 2214846491) (lf 9298239962830412316700) (lf 2214846491) (lf 2214846491)) (node (lf 139100905971885) (lf 7305541231908302716936) (lf 139100905971885) (lf 139100905971885)) (lf 66527500738601) (lf 3277089)) (node (node (lf 8412490009117514285188) (lf 9298023798844391161900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 963883583378350214) (lf 108861046964236) (lf 963883583378350214) (lf 963883583378350214)) (lf 62129722695761) (lf 3391851)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 7896071253637961613364) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794255) (lf 8117360102938608271372) (lf 1794255) (lf 1794255)) (lf 132507057856721)) (node (node (lf 94568470151309) (lf 1135001673762045996) (lf 94568470151309) (lf 94568470151309)) (node (lf 1433767) (lf 9298276023513268551766) (lf 1433767) (lf 1433767)) (node (lf 6241869851) (lf 127557308317776) (lf 6241869851) (lf 6241869851)) (lf 16980599003)) (node (node (lf 85232590957989897410068490) (lf 1117002668952191000) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526425) (lf 891811142845382682) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214430625952) (lf 8117504231320823922724) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304359002305)) (node (node (lf 123705863954577) (lf 8264925063722461151272) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114325167) (lf 7305604282303086018568) (lf 17114325167) (lf 17114325167)) (lf 9150666052579048063144) (lf 3195197))) (node (node (node (lf 1543577607) (lf 756688309945958424) (lf 1543577607) (lf 1543577607)) (node (lf 11745468579) (lf 9150666026733141884986) (lf 11745468579) (lf 11745468579)) (node (lf 132506252353737) (lf 8707908114877520871436) (lf 132506252353737) (lf 132506252353737)) (lf 2056439)) (node (node (lf 7674638256168252833928) (lf 1008911879311720512) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751766697) (lf 16577003528) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709890977949) (lf 9445471640749164757018) (lf 123709890977949) (lf 123709890977949)) (lf 139105067180253)) (node (node (lf 6241361947) (lf 8264898035527627112476) (lf 6241361947) (lf 6241361947)) (node (lf 1548349) (lf 846775148047990832) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 8560280145480326545468) (lf 16443580645) (lf 16443580645)) (lf 3318163)) (node (node (lf 8265006124671624741008) (lf 1035937876733116456) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197728417) (lf 8117306057544056471560) (lf 141300197728417) (lf 141300197728417)) (lf 13429788193594314407980) (lf 3195211))) (node (node (node (lf 9740061028098481635332) (lf 837755302262030364) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538124849165) (lf 1080980472224153684) (lf 33538124849165) (lf 33538124849165)) (node (lf 981902380739747986) (lf 114359947362336) (lf 981902380739747986) (lf 981902380739747986)) (lf 16980549861)) (node (node (lf 10182981059645553131524) (lf 1117010364996714582) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 103916265447589) (lf 16577036300) (lf 103916265447589) (lf 103916265447589)) (node (lf 8523538463) (lf 8560280126788628873242) (lf 8523538463) (lf 8523538463)) (lf 9335178535360133824700)) (node (node (lf 121506840682651) (lf 1080973872201596956) (lf 121506840682651) (lf 121506840682651)) (node (lf 95509714830349899919622172) (lf 990906275217506384) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15504007367) (lf 3227925)) (node (node (lf 125905424130211) (lf 9150666016837537234984) (lf 125905424130211) (lf 125905424130211)) (node (lf 15302557896) (lf 9445669789237164769288) (lf 15302557896) (lf 15302557896)) (lf 17114734767) (lf 3342685))) (node (node (node (lf 7379454317793297612932) (lf 954855489643642920) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304007577765) (lf 1144046260170244208) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510272597) (lf 120958090969136) (lf 6510272597) (lf 6510272597)) (lf 8121032761)) (node (node (lf 204809) (lf 6346391613663047041048) (lf 204809) (lf 204809)) (node (lf 1564839) (lf 12617932860) (lf 1564839) (lf 1564839)) (node (lf 70925010313297) (lf 9445624766435030515744) (lf 70925010313297) (lf 70925010313297)) (lf 70927023743073)) (node (node (lf 104464343359642) (lf 7895981169550786134046) (lf 104464343359642) (lf 104464343359642)) (node (lf 9298023808194401632412) (lf 8707493781512778776584) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 13282196226605860028456) (lf 3260709)) (node (node (lf 6912598055) (lf 8855392013067104190508) (lf 6912598055) (lf 6912598055)) (node (lf 14027399367) (lf 129751768203276) (lf 14027399367) (lf 14027399367)) (lf 62129722499121) (lf 3260781))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 8855446056262632734764) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147913) (lf 7674566187574735667212) (lf 128106595147913) (lf 128106595147913)) (lf 16175177961)) (node (node (lf 1155085) (lf 1080956279210246184) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 8855446078252865290324) (lf 130304812884133) (lf 130304812884133)) (node (lf 8120885273) (lf 114361826410556) (lf 8120885273) (lf 8120885273)) (lf 9445854497302812360888)) (node (node (lf 828750302635278472) (lf 8855193843688383250456) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023575) (lf 14765416540) (lf 2023575) (lf 2023575)) (node (lf 8657838113) (lf 6936768495413189017636) (lf 8657838113) (lf 8657838113)) (lf 70926889525345)) (node (node (lf 35736342749213) (lf 7084387480700872769566) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228341791) (lf 96766150443016) (lf 4228341791) (lf 4228341791)) (lf 136905372803301) (lf 3522863))) (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 1080973873812209716) (lf 101716168319113) (lf 101716168319113)) (node (lf 647239) (lf 8707709956493916209164) (lf 647239) (lf 647239)) (lf 141303419314385)) (node (node (lf 97317584773261) (lf 963869285968166964) (lf 97317584773261) (lf 97317584773261)) (node (lf 62125695688745) (lf 9372026976508780085344) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569883) (lf 140752253354076) (lf 14698569883) (lf 14698569883)) (lf 1144052860663316666)) (node (node (lf 981871590655615122) (lf 8855401009271242670104) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9150449853405299277976) (lf 806234503990509600) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1876069) (lf 7674737344151785357360) (lf 1876069) (lf 1876069)) (lf 141304224751841)) (node (node (lf 106113677893777) (lf 8855247895680004816936) (lf 106113677893777) (lf 106113677893777)) (node (lf 70922862567473) (lf 6051252706886319079432) (lf 70922862567473) (lf 70922862567473)) (lf 1630370142566047842) (lf 3375425))) (node (node (node (lf 10134560903) (lf 954846693550620696) (lf 10134560903) (lf 10134560903)) (node (lf 11678351522) (lf 8855401031261475225664) (lf 11678351522) (lf 11678351522)) (node (lf 1008921229322158224) (lf 103364428267546) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2056371)) (node (node (lf 14161207443) (lf 1144019868133081152) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 891811141637423112) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709890928797) (lf 8707655920994969059354) (lf 123709890928797) (lf 123709890928797)) (lf 141304224653533)) (node (node (lf 4093911069) (lf 8855211860285916020764) (lf 4093911069) (lf 4093911069)) (node (lf 33539064504349) (lf 990890336124108848) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906676901) (lf 8707854103567829532742) (lf 15906676901) (lf 15906676901)) (lf 3260681)) (node (node (lf 1368227) (lf 8855392010868080934952) (lf 1368227) (lf 1368227)) (node (lf 9445602264933595545776) (lf 8117360100739585015816) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 139104396091565) (lf 3260753))) (node (node (node (lf 92919001325703) (lf 1134992877669023772) (lf 92919001325703) (lf 92919001325703)) (node (lf 12685025453) (lf 1135024767264325718) (lf 12685025453) (lf 12685025453)) (node (lf 7852499029) (lf 96768029491236) (lf 7852499029) (lf 7852499029)) (lf 16443416757)) (node (node (lf 10268893319) (lf 1080989264559079524) (lf 10268893319) (lf 10268893319)) (node (lf 1098979476296319140) (lf 1112503466565697548) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510321745) (lf 7674584212968361459744) (lf 6510321745) (lf 6510321745)) (lf 17249067199)) (node (node (lf 121506840682637) (lf 8855446047466539712540) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021021) (lf 1153049059969204328) (lf 139100906021021) (lf 139100906021021)) (lf 66527500755045) (lf 3244315)) (node (node (lf 125906229469349) (lf 7822230229749414133804) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 9445777875628221857800) (lf 1630279) (lf 1630279)) (lf 139654084739278) (lf 3318163)))) (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (node (lf 26940786663433) (lf 9150666019036560490540) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035209) (lf 6936714439023520940044) (lf 128107132035209) (lf 128107132035209)) (lf 17248952553)) (node (node (lf 9887652997285959254020) (lf 837764098355052588) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1433647) (lf 8855446079352376918102) (lf 1433647) (lf 1433647)) (node (lf 8120967193) (lf 140750105870396) (lf 8120967193) (lf 8120967193)) (lf 2056315)) (node (node (lf 828750302635278472) (lf 8855211858086892765208) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543129) (lf 15839158380) (lf 4362543129) (lf 4362543129)) (node (lf 141302345474209) (lf 8707655926492527198244) (lf 141302345474209) (lf 141302345474209)) (lf 70926621089857)) (node (node (lf 87046201075363972919820312) (lf 8855446048566051340318) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12953575599) (lf 120955406614536) (lf 12953575599) (lf 12953575599)) (lf 136904835899561) (lf 3326257))) (node (node (node (lf 9463472261) (lf 131951059927107) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160329) (lf 8855446060660679245876) (lf 128105521160329) (lf 128105521160329)) (node (lf 1712209) (lf 8707754992490189996044) (lf 1712209) (lf 1712209)) (lf 9445818463007429755056)) (node (node (lf 114909770817673) (lf 1135006071808557108) (lf 114909770817673) (lf 114909770817673)) (node (lf 62126769446953) (lf 9298240002412830916708) (lf 62126769446953) (lf 62126769446953)) (node (lf 12839492374438441861204) (lf 7305631313796454940698) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926889492541)) (node (node (lf 1286173) (lf 9150593950447406153752) (lf 1286173) (lf 1286173)) (node (lf 138001528627387) (lf 990890335050367008) (lf 138001528627387) (lf 138001528627387)) (node (lf 128108474425509) (lf 8117504237917893689392) (lf 128108474425509) (lf 128108474425509)) (lf 141303956250817)) (node (node (lf 123705863905425) (lf 8855274917277769089064) (lf 123705863905425) (lf 123705863905425)) (node (lf 96718788228421268288241712) (lf 8117288043145546956808) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 59930565189677) (lf 3547567))) (node (node (node (lf 13356032135) (lf 1080947483117223960) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 9150666030031676768320) (lf 1417261) (lf 1417261)) (node (lf 102157552558725185994768402) (lf 127553684439066) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 9224480056518695862450)) (node (node (lf 5704491033) (lf 131954818285680) (lf 5704491033) (lf 5704491033)) (node (lf 417811) (lf 1044933528968298504) (lf 417811) (lf 417811)) (node (lf 1008927827197329564) (lf 8117459189826991996954) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 139104664527037)) (node (node (lf 51131384602653) (lf 8264952078723155656732) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738221977629) (lf 1044938479656304700) (lf 35738221977629) (lf 35738221977629)) (node (lf 57731273482311) (lf 8707854109065387671632) (lf 57731273482311) (lf 57731273482311)) (lf 3195149)) (node (node (lf 55528894308389) (lf 8855401018067335692328) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602263833815416992) (lf 8707709954294892953608) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 138554573168812) (lf 3227993))) (node (node (node (lf 92919001391241) (lf 1080950781652107294) (lf 92919001391241) (lf 92919001391241)) (node (lf 11611185293) (lf 1035953272043389028) (lf 11611185293) (lf 11611185293)) (node (lf 1761367) (lf 120957285662756) (lf 1761367) (lf 1761367)) (lf 974951)) (node (node (lf 10671546503) (lf 1135043455203901560) (lf 10671546503) (lf 10671546503)) (node (lf 1564857) (lf 12013748250) (lf 1564857) (lf 1564857)) (node (lf 1056865) (lf 8117360113933724549152) (lf 1056865) (lf 1056865)) (lf 70927023841401)) (node (node (lf 990895282651873420) (lf 8855473069064303984668) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472877) (lf 6051162634893771505672) (lf 139101174472877) (lf 139101174472877)) (lf 66527500754985) (lf 3178785)) (node (node (lf 125906229436549) (lf 9297996777246626889772) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 90169349013516) (lf 118210990497927) (lf 118210990497927)) (lf 139653413453998) (lf 3211625)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 9372062976718496792620) (lf 57727112224777) (lf 57727112224777)) (node (lf 647179) (lf 8707601870102859120652) (lf 647179) (lf 647179)) (lf 17248952497)) (node (node (lf 774704907479523460) (lf 1035922481959714860) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819243183) (lf 8855473100950141190230) (lf 12819243183) (lf 12819243183)) (node (lf 1549304248956256280) (lf 129755660517446) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 8523833403)) (node (node (lf 85232590831888008332066826) (lf 1008916277895102488) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622745) (lf 1112479278249050138) (lf 12416622745) (lf 12416622745)) (node (lf 140752589652128) (lf 8117459195324550135844) (lf 140752589652128) (lf 140752589652128)) (lf 141304359002361)) (node (node (lf 123705863954589) (lf 8264916056523206393896) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325087) (lf 6051225685288554807304) (lf 12819325087) (lf 12819325087)) (lf 132506789159081) (lf 3359035))) (node (node (node (lf 1155205) (lf 1080987063388209163) (lf 1155205) (lf 1155205)) (node (lf 8560118005452542083208) (lf 1080973874214862906) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1513271053890756686) (lf 8707800028486463782924) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2007267)) (node (node (lf 936845489248239752) (lf 1080966174814896186) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11216124835161333678120) (lf 9372081032898448162936) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12839492374438441811996) (lf 7674584209669826576410) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 114852675792889672658419772)) (node (node (lf 51129505521691) (lf 8855148809891132719132) (lf 51129505521691) (lf 51129505521691)) (node (lf 16845889723) (lf 891811143516471332) (lf 16845889723) (lf 16845889723)) (node (lf 134706081112293) (lf 8707854091473201627184) (lf 134706081112293) (lf 134706081112293)) (lf 9482770506746634698944)) (node (node (lf 8264866511433774596240) (lf 963880282695057448) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197744801) (lf 6936714436824497684488) (lf 141300197744801) (lf 141300197744801)) (lf 68726792429613) (lf 3260743))) (node (node (node (lf 9740061028098481635332) (lf 774704907478728732) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538393350157) (lf 9372062987713613070400) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698602707) (lf 96767761055776) (lf 14698602707) (lf 14698602707)) (lf 16712114405)) (node (node (lf 10182981046451145162756) (lf 1117009265485086804) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1466515) (lf 9395658764) (lf 1466515) (lf 1466515)) (node (lf 8523620439) (lf 8560226083593100328986) (lf 8523620439) (lf 8523620439)) (lf 9445872513900345131196)) (node (node (lf 51131384569869) (lf 963880281889751068) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311901) (lf 1044943977214443590) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257891) (lf 9445777921807710224476) (lf 15638257891) (lf 15638257891)) (lf 3326221)) (node (node (lf 88255274414891845003001860) (lf 9298167911833444024360) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14295834757) (lf 9445624753240890982408) (lf 14295834757) (lf 14295834757)) (lf 16175128783) (lf 3244381))) (node (node (node (lf 6198790635083801870468) (lf 837761899331797032) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906218125) (lf 1117019164847833190) (lf 15906218125) (lf 15906218125)) (node (lf 135254360342678) (lf 103365904662576) (lf 135254360342678) (lf 135254360342678)) (lf 2023639)) (node (node (lf 1253401) (lf 7895909108658213191704) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 16577232932) (lf 1564851) (lf 1564851)) (node (lf 6510321745) (lf 8117459193125526880288) (lf 6510321745) (lf 6510321745)) (lf 70927023808625)) (node (node (lf 88521357615255) (lf 900812295054360606) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905906333) (lf 7674476113383164837896) (lf 139100905906333) (lf 139100905906333)) (lf 66528037642281) (lf 3326241)) (node (node (lf 8412526037914533249156) (lf 9371810775139363586092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035941177416278150) (lf 114358605185036) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 62129722695729) (lf 3441003)))) (node (node (node (node (lf 89070240841860) (lf 3391869) (lf 89070240841860) (lf 89070240841860)) (node (lf 128104984289447) (lf 9150449850652492824628) (lf 128104984289447) (lf 128104984289447)) (node (lf 1786062) (lf 8560081960708442816524) (lf 1786062) (lf 1786062)) (lf 132507057856689)) (node (node (lf 94568470126724) (lf 864786795630952494) (lf 94568470126724) (lf 94568470126724)) (node (lf 1564847) (lf 8855464099248444571744) (lf 1564847) (lf 1564847)) (node (lf 745499) (lf 129756331606096) (lf 745499) (lf 745499)) (lf 16980598971)) (node (node (lf 102815008792731) (lf 7896161310237346398232) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 936847139119169562) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 8707800041680603316260) (lf 15504023779) (lf 15504023779)) (lf 141304358969537)) (node (node (lf 123708011454623) (lf 7084360464600666636328) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325151) (lf 7674539163777948139528) (lf 17114325151) (lf 17114325151)) (lf 9150666052579047833768) (lf 3277117))) (node (node (node (lf 2617319431) (lf 774702708455473176) (lf 2617319431) (lf 2617319431)) (node (lf 12550791341) (lf 963880284305670208) (lf 12550791341) (lf 12550791341)) (node (lf 123709085524113) (lf 9445777877827245113356) (lf 123709085524113) (lf 123709085524113)) (lf 2023651)) (node (node (lf 1204243) (lf 1026926277821235264) (lf 1204243) (lf 1204243)) (node (lf 97318390276241) (lf 806234502379896840) (lf 97318390276241) (lf 97318390276241)) (node (lf 139103053766869) (lf 7305703371390492999706) (lf 139103053766869) (lf 139103053766869)) (lf 139105067180221)) (node (node (lf 33537051025421) (lf 8412471988117571960860) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026805) (lf 1112492473865175088) (lf 35738222026805) (lf 35738222026805)) (node (lf 134705812644005) (lf 8117504250012521594950) (lf 134705812644005) (lf 134705812644005)) (lf 3383707)) (node (node (lf 8265006124671490523280) (lf 1080973873006903336) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115288670369) (lf 8707601867903835865096) (lf 106115288670369) (lf 106115288670369)) (lf 13429788191944845590572) (lf 3260747))) (node (node (node (lf 1188972293469052932) (lf 864776900026302492) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 59927477723173) (lf 1008923977697722454) (lf 59927477723173) (lf 59927477723173)) (node (lf 1744981) (lf 120957017227296) (lf 1744981) (lf 1744981)) (lf 16980549845)) (node (node (lf 10182981059645553180676) (lf 1026943870007279712) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 134702859460773) (lf 806232303625043980) (lf 134702859460773) (lf 134702859460773)) (node (lf 12913288357932333449294) (lf 8707854079378573721626) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 9445872510601273245884)) (node (node (lf 103914386186381) (lf 1117002669220626460) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714830349899516968988) (lf 1044949474772582480) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 15503777959) (lf 3277077)) (node (node (lf 125905692565667) (lf 9298239969427482083368) (lf 125905692565667) (lf 125905692565667)) (node (lf 14228717700) (lf 8560280116893024223240) (lf 14228717700) (lf 14228717700)) (lf 16174932143) (lf 3162463))) (node (node (node (lf 7379454317793767399558) (lf 963862688898400296) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915728511117) (lf 1135043458961997944) (lf 103915728511117) (lf 103915728511117)) (node (lf 8120885333) (lf 127555160834096) (lf 8120885333) (lf 8120885333)) (lf 113643749955258445950943288)) (node (node (lf 2214797321) (lf 8855148807692109463576) (lf 2214797321) (lf 2214797321)) (node (lf 1564823) (lf 13289021510) (lf 1564823) (lf 1564823)) (node (lf 53332555735073) (lf 8117504229121800667168) (lf 53332555735073) (lf 53332555735073)) (lf 70927023743041)) (node (node (lf 104464343359638) (lf 8264916051025648255006) (lf 104464343359638) (lf 104464343359638)) (node (lf 9298023808193998979228) (lf 9445363544462503018504) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 136904835916005) (lf 3309861)) (node (node (lf 11745435815) (lf 9150539918246993887276) (lf 11745435815) (lf 11745435815)) (node (lf 15638012103) (lf 140746884644876) (lf 15638012103) (lf 15638012103)) (lf 70926084153425) (lf 3309933))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 286725) (lf 286725)) (node (lf 15503515783) (lf 9150593961442522431532) (lf 15503515783) (lf 15503515783)) (node (lf 15638077641) (lf 8560009903114404757516) (lf 15638077641) (lf 15638077641)) (lf 17248952557)) (node (node (lf 1206980094170578948) (lf 1116985076229275688) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130303739076749) (lf 9150593983432754987092) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120967253) (lf 120958896275516) (lf 8120967253) (lf 8120967253)) (lf 1153058410315284664)) (node (node (lf 87971199107208) (lf 6641602569237720039448) (lf 87971199107208) (lf 87971199107208)) (node (lf 9076653869361316282518) (lf 16577691740) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010214945) (lf 7305703376888051138596) (lf 70925010214945) (lf 70925010214945)) (lf 70926889525313)) (node (node (lf 35736342732825) (lf 8855301933377975222302) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341883) (lf 103363220307976) (lf 8523341883) (lf 8523341883)) (lf 132506789388489) (lf 3211569))) (node (node (node (lf 106501) (lf 3277185) (lf 106501) (lf 106501)) (node (lf 128104447385737) (lf 8265105214304626065460) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027448519) (lf 7674737324360576057356) (lf 14027448519) (lf 14027448519)) (lf 141303419314353)) (node (node (lf 114909770817677) (lf 1008905282241953844) (lf 114909770817677) (lf 114909770817677)) (node (lf 62126769446959) (lf 9298276029010826690656) (lf 62126769446959) (lf 62126769446959)) (node (lf 16846119067) (lf 129757942218856) (lf 16846119067) (lf 16846119067)) (lf 2072701)) (node (node (lf 981886983952629915) (lf 9150548914451132366872) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1531963) (lf 846775146974248992) (lf 1531963) (lf 1531963)) (node (lf 59930430971941) (lf 8117459201921619902512) (lf 59930430971941) (lf 59930430971941)) (lf 141304224751809)) (node (node (lf 123705863938193) (lf 7084387486198430908456) (lf 123705863938193) (lf 123705863938193)) (node (lf 70922862567457) (lf 6493974564656153624584) (lf 70922862567457) (lf 70922862567457)) (lf 1941613) (lf 3408193))) (node (node (node (lf 11208302727) (lf 963853892805378072) (lf 11208302727) (lf 11208302727)) (node (lf 12483674284) (lf 8855446067257749012544) (lf 12483674284) (lf 12483674284)) (node (lf 1080978823360086160) (lf 108861986488346) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1859795)) (node (node (lf 14161240211) (lf 117661167124566) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497287824) (lf 1112497968739041288) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 139103322218653) (lf 7305757414586021543962) (lf 139103322218653) (lf 139103322218653)) (lf 141304224653501)) (node (node (lf 6241394717) (lf 9150359765465805717532) (lf 6241394717) (lf 6241394717)) (node (lf 68723570860085) (lf 1044933531652653104) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547813) (lf 9445723866517553774662) (lf 16443547813) (lf 16443547813)) (lf 3293449)) (node (node (lf 1859747) (lf 9150539916047970631720) (lf 1859747) (lf 1859747)) (node (lf 9445602264933595545760) (lf 8560081958509419560968) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139104127590573) (lf 3293521))) (node (node (node (lf 110511187370119) (lf 756691608480841758) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879686285) (lf 1080987069293920352) (lf 11879686285) (lf 11879686285)) (node (lf 14832804051) (lf 103365099356196) (lf 14832804051) (lf 14832804051)) (lf 9298276040562678857908)) (node (node (lf 14429659287) (lf 1117024658647875696) (lf 14429659287) (lf 14429659287)) (node (lf 1098981675319574692) (lf 1044933529236733964) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8657838173) (lf 8707601881097975398432) (lf 8657838173) (lf 8657838173)) (lf 17114816703)) (node (node (lf 121508719763613) (lf 9150593952646429409308) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557138605) (lf 76974940848136) (lf 106115557138605) (lf 106115557138605)) (lf 57731273498665) (lf 3277083)) (node (node (lf 125905424130181) (lf 8264952087519248678956) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736550504854511682) (lf 9445795890026731372552) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 139654084739246) (lf 3342687)))) (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 9298239971626505338924) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044949476249747592) (lf 7305649320498383061004) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16175145169)) (node (node (lf 86321394720901) (lf 864785696119324716) (lf 86321394720901) (lf 86321394720901)) (node (lf 1360121175547961382) (lf 9150593984532266614870) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1549304248956272724) (lf 114362497499206) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 8389615723)) (node (node (lf 101165808427144) (lf 9150359763266782461976) (lf 101165808427144) (lf 101165808427144)) (node (lf 8120639529) (lf 16577822828) (lf 8120639529) (lf 8120639529)) (node (lf 141302345375905) (lf 7305757420083579682852) (lf 141302345375905) (lf 141302345375905)) (lf 70926620958785)) (node (node (lf 10625756967207516225564) (lf 9150666011339979096094) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575583) (lf 127552476479496) (lf 12953575583) (lf 12953575583)) (lf 128108474212521) (lf 3359031))) (node (node (node (lf 11074084997) (lf 1080956277062172683) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 8855464075059188760628) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1513271053890756686) (lf 9445624755439914237964) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 111830139851395718072385586)) (node (node (lf 114910844559497) (lf 1144013271063314484) (lf 114910844559497) (lf 114910844559497)) (node (lf 11215908654132681343016) (lf 9298276037806919712880) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12839366271999406669852) (lf 6493992588950267789338) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889361469)) (node (node (lf 2214830107) (lf 8855464059666025971736) (lf 2214830107) (lf 2214830107)) (node (lf 12685107355) (lf 1044933530578911264) (lf 12685107355) (lf 12685107355)) (node (lf 15906676963) (lf 8560226095687728234544) (lf 15906676963) (lf 15906676963)) (lf 9482770506747171700960)) (node (node (lf 123708011454617) (lf 8265006128515753967656) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228421268288241696) (lf 8560009900915381501960) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 68726792478765) (lf 3162439))) (node (node (node (lf 891803995751907463) (lf 1116976280136253464) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 33538393350181) (lf 9298239982621621616704) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430150867) (lf 129752707727386) (lf 14430150867) (lf 14430150867)) (lf 8121131093)) (node (node (lf 5704687641) (lf 136352864796792) (lf 5704687641) (lf 5704687641)) (node (lf 1482931) (lf 1112516660436992008) (lf 1482931) (lf 1482931)) (node (lf 1135030266232520860) (lf 8560181047596826542106) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 139104664395965)) (node (node (lf 4093878285) (lf 8855247889082935050268) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311925) (lf 1062952878165819452) (lf 68723839311925) (lf 68723839311925)) (node (lf 57731273252903) (lf 9445723872015111913552) (lf 57731273252903) (lf 57731273252903)) (lf 3244301)) (node (node (lf 88253503491431971867082756) (lf 9150548923247225389096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 581699) (lf 7674737322161552801800) (lf 581699) (lf 581699)) (lf 138554371768492) (lf 3277145))) (node (node (node (lf 110511187435657) (lf 774711504548495400) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906218149) (lf 1080989268317175908) (lf 15906218149) (lf 15906218149)) (node (lf 5839151175) (lf 127554355527716) (lf 5839151175) (lf 5839151175)) (lf 2040055)) (node (node (lf 14429708439) (lf 1144050654458658936) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 16577151002) (lf 1515687) (lf 1515687)) (node (lf 794657) (lf 8560081971703559094304) (lf 794657) (lf 794657)) (lf 70927023841393)) (node (node (lf 990895282853224588) (lf 9150620974244193681436) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 139101174472861) (lf 6493884492663606050824) (lf 139101174472861) (lf 139101174472861)) (lf 66528037642341) (lf 3211553)) (node (node (lf 6641602578041397330052) (lf 8855301941074556616748) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007083520135) (lf 96766418878476) (lf 127007083520135) (lf 127007083520135)) (lf 1974385) (lf 3228009)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 9372080991117006307372) (lf 57727649128457) (lf 57727649128457)) (node (lf 876635) (lf 7305703363693911605260) (lf 876635) (lf 876635)) (lf 16174948529)) (node (node (lf 85771571798148) (lf 1080958478233501740) (lf 85771571798148) (lf 85771571798148)) (node (lf 1450159) (lf 9150666042126304673878) (lf 1450159) (lf 1450159)) (node (lf 1794139) (lf 140750776959046) (lf 1794139) (lf 1794139)) (lf 8255266875)) (node (node (lf 85232590957989897477251082) (lf 1026930676404617240) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622837) (lf 806241100657721370) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214430625952) (lf 8707755005684329529380) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304359002353)) (node (node (lf 106113677910169) (lf 8412490009113151242280) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325179) (lf 6493947543058389352456) (lf 17114325179) (lf 17114325179)) (lf 136904835670185) (lf 3391803))) (node (node (node (lf 1351813) (lf 1080987063388209219) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123400) (lf 8855446063959214129210) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1513271053890756686) (lf 9445669791436188024844) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2007251)) (node (node (lf 936845490254913676) (lf 1135009370343440442) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11216124835161333661736) (lf 806221308240166920) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123709890978005) (lf 8117306067439661121562) (lf 123709890978005) (lf 123709890978005)) (lf 114852675792889672658288700)) (node (node (lf 1946378253) (lf 7084306414808068325404) (lf 1946378253) (lf 1946378253)) (node (lf 16845856923) (lf 936847139790258212) (lf 16845856923) (lf 16845856923)) (node (lf 15906709733) (lf 8117459208518689669180) (lf 15906709733) (lf 15906709733)) (lf 9482770504547611443392)) (node (node (lf 8265006124671624773784) (lf 1008916278968844328) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557171361) (lf 7305649318299359805448) (lf 106115557171361) (lf 106115557171361)) (lf 13429788193594314408036) (lf 3342663))) (node (node (node (lf 1188963496369373188) (lf 783712106733486108) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 59927477755949) (lf 9372081002112122585152) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430134419) (lf 103364830920736) (lf 14430134419) (lf 14430134419)) (lf 16712114389)) (node (node (lf 10182981059645553180690) (lf 1008923973939626070) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1482805) (lf 12013633548) (lf 1482805) (lf 1482805)) (node (lf 6510272543) (lf 8707800036183045177370) (lf 6510272543) (lf 6510272543)) (lf 9445872513900345000124)) (node (node (lf 88521223397517) (lf 1008916278163537948) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570810909) (lf 1153057307581481030) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257863) (lf 9445795942803289505896) (lf 15638257863) (lf 15638257863)) (lf 3178773)) (node (node (lf 88255274414894044026257412) (lf 8855464068462118993960) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15369576581) (lf 8117504215927661133832) (lf 15369576581) (lf 15369576581)) (lf 16175128751) (lf 3277149))) (node (node (node (lf 7379382255801213173892) (lf 864783497096069160) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915728511141) (lf 1117024662405972080) (lf 103915728511141) (lf 103915728511141)) (node (lf 1108003719927611542) (lf 108863462883376) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2039929)) (node (node (lf 2214797321) (lf 8264843990133075312664) (lf 2214797321) (lf 2214797321)) (node (lf 1466535) (lf 12013928496) (lf 1466535) (lf 1466535)) (node (lf 8657838173) (lf 8560181050895361425440) (lf 8657838173) (lf 8657838173)) (lf 70927023808609)) (node (node (lf 87971601793174) (lf 8855193846986918133790) (lf 87971601793174) (lf 87971601793174)) (node (lf 7084401006900703232156) (lf 8117197971152999383048) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 13282160193960349040680) (lf 3195173)) (node (node (lf 8412526040113556504708) (lf 1080973873275338796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789254) (lf 120955675049996) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 70926084186193) (lf 3195245)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 9371810779537410097204) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 8707655913298387664908) (lf 1695823) (lf 1695823)) (lf 141303419347153)) (node (node (lf 88520417976457) (lf 1080959577745129518) (lf 88520417976457) (lf 88520417976457)) (node (lf 1450033) (lf 8855473106447699329120) (lf 1450033) (lf 1450033)) (node (lf 14832853203) (lf 140751448047696) (lf 14832853203) (lf 14832853203)) (lf 17114816731)) (node (node (lf 102814874558611) (lf 8265096191712208519192) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416524441) (lf 1112503467505221658) (lf 12416524441) (lf 12416524441)) (node (lf 15369789603) (lf 9445669804630327558180) (lf 15369789603) (lf 15369789603)) (lf 141304358904001)) (node (node (lf 88521223381137) (lf 900818892795314216) (lf 88521223381137) (lf 88521223381137)) (node (lf 1581121) (lf 8117261021547782684680) (lf 1581121) (lf 1581121)) (lf 9150666052578913616040) (lf 3309885))) (node (node (node (lf 4764803079) (lf 810731505474502680) (lf 4764803079) (lf 4764803079)) (node (lf 12550774947) (lf 1008916280579457088) (lf 12550774947) (lf 12550774947)) (node (lf 132505178546321) (lf 87971265249306) (lf 132505178546321) (lf 132505178546321)) (lf 2023603)) (node (node (lf 221203) (lf 1080969473349779520) (lf 221203) (lf 221203)) (node (lf 132504104607889) (lf 806241099449761800) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510733455517) (lf 7674638252865355120666) (lf 121510733455517) (lf 121510733455517)) (lf 139105067049149)) (node (node (lf 51129237069837) (lf 8486258964412544385052) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026781) (lf 891811144321777712) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638241445) (lf 8560226107782356140102) (lf 15638241445) (lf 15638241445)) (lf 3178761)) (node (node (lf 1335331) (lf 1117002670025932840) (lf 1335331) (lf 1335331)) (node (lf 141300197695649) (lf 9445471630853560107016) (lf 141300197695649) (lf 141300197695649)) (lf 13429788193594314358828) (lf 3178833))) (node (node (node (lf 84122371432583) (lf 954848892573876252) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403915789) (lf 1035945575461994582) (lf 59926403915789) (lf 59926403915789)) (node (lf 696403) (lf 127554087092256) (lf 696403) (lf 696403)) (lf 16980549813)) (node (node (lf 2080579607) (lf 1080987065535823968) (lf 2080579607) (lf 2080579607)) (node (lf 846777897163571364) (lf 1112492471449255948) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12913153246644708950046) (lf 8707908122574102265882) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 2089087)) (node (node (lf 121506572230797) (lf 8855392004271011168284) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399665309) (lf 1112516665268830288) (lf 103916399665309) (lf 103916399665309)) (lf 9076843046387410583718) (lf 3326229)) (node (node (lf 99517413531813) (lf 9372026945722454507560) (lf 99517413531813) (lf 99517413531813)) (node (lf 15302459524) (lf 8707854069482969071624) (lf 15302459524) (lf 15302459524)) (lf 17114652847) (lf 3211615))) (node (node (node (lf 7379454317793767399556) (lf 1008898685172187176) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304812916909) (lf 8265105231896812109908) (lf 130304812916909) (lf 130304812916909)) (node (lf 5839167513) (lf 129754184122416) (lf 5839167513) (lf 5839167513)) (lf 141303956283625)) (node (node (lf 3825410057) (lf 9150296712871999160344) (lf 3825410057) (lf 3825410057)) (node (lf 2023615) (lf 16577511494) (lf 2023615) (lf 2023615)) (node (lf 70925010313249) (lf 8560226086891635212320) (lf 70925010313249) (lf 70925010313249)) (lf 70926889590897)) (node (node (lf 104464276209814) (lf 8855211861385427648542) (lf 104464276209814) (lf 104464276209814)) (node (lf 4362592315) (lf 84671522357256) (lf 4362592315) (lf 4362592315)) (lf 128108608659657) (lf 3326245)) (node (node (lf 15503532199) (lf 8265105209906579554348) (lf 15503532199) (lf 15503532199)) (node (lf 13490512009) (lf 7305604284502109274124) (lf 13490512009) (lf 13490512009)) (lf 70926084153393) (lf 3342701))))) (node (node (node (node (node (lf 90119) (lf 3473779) (lf 90119) (lf 90119)) (node (lf 8486285992611741450374) (lf 9371954890327439704108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399305) (lf 8707583855704349605900) (lf 14027399305) (lf 14027399305)) (lf 16175177937)) (node (node (lf 1206988890263601156) (lf 1134999474738790440) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304812884109) (lf 9150666041026793046100) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510256153) (lf 127555966140476) (lf 6510256153) (lf 6510256153)) (lf 1121531563521933496)) (node (node (lf 101165808427158) (lf 7822194189957278826520) (lf 101165808427158) (lf 101165808427158)) (node (lf 8120639541) (lf 15570722920) (lf 8120639541) (lf 8120639541)) (node (lf 141302345474257) (lf 7674638258362913259556) (lf 141302345474257) (lf 141302345474257)) (lf 70926889394241)) (node (node (lf 10625612834976808796184) (lf 1008916278297755678) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341855) (lf 108860778528776) (lf 8523341855) (lf 8523341855)) (lf 132506789388457) (lf 3244337))) (node (node (node (lf 2483134469) (lf 3309953) (lf 2483134469) (lf 2483134469)) (node (lf 128105521225897) (lf 8855401024664405458996) (lf 128105521225897) (lf 128105521225897)) (node (lf 1712335) (lf 8117459182130410602508) (lf 1712335) (lf 1712335)) (lf 132506789224625)) (node (node (lf 114910844559501) (lf 1080962876280012852) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737416605737) (lf 9372081019704308629600) (lf 35737416605737) (lf 35737416605737)) (node (lf 1126020867820241050) (lf 140753058660456) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 68727732019293)) (node (node (lf 981886983818403986) (lf 8412724187497681911832) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11585104751533025091634) (lf 1112492472791433248) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 130307766132963) (lf 8560181059691454447664) (lf 130307766132963) (lf 130307766132963)) (lf 141304224686273)) (node (node (lf 123708011454621) (lf 900822191330246696) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862534705) (lf 7305631303900850290696) (lf 70922862534705) (lf 70922862534705)) (lf 62129722712165) (lf 3440961))) (node (node (node (lf 13355786375) (lf 1008889889079164952) (lf 13355786375) (lf 13355786375)) (node (lf 12483657890) (lf 9150593972437638709312) (lf 12483657890) (lf 12483657890)) (node (lf 1080987069898670224) (lf 114359544709146) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1859763)) (node (node (lf 945853788618670227) (lf 123158725263456) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 434227) (lf 936847137911209992) (lf 434227) (lf 434227)) (node (lf 139103053717661) (lf 8117414153830718210074) (lf 139103053717661) (lf 139103053717661)) (lf 141304224522429)) (node (node (lf 33537319477261) (lf 7084360458003596869660) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860061) (lf 1062947930162167856) (lf 68723570860061) (lf 68723570860061)) (node (lf 9003074085041039229092) (lf 9445777909713082318918) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326217)) (node (node (lf 1351717) (lf 8265105207707556298792) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595480224) (lf 7305757404690416893960) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 138554573168868) (lf 3342673))) (node (node (node (lf 110512261111943) (lf 864777999537930270) (lf 110512261111943) (lf 110512261111943)) (node (lf 15906250925) (lf 1117015866312949856) (lf 15906250925) (lf 15906250925)) (node (lf 16443482325) (lf 108862657576996) (lf 16443482325) (lf 16443482325)) (lf 991351)) (node (node (lf 10671546515) (lf 1135039057157390448) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123072213014) (lf 1112516660705427468) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6510321697) (lf 7305703374689027883040) (lf 6510321697) (lf 6510321697)) (lf 1153061709118619838)) (node (node (lf 121508719730829) (lf 8855464061865049227292) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472885) (lf 5682227753418909384712) (lf 139101174472885) (lf 139101174472885)) (lf 66528037642343) (lf 3293467)) (node (node (lf 125906229502117) (lf 9297969755648862617644) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664488512300269574) (lf 84671790792716) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 131956832059566) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 9372026947921477763116) (lf 57727649128485) (lf 57727649128485)) (node (lf 745551) (lf 7674584201973245181964) (lf 745551) (lf 745551)) (lf 16175145137)) (node (node (lf 95117487743109) (lf 109962706681900) (lf 95117487743109) (lf 95117487743109)) (node (lf 166030416928806) (lf 8855464093750886432854) (lf 166030416928806) (lf 166030416928806)) (node (lf 1549291054145634328) (lf 120959567364166) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8389615675)) (node (node (lf 1269787) (lf 9297933715856727310360) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 17181335680) (lf 12953526453) (lf 12953526453)) (node (lf 140752589652176) (lf 8707709969688055742500) (lf 140752589652176) (lf 140752589652176)) (lf 116061638510497148659695712)) (node (node (lf 10625756967207516209176) (lf 6641602578033813061672) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114341567) (lf 129751499767816) (lf 17114341567) (lf 17114341567)) (lf 136905372803273) (lf 3408183))) (node (node (node (lf 1122437) (lf 1080956277062393896) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123428) (lf 9150666023434607001652) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 184724396580942) (lf 8117504218126684389388) (lf 184724396580942) (lf 184724396580942)) (lf 2023669)) (node (node (lf 114910844690577) (lf 864793392700719162) (lf 114910844690577) (lf 114910844690577)) (node (lf 11216124826914795126824) (lf 9372063014101892137072) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12839492374438441861148) (lf 6936714446720102334490) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 68727329366109)) (node (node (lf 18143888236557) (lf 9150666008041444212760) (lf 18143888236557) (lf 18143888236557)) (node (lf 16845873339) (lf 1153019921635999776) (lf 16845873339) (lf 16845873339)) (node (lf 130307497681061) (lf 8707800048277673082928) (lf 130307497681061) (lf 130307497681061)) (lf 9482770506747171700928)) (node (node (lf 123708011454609) (lf 8855301938875533361192) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691421857) (lf 8707583853505326350344) (lf 106115691421857) (lf 106115691421857)) (lf 68727060930661) (lf 3211591))) (node (node (node (lf 1122313) (lf 1134990678645768216) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 9372026958916594040896) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 140747824168986) (lf 14698586323) (lf 14698586323)) (lf 8121131061)) (node (node (lf 5704687645) (lf 138551888052348) (lf 5704687645) (lf 5704687645)) (node (lf 1532083) (lf 1062947927477813256) (lf 1532083) (lf 1532083)) (node (lf 1135028616763703452) (lf 8707755000186771390490) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139104127525053)) (node (node (lf 6241361933) (lf 9150395794262824747036) (lf 6241361933) (lf 6241361933)) (node (lf 35738221912093) (lf 936857586157355078) (lf 35738221912093) (lf 35738221912093)) (node (lf 13208400238713586106406) (lf 9445777915210640457808) (lf 13208400238713586106406) (lf 13208400238713586106406)) (lf 3260685)) (node (node (lf 88255274414894044227608610) (lf 8855446054063609479208) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 680003) (lf 8117459179931387346952) (lf 680003) (lf 680003)) (lf 1135039063399366828) (lf 3178845))) (node (node (node (lf 110512261177481) (lf 783718703803252776) (lf 110512261177481) (lf 110512261177481)) (node (lf 12684992653) (lf 1117018065336205412) (lf 12684992653) (lf 12684992653)) (node (lf 712775) (lf 129753378816036) (lf 712775) (lf 712775)) (lf 2089207)) (node (node (lf 14429642887) (lf 1144052853481914492) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 12013797408) (lf 1515671) (lf 1515671)) (node (lf 8657838161) (lf 7305757417884556427296) (lf 8657838161) (lf 8657838161)) (lf 70927023841377)) (node (node (lf 1302559) (lf 9150666010240467468316) (lf 1302559) (lf 1302559)) (node (lf 103915996946589) (lf 6936606350433440595976) (lf 103915996946589) (lf 103915996946589)) (lf 62129454227497) (lf 3244321)) (node (node (lf 8412526040113757855906) (lf 9150449846254446313516) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575865450695) (lf 103363488743436) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 70926084186217) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 97318121824421) (lf 8855446057362144362542) (lf 97318121824421) (lf 97318121824421)) (node (lf 12175328519692063621130) (lf 7674638245168773726220) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 141303419347177)) (node (node (lf 94567664820356) (lf 1116987275252531244) (lf 94567664820356) (lf 94567664820356)) (node (lf 12819243183) (lf 9298239994716249522262) (lf 12819243183) (lf 12819243183)) (node (lf 761947) (lf 120960238452816) (lf 761947) (lf 761947)) (lf 17114833147)) (node (node (lf 85232590957988797898440714) (lf 1080973871933161496) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526441) (lf 1112485875318915098) (lf 12953526441) (lf 12953526441)) (node (lf 140752589553824) (lf 9445624768634053771300) (lf 140752589553824) (lf 140752589553824)) (lf 141304359002337)) (node (node (lf 123705863954585) (lf 8855211866882985787432) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819226783) (lf 6936669400828223897608) (lf 12819226783) (lf 12819226783)) (lf 9150666052579048063176) (lf 3522875))) (node (node (node (lf 1105927) (lf 702645114417414168) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034107016) (lf 8855464078357723643962) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 184725470445649) (lf 8560280119092047478796) (lf 184725470445649) (lf 184725470445649)) (lf 2007219)) (node (node (lf 936845490254913672) (lf 109964048859200) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 97318524493969) (lf 12013600776) (lf 97318524493969) (lf 97318524493969)) (node (lf 139103322218715) (lf 8707601877799440515098) (lf 139103322218715) (lf 139103322218715)) (lf 141304224768221)) (node (node (lf 4093878299) (lf 900812294920142876) (lf 4093878299) (lf 4093878299)) (node (lf 9224227824150620029082) (lf 1112518861339328548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307766132901) (lf 8560181066288524214332) (lf 130307766132901) (lf 130307766132901)) (lf 9482761497348356702400)) (node (node (lf 8265006124671624773776) (lf 1026930677478359080) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557105825) (lf 7674584199774221926408) (lf 106115557105825) (lf 106115557105825)) (lf 13429734148749317144620) (lf 3162443))) (node (node (node (lf 1188972292462395396) (lf 810733704497758236) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59926672416781) (lf 1008922878186094676) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698569875) (lf 108862389141536) (lf 14698569875) (lf 14698569875)) (lf 16712114357)) (node (node (lf 10182981059645284696068) (lf 1080981567977685078) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 4094074917) (lf 9396215820) (lf 4094074917) (lf 4094074917)) (node (lf 8523620383) (lf 9445669799132769419290) (lf 8523620383) (lf 8523620383)) (lf 9445872513899808129212)) (node (node (lf 103914654638235) (lf 1035937875927810076) (lf 103914654638235) (lf 103914654638235)) (node (lf 95509714830349899919687708) (lf 990906273405468723) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 15638257831) (lf 3195157)) (node (node (lf 88255274414894044227608580) (lf 9150611973642008690728) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15369674885) (lf 8560226073697495678984) (lf 15369674885) (lf 15369674885)) (lf 17114734799) (lf 3293533))) (node (node (node (lf 7379454313395251101828) (lf 109962438246440) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318390243469) (lf 1135039060915486832) (lf 97318390243469) (lf 97318390243469)) (node (lf 135254360244374) (lf 114361021104176) (lf 135254360244374) (lf 135254360244374)) (lf 8658034793)) (node (node (lf 270361) (lf 8855139800492854706200) (lf 270361) (lf 270361)) (node (lf 1466519) (lf 16577331248) (lf 1466519) (lf 1466519)) (node (lf 6510321697) (lf 8707755003485306273824) (lf 6510321697) (lf 6510321697)) (lf 70927023808577)) (node (node (lf 855771900802187414) (lf 7084324430306089467934) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9298023808194401697948) (lf 8559919828922833928200) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 13282196222757368004648) (lf 3227941)) (node (node (lf 8412526040113757855876) (lf 8265096202707324796972) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035945575865442438) (lf 127552744914956) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 70926084186161) (lf 3244397)))) (node (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 97318121808009) (lf 963880283500363828) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465223) (lf 7305757406889440149516) (lf 5436465223) (lf 5436465223)) (lf 141303419347121)) (node (node (lf 97316510998665) (lf 864790094165835828) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416622125) (lf 9150666047623862812768) (lf 35737416622125) (lf 35737416622125)) (node (lf 16846135515) (lf 127558113624156) (lf 16846135515) (lf 16846135515)) (lf 17114816699)) (node (node (lf 120409073885339) (lf 9150539907251877609496) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622825) (lf 990890334647713818) (lf 16711622825) (lf 16711622825)) (node (lf 15504007331) (lf 9445795905419894161444) (lf 15504007331) (lf 15504007331)) (lf 141304358772929)) (node (node (lf 106113677893785) (lf 8264952085320225423400) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738356162593) (lf 8559982879317617229832) (lf 35738356162593) (lf 35738356162593)) (lf 7315742819) (lf 3326269))) (node (node (node (lf 4764917767) (lf 864774701003046936) (lf 4764917767) (lf 4764917767)) (node (lf 12550791331) (lf 1080973874617516096) (lf 12550791331) (lf 12550791331)) (node (lf 132506252353681) (lf 90170288537626) (lf 132506252353681) (lf 132506252353681)) (lf 2056419)) (node (node (lf 679955) (lf 1116998270368809024) (lf 679955) (lf 679955)) (node (lf 7084346957107568115856) (lf 1112485874110955528) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 139103053766813) (lf 8117360110635189665818) (lf 139103053766813) (lf 139103053766813)) (lf 141304224719085)) (node (node (lf 51131384569883) (lf 8855193845887406506012) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311931) (lf 936847140595564592) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443613413) (lf 8707800060372300988486) (lf 16443613413) (lf 16443613413)) (lf 3211529)) (node (node (lf 1351843) (lf 7896161319033439420456) (lf 1351843) (lf 1351843)) (node (lf 141300197630113) (lf 7305703361494888349704) (lf 141300197630113) (lf 141300197630113)) (lf 139104396091621) (lf 3211601))) (node (node (node (lf 92918464454791) (lf 1008892088102420508) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723149) (lf 1080981571735781462) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241820755) (lf 129753110380576) (lf 6241820755) (lf 6241820755)) (lf 16443547861)) (node (node (lf 10268893331) (lf 1117015862554853472) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424759972) (lf 1112497969007476748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843297) (lf 6936714450018637217824) (lf 1843297) (lf 1843297)) (lf 14093889002893577470014)) (node (node (lf 121508719730843) (lf 8855401011470265925660) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021045) (lf 1062963873282097232) (lf 139100906021045) (lf 139100906021045)) (lf 1908841) (lf 3162395)) (node (node (lf 95119098552453) (lf 6862999537914772619308) (lf 95119098552453) (lf 95119098552453)) (node (lf 125358554284164) (lf 9445723832432693313544) (lf 125358554284164) (lf 125358554284164)) (lf 15503843503) (lf 3244383))) (node (node (node (lf 106507) (lf 1026913083681701928) (lf 106507) (lf 106507)) (node (lf 130304007577741) (lf 8855401042256591503444) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120967255) (lf 140749300564016) (lf 8120967255) (lf 8120967255)) (lf 141303956185273)) (node (node (lf 88520954929289) (lf 900812294651707416) (lf 88520954929289) (lf 88520954929289)) (node (lf 1368215) (lf 13960110160) (lf 1368215) (lf 1368215)) (node (lf 8657838161) (lf 9445669802431304302624) (lf 8657838161) (lf 8657838161)) (lf 70926889590881)) (node (node (lf 1318945) (lf 9371720695450234617886) (lf 1318945) (lf 1318945)) (node (lf 4362592303) (lf 87970057289736) (lf 4362592303) (lf 4362592303)) (lf 128108608659625) (lf 3440943)) (node (node (lf 11745419427) (lf 8855401020266358947884) (lf 11745419427) (lf 11745419427)) (node (lf 128107132035271) (lf 7674539165976971395084) (lf 128107132035271) (lf 128107132035271)) (lf 62129454063665) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p28778 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7c10a88170e7e03e402d4e7b8e9e393c0c74e7981ee24a271ac0a11c6939de07b80d29ceb111c2208407016139ce30684408eb3202c3ac4e71842a39be07c8e6d8042016a735c1bf03e539a60e2801a8c47188c2204dd781ea375c0c38e678ebe398e40a876a9c1f128420d4dd18f8e1dce3d087729a7f19cc6e847d599261ac4647418d874206323cdcc8108421e6c69f87d49b4f14242214d3f8496093412a8e551a7e34540528da68fab1e6c70787d51cc135de6bb87f48fab10442078c930b721fe43ff87d51cca398c6474e65814a36b2731c1511cbd39862108c8c9cb307141244e5187120a6c1244e498a1238d620384429c1f324c7078bf08f371e6c0a18c5699ef00c47284c018056028404a479b8f360954649479b980233dc62b83a10822324c72d85b918ce1fe43ff879b05ae0d6a67bcc010842315c1d08cf7014238d41458e489c9b09ac4864e498822324c5c385b90fea1fe440b87ff0f0a1e6c15a8359041a0c947268c669c6b0e8420882b10f0a205c3fa85b9192533de1d084111a7e16e43fa87f9102e1ffc3c2879b056a0d6c10482d505ae3962615c1bf03d930066008e55053a104467b83a11cc2205c3c282b1051630ac2dc87f90ffe1e6c7244c2b985638d43a887e30f3a392672483589cc3104c20887f50e9616e40448c2a8f33205c3cc4de78a1a379a72fc4610961397601080549c1f00947074cd18c22334272dc26b1b4d39666888e41806206fc7204c01829a050c6004e578ffe1e6a72ac25504a630aa705c53d03e533de2098cf71c163002729c7a10ea538d62098e349baf104c2078dd69ca309ac04d4e4f8ffe1dc2726c26b0489392e3c282b09c930c9470ec2491c3a0912723c8170fa1391628084369c871fe46cb84ae9c8309ac0f64e3f8a0a10da71ec14b095d38ee019853d07b938e619282489c6f13fc21b4e35828e0222719c7d50ffe1f0c21b4e318ea61e843e384369c5f058c04a4cf7882233dc67782550b7138b600f80869c5710dc714c2b51c4f1e243e24e0f8822383a712c1bf0035388e0b281ba9c43007c02b4e1f865a04923b2c7ff0ec938760df82889c37184c2f44e19837e092270bc02f00f1385602383fd07e5368e1078da29c2709a4708c1bf03e1383e70180869c1b1ac412f81530b72382e6b180889c131fec3eb4e0787660ef41824e0585a60b4400d4e039ac616e26d0c01f042a3682700c55507f60fca6ffc7370bb21cc23c4c7e30f1137f63e387d9085e103c2564d4d89d213ac2708d4c9bf701fc0128141010937e603b8075063a041a6fbc02f07b937d627d84368ff71f8c3fd4df3806a0f7a6f8c31d021537be2eb841a9bdb03a42394dbf8cde0e546df46e78cde1b9a6f5c3610d361b4a18fc31f046937a6166831305c1379e30884469bcb0bbc175817c9bc7021c6f0c42f1bbf1d4c3d087c6924b19b4492474190161d02344c66d0636163c3444ddd8cda1a226edc8170fe936061908d8087930bec1e44dd983460f1a6ebc0bd022537560898dd39aca1d22492c595124937462268474903f1f6c40a87bc8f27207c3c94dcf83fa15726e6c2fb0205372e293864a9b7b19b418f8dbc9b9319642df86d087330e642f34dc78cba0b8a1b3c2cd06ce0c3c32e82e0901f170c36b47a78f4e20444074dc58cb21b52172c2cd05c905e6166830f05c105d60ba82fb02f1370e3a58801902e1db23f3c8010fcd200e3368657062a1a0a39dc73b100618b26e0c51b0ab936fe34f86e68f1b1cec3c682e69b7b19443414dbb8c860c124d2c66105c5266e167866f0d3e192a16fc2cd05bd0b8e16682e2864f0b24193490d837e090a483c0df021112164868485120d16c648489290b62249a3adc7ff0eb51b6e250812285bb0b3416e46d78db618c436b4935926a266c1a189a49b7319cc072844d08e536de3368653123936d632c86d91b6718fc2a34db18cda36c26bac65b0db126fe1738d750f450f2e33689be821b18c43208468820b04341778104878f0f2c17583c69b630c7c32a868684670c7408582ff046536be5258aad0de22aba6d6c1631b5700cc04a471f8e3e0e3c37347ef863a08d239cc7390fdd36a61428da78062025a3c8c31b0d111dfe01983dc851b0a34173877f10221e424e2c66d124924ae0198096924b0c7c344491f8fea205c3f5478184ee025a11bc8010f0108c611882ed046d247618f868688f3247448f892508f224aa4e0c3210d1126fe1908686924324844e689d108f22712490c921138e11ec4e0492188fe12144df491d9236248423d891c923711fc242891a9b4b194c3404da3804e093c6d0c0871b3f0abc6cec74b102e1e126cdc2950bcd36663a78d978ffe1f526cac0230426015a6c9c4270835364613985c88ef71f8c3bd4d8f8c0e17226c6c2730b9535860138d61010d362e213860d0889021e03f80869b13004c6c3c0a71afd36161068d83807a015a6c0c6510d0935fe13280969afb005c0098d7b845201da6bcc31d045d1eb640a87ac9aef205c39f4d75903e1e326b9c55507e535c607a81889adf004c1ee4d6d844a01da6b5c6071ad3109c2224d6781fe0c126b2c8150ebd358e3fd87e30ea135860e88d5f8e9a1dde40587769abb14942db4d5b872a1a7c19b41e583b2079400d4d59863206a4085422781ca11ca10dc22704360c126abc04907ed) (q (ReplayFast.packedGroup 6 0x119c7a64f7f894a0cd40934f7d84ce17227bdc3150d093d7e2a18ea29d7f093c1068f5f1d7d3de618a82e09ee3093c1068f709eef09b40f84eb5893e128474b4e219c5a3ad47104f7584ce090a7b9c00b1ac13dc67168f6f8e9a3db63a08e6e9ed714b429f8f4c9ed3128c3254f679d6a021a7b2c6c91e993c2e09a8f0a9ec7185c36a4f619d6a021213cc2791e913d7e75a8e2c9ebb099c7974f5b80561e8604e868d84e6025a2d1c68d0f42168a462c46f11893d0e1368f429e5b00bc7964f598d86171a7abc4290152011c01783fd1e5a0f6c6dc83f09eab028c7a9c27f12553d4601a854307c1372e2998dca9e9f14d47a34f4d9d6e106a7a5c44d08e53d2630485c89e8f180c2e44f4584963d0e01a8543037e3cd40fa81f11e830c441704f3f8932045a79ec4970959359e0808d669e2f125c78b4f3b9ca6021279cc3911d2d3cde26e87e18fc21eca79ac53f0b9a196c1f04f338cb61b52798c7ad0e793cbe30d85350b913cb61fe804700e93cae05e813902253ca635083369e4f0c14792c0e701d6006a791c6a90bee16f2790c0a304ca3c7c00980929e3f09947624f1d8aaa0fba78dc3db1e33197c2a34f1789c212b278ac02903ae38c406c4f13808e006a788c0c700353c3e35485f70b713c36011820d00ad3c2e05e81129e1311bc39e87ad07cd3c1e3e587d29e0b028c781c265125514ae0e0852a9e030a542f44eff8f560fec00783de9dfb14f4144482389ea379a3d2c0a904520b123cac3ad0f2a1e923cbc79710453bee2ac85209df316e477bc415095d3bd629885450c953bce00681d09de300bc02383fd00ed38060a780889bcf11842594dd58932246e05e8116904f00b410f80728c5b18b43cb832687770ec41dd4825803e021240ec21b0589201624d88049037095c716481784ae202240ac42907e114ae29585530a41204633b8a0a8aaf0ff41f842078aae081a405ceb3101300940434807808e3892402c0251ba91ffe20f84308f93109c6f346df8916246a2a7c66b0a9d154633585508cf7199c33d46698cd21b7a1f4c3cd07d104660408118822f020408b4115810204521f2c3cd07c9044e040811287cf0f341f3408580fe0212044c07f0111022e03f808a8f5710a470047978f561e5a3c1c7ab0f051e8640887c88f3f1e843cf477d8f421df23b4c7a10ed11d763d0875c8897205c22547b7902e1eda3bac8170ee91ee640e87b88fe7207440d4795903a1e523f1c7e3104d1e763f1879c8fe31ffc41247cd8ffe1f323f6c80b0fd91f2e40587ca8f63202c3d8478f902a1e3a3edc8150fb518b6404862c8f93201431647bb900e18b22d1c7f30b451ee63f885a288971f2422544178f76105a3dbc7b9082d1e3e3db841685cf1e3c1734d818cda3602344c72b0d11373e3388dce9bdb11546f64dc18ce2370238fc66f0e3d270633689c09b4b19b46d247918cda1e4248ec66d12391a1e33686868d0719b434146818cda1a02063c2d3018d1a16336868485c30b34170455d8ce21572113c673044d11c6339847088e719cc23944778ce611da777c26d121936de2c58db68fc31ffc3f04dd580fe04d405e8dd501153bb600c823d024d390e14a82611219088611081f08e97021c3a588171c853bae01a84670a8a0f82774c42908353ade24f8eb69dcf19dc4724e25805a3892772c51d00353b8e20c84ca9dc314a429c864a9dbf10341ee4edd8a4a16f21ddc3bb1dad3b6e34d82469daf010c76b4ed987620a5c1624ecf813a3b3a76bc045060938be0518e2e9dab148c2de4ed1879a3b42769c0a31b593b4623783e69d9300847644ecf82c63b3601580948e8f1e843a34ecb8cee299a3a9c7530f421f1c2184ec981f20152763c4ef086501f6114807b80f6003c03e4ec5852a090a761c507088d3b0635884ae9d7f00f47104ebd81f613dc0c741f7807a3a4a0f7c1f7002607ba75dc6590db13ae622784a69d6f12743254e8784560c12400c2d701b11d8640b87608ee33a1c3b847d190021f4275ac73f1d67205c3a54eb1875222da757c1e104613ab607d810510953aae1d486a911813aa60108d829d4f00f4752c0211d253a8e01a83dc9ab70b3c6ad4ea18d3a1b9a74fc6b10b713a7600f8215010e367415a4e438e7e015219bc2cf07260cda207c411081e1ac47214e9b8f0a0ad274cc4fd095d3a5e16783368ebf1aac3588ca288eb19cc23a47558ebe034c40a87549d2b0e841584e9381f60152748c3a306b13a3e1358e8d837e091a745c14d02a230ba3c5c7a10f153a26226864a9cc7148c2bc4e439c8616e2725c2151b05016e211805a831703dc3af8e6303151fd63fa88171c953a1e3ff87429d0b1184256405b80b63202741ce83087e10e445b4e83917a10ec51f4e8182e213b46b84e7f81ee063a73ec4ad1ceb391c3df4e6182d20252718c52308b60f823eac7f5102e1efa3cdce31010d016e3cd805b0fa939560698cd18e7e1d5e40b87568c4710143114413880e37da02dce610f36016c64986ab08261aac20e8cd1014a325462b841b0c221284622817502e213b44c54dd785f60f02668c41d0886111c35580331b5a101c04a812b02ba33443088cf917a60e840b88dd680b739843cd8e5519261aac02d84138a0e325202dcbf10d5605345f8829d083a104c64a8611088e110473a80ab080a02245c38c910e96) (ReplayFast.packedGroup 6 0x2d22516cc7d0e571cac158480b893a127c5168a6d1d6e07147ca880b048d29b657b82b10f0a3acc4048ad8945b092c12381bf038a3adc516825504be096c6044a2d9676095c56e49878942312c170849d093e128420c8aed1d6e0c140e28f95048e092c4058cf71d9e08bc1e88987133a2c64626499d80920fca4c3cc83173632f4659821505ae2672405cef505111cae40587848b3306d4250849f07120e74168864716162c1c123859919ee151c1178aeb15ea2bc457c820f0a4a04dc49d459984962c5457a41ff836a28c438d86df0942127c1dc8389077e0ecc1de81b308321cb42f3866f05160a6439581ff048e28b474789870a423adc7f485970b3201bc53681df07fe415a7f4c2cd006a07cc1ee806f0469261e0da871b0832179c14583bd07661cb433781ff145a092c26884a1093e0ee41c483bf073a127477a84190bce0a2c1e8904b07de261a58aca3705621e14759880915a9261e5858aff20a2261c58a4a2d84961cb433784d1036a128424f83b907120efc1de81b308320a2416f8ecf014a023c1168fe91aae0fbc7038b0b07a2166457f8b070be22bc457c852514593fa682b8eb71fd2148282bc2f7009a38127f4c2df09a206d4250849f07120e7475b85291fd141462fc8a849fd30f447f49051146628de51b8c990bf231ea828ca8114653fa62508c4d18962c646418b19199232cc23782d7143d2c662f88a85197632b47f78b94950b0ac402d87891fd11cae38d872d0cde128424f83b907120efc24e8a8508ea0bdc07780e91d6e07141238521003607a43954a858e361cb433784d1093a106423982f701de3adc1f981c507a21482395c08f05111c6e20c871b0e56178a518c6df036a128424f83b907120ef424e867114fa1c9451884710aaa1a1a518c1b5077a1b7c250849f07720e243388a7d0e4a16048258a851d6e1a1c2aa8aab15fe261e274895592aa261c0888a3095572c6c58c846f09d2296a2c0c5810d0d2a163388a7d0e4a154c3434a81994a31f42ff8c9a946728cc4ac8111131128de2f885f318ed28b65558a37068a28b253ec2491cb20b4475b47258bba175439646df836a106425d86c10e4a1c6439385e320a211e623c86df14fa120423e8a8494fb2a042438a8c8dbf122436f848314f907fe00c8017002603c40ff50559dae01e2536c289044a02ca4dbc9b720aa29b42b88a74a0ab15bc2b98a6e936f26ec4de856d136d414e2ff87fea0a319c424e847305ee3adc2ac8470a09f0bcc1cb8e591d6d413605587c8a097109c3088440a093118482150478bf210ca822c7bf1fe13fce2d68ff30865410e0a7902520833664256503f8f7e10c281ecde11bf540ee02383f0a073125c21087b6a06f13a4217503589e610ba7e8c02b1fa1380e701808a9e571264795503384e6091a818c4611e2d169e3cf87d8882f16bc2d384169f83108c2378fc0a05f377c219502d865a40ae09390298032091a813c7bf1d664096012814f0109408e01e83e6a0430cb4093501f8b2a24720ffc01b1c0a07fc1824fab8d32106a201c4031f5540760568ec2a03736dc6d883dea0331cd439986511239358e01385251ac5405e284844687130e2474b50158cba1a6c74b82eb07223bbc16f433787020eb208dc11b066d29ae53589bd1372158c4db4a6ba02a15c42b58a6aa02b29cc2b28a6ea02717e43ff50118d2e1b9a807c6190881088601a81bf0a7a088276fc0351dbd4036013825d010d402e20885b6a0133ca4124500784c206fc250849f121a091c1498e96a00b1a942e5478180621e023d3c1590942132a1d5c67b0f4e0eaa2e7c61b006609fc29a85cea007394c6fe5001803e3ffe0a480849ffb3fb421745cf81360f8426385ce882f105c6cb84aa9ff719b42cc4ff79d663fdc3df842e9ff311943254ff7807a1d243a687ad0e820f9c24080549feb03e40694ff38f1e1ef27f8c4fb085d1df63be87fc9fdf17c40118d830ffe3fb63a387c69f6b007c7da4edf8a863b7a7f5ce7509653fa63e284309ac716dc6b180869fcf1ffc7f2cddf010d3f8e24c87b687eb147428d801b1bda0fd27f0c01500f13f7e0958cf69fbb002c02b4fdb881a1dfa7dcc0231f713e4e2048f929fb31284774409582ba02527ebc27304853f5635484fd09650c1e183867a9fa7034c00480548fe702f47db46b38fe61aca7e8c09f04fe025a3d9c7cd0f653f3e22684688ee31dc40c44fcd894a128c7e5c52d0a7e192a7e4c03304ca026a7e3c46f14bd35fe019809f1afd03b607684769d0f08747434fc59f7e12b27e1c6590a8d3f06097849b02e213743ee87df0ec21ec4089800907cd3efe3ae87d89eef06fc7bb445588aa11d279ec4e71e793ef600480d29f7700940424fb983ee3c2601e84231e113e9e00f8fa703ed3ede0b8849b02253ed60a08f619ec23a4a7d9ce6703113ec600b81f29f5f00b403a8079043e02d27d6c0bd01a53eae0238d729f53150c13c4d838426360a085c31302153e9e39f8fa59d6637ea6b9c4291ae53e8e27284aa9f4300cc7cfc27301353e76019809a9f3700ac04e80949f330a14018809a9f2f093c0434f95838a14827bdc6571ef53e4e29a8df680fb02a403e4f918e9e365c78b4f8f803611442344f8d8a1613327c5c66105c93e260f681f10a820b827c3c61f0d86172a7c2c39d05693e0e35284aa9f03))) (q (q (ReplayFast.packedGroup 6 0x11cc02385568a77077c14e891d01d6128424f81b302ca058c25f84bd0a763bac144871d0b2e387412189870026194c1f0459785320a6c5fb8e97048e004c1f086531bfe1c940d183bd1126225c117856b10d914ee305867d0e6e068c5f985f90b2d077e48e80eb094206cc0b28163097e12f40ef853b0cfa22b41df82950c261ccc6ad824913cb004c1f049e38be210c2456c8ad18ed269e3b287c2915b2fb46398c7d18f6097c01284210ccb021c2f887528a77077c48e80eb0942127c0d9816502c612fc25e866512e6261c70e8dff077a3bac16e41df81d606cc25f865312e631dc250849f036605940b184bf01d6194c4b9891d130e38745f68dff0346198429184bd0256125445685d90b2e194c4b98bed18e631f412f8a370a760a240ef48ad804a021475987bf0e9235943a887fb0e5a17b46398c4118fa097c05e8f0b022e10842de83450866135c45649879ab60e243984973877e184c39b491d81d618dc317849f036612fc24e8fcb03fd232610782d703ad165e42588d10a4f122447241b98c0a172a08dc11b071206e20efc6610ca6077c4f289e3090e24120efc1df019a27ec24589f683bf121448440eb836612f46098c23052a077c68780eb048e09b412584bf03fe12f40b281630256127424f852720961f240d18dff0b12269a293c1ff0c0a077c681859717da2b545f78bf317d63adc16b852717ee17fc10789a3114e288c03782308b2f07fc2cb849d093e2bd47e5459783fe0a2c29a8523093a127c2cb80891f961d445788b070f12083c2ff82ae8b2f320c6348c99004e083c16b808b1abe075a0f4c5271d6d077e339866d08f103ae6098c23052a06cc0b181651a1e091c14481df093e12fc24e80eb034637fc29e89871de903ae0d9816502c6304c687824718460a5414481df03d203ac0f08299097a06e42cb860b0a563adc70288c920ae155438d8d210b3523262958eb705ee12744b9807b08ea162423c4597893e06cc0b281631826343c1238c23052a0a240ef81e901d606e41de8299097a127477a82f7119225cc23a8596919338141ed905707d6165e34384788b2b03a400d431f919221dc2b588cc83bf304c61182950366058c0b28d0f048e0a2425f8d03097a24740ef803503e5077e14a8299093a10640ef831f1d6e0bdc17490571c0a08d42aa860b0b2e165423983ee8b2f165c690c3eb08f10c7e14a82990a563e5418f8724923b304c61182950366058c0b28d0f048e0a2425f8d0312e624746854d0f85a2071475b4d0b837e00b40f94d0382f20b8418a8dfe92e700b424e84a10832011c4038e05018e03a44b98eb6923b08940d9802d182606fc12380eb097a308c25f8d031f2a24743924d03893a3adc6e782f71c0a11d402f81b90e3611e2611cb1914f9304e250849f0366059425f8d5b1d2e0e24399873105d6182c3434b498192288a59dc03d1d912cde3b2874f01152c6620c8a738ce219bc2f54a338cc60b8a11cc2390b021c74518c25f04ba340a2c0c5811a420964685458184a6093c687423997da07ae38e8c23049a304a0d9c1b3094207ac2c08239072608f4792817c847316040f581b3146203ae2508a3302fa0c0c07580e714fa08e400d458183d606cc25085811e52091c12282d1038a0a6c0be83031d6e28c6360846709a1160625083b90d8e0dec1bc84d1059a198c1c9817d060603ac0738e691d6d07ae25081b31bca004c58a817d14e63b141238f2907721b1c1bd81bb09a2198c51882e3005a07ac2c080b294e7004c0d984a114e6098c14a900894e72c640d984a100262c540be8de514e60ee4363827104d2134459b858186060bdc82586110e6e19542c08f951d6d29ce0198b1914e63d6401a8288963306cc2508013162a05f418182f716323adc28d8419093a127c59d85e7052a3f2c0f483d520962cda59dc1e90c0a18443098b37966e00cc01780b2966f06ec1dc83bf1b5a0a2258cc6c10cbe134258ac39707260922539c6130c22181400981b309423ca4539824903760a6c2ea872702fa3e5426882f70606119c75b4aab95562c54489847f12312c56241848114cd2aae52d891109162982539c08f051200b40594a3385fa413a518ccf7011e0b8c123837b1e51269e30285c70b321cdc7e5898785d21a1a4b9c5591aad1b7e43b880b119506ce36f84d108ce06ca21ac421086925ae10a820f17751c7612b825104aa302a0ffc6050b8d06ce36f81b50942127c1dc8389077e0ef40d981ff0c0a172c139826d0b3229f414c871d0c0a25ac82543078c9e0c1a4b5c5c707a213424aac56b12d51c7605986050b32171c26884a1093e0e2424e871d0a6a0f447e58801045e1a1c70b82f70e4a011c23a8aab101624dc4b98111134d202e2b9856914e51c7630285990b8e1c74400c49d093e14d45838fca8e3b02cc2e384d10abe08bc38e804707a2385a38ec5c709a2127424f84a108e20f447e58a331555166620c83b38ce219bc2f141ff8dbe06d41dc83bf07660ef420c8a3103fe17b4308860b0e3a17ac145829909a2116c0da84a1093e0e241ce81b30b32261c40580b319ee28b4125895505621e143c487570f8a200456ec421086120066418b8918d204dc01180bd1001255657b8eb71f2a0f444aa84e918ed28b604d8013048d202e7cd880b17f228b41258247037e071475b8b37049e) (ReplayFast.packedGroup 6 0x222711c6ad06b105ce1db8e228127058413d8092824703040b981229e6f0c4416e4f2984d22432792c4af1e3b36640444f0b85062c622a0c5410a5e192a77ed02f204910d6271843487bf00bc1ef4e698bfe10da72ec32d0489186630c84449c4b1b3c28481650b9a13342a0852f1d6d386e1368e8c9bff3a8420d4dd38a6e0a147a34dcd850e02626e1c3a10569355e05387809a4300f42378f3707cd340e0a584e7092e3b02611c4ff085d304e2048df6966f0fe41ec4b19837e0cb41234b1584ae021a540ceb7099129f61fc83da94db03946fc4a41895e3cec3ec4a3b815e112222cc0c508b128de32d8468940b140407d888b086d27de6e9808493d7410404449e98bfe36824f3c0190182279658a817a93c300940428ddf0ffd277e4ef82ff0fdd277e0358df093ab17ec21b49b9831e370c6fd499b80da06740824987820a11e24b9c6270b391e3601983e0807700ec3c6491d940a12244fb4907885e092c7f248ad9c9e22663e1842e912f378404248938c0210da448c2d711e1222e7f68e6c90bb10a478e480b81ca11d20e4c1c903960d6a02acffd00a920060078fb0878b0c646e683c48fd3107c3d4c501085d1e2e7d880728f0700bc1f0474b906e215c066885c8e4b13c40c74715829a1b7e12c808a8d83130432d86d08c7b059c04d45eb80e2164c20645d188e611e22cccef50b2f00d41f0457b901626f42b389b88a77108481b43d7815e1f221e9c0bd004a2cdc08b431f85ae2cc211cc2cf059a15ea0f5c59703d5046e0b2837881d703ac4f889e7067627aa075c0eb13d20d144f040eb867e0d344ef40e3803e1d2a034c2370f510196070817c80c7018c03480eb01c612ec233823907ae019417883191d6e1cdc39885d11f290196071823907a6412c1eb811b00d212ec4b98467097a019403180eb093e1284084830301c23adc7ca872514fa261c05983b9036d08e607184670976019403480eb047237fc1de81090606343c06f423980c6038c2338069097603ac6dc8065093a127c2508419163229f46878eb7130e037c1dc8109018e1cdc39882ed003617447ca83d107de01320efc28f0f061fa20d4ca3d148211fc51d411b81c6119c25d84bd00d203ac24f84a1006636ac04d81a904de1cc46ff89870cde29f2071c0e309a2058c0ef40e38cfa0194031806901d6127425086a50d8612fc360831f02363c8467b80331b56026c1f080a50496148c2a382270c76071428d80df01c608e451b8a8081c7128420c8a7d1ab617aa06fc0e301be006a11cc28b046203cc063801b006e08e429d8ca512d6248229dc5bd0ffa1fec3c587c5055e14ec106820f171914ee56e8c68847331f42de8b830fee1d0472e411b80c61b0418f84bf0d8619f4032849d093e128420c811b07c208e48038ef506060bf42cc86110e4e02cc0be81b6863f182c2a985991d6d046e36086c3093e128420c8013006a046c338831f14fa090c6ad8e1b05110c7e14a829b05123a5c12342398a8e071428d811b8472178c2f38d5b023508e63098715051217ac0bccf39048d0196075849d09423b3c07f802f018e05e41f083db00ca1024712801b038a077c36186c10a8d077e33e806901d6127c25084d112e6261c0cf87371bfe181470e41798942127407580ff018e00bc080806300d2127c25d84670c7a1cc4396839d07720e240bc85ed0c0a03ac0318c230a760a2c03489730942127407f80c71d9e0c7c0ef823914d918f633786e31a1e3b5c00d431f80d225cc0758ecf00c6127c250898718460a2c29d8dff0c7616641ce85ed0c16151c0df8247049629b2031c06901d6128416982cf05ee0b4417986371846091c14a817d11163b3c017801b00ba019403183db1bee12f425d81b70e4a0ee431e82890a7a0c7c583463d8c7a181436f8800911f00f457d488b81d6222617482f702111c6e14c829b060919f60b286c709a115ee0b283b90d8e0dda047c20f13a901a603480eb064219b424e86870c16023c0b283b90d8e1ccc2a98eb713360b341bb45538a5219f2047c06901d60c84343866d1a1e127c250857b02c63b3c084890705ee0bec07080e31d6e3a5c00d8553145a1c6c04781b68af70c84343860b0cda343c2508419111215ec2f385e3052a356c12385351df922261708d0f0cfa3adc16982cf05ee308c1238109052a077c14481ff8d8607fa33ec5531f2901a607583210d82195432984d103fe05940b180688b2f095c2c0453b85320a6c6b341df9c4a018c68541b38512223a034c49f09423bac1ec83e1002601a408482fb1d2e092408dc247052a0a22075c4a1036612f40b284bf02c603ac08d86110f9202bc0d187370e66194c6ad81ff1dd60a244f28246823703ac31984190942127c0d9816502c612fc24e891d03be0a7429d811a8aaf016c218453b83660594250849f05363a5c145812b0a76077c2ab825701121d443c4829d123a03ac0b184bf097a3bac144824700260f8433086531bfe0e740d182b11116226444485f9068a320a2abc53b03be0a7448e80eb0942127c0d9816502c612fc25e855705363a5c77582890b02091c00983e10cc2194c6ff81a3112220ec06688888aaf077c14e891d01d618cc20c84a1093e06cc0b28163097e127408d453b923a06cc0b1853b17f1046e70e8d5b1d2e046c4c385eb05f60be4059867d0aba)) (q (ReplayFast.packedGroup 6 0x10a42aa9183133a1b8c10d4449815e11228c1c625230511262868448a30b04d46235183885215546b9859b133a012c33f83050dc70a5c37185e4a1a310a42aa90d0a303141c8254e9982921aa474c4913922e210421f8912a2ff12840af84cca2fb17d471b517b844a384a8bcc4ed227945de2738de6a2eb3acc3df8adc824b05640924e03829e1aa4701511789360f4a7dbc423222d27de09789f71f6d063e1d4818ea2e70cb414449678ae2259a7dbc12f1f6d45c60b284d0a2df093c68a516d826a33728b5c13516322e828b4c7531011459e16782d1049135b60168d6ca2cb03e409c80d2a2c71a941bb5059a0b237528b0ce090b79457e85f8adca2bb1f54216515b84aa1ac42de51599d0e359c03d515784d20de271cc1bf1c7145561bd823b06ed454e27488dca2a31f542de438b87160f0a8a7c0091d2545363d690c4a2970e8c67f51498d621f420c3c171030d451e3b08fb6830f04c40c3512d81ee44b20fbcffd03ed3f767ee81cc9b8717e412a8dc28a43070429051458262063a836d06d1d293be61048e11806209ac708481384aa1ac40a58ef88fcf1f9c409492d925a2aa42418a8ea2871fec2de40c18182006a8a0c2cd05a207ca89fc4311c4e0aba10cc22304320c1289ec46f22552666153829f13313a5612a8e94831b05c40c6513b88b6123289cc51114c944d646b806d12450636098818c9d3f095474f50d9893244d23e8c18f0fa212ca3cfc79f0ff91d9e07a87f30ece1d8c3bd874121b1449e89385bca26f003406c5135826612b2899c0e101821b6a898cd650fe5081e0e18206a25f057425084cea25b050c0c7475581ea1fcc09680bd0ea944ae0b8849b09b9449e89382b4a25309bc516c32d02b628b2893cddb0f0904962508124a22f020488b5125865a0de2891c3350d6e1a8a890c3a90569447e24c813d095d44761db837a9fcb3f94218511b8ce20fda88cc27d2125445e24d878e822b05c408a511585a60b3c093411982de0462889c1bf02f13da62528f6886bf07d41af85cca2231efc21a50fd8cee124a864d02f0109415e36290109ff719c47fd48c9a1921ef231dc02911910fd631d83f486130aac1844d21884634824f3c9e702e9383620f8ff087a704d41e94d6384ba358a03fc07f1c1928c612b8a30a03b0bd482b40638a16018a225c62920390f3e1e7844aa02b09c487e40938146024a58cc269163119f6285867c84430984110435f86be40526eac1391ba9443e01983da94670c4c5194ded8ce637b216dc64b05b607d2886c6cf221718242e548ef91da230c38088eea21312840ac84cca20f1b3c2e64f3f844a01ea165c2951cb90b2616582c91e7d0e661cc85e29be714f46f9510581ea0342881c3fd1bed440624f8fcaa1ff12840af84cea1fb0ca412250fb850e025a821c497208543e62138da6a1ef13b4237842309b943d600583e6888b18842224797815a1e5a879c3210d0935ee01784091af501f603e807702023b6476b50f18a7642fe85f87bca1df140473450ed884a0fc2875c73b134e1fca874c2731e7100e601c87a30759439e3038446896f12dc20d4819884240d239dc4210f511ad639d88190d6939ce2138e728fe704b43f950e5850a1732871cdfd0e8e1d747e94fad825a3eb2870c42507f2111286fc8470906235286ec6550d01436e7238ddb095a10542db50d980a6435e00581d0a1ab101486750d3883e007c7fb8086a1a3183c6cd50cf8a7a3a8a866c3ef133a3d2a865c7b50e8e3b22864c3cd092e108c3c750c78a460f627a9c7410f8240d2053c0a71ea5431601e8de8a01f101480750c3a0d61d32860c03d0e9242fe3d68de8a17b12b421088999b2e226285dce6921733fb4737500389e640940a78461200542de7d586d4a16b12d420d50b38a7e14b475b8ee8a16314d41ec50af805e0ff41ed50ad819239b2855c4050c1a14242138440a15311342384ed18be21ffa3cbc615080e35a20bcc17904851a4e127808a881702842058d8a870b0e1434983270f2e19a26f4c4231da119ee28680a5088d17862f0841a8757198c6f4430d861a19ea184c3090ae6193c38583aaa03f195480f45918b22271216fc65d05bd429e09a8c4ca14b194434050a3821a1b02850c6530795427e6af81d4a13b1b1c26641e3862219840f182e2a137195c18a8686a133185480b461f8c3e425e36285caa12b1d0402950938d9e172a69fc4df08650fae07783eb1a7d42460a0808a9e73028479c508f8632041a6cec2b51b3a0222846c6550795422e17d8472a11327044e2807aa10f0da41e3508582920222841c02d05b2088c0f6508184de18f283fc16720c541f60ae809aa0f7094c0a98088a0f313cc2194f97804e3e5a810c4a1204141de1458f28a0eb1b343254e1f8942057c70f50738e9a00ee3a08e70807300e401d5071884a106a837c24d1b8541b61458e4ca0d71d04764506984de0262831c03120c5419e27d8432a0cb00c41408096a0c70a0404d4d71828a35c2711c3a31c4541867f68436a0bf1adc325505d807a3fa43ff42dd86260b7282dc0f7031141661928e8ea0a339d4257504f9f4a10da820c7cb0f81233e35688ce9f4b3e943df4d838046360a81bc4250802402602383f2a00f33440684241848200640934fe99fda015a7a3c7ff1e771f043a08ea49e7300ac04b4d9f9b3e) (ReplayFast.packedGroup 6 0x416e276905aa04b40940a791c0a19700f486590c49fff394c7ff51fb84de3e728fcc6b102a212ba87bd10307fa011c1fa8d62a17f42fc21747e19bd21f8487b51f782ba09fc7ce4f8d8d863e328fac1551f3547ce291878c9ffb1e347ce85c5099d3e0e3c685c708b63e0a749c5011ffa3a4a8ebc2870c79438e23090e2a0d30584834512b8c263c02833c00f07b5410e1e58730812f025c00981789f6313ec2fc90670f7e391c6ed88129f4b0a1c36281b89def09bc4954dcd84ae42143a8874f0ff6365c78784151d31358e8818f19215d2d367e585c6967b007c045451f82b6418a100c2010a3e15722ddcef70b752cbe2c18da4965b150c20940eb849a03aa595c2ff05da0422591c02d1f6201e2577c543006a07c256dc02d03e20c4410c8ed7018121be36181b8831f13f40c742a5910621d4152886e957b03644c8c48701a114de2f8802704ba358c2088fe4811b0bd41748857011a14dc11a408d85a20b346d482851f3202340fa488f8426083c55e485785a20b34018828503d90b4e0b08dcc803b007442b8b0b15ea0b4c55b8f93160e17fc8f58ad5111e2bc48f68da2911f3d7c56d806722550b4e16991eb15a90b4e57a82d105a622344478051160e08548eb8e20911f013c447888d1c42082456d90d313222cf256dc2d1059a150c0f94857a3be2c2a028c53507f60f7200ec01d10ae2c2a00ec03315aa00d45788adb003a2bbc04387510e9a1dec3a0875915f20b5c0a68ec900160142577c24f04b22ce48ef8b4c95b700bc55b498f85ae263a49ac4e3208505b60b68b0b15de140449a91e70bf210da49acfa5126a2b520b6c85702d922ee29a85c682db2be40b6814323ce05b41d0829d05e60ba41e08935085622ec05a889e9177479c0b683a105a20b3c124828b10b2386c14e82f305d20f0444686a50b8a24d48f3829d085602d445d8adb01122b5256dc7510f121e7415681c915e12236125885882db05b442bc27110b105b659291e702da0e8c597893515b6094c58880890c0a1d443bd900316561b0c2e385230a8614d4591863b165905b649a91e7053a10ac05a893515b62c9458891e704a60a7417982e90782227c44688570b8622f4300816d165d47c607d883896670b3c7474935966624d282ec5f920b92cce1378858915f00842ff821520b9227e16782cd113e22bc1a288c093232b0c1068b32926b47ac8f38aef053a0bcc17483c115f20b441678249048e092c747829d05ea0ba41d08991045a24d4578820d156d264614591e1132217e4585499187422a1249ac2cf059a264449a809110e947be05b8e5aa3db0a2c8b351eb85a20b3c81951e9882a12c28f3d19f15e947960198e048ccb007c33241d5805207528f1c27b02d147860158f12a33f0b44167919ea3bf0b441678267048d445614582489c170b441668e0a962304ac0a78135165644545884f61842639ba4fbc01f13ee04bc0048f60a06305148184897804a225a8eec511118d3c4e16882d31e25476e0ae91149e77107c01e8f3b1fe14766023912aa3af00dc00d506ba0d61f0242cc2d1059e091a42bc2cf059a216442b833b10b54756143809aa22b128488a51d3812224120b6c6c302d947461098e6c8ee31dc473651c982964722888c6c719051fc61fd90ce8a671b6c0af8c828483098c12041e98a6607a23e1c7110fe21f0a81cd03922213d1e01e8f46a39f00dc1f351cd8d4a12ca880c49d22011e7e0a182d704b61aac3cf41f78a0207da3cfd19b0f3e16f28e5c15123931ac425942418942057c12051c78cba0b928e2c67708de2a32848c025212137ee75987bf0a751da63b487f28fd337ec75987bf0fd1470e0a78e0123833664818473b9d661efc39d512b805e381236fc0270dbd228e3e184348fcb0b5c23788a28ed344ac3b487e48f531ea404351bf8ac615ac0e847658fe61d943e18e44a37b116c3c146418c821b4a8ddc02902860b5c06851b988de2a2a8d9c0e508ed075616b81d4a07b140481e509f829a0b5c84f808a8fbf15d43f687c08f6311bc0b8912b093604c43ee87df0ec21ec48d98112a36f1d6c3bc42dd85ba01ea7e0c4ed1f813b1e2fd8ec6a2ff0efc28581baa0eb1b3c8bf46bd8d7a41d28dac15f226532ae0a08135195536ee131824294e318e46dd457b8af629d4538856b137543f627a90fca1db011c20090eca36700246f44051839a002402880d084830cb41204bcb829a2f2a8d8c135189a40b6250816520593b6e76d817897bf138c2778bdea35f1dd40e651ad8d5a208a8d5c171188d3fde20f8ff6a353070c12443579c3606fc19285cb03da1a9416a8356a34f148c7be47a99d661efc3d450158526405230dc61b0b91469619081068d0b3dec342865303e5468e338866d0b3540860af9020a343109c2f4519f852a09228cecfa50e75466e35583a506b518961df86250f49466610482be9b8f1bac26d499d8aaa21744ce85e3073211cc32086e686f30de46e38374a32f0a5413182c0a287098c7624acda2861d42565c017002601d2182cd9709610a465668acb0609085e10b8291057d42660579098a32b142426651938d5616f28c8c14d1a71463e33785e4a31b125c2555099884e42628c5c25d04be31928c4c2cd059e0dd28c3c4150955460e35588e68dc719b433787348c5306ec07081b6889318a4224421b8c4a)))) (q (q (q (ReplayFast.packedGroup 6 0xb34324906507861b4c55a8215110a21c443a8887069a2b063808c8a8c93191c31b82f51622151c8be855d07f221da17bc2f7052218441c586470c6e2d145a98ac10c9241942a38ad187f21dfa324c6430c6e1922560c38b052210f459986470c6e2aee2a3877e8c931b4c3244ab595a233ac56042f787c6115417a829105ee01348f24649853a0ba417983c316c633ac5a5445585220e2c31b864908aa2bfc2138407221e3fa4234445582da00742d28e3a852317b4148845515aa2bfc3fa91d915f51fd620f916888ab2b548f38291071617b422a801d159e2ad45ad4455a3ce0a441c585ed08aa2d6c8f68da1158d11562f6838b23ce0ba417a829d046a2adc40d801f0ea23f9492c87fb20150a4630a8af50522181c30a838b0bda2aec3fa8ad505d20bd4117820905a20b3c124885904d20a2c6cf845502822c923fac5ed0c0e18441488b0b05a20b34574802d03da07cc29182d1059e2c3c124826905161fd457c4ae98716181c14886370c8e2ba255dc4270c8e18dc55d8ae98a8e104a55dc0ab005a18dc324840707b6369c23442918c22181c30a838b0bda48441488ae916c22b3c55ad1ed1b410a4617482f5046a0bcc17b9259222a0a4455a8ad123da368c3fa8abb158209a442c511585a20b3c583911515a9450629182f505e60ba417b82910a4a450455d52598a462c1c292914115e1445688a8da0a423185457a5141806a45028bec8851102158c43f4fe9980238d420392109c773b3c32386371c762ccc2a34e3b8c6e1924234878c959f00745638607159d2c468e082f505e60ba417b8291041e2aea1c5c5ed0c1e0e2c5889259156e183c301860d16be2bd430582f505ee2c3c8f28037009a0fec71d8af122fa08340118fe8a4b3183457f4b1195aa2bd416882cf04920a2c55b8e2d0ea21e241578209041a2c44578495b803e3f923fac6ab07461fd42de438b8c161834301860f12b62bd4321863705d20b44167824910b209bc1c586d315fe05b404e9258916b22ac19d88b4a4b32c3c57c8ceb8746227a3eac7d5208d256e30786030c1a182c2018b5f15fe2b544048af515f6107c75987bf208e13bc587493792b624dc2b989589843308467552578386091a69cc02b0c7930265b68c1b042630224abc95712b5308627384e319d1006600c824892db0534642438d871a05da4aacc21029e34e249ec66d0cde1cb22b4c56912aa24f42b3893e92ab15cc4aa4569928225bc2b4896c92af24dc2b58956a4ab0c4c0835253803e378a1c4c69b07114596010846122c9494633b89bca49f35943b5905a9fff184428947d99ffe1f62800c6811b4a19442e34e7ba002052473d524d80263c7a925cdbf0bc9492614a8244825303b46f6847108a604a2923c46f09d61232922c60708813fae0958f9e9fbb0b5c002480d9dea1664325866303e91ace1398f4e86db13ec7f58ff0860f13141b686d683af193c18386b31019073e01187850f0e1dd43a08fdc800b075c00281cea1cf1a840bc4bb9a28e34248738bb8a28f451c698820d17b5451e107821317851ec621187b0a27b13b424d8171084644f43f087dd0012451a6d9c6311b65490e18d86868b77391c6ed85baa48309bc121523f8bd2178c101855ca46f04ac7ce4e8182663a02779c0bd0932008491b4daf82aa33da558c469089e106a50ec519118d286677980d2940f00840fb4a01828a438a02ac03d00a912f625e841a93fb12942518ee083370e340cd817a9303287450c84d9130125fe19a824892f7142422046a388321a8a4bcc97913fa25ec26c8a0692f328044bc84d312fd280626a84d71401293e3768daf1562293a87bc02f21ed48f601982731f3e48ee4958163016d36160118d84a47300bc1fe804700f12f265e491c1841a439e10a8c6c97932f241078bb29f6705c47d946ed8dba1bb27dbc6f72381098621390e6842f098410b4e0b879a3eda103c299040d1d5601087548a5f14bc77d4b11806a382a22ac147162103a6074845496bf00745af4a858b4a2a12712c2831c493f4e0108fd2a12b1ce43a24fbd841a007c7cb8d610e9a002c84a40538eb23ef402949eb89ee27aa91bc4611d0a3efc8b24e8589e63a1291aceb30f7e40d2919c0a91af507de20f81f6a17f108c01e84e9217d3ece3f984f1025a03d47d95231849e3f92917c4091c7548b630285c880a300cc0284efb83823bea915c16319ed48a61068a0484370fec10d52278f56003c0285225842a17fc502505d841a417202ac41f00a9438e01084f301f2438a911c6450a8d488612881d0a43f178c1cc8ea09b1710146c543ff87fe10946b98555001e43341ed521d8a1a412a90dc3a9191544862fe9120a43309946c4cd891d89485e322863308d143e605590f8a42b10147395213884a0fe46d352118986443a838c4a120e1483e2508d92a1f3101c87c42cb84c60b2a8b7c25722dd3a361348e8c8d0b1a142ce4f25829e3c92906c67714e9482e33b85ef14e9482627091b8a40f054c36f520588de17cc5455203892e480623786dd09b528c624585788b0328c42c051ff872e01928fec017002601da559cab11b5e29465588ab28ddb1bb46d78ab123f91bb637986fb0dda2942559c70515652ac638586f7156147f637986eb14992ac63808ab0a3831bac37a8a48875f0bdc324847286f30bac1d7839106f1) (ReplayFast.packedGroup 6 0x45fc23391ff00ca18941cd9042844304d4627814d026a050461e85d70de2009411082c48de30edc62142218256053409a8141187a35cc2eb829d23ce3c2c012866d09fe08843cd85fb0bea45b4017840900f908867bd824b223a322412e802f195e088466542c5858a1bc244fc67718950b1605488ef0452183c1628ed9113d23be27f8dbf11de10dc3df8eb3010e092c92448ef8bf6312a378c0a911de1bb430786f118953c2e4d08c428de319dc47788eb0de222fa76ed02f1f2d37be76b82068baf2c842eb8135004a37ba76dd0af08ca119c881804707fa00bc20c849f15d63c4c1fa864a9c771efc7124cb9884213bc65c4e2589fe39a26f7cc4d0842377e2fc82571fc9332e6d290dd07c132e658a8ddf208d2c8609a8c40962700bc2048c1307b614a429c84651d6e1af426641e983d23d622ebc135029a310c09581351ae600942eb8271220e169400e8cb90a861b3c1278b131426106c267909308ca3f2c58fcdef163d175e09a8d730d9e04ac2d2801d004a2c5c21084e91bc6092c50984cf08ca441c849841b1f96175c58fc32f0d4523160a78e25026a050461e80e3173a02ac5908b1f080e104c01783db021a485c32f864b089a43b44628cca9c4b04d40718b7d028204d487c8c3c9b4f19dc9234da38bde3b726cfc271212533560268f1095d719cc33883ee86bf09b41af4a13a2021732071ca13230a038c6b98141026a2bac61e4cb38cee13ac2484aeba132310247fc0af2425038e6b98141026a30f40a6812b1966038c47f90ab189523fe284829d009e157c10a8c4315da2bac36791952196127424f8c451c4a3f2c1fc82310b8e26d430e84eb189d038e09a88ff01f2038c6264cb394264612071c25701c52d3624e849f169923fe6b98a13028204d461e814d025600dc01e88ff199232cc3d58cd299670a7401282151cde1cfc7598b1519aa021c125835f196523fe01290ab11fe2c543a687411ce2312a47fc03d2156142401b829d01f2013c6218aed189a2bac6228c4b0d9e109410a84cd093a389411883f907e2089c47f4d73826a35ca509c135142635ce0a78c4899d7018c2664cdf849e3ef2509c025142632e66fd8086942b3bac7748eb70a623bea509c135029a284c1258a1504ba310c626910d1881285661f8e431881284e1258f7104ae310c5098cb710de424c65c85ed0c0638dc636803b80761f02509c90d1899284617782eb02f527be50889f10dd627ba508c6f70de228424f9ca1513e61c045094cb3997a093c65941b98d8a09c40dc4b1184d606fc5888e108b6b10542da4593892e1aa47d1436384e617340188f991c3606fc70883630b2533460ad827b1f390ac61d1824d05612d8e303900096c3391c80284ae813709fc04d4b5f81ee124a0fbc02303ed2d4e2718497217901f63078229015201f25a5c45b218d2d1e1338f86968b09446394b4388a6129a4aecedb0b9523de4ae894d019a23da16dc0351dea0b6a59fce7d208d2ce67378cd122c92cd62ff8d009663113c6c941fb84ae07ec62f4b27865e3a32592d027086907ee0fd824f0a863142577c439087a237a0fdc1fb049e31420fdc24b049e094c0fd890d9e160d7a0fdccdf03f617322c9c1f506220e4632e82e083f70a7459381bf1db6243470d8391037e21647af803515de07d42e483110b2607ec56d823496233d040fa4afb8bb6106a1afce1b037e150c01a835e95f318447614af589d64712360caad1f561b02578c67713b1156e4fa8eaf1375012e025855b07e52ba673e842c959f42e42184353892e3c5c1a984aa9577196c55ac44f08d1137620f846f09d21372559c3fb221e21761fd8d7310ba01247a54a6b89e6378a45ac09f1169295606f810693af102486749d5829a225a4e4c09f0f0126a63df88189343182488c4995804e3d9c6c148b59256478c6d548ab8826146c6b1489f9d421782447ca7d001e0fc2389c2491b76356a36cc4f913a91a0e20283dc8c931ac452046478e26404219bc183066d0e3e1c78ea0872f0e5c79346438caa43ca31bc6571ef11656077859488ab3e642a18f51098e43921f5c45b23e5087610e80450086456210ec07500ee08746b343c38d4a29021c5c1a314990c7e05e916485ef11bc54a42f58dda2acc52a4291911a0a42168c2d1059a00d40f642f3814624aa148c29123d61154148838b0c8e18dc17a82e905a20b3c1798b5f159e2d8430a8611168e08d4341821505ee151c12485d522fa10f453542f3a33e0e2c1798b0685ef0b3472042f385e60ba417a8455071608d414885ed0c8e18dc17b831f078645045998b110a8e21fa1e1c5ed05221154179838b05ee0c7c17482f5046a085432386371666151c92c887e863f190c31b82cf059a2cfc0b68dab1b5a05845a186d916721ac44558e8f063d0bde57a82e905ea08d41668e4105d20bd411a86470c6e0b3c1668b110a8e1dfc8f28037156e0bdc59a85251b2a26544d089a90e7e1d140488ddb0f1224ec2de82b506861a941ce837719050bde8f2878d07d600dc588863705d21a1c92c8af11392275c6ca847f20c10bce22a838b0522191c31b861105ee0bcc21e8b3315750bce17482f5046a191c31b864905e641942a38b31111e149443f42f398fe190c31b82f305d20b3c16683c30da62ce435588b5113d192617486370d060bd411a864305e6)) (q (ReplayFast.packedGroup 6 0x1fd250ec1cd17d1200601784090a7a08946b68f3f23fa20041898a54875b232c3058a1c80d30eb4034828e9adb10246b64e298bf235760fd87f485bb3cdc16e4cf9a23e30f25d8cf59176133d62f88d5c99c3184c6cd41cd839a3c0c62b81cd125609cc67090431b56059c125826b18be314c62a8c510bf240fc8af8add00161efc3ba81d491430b944504ce1839a3c0c6298cf519f2338267acc5318ae410c67a8e28a08741ac5bf4b6188ce14e43c641cda0d6073404f8b7e8f2b17c4768852522a107366298b61085602dc015908118ae107c5b0842b016e00ac62a81cd18be1e542fc84310f7e1ef43b087750f5a4504628826b19ee410c747514198aa40fc6f4800b03a9073662a8f9308aa3174628914109d217fc10784370f7e1f143de87750f121eb415a8de90746002c0008c61039a21bc3618605069a0d2c04889708fab17e435584ef0faa16f2158c4ef0562389c2195043864a41f40958c3d0936246a5b0cc5316c210ac05b8cf519f13c4e2798b3e99f3315c62d8cf91e2540fe29185251826317267ccc5f0bf2107c679ccf3086133d601591d50256056c61e8fa518b6315c24c8f93083e317463085ff09f211845744cf38f7e391c69f4b6196c2314a677c15118e52d865b08ce198ae316c62a8c5f083e1e542fc903f0d6217e47238ddb1d3e16f420a85230f1a116c27184aa96c310ac05b802b1f2638a46778cf319ea125c27185ff086a1efc3e28e470f12410c670824d041e0ad41d18cf904e63e7c302812b16c138a67c98c5b18aa317424b84e320a61efc3e28e470eea1e248218c51228238a2821c2850a86410a714c5ff041e38a415a8c610c0a3e0c291800506960d342574b358bf22cd28acc02b02d23e7a873d0e7048d450662a824d18a144de0199080a04f14941079026a2570fac2de511589e62eaa451c49709c612bc6cb88a2a20b149409f50f98eae1dd478a50f38fa61d6400150cf9ab6492213dc27b249a18f2863c671231d42f613d863ca1571034887509f84fe3d3a22cc49d08ca1162835d0cb18ad404e8359012a13b0e8c15a50839e123612832c42b23dd015601084f301f20152830c27320871e3422d8f9d0b9a04ac8e650419ea6361281dcfed10313b060a98ec0a05f37ec80645b98d6216e4207915ca057154c20d849f093a3adc77084670f19409e2de8005069a0ad2805c635094d38a62ff86d9074638a22bfc2e5049a263a188d0cb18490b8e331831105c50b7e1b882de83fb07f42bf8dc0a00b1d6489b4e3f8bf638fa78dcf1b1bed3ef630985e5225610a41004e898cbe3a2209fc6b1027d3e8e16b913703a928b61438a2c81b7116c1ef40d589c234ea001c0db000603527c3c8b310c20d0c45347df8a4a1f7c7684f79936e37042bd4f67804a3d9a7b8c4951b251c5620987151db13d9e032808a9e83107c1048add08de13a43de87c10f5a1f2c6f483e5006e15ac03980f30921341669485371a093c9e1dc8736968b096c5a24f17828e097c0444f13a25230f2708ce1119c5375e1778dd6857b0af46ec4f1182b64752407c373101d1e5612a8c5e8d1f0df43ca868e9e1f19b4337872e85ff0bbc17f82348d1f1a3c1be833f064d3b1e0148ec6857f059415f461f84fa187a528c6fb14a13bce09c8ef29e17108c8bc4ebb8dd23aea486c28312191ca62139244860f1ca41834ed9880e0e4a025c42900952b6e009868c859b0b3456d435784da0d5a3b3c0210ecd2676214899c9d8f096484f4e03804a380a528c5ed14a13aee2158d4c9bcb0084882463b849a18ea2c7c58f21b9371e1378d5a9b3b00340e647b3890e12244e84475808e010c23a43c985de0f22247c7b3091d35ce5ff8139185d190631a86409a7f126409c8e84995f0cb4138902a8f6313b43d849fb88423b1a4f9c5fb18fd178e2138203840637042f149ef829e2902477c6770a06299a102c047040a1572258d10f0efe116c29191610961234e14d824904860ca414448c5883e123c820842e913f376c72384f90d52461c787479b873a17b415582a48ea706fc1349082890b1214243848b13f5030602180c08e2b485c78c46f1885240ea1e0c5c51d750c5e2638d7483bb077479b42b9862e0ae41e04365861e0d941e041278ea6022200cc019024d080e2f182030bd11b362a185c88c4b009c38a46178c06178a2ebc3a1028e36721c9c02f07b50de64f789f2865713e43ea8f22827f126409f825b22c212ba162c46f1b8e491a09ac283220d038e54f8aa10e022912032c0e3026a01945be42bf8a1642720f4c61703d10a5e031841a844306d46f28686842f3b6c7744065918a01948c2417386560dda032c13515da050409a8c3d0bae02a410b812b029a35cc14e91e700ca088462186cd02e60afc2608681052e227c627429791a6032c4264217829a04d4621813515da175c0a08135187a0edc14e91e7052e01940a68d7302563c2c0548d67057e31346258537042e30fa14bc14d026a310c2108141026a30f42eb812b1ae6009403286cd02020a5a15fc02f08122c4c26083da852f02a415f80871d661efc14b82e304c60ec41bc837505860e4c2f68d3f036d0a5e1d880a9043e09d414b42bf876202a412582c5043e0a5e14b82be858b0b8c194837484431b1c62140658256053409a8141187a35cc2eb86f1044202a428581b709a2) (ReplayFast.packedGroup 6 0x3fbc63e4f8384a209346444ef9a1b2116c8554d338be217fc6994ecd852a49246ad85e49d4f17fc4414e7798fa2e3c6c28c6e9193232440c4e319bb63c8c718889e9c7b1ac48c38e9e9c4f389c72248019e8e2e121b0c1f706c2281c4008bf6940f0734503841f1fe207340fb83610f821d0471e48019c8610ac05a8800940f07dc5fa83619c8607345038361083e3fc43df876120ca48bc73b8fb118f539de7478cf7190e0c940ad8dd51895281e0e68c9f245e281c5c5485f8a0241aa1b0c41f039a39dc42f8ca51f32150c7a8836121c9217e27d841f1ba610bc3e0874110bd39de6508dd3193d16d62da83eb239138f67538b6490bf48bc7538b8e8757384c1d58e6a8b6b1ac42da885e9bd33be450241f781c22fdc0e680e117d607dc5b2802f08120f6c22d88c58a02231259dc6e12245298e7858be691e312844784a1f8a462446138910691e3057c65740e181c2075e20f81cd1222140421787bf0f7a1d5c3d687db03ae23c46f48f0b0012312c07b91bb1f0523c60e68501143d075e0eb81cd0a02107c21787bd0fb624440fb842b1e162df43ae88f09223073463685011222287e204910f08b6231623780f711892446280841f085e1f043a08b3b1701075e71e81d7194a00cc0e691d7190e11bc3d88c4b02ba12847fe846721521a2e0a182d705ca25220ebc1cd1c7a07dc73b8b61039a14040b6842b161a2e3c23784091826443c29490eb01ee11948548c4d0c96296c488815d0d16145c260913324aa46944a986e914c6287c530814303ad39de2158603213e14d47c988bb016e1e342638daa9c7b31b48658b811f2631ba478cb8d020a2d8407b88f09c1b027c7664b9f8fe62e7a478cb8505ca096c16b814311e2474c41e4dd180464172608c42b247916ee08285ba967f0e8421b8dd1225922e67f18c7f074a31ca2ddc0f710810eb67c98b80845b0bc4180822d1ff50db639f875700050c2612d86b1029616ea070c0e106122fdc0e688b909f60db40708309083e2cfc2048c111fe21efc72383ad17da0b2c6818bee875b10ac14e85f9016a0eb2608c41f039a2f9c7f88e3d0f792cfe0e680e106122d940fb8bea917303841848bf486db03845fc83099822073445c8309167e0db47068e77083e3ec47c1d129190d38367068e779afe31ea706c4fb083e411c3df8e4722810db60e6841f0812304c8878e771c1a443c22d841f1afe44a463986b102960db2706c45b0a46383273bc409221e116c609852309f6107c70688b5188243643e78e3d8fb63c2a706c4fb0bf2411c12887bf028a436a59fc1cd083e31b459f8e0d1afe318a706cfb11bf92cfe204910f08b613ec61f813309322cfc45a8c629bfb44a46324d81828a3cf2608c8b9061232940e68409028a443c22d8b5286fb00a4126837c91730c2464f8ca118d635fc63c88b90399302e00681d4917317e41288409221e116c6098523083e10ac60587bf1bb616f445c8c850ebe182c2789138917344a41378c491f3a04ac01488b89817140482348b9817a1d5c73b475d99a2056c362c0b71b55146616b84fb08c203dc6fe875d00050c260e683091e761b1428c48b196fa44a45c246c5839a107c36290451c8e1d845c1826524920c946ea8b7d2252340c5c2485f8d6238f2362c1cd083e10ac14e8fb1016e3bdc5c24519839a0c2479d8b8e86fb050c7d1430998d607340fb8b8a83070e848a240e181c2060c7c98fd117ed00460088fe08307073418480e106fa060c7ae80e086fb073484f8f3b17190d86095845b1c190c2607083091fa23e4c61b430981c20734184911f18210c260e6909f18da3ee45ed40e1839a44547c180e11f262fda070c0e1030731b40fb8b7681c310ac05c84fb0c063d3c45d8c0b06721b141b8836106d60dcc28c88a511ba22e4458885f030a0df40c1884710d203846c08df111be0c2443e4c0b8c0622ec352841f1816052c67cc46106d9302e5b78c7319f2302a7c1c1cd083e3e0c0158f931fe21efc7238fed23aa056c8a0cd3f18953fb663d81cd190e107c7f887c70ee613ec8354f83839a13ec2158f83081a3fb27c1c1cd09f6107c3018ff10f7e391c29a84971f0544560e69115186e30447c9911f9f722dd288ad1151f26327a88ac1cd08561acc1188bb9081a140428889b4a0d70e848964fed816e47727f1c3a124353836352836c99f338347f68d8486b7093416b86ad06b5168e7238133093202042d184ae943b1a948bb408181023f8a0e6c1cd18ad07ee0128dde839b07ec7218a1d039a2fa467c906a9adb099c14a8f75048a21bc100924a99f307ec0e68a1d17d231743048c51004e33e488c8c5504b23f9c2fd8b4718c133e60138609083e316c6b684f30496096421785cb18aa1efc35282cb1c8e33e2835cc5118ba14dc62f4ba3826e30f250ec1fb1c862e8c7c98a1d18be0094628904384ba40fe20f8d5c9c531b843994d6d883e29ac62d4ba383f6390c8358a1d1746009c0fd841f1eba2ebc12e8d5c97630cbc12241fb98a628740e6906b176207ec21580b510022dfa672c26d1e9d2ec650e8bb103f707ec3fa85ff18b92ec65d88f93143a07ec6b68a1d03f6107c67280271abb13a46f14bb1943a41ac5d88bad0bfe35725d8cbb11c522eba5d8c535004a180c0fd841f1fce378c3008bb122293cfe0fe85e69e6f14f48bd4d6d8bf2))) (q (q (ReplayFast.packedGroup 6 0x47d40198f9f083e3d4c73b445f813e05546d580a323ea043c20f90cb170617e421887bf1c8e138c24b91f9116108de0aa8f20830744a411b40f182aa3e82070c20f22b900360108d85041a0b5c078873f001a46ba04fc41f07c607540c1869501c200c422f81cd0d4e1e0404f8b7d007a0084749445f9c5e3102070c45f0d2a060c0ea8c410b0a3b4c04183e301c207322c2c1830d2a31046bf8b7c88bf1a540ea842b07c616143dd845f18991eee2c2869503aa22b4626855f07c61eea456c58503aa020c1f18ed303ed228616b91bb10bf00340e9458583061a54661885f009e161242fc6950d4e2df47e88c4c8f7709fc3048f1f21261c961008ecc8d4f060c34a8c4081c303842f88f468d2b43ac0ea83e3039a058c79081d507c6073476781830b9f432c5c145a380c60afa2c2cc1103a9117e3c0809f0b9e3b7a0c1c1d508be107c0c185f908621f1c3b983e3039a1614019885f2102310a2c2c18308be107c2fc84310f7e1d841f1869488ab08546e1418387c6117c0e681d50306168c83f845519120e842c24667853a41922c2c1d520fe322401e83e3039a03d475281430e86393c392418387c6117c0e681d50306168c83f845519122e849178cdd0bfe16122d1c03303060f8c22f81cd03aa020c07085ff0b46389c65b45a388be0f8c04180e10bfe00cc0e681d523ae310c2c2c501167d060e22f83e3039a07542c2845520fe322420f80f70a0222b40c1458587c6117c0e6808301c213c42d187f288bf161422f86668b0b07543338ecf16fa058c67b8ecf02c644e47ce824b083e17e421887c50f121efc3ba87571bb62e045c28029017a409c09b82d7171a03645b0845b05ca1e3488785851299199e0ea86a70cce3b3c8658ba08ccf199c0ea46af881a26ea353c1d502c600cc33380bd2272322409b86a701e23fea353cecf171d199e767829d182118b6849895c83ab02040ea862d0cce22d463c46678102312404183e303aa0d843338ed10f7e1d8434ac7f30399199e0408c4907c607540e6808306c200cc0408ca11f3e05a409681b9194638fc1d485050f8e1dcc73f462d810231241f181d5039a02047d98b8a859309bc05b892a83ab0b2404e892b04d60204635857f059202747cd81610102107c0e381d5198e0b5c4508cd913c614943df87750c763c0c65f41d58afe0b2404e8f9b02c204ac04080bd0c5a35fc01481c71256092c20f8c7305ae228469889e30a4a1efc3de87570eea1eb406c80d103aa11f487a462d817a15fc164809d1f3605840958081083e17e421887bf0f7a1d5c3ba87ad190a00a401982d722a20364068820901e611f48e780728b47269c734457f8592020404e892b04e63282164cf0501020b245c58c7908bf00f480942c99e0a00cc040845f19b643946638cbf00660d7c13982c9196a3cd41188bb90afd117e040845f1941118e873841a88bf02f4019808121ca0d7c7cf812b18f231ac5c580f119090b2601982731e6a14d41f08d910b9a04347b140f1841a3614126911481030f8c04080f1039a22d41648f3b16f90b2604080f1083e0f8c0e68ff10f7e391c04183610abe13ec45a842b1df103c67828081810203c462082c9135103c622f808108c6168c0b68cf702d241945768753164e33dc0df826b0062393438d8e8f05320e5c02180df0b2a03c41ae80c31dea07d22d1c8af04d624ac04e8b7c88c7020422f905305921efa22fc08101060f8c1b0912304d624ac7ce809d0256438c5be42c98ec24162147c16120c508de6398b4520b902068a290410b4602048918c3f20a61f143c487bf0eea376c2ff83e3041e0b240e684fb028a313412885250f2a1abc67a87df21b60ad415780050d4e167c335854d08be0dfc163828f046e1eea1c1c46121b50b2682987bf0eae1dd4015820f22ba376c723809d1f3641a40958f83191233d420a8e84810322bc82987c50f121efc3ba8ddb0bfe02045d08b9304a21494014820f204e0abc0e88b97051606f49204081915e2e0482987bf0ec23cac6ea8383079a107c040869502720b2405e80330f8a1ce43ba87571c8e17fc1f1820f22a241840e684fb21b2116c22f84630f1a148c2bc85750cce152c3165061a0a61efc3ab8775006602f4107813922a222bc89c8b848b4741042d19123187e414c3e287390f7e391c2ff83e3041e3d6c0e684fb22b2418429185791f4a19dc62745a3915e414c3df87750eae10ac01985a31726083c8ae8b9722c343ec87280b6a2bb00a40a8824d05ae36748a845a3915e2e0482987bf0ec204e416483cd083e02f401985a5115e1f1439c87750eae391c2ff83e3041e45448ae81cd09f6436422d845f08c61e3429185790aea199c2a585a2a2bb43945c25151849a0b5c78a5041a0824512450cc13081222828a2d12318814506639913982c247ea872c16123a9410604183e306c2448c8209139013a41a461f8c4b21ca310a89ccc3f16fa37446265041a24641047c98c4aa083448c61f841f20822df2891c41f1131447e330878c913313cc44c8d3ea22b0b5c87c873ea1cb304c20482d7114314e445050ab813a396a82ec6b10f2941160df895c9c4f083c8408e2719113fee67b8c6e9c6f180471b4fed84e62b6c4ae4fe19fc63ec47f04fe3971e360c6374fe198ca360c5c24e279c4e41ba7d8c4fb0be216d27d1cc631706) (ReplayFast.packedGroup 6 0x2a41d848ad852a492c924485f90de446464547f58dca179234fcca10763182414a82671d8a4924161820107620efc2f2869f0dcd1fa61658c488777009c2ff923083ef284c26740dd817a04dc06c407da17e0eec0068bf7077600345b2840907c60eec0fb807d01b90eee3f483ba8f7740b4032445f881201f21ddc0dd07c607341dd8c6d08be42fc5c0445fa46600dc87843bb8776117c3d2d003193d117e1dd80dd08be400c869825d1eba328222fd003004e0f8c5c58f930812328412e868f00fa07321ddc3bb07c6117a1ddc3bb0f4a1eec12c87f49003284c20d47f5849603748868c868f77009c20f8de30f4a0eec06e84ff168e329a3d2c3bb0f4a097465247a5804e40fa3c2c0f30d4d1afe25082be8d4f0b5c0a6800280fb183c14e91e7045200bc8d1807c877703747ae80dd217e009c1dd9043171d0eee35385ed053a479c0548229005e102491991a3043a0eec14987a48d4f009c20f87ff1fca1efc125825d04b23acc64491b101091a564888bee8d1f107c3d4468b867e1a3a2e7c8f100c916161298808875b1ac48f4807e862b11bc46b42c596ca3e4c5fc40e19bb6391c3588e9f02a247a206ec0e101ba318c63d8027207e092c12e8f4f18f9038606e82c501c20c54013824f207d0c56027841f18da0eb40fd8c6e81c30c540138ebf1f2e093c3a68fe70e8217b42fc86011cee038428ccf5917210c566368b81003e14647fb8c6f062a38b2162c41f058a009c75f8f97049e3acc3df857f0b0a29ac64f4585883e3e4c6ef8de309e632822bfc41f206a2e2a162d00318d503760068bed001a2fdc1f180dd03ed075e35f85c681bb003420f8beb01ba2fec30084ff086e1efc3de87c11bb61f6c3a087cb1b0a2d947c9802f081237dc5fc83db0a46094422d85bd0b6e105416240dd801a03745fa8beb0c16142c006846f09d2075c5b28f9308122fe42fc8a6483af107c6c28f31204503760068ad315ae2fac20f84f3085e1f043a08d8516ca3e4c2048bf90bf209440eb8bfb0c16299446589f5035606940cc81af0512245c4ac8989147e0ce487880dd06160cdc1c08041137d146620f801f1bbd132e81e81cc88bf1fa40e643618bf2095c3fa431584963d3a116c1532359075e27c90470f7e0cac44f80db8a46036a0c1c41f013f095c2fc8126801b060c7e4800d02ba027a0c1c183013e003411683e31d9e0734015815d0942075c63e8f991ffa475c6318467215231cc237868a83af003404f815d19ee0f8c006822d1d9e0734280841f085e1efc3ab8183013e03dc63181d70be244a4639915f001246ea116c5cf0307003404f815d19ee060c1f1800d1d9e075c0e6809f02ba3e7412591290bfe13c421b87c70ee61f043e587bd0f5a1efc3ba841f01ee457c237906b001600041f28491237e31920c1c00d013e05740198f9f001a027c0ae8dab085602dc006809f02ba33dc04f81d50b0a17e40c141d5a1962e3a0c1c09f001a12840ae8f9d1dda00cc8ed810f083e10ac1f184310f7e1ef46ed87ad0306457c862803715722e044588b8d1722006c158855316c20314145897f0c95060e0ae8f9d0496476c250850b0996133423284670d4a1adc2de85231fb6154c305822d0c95047626088ba81e31334232905e810300c47888f991b520a142af81bf1c9a386c14c811d023e006c20d806100be176c7bc8e41062a3e22006c0f103aa0204006851f1e863282078c00d1c86020463c81d5001a147c04183e301e20d8476887c50f1202042d28d33039a41b464240f183aa055467b800c810300340c189c907c603c40c1845f083e073427d842f0f8e1dcc00680810a3e3d0c27d851f191241ac63e445fa3ea15fa0c1c00d1c86060a078c08307c6003407890ab06c20f8c85581cd0d4e3b42078c00d01060f8c07881cd140e3b442f880810f7e147c7238ddb1f6220020c1c0f120ca0032078c00d1b5e0202070cb8f0a6a2e3204dc255176500360068d7f001a03c4070809b013e0f8c5c58fef1b06084c650873f04fe1d5c3ba8f490a4600a466882f31f3a32140e6812b05ae217c6f2400d813e026c07080f107c631e401485ff041e00cc0068b8b23ea07340c18ca11e22321412682d720de050c3c287751b3a43e20c1ced10a4a1efc3ba91290c763212006c0331fde32847888c85049a3fac00640f1813e020c1f1836102aa3c8404f808307c60d8404d80f123ea2e2a078c09f013631e40708dd11942020c1f180f106c10386635809b813e0f8c22f81830d2a03846688237039a026c7e88e0d191204ac28c409b883e0f8c04f8237039a3fc43e087411b061efc7238033171e026c13f812b143a442a070c0e1013e107c1f191f50f75038634a845f013e107c21583e3115a07347f887bf0f821d5c3ba87411b0600cc3ae8b8301c22e12456c18308be027c0aa8f9d04e631f44578b8e8d2b107c1f1809f08be060c34a87bb839a3fc4353c7bf1c8e40c234ad1f518de2e047aa88af18c5060e22f809f07c6169476887bf0f82391c6ed87410b0a073434a8383030633446bf8fe08707149427d8ed10f7e17c4128814507051a5622f8ed10f7e376c1f1809f0b0a073427d85f11c8e16d46fe45859da21f143c487bf0eea376c2f885a5021e05548fa8dab1f3a028c1258fa3115e2e0481388b088bf027c04183e306c2117c0aa8dab0146)) (q (ReplayFast.packedGroup 6 0x2fb40fb8b65037e23c47778e1b066200b40608bef0bb608640a183a106ad0e1e0068bf500aa11844624383881a02e4465435380da39e21a7c5f10bfe3072166c2cd03e9015602a82c79c86001a146ceeb006a0f842908ff8823318141464055801a046402a803d20262fb202ac007001a2d944eb8119001a2fdc5f690530f821f2c3de87ad0bf22d942d28055000e00d41f181cd085606fc878846f09d200dc00d80e906a6142c0318a5b058e0f441a74353806a18ac6658bfb0cee2a52163ca8b11aa1324315806d0e4211e208cc055000e3bac1f1800d08560074163804f06a6046476f852b07050d4e0068bf8858f0f8c003800d08560b145fc82c706a50e0e30188bb0d722b64325434f88b6107c1f1846f09d242a41f2848d0ac619dc544850b17f501561a7800d00aa2fd21a7c34f000e003420f8bed17ea13cc162853d006a17e483c87bf1c8e376c5b2822508120f7c22d8e3d1c262fba1a9c40d1ebe2de21a7c00d17ea0d3c1a98bec869f00341a78bec86a700340038bf5083e17e421887bf09e60d4c44c8be686a7376c7238b1917de118471e434f801a2fdc006800717f2414c73a85431ea2116c17386a50b8e1734302828317f61ab45f742e789c64632163c543006a06fc1368eef06be2b640fa829b059907de5fb88af17d904a623b81bf0b2904662328f50800f001c08c800d17d502fe229847080fb240c0378916800f001c03e80699e12360a003c069000e0b1c03e80bf083e13cc21787bd0fb604642af800d025217ec5fd82951eea480c7de4129805e18240fb83e3039a107c279842f0f7a1f6c3d684a902320034215849708de43c42888a6307ca136c54580370252152436e80e90bca08fc00d41f780fa107c279842f0f7e391c08c800d015207dc1df861f117a2fbc230835283ef157c5fd90011dcd01062308b5e807f17ac49290df11bd001e08c800d17da01a403e820f0bfe0b1c05f841f09e610bc3e087cb0f7a1f6c3d687c50e721e242d28119001a2b4c56b849708de43c40fb83e509b6001c020803f0a92152c36e838711920b9c14585e50c0a2fec33b8579248e148c8de42e78d220acc3dc882105ce0e9c33440bf817e0b1e08c800d16c90a363618f590a1614fc29683d1150102fe0348119001a02fc5fa806900fa157c1f181c2817f046403e800d017e08462ff8bec817f046400680bf17d907de27484dd103e10da05fc07d041e04640068bf503ee092c05f886f0e722fec3e28e2483ef07dc03e40bf841e092c126886f0d2a1a7c5fd4069823200345fc80bf00d204640068b6509e601f42928ed10f7e1ef43ed8119001a0f8c10881cd06122fbc1658a628423003403e85f10a4a3b4408c82950f8a1ce410884f30fc602a41468bfb0d5219dc3ca87110af2092c1ce9198851b003456b8ad3053a184c1df889d117a457c1bf8041007e0a32034c07d1da21f1439c85f10a4a084405f8119001a01f45f685f10a4a3b443df8ddb0f8a1e243ba841f041e09441c1832b204e1f7c15782b50a9a0dfc03440bf8232003405f8bf9023200345fa8119001a2d9403e85f10a4a3b443e087cb0f7a1f6c3d687c50e720464006841f07c60a5423783e50a920b1c2b5867703ee2fec125825b19c209145f78419065a0afc53181cc858f11bc274802f00fa0f8c24885791e8202a407b81cc8423084433c8578817f04640068bed023201f400680bf17f107de20f84e922be11bc21b800b00021efc3de87c10eea1eb43e581d107ca148c2b1913b0f0502fe10785ff1da2149412887950fbe1efc3e2866b0a96376c3ba87890e72409c2db80050af210542d082c70c9e19dc35a846d08ba02fc1e74119a17e400c08c41c38c1235b208cc1f718d61a3c0fb807d083e14ec27490f10f7e1f1400080091d661d843f180851bc6092c08c860910de44342e58c7118ca1a942fd8677069e1c4208cc29d23ce04ac20f83e30996092c5c08af318de02a412f8ec5249231940e1832506520cb41db8d67187e06c424d81188e5b094c093468fa0061a3a34fc6771cc51a3e0fb868f18d607dc631807d20a61f043e587bf1d6617fc2d2801d03ee107c57990f109d211bc0008fe5010a092c129812b10de319463886cf0cee284c89d84ce8d1f07dc63181f718de01f4829857f8f7e0ec6759881683ef42fc801807d03ee0ec429b80270abe107c1f1857f04b21a3c0e68501085e1efc7598085025e1fa4642468f971602a434f457f804e14dc2af83e30d1e021c0e68eb30f7e15fa1d8c1f700fa107c1dd8c7883ef225c03e80270abe10ac1f181f70c120ec40e6868f0a02092c42f886f0bf619dc8008517153d0ec63049119004e157c1f1903f04b20ec45c241f7912e107c03e83bb004e0f8c0fb81cd0e5a17ec63f886f04961a3a396c41f07760f8c0e68537003a009c21587ff1fca1efc12582591d6621bc63980850a2e1b3c8839075025604bc29f852d099a2c5c75b41f78a6e007420f83bb0abe07dc2f685fb18fe1b0c7ac850b0a7e14b449e8eb709921b862328fcb0dc21cb439983bd0d0d07de29b801d083e0eec01387ff1fca1f0412582590f9631cc0b286cf10de31fc33b924708b62bdc0fb4897916a01f429b841f004e40fc2748259112e322429b82cb214d22d603e8537083e0eec63e457f87c61a7c054857e90bf092c12c885e8763) (ReplayFast.packedGroup 6 0xf8c7c98c9918d211bc017820f06ee12840ac81231f1a11dc3488ccb14c2236403789cc86ef001c107824f004e108c6239185017a126c04587510e921d343c4877b1aca1eb43ac891b07ce0f948a88f15064a002c64182d503a2059436783770ac23e1234fc419071e17a234cc52303fd1a562a586950a8604d47a14695800e31640038c690d1e14ac003824f004e326410784ed0282022c3a8874f0f12393c890906b193a06e46414691993219dc64e468f9f2617aa33cc59508ed1536138822d1905152e0038c97204a15342a586b3000519ae0b08c828a97001c2a5466982ae32ba327c0bd167117ae00390cb1711178e6e58d908b6f001c5f9456ba3ea2fca2a6cf930005152e8658b728a5b3cd42e485cd0c0a42da295c00718ed14862a18f51121a386c13685c90b9a1a6c3028f32891b054c7c880888007169400180070663409464b42cd829227aa0e7c2d7039e132a159c2b30af20e74380870d1f6e2a9a163c47108a6106a0eac081041e2daa060c7172021029e3ab877522b90156017854306be09b40df8e1b06620b32001c00700062fe464d80331b0e07540038c9b19423ce460080a1080e35a4308880f1952015483488cf191101566548c7d18be421c75840038182000c13f8fa9014d000e060805507c6000c21386070836123405290690cf60b1c2f182791d41123600190e900660f8c80e8273084e181c1d98d8f1f3a172c2f184db04f2415c0b4418f9f56402c36a4003800e31dc64b8c9900062e2401082151c9600cc39f87450eae1dd43c4818f016e4394641915d099631a464e82850a8648b20c7c0331b5243ec634915d1905000e01587a1000e326464b8c59028a118407b84f7008232743028fa5190641ac1d0876d0fa21d5c35280030b960b5c1428c68808313dc07b81450cee063c24680408a332a7c21d8a74818303040038bf309bb109c2098ed90a7e2ac226dcfcd0835132e2fe909c891b1f2c3b7446d979231ca179c46d1905056e0ad82f317ad11b645c914b19d1117649f893b0ada25021e7c88310fe15b444242f382b62f041078bb6858f1e342e3865b216d060e55d85c682b7470469682131a0d02068e08c0880ab092c00380550102029c5fc8d891935029e0038f490a46056c1798f9d1fa2029c62c812b1932325c5c48c6901ea00846c1821309ce1cfc3b887570eea05c46238cd11142320a0adc00717e61e5c060d0cb16c902060038fa917f2355c64d40558496001c1f1808100aa013c0608bf918fa32946508c6f1fc63e747c1873f02b61d5c18f8c4c8183092c06091e718ee2fb457b84270c0e363c7ce892b0836172c2f182790a7e14b405286990305030612580c11f3a24ac0198f350316109c3038d8f014a106c1d985cb0bc609e42968699203a060e32590570305062e63480b7049a439464140c184962fcc5f584270c0e03046c740558102092c00382c703160152163cbf9171e3ce464d418b8496001c1f182c70316109c3038d8f1e72172c2f182791702415c1268b848317092c7ce812b1256325c5c48c69013a093462c8c8322523e946238c9d09fa0ea43f9817103150b1e1258b6517e62fac20984270c0e030612682790b96178c82b8bee8103092c0038081009e0b1c06081d4858f092c5f98c9b125602dc1478f4284f30be46e083988307128c0b440818496001c1f1818319322fcc5c48c9b01020d7a0c1c18301822e3a0c1cb2d1e722fe2060c5431b1d015663b8bed1e722e0a003d0bf000d003612f8808800f0b1c060800d1d661efc3ff805501822e3c0c18007001a3acc3df87ff0bda107c2a183cf184609e21e7c0070182150c75987bf0ffe17b43008518830703045c5841f246a003202ac5f9170500360068055030620241d3c25f04ae31ca0c1c3a70306003202ac0c1001a01547dd8bcb000e003402a8f4510110156060800d000e0e9c02a916a877f18046a94361978617fc5ed40c1858e00340608361029a31cc0c1c0651632001a060c00713ae060c06083a71d661efc7688c7a874f3eec00641838182060c006436181820d8400643878d563a421abc15318e509e67ac8c7e81830b1c0608c7d01820034003841f13ae09e46448253029a08440934279800e003413c834f9632019213cc00713ae00344f082118bfe32920fbc14f2321030600380c10a863d447c9845b001a001c20f81ff026a07dc63f8c7309fe27520fbc00d04221ffc3e087cb03ee05346458da7190d07de108800d083e1cb40fb42118bfe180465341f7801a322c64385fb13c10306060800d200631e2060c05501820034801896c8183001c2a18055083e00340608f510cb63e4c08686d50c0a1b3412581270bfe1e92060c00d083e171c2e685ed049645a202ac90d000d00360038035001a14f41f0845b118a0152006c00d17ee001c72180c100aa05fc003800d08560d3c5fc8bed016a39143e28789006a07dc5f78dc308aa3d045b241f7801a03041a780551c8a1ef43ed8a63070e0034060834f00aa39143e087cb118a03dc237845b196643fc3638bfa81830e1c003800d0a8609e40ff80c117da18045fd40c1800e0e1c00680c10a8609e402a817f03fe04d41e388b9085602d45fb8603117903060038fa9001a0844006800700aa0e1c2af841f08621efc3b0879901821fcc5f340c182fe05b4250841b15b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab443a828b03ae1a7a19dc33b067e21c48e3888683af459c72c81d6818302045f9808100822e2404084290182020464c8027010e1d343a082130c12365400591a71ac107a62ac8f6883af136c0eb8f68818309642c78c828103000c0408c6701022fac21484cf0b4a00740f4808100822e040408c6d099e3f642148041018208c405983990bda18142db824b0b4a007421084310f7e3acc41285eb18ca441c5798f6a8bd7094c09d8cac8b6f38b47598c631c7631c21cccc6d18c6470475340818082000c0408b87073202042db45cf874613bc715454b8852173a27cc24f041e0eee138886c8733133c04080410a96009c21485a5003a10841cc86cf1b3e17b47f2824b049e2afc40043998842009c1c48d5c810302041cc800317e1020626785a5003a10a40f484cf073201042a580811dd2127c24e83bb15b2169400e84f917f617ac4fd43bb95ce0eea2a5c0c1099d13e685981fe88e713a485d43bb8b4a007460d8fcb03fe30ec27780f91116224a1ccc3990842008c274847287330e6426780030842070c64883bb18e90e6626785a5003a10a406081e9084210a42d2801d073213e41dd824b0712106c3678af714250e665848ee9093a127c2d2801d0a96127424f84210046187c6f181ff09de329a0f4c6030aaa185c1cc86030766106c0f48dfe89f3084c0118fe509f21a64161461f8b4a00747e5454b84960e247e5910689f33dcc71044cf899e31ac267900317d5133e27c861f08420eec2a58c7909f210842a58027099e10a430484e91bc6092c12c85cb190a405482b8f008c3f133c2a5861ba44e327a2c7c61f0579046621081188a97400c27ccbf5099e01042a580b30b1e13e49138bf689f3157c109823117da17fc441860517f613e444985eb8f821d047b0458f8082133c2c7922716ed163e020854b16da02cc2af85ff041e08c4441860516f6118433b887910ee163c442454b899e489c2148bf709c618242d2801d0b9e187c2a58bfa8b9f18241d98f0104ce49247be84db1ab516de0208b648b4f1ab4451454b8bf619dc800850f153d133e0018c8f0006400c5f84473920e3d3a1f1d03b1b290e566188677186903062148b470579029e20183e28083010410b822f00833e4c0208003191901060018c670182029c0e6800318ea32442ff820f0a0239a43df87c5005e3acc3c48f9720de2fc464090811f4a323c0208c948233009c1278de28183182414a826724923dd400982010bca172c1ca8dbf01821c643238119058201ac03783db21522aaa053cf5b014d0d7e21083ba85e70e24632825318c50b0e2ff89f2857b182413392491b7e3c0208cc609052a099c16140a7814e085c053802f1f26000c23982f31a4634446128d3d169e2d4412781191a82332c2fe8677057a0594478827100ca251215ec35f19060b5c0a683a3115228bc4a782bd14350bce57e82f30b4a00740178f930232152c21084cf18da345c2fd84ff004a173c86444cf8842169c64880270bf6133c12788f109fe2c8486445a798fe0eec6a3454b805e3e4c2d2801d02320bcc63380270712021c75987bf084232542678e371a4d0e2612c8388899f17ec7f2411983fe181408c850b0d8614fc37083da85e7169400e8f9315be30a46068c15041e17fc26782f3185a389433b87c50e72287c2bc44cf9f2630a460a8c0d041e307c12682d709d239a43df87c50eea1e2400284cb0a4607fc6164473814e3e4c0e140a7814e08be1fe8047215e440c40a853f1f9d012e0258db9247208bc177847288c7138c24b8e7d0869029e00180a7184a409469d40a78006323c80180a68713093c63940a780060e2457e8c0d182a000c7c98c29041e17fc21a87bf005e391c2d2801d014e118469f8c1f05ce2ff413886a50cd23f342e643e387fa3cb4778804b1af10e260548f931eae182414a82671d8a442c1618201115a1c642f242d38f7e391c1734285892e054457441d583aa2dda04cc2d304e62b6c1428fd70132176c0aa846286bf0b94331853f0f050d6e16b86251d8e40143a6434180520b5c31d91b701b10c0e8548471093a133a179c1ff22020afa170c499188d0a161398fed02aa02620bcc15107461ab441185a706b502368fb808c82ef2f540a28ba88007000c2a5412397aa125c72f400380060f8c34781c280bf182414a82671d9a49242e5805f0c3502363048f7d04ce2d1c8859249115a0a5402fc38903fa0b02001c00706be048c6e982850062000c83e8c4706be048c02f8f991ba6000c0b18031050a18f443783c7000e0bcc83e817702f1017e0188da910ae023402f8e0482ef320c339830305e20bf431786390cde2ca40bb82e11d2e05c44c089770682260a0bcc35f0246374c0018031050a18f483e8e4d037e41140bc85db0c6218fc7a6456ba35a169c7114123824616da1afc54b0246001c1af8c7718d217ac2508bf302ba31a463b83e30ad600ac62c8f1119060b5c1d081430c5a251c6eb847708de2522316c2e50cc61b24267435f800e0d7c63b45eb800e420c5c4435f8bd6048c00385b70056475c6418ecf04e631646348c4702ea21bc0b8824d06bd14ae2ef859a87cf0a1c849437784e63e7c009862c86bf0bcc1e3886712ee09cc05a41238a96048c1af84a10836150c1bb435f86be048a1bbc26d1dde176c2e441238d2a14ac2f5854b000e) (ReplayFast.packedGroup 6 0x2060df826d03e9017e22e805f0ae6259a02fc96f0ade25a2028c6ed05ea293c52886fd14a50106001804100a23232020c08100be0ab4020808100be025c14e91e703a5017e0408ee900be02347d280c0811b020402f91eb0395017e04081cf00a231a40408033011a0144641804100be056c11883bb04e6026479a82e518ee062c4c7408d870a017e040805f053a479c2a5405184fe014404081c3057a180c1f3808c857b014404080412479070e13f808100a201040e1923c85673ecc622427f8102014413f82ad850e00cc31e427f8102169400e805103a6010404bcee91fb2127c13990e7012e004c05b81631f3d074e77484290c1209fc88583b310de3d942ac921e80a30204001805103a60a1c1568d1305663d3c63642b39f4a345c36c87bf0ec200cc8728f11039a1fcc65842ad8102074c0e7c04100be073a0e9c0510006319c02081d300a22e020e9c0810b4a00740e981cb83960cea0e9c05118d60204156892b00663cd47ce84290a5a0144636804103a608c405b8c6305ca06940d191c109c617fc2918e69133e26b44c989cf0f8a0d244cc829f0c0a16fc3c487391916176415941d381023e7421480330a5a169400e86091eaa0ecc26d8168839f00cc8b04051810201447d282870082000c0e781d3179e2f4c15e8f4f17a10af62fd843500661efc8728f110ec207343f98b9883a7010404080511f4a073c774805f0182074c1b0803321ca3c445d587651739074e020808100a23e9477480c100be08c40e78bdf050e00cc7ce8f3521ca3c440958515020a1a0440c8b530f7e1d840e982bd041e1ecc48042bd974a1fcc5ca41d3973e2eb20e7c003039e323c0e7808100a2010401981d322c109367d98ccc83a700cc87281cd050e3e74095910b0d4a108467c41cf810201447d280411dd2017c06082310066439428a8d4d03a6073c8a390b9086d091663f86771a61074e7d28ee901820a1c0e9820d09c63e7409580331e6a24ac4da899b0d0224043d98b5283a700cc78890e51f4a3ba4060805f092a0a1c63f84e31f3a04ac0198f3503a6084c36c87bf0f82391c3a08681095a1ecc8e841d399da43ac66040c18852180c2aa921e80bf10a47d282bc80a3014402f800300822e1a02fc051010201040018c8100be1acc06040eb85a62062060cc8f046200cc1a8827312563e741dd81a509c631d4106824d1325017e0018051191e0144060805f010209fc30487251d890306040827f1e92442c304800300a2320484f85230842008c92482951d8a3f2434d81bd040205546e285e5039a1c6427d82c10182082416b81d281831dec3e2842e80a302040608389006601447748429008209cc3468f9f21ce3cd405b81a50346064400b82e5170a2e0c126824508a6129c7d586a101d5091621483f7048a25e216fc883132e26ac048893f06860cf41a389a3135e276c18782de86773ba421485550676185c00b8d5b20650e260608385810201041a8c27303ad08fe05b851109d2231a0e5cee90946129421486030766178a0c7cbe3041e31fa0c1c4ff18fd01460408ee90396030421480410066014411881830bda18140c783bb047e09cc3468f9f0a5a068c0d28d4d165e274c4c989ad13a20d44560423f87120e620c1c04101820204028823100663ba40e5842903060eec139868d1f3e172c87381a3034a3eac6e28017094e114c1fb82450e6a19d411f91c1042631ea11fcee904e6439c21480170b963eac253845307ee09142f4823f0a92060c6e286e9037a148c01183bf0aee1fac3ba81d103a60f3c2ff824d13560e144ee43cf85ae31ca1dfc05118963bcc30d42458bba356c12243bb816e39820c1c1830f190e668e08bb908da169c63f433b8852155430b83f70d3a2d0a0e5c04101820cec30182310c0a17b40408ee90946075c2e081cb0f1a0e246a6850f08d210dc33187c1133e1d0485641d792563e740aa80b6839717043c68d4d0a1e11a433181d7012224e44b081cb12950e268e0821307110cee04085a5003a0cea1c4ccef1a610cee21483b309b63642156c2730101075e452887d0396236a0e7c2c3077e34c2060c5a5003a152a040c081018231a20b5c39b2021030600180810182323209dc6e90a1d030691380c101022fca060c16b0102010406089a10d9e056c11880b31dd20eec1278b410496223450940c1804e05ac7ec80810082320c12c80c102b608c40598ee9093e12740e7813b011621443a884bf09721e240eb8c990996327430281ff127a2bfc7e541cf9fb22e6c58d8b1d197a334c7e581ff039e335a0ebcbc1197a04ec7b7808a82d702045f98041018208c4040815b02d602cc1568c7682d7075c02080c1046202040ad80b300ca05ac42841e980163c320ebc42900820304118808102b602cc20d802703ae2b1c5eb8ac917aa2f0426d824f03d2021c43686050e9e2f646cb854c83af10a402080c1046202040ad80b30836075c19d8389049622341278b4109b639740f485cd0baa1b2c7ca8f688713010405983ba867734b4156c24f0775075e04081d7192d07a643f8883079e171c2b0865103d222020ebc0c1008208c4059808102b60e244368c830852106c0a98851023e21cc64c81d70bda18142e188870d5a0cfc74e8c7e83af010405984290836047c4398389004e021c3a887890102320c1d98c770676)) (q (ReplayFast.packedGroup 6 0x2e408282dd06fa03dc425883b0512038c854884501fe16bc42784c70d8e20dc0a08c3481ff0df423780fe81c7163c02280b9020a0df407b883b0512212c1c480e3108621242d7884f06e20dcc41e80cf0e95038e1be81050b1e02e4291858d0b12038c07b8843109620ec4268839051211ec15586c7108a20fc1b48302871316ec1becba921960bf216ecd3b21962f5207fcc25179a34441c48cde81c730d467f8bd91a3a03d466f404588061024022910f0efe48bc0718f9b013a3b3c0b0892b05ba320c854810d078203fc3588c6906b60b5c51440ff9a321f9469d40e388120114887845b0efe148c91780e3008a1024887877f0a7214a464e8c5915fe2c046468c9706b613b475b842308ca1da47708b3b188d038e62c8c6901c61f5c3e787d30ef635943ac87f306fa03fa1adc46f19190cce2378d108663092c12a8d39190506a628885be81ff320c8948c4681c7360462c4077951220c420b40458bae100c0224075829a0d6a022cbf300ee01d40228b0115fe00bc20480e31bee0f6c294853908ca3adc32580ff0202106c38d81a91bde359a0d4c6e506661a8c35e8e1c80ef01d45808aff008a03fc7438101005e10240718df707b614a429c81fd08ca192c38d87f4808b01d45808aff005e102403b8079008a010c0718df707b60094294853908ca3d3458a864b083a1d243d681a91a82381c285822b8d6e38a20d4c079006e11bc1f485490b3601e400b88d320aa19fc64e407780ea170c07180771939038e2c785c880ef10246fb850b0b1501d603a84090456468c01780771bee14a429c80b523fa2954174831906423d3429580e280ef0cc403a8409045646cc0178511016a01dc8fe8043035221ec43e84d513ca21920d4c2ab0a22041c18c8321035108ae11582090b1e00bc2048df70a4629540de8d6118d101d60178409016a01d403d8acb008a010c11585dd1bee0f6c294853908ca234c5388aff1602192a2eec409005e02d403a804308ee01ec1158acb0a222bfc555866d0bb9162e2c58aaa8bbb234c76b43318662175e204853d07be089401783ab081214f4112859d005e2c8c70986368663100c19845cd9b6e304a2e4d1c3192d15862b08d3a8b8710242e1433188120cc42e0cc2508de00bc2e08a5e8a2b118461744cb8a162a2a198c40906620ebc7e38b4e8663145420485c3066237dc294853914be11bc26545c3805e170685483da899735045a88eb7099516fe67d8d3b09da46e228ac4090a2916de51982e300f1169e28884ed14c9163e1288257181d1586612916f2385156e2ad877e8a9b0a3c0df826b03ae439c774454b84760fb611e812188523ba42f485e71b8e0fb4090801a8a8701fc0a98411024d14be1fe80470a5d07960f292388a830ff402390f70a5f072c403452d805e011c1fe8f2d14da205228ac0b5119513ee0178f1a899f0fec3d5885d20cd132e15f82890e3a27d2002d15b0efa0012256c3fb090b02cc465445d820a03dc4254457981646ea151c0b703e714448a940f1821a0a8a031c1630a162d842a9902b00c603c477141c18d8e3bac01a83b9057e19f4285849f093a3adc39b8ef50382426c6d881f2885f10a414b43f7a0e6206a1e7c0b307750efe5668b14877709a444a43b5932e277c485439984de265a028c051035e0b4a1c8c53f0b8d0e2607a8bcc870f44a416c4385878e22e452243638c4a36641164361816608c40ad888286471214191434392c628d41a18a2a86af2cac3f742a5947e29d437b8a7881c70a941ab879b01c50d5e45e82a111390d1e24f849d0a82171a1a2c8b311ce0d1445342c1868e0b0447286f511d10d1e47088df0de62372180c419243d0bc612a838685870b3c16141ef9b4a07ba151c6731d11000e5b18002850700d4406426d8bf22a1211ac2530bad08660188b10838722ac81b4041808233940014135834a068403d40e38546226a001c041000609b4361852081032d4c64140038082150c01a826d00060d9c040408d8c6618fc36a403f85e20c0411a4003843201041b1813504da0d1c10c8041006a000c76f86cf01c5000e0208f5f1ea23ea4001813504da0d1c6de803f04960a0c2e18f330d2e3b7c0e1806f011900fe0208347026a1b347af8f511dbe01bc854850f1a9a00fa1a3c219068e01021a8cd23114634921a3c0351eed04e6032813885fb0734678426d808209b417e433f982a0d5c6924139984e04e45fe433b9a46305449a8d2485fb08642e642c38d42115c32541c39a8235146168d4719160b0c0a98421024d04d6020821904da01040e18fd9026a0bf429784290b9217341488f6485fb0bf431c8e971c350c8e48e890885b346ac62c422384460b641da8101064509fe54f827f15410c3e5228a03054e273a0e9c1d3061e1c1438588ea861f22fc37e88c083df200c4e281ee85eb13c461042d391ca23a437588e685831c2437c88ec8433150c02040998852011c04c802d00f220540ec859504310af63509112855b22f4459833f11cd09fe3758aa2811b02340fbc1f70e161bec47642739d16320a0fbc8e50dee23a20e9c8e711ca1c0445e41cf9bae423a0e5cded1029070e2908040831725540fb8151186d038e11183910101030607180c1154a1c2c52440c18e0a1c0c37e8a46813319cc88d40979216282c24189fe811b22f445f86f31185) (ReplayFast.packedGroup 6 0x289a0eccd3d039711bc4918a95091229fa0c2c3150ac1023e31a922280ef00bc022818503b201dc1ef90a907562c8c84d81ca80ef0114008818503b201dc8d9808e83b7309403cc51508de29fa03bc5450a62148c017807900ee005c33c81db0cda426c6d28687063607b41748393045608640f2422b88ca142c115864a8433092c1348c8304e602243a887fb22b6352416e8d3a840b30c420b8d4883b300bc6fb81e103b219e40f2825713e907967e38c24839726dc0e54185830a1914238808e83b715ec0e5cfc71a7906a601283be830b011427d4177a386352203bc2051b9e385a008c045059a011403b801102ee33f45d48215030a06a4233810501f2240c48b823107a208620d4ccfd175208540e5892b0352041407c8902839733f45d48215039641fc641810504aa03e41c381a90769072e67e8ba9042a08c46718251020a0e1a0c2ccfd175208542888cfb09c2273c17f8df101f224a20bbc04500ee00440bb810501ee061483f8c8304aa09ac48541858462056c08280f7120505de02280770022144427691ef0462056c4e7416f8b5a45da008c045059a0042071cdb903c9004603b8033008a00448f0804707fa440c85790f707ea05bc0718b29100e09ac0df8451021a0a0a0b7d10307fa011c01983310956076c0e5801a81c71444276826b0705029e881892b014e3bc2047c35b14bd004603b8033008a038c85480111b5624ac0b788d7098e130c0b3809511ba320c26a84d310d623a46e3839b068a0d94156401181c642a40088cfd05fa11bc52f83d100de01f4708401181c642a401981770662119c255809100220f440378c9900fa31a483f8c830742050c4a8924300bd01f6292808e802300cc07190a902ee0cc4255809108ce1dfc64c801120fe078464183a1028624dc921895080231dfc01983310956024423385470a3601f42bd908d0d0e0044508831b0db60b6449988fb030a261203ec77f041201ac0f18959169201f20bbc51109da0d6c54540e380661e340718dab12562344125816f012a059c641838d117a0e8417e846f02ee235a1c6cdd7071a0b64435416f8a2205bc46e40e39932038c1988c59006612ac887806d00de1e341d8907f1906050c23d44aba0fa0b640ba897c88f702440f388f6876331a410783879386240c4cb80cb012224fa071c511192e138407143839406095464183870a3e05d44c54077808a01dc05c82cd020a212c07b80f9175101de03b8045042e0e0c6018c2f09ce14441fe8c310be629921c1c04500ee085c1c185f3204a35221c1c07707fa1444532816f89da138467d40a783c2029a03bc04500ee05bc0228077070617cc67e8d3d1f4e2f5a1c1c04500ee0e0a0d4c2311d5e165a0b7cc310be60e0a03bc04500ee06a4854816f1862300c61285f308de03dc52f892307a242340388a8f152a15c44e5416f82de0b362f98c9882df42a412b845b059a0b7417e84ed101200940a080f70e921d343a78d650eb2393c3f980d320b641ac66480bb02de14ca16ec42308de297c46b83d100de2a3c4e5856507ca0ec43d742cd99fa34f4276846f02822a2c261895e835300bc02280b5193217cc5f9825707c223440bb88d708fa11ec42590a111c905de23886350c8a151c8d9847705de165434381db141612244854077808a01dc28890a902ee13840d48c31240a30920d4d0a902ee138424b845b0a22095c0d485f315160c4423782fc83530b3467e41779a9217cc0d44077808a144403b84e1082e30c42f980e388c22a0a03bc5111a9233ec2f985bf09da03dc8d98928808b038c55980e3008a05dc03b922b0a7a165c22d807717120b7469d828f19060df43e987590e8203e40a88fd285bb14f42cb845b00ee2e241478c83218a1ebc723837d05b901de29e8077079b2d8410cd07f043101de2d785972152144403b8d3b05fa138407d82fd020a162a03bc59708b611bc03b437d892e138435884aa80ef108c1e682dd020a0df407d849709c201dc494458b908e162c2d845af8b2e42a422d8bcd17520f34211846f0b5e41fc641810502861ec407b8b9b02ba23ca2d7cba909da14445ea8a8b092e01da0bbc0e3008a05dc5c485af0b76420c6a08b4f16a2018a2d7c5bb05ba03e423084e12272320c358815105ae43cc259417781c601140bb85bb0b5e05dc106803306fa03ec73687431c9e13b483585c28baf050c44845c3a102320a2d7c1770a220b74082837d09c216bc2ddd0cb1a2116be07d884704a224242c5c091028a23d20bbcbb702ee2ea42768bcd08de108c0198769173602dc04a4177975213b41288511175204140bb80f7108e242404888f48a57092c12a866b1f390fa6011814501ea3cf43eb87d30ef61d6450c40ff84ae03fa188c4970599038e26780e281ff470c5ea40e3808a2e24188804501c60fa45c4853d006a206c3a687410eb214ac1f0845b01fe350407c8fd300ca053425082bf190514ae0228b8910361d2412b914d083b470c69d441784ae470a1f4c04517120c4440d874d0e8203fc68883c1841a39ba1b4c68b1165038e02280b906d2038c08283c10a220e262768388878314f401a83e1215213b41e080fb1096211c42484c10b5e213a1e0cbcd08de03dc42240e3808a0da405c80e309ce12a42888105071303dc42343699752300c17e80ffa182206a071c58f008a))) (q (q (ReplayFast.packedGroup 6 0x280c8738a45061e095414f8c8b142e178480c41cba2b60fac71e416f8502418c501812b02dd062e1078525244104fe008813f0396056e29780e0827f00442fc813f0172001c0ad818b039a3ab45b8418b8bf202e40c5845d16d1062e21084e9208e1f043a080b90bf2062c2fc80b91d59062e46583fb1ce230120bbc52521ae365209fc011027e001c0ad8b7b185a062c61d821508e5056e0ad8010827f00440bb815b16ca001c2fc813f181a2b7410690b8827f062c2fc8231027e02cc441417782ee00440c581cb82b607060038bf0831717e42564177802205dc20680350bf2001c0ad8b711852085427488cb137629940d582ff2036245c23b8a75030b120c52f4177885e0044210817709be411c3e087410382061426f81c10842411c3df8e470bf2062c24b842108c23a1469f82e7050a04ac5b386a516de0cb41dc9156831710842fc84df208e1f043a080b3031620ac0e5418b9ce2062c87141cb892e108426f90470f821d043df85f9077209a40598829112a22f43db85ab0b5a0a9c47180eb1cda220c6db8526838310840c8c57f208d05de00885f9084210c43e0874102b605dc0c2cb751ce230da0bbc5f909c602cc46e415b884207ea09fd1c103a9048e0a888a281c3100c87b40c7889a1bc2033d0c11c5901168128d4a8023004464d4039842a3dbc59e4011808a004403380c7007217cc6a78bd701c215348658d3c81ff09ac0df841b03ae439a070c5f317ae30c440d87490f5a03848628d3c81c310bc2f982048073004401c852b018e019c07080fd851e00d41358cf7037e015c4958a0302aa06444be84d509ae27fc50780e90b2a356c92b804d0035038606380110072019c2a640d5934624fc1a58355224d015e1358cf7034a24aa01cc04500ce00e4206848480a708e41dc850b0dc6070201cc011007210bc64e4039818e019c00880450072320c12a805316e62f54358815301121d3c6cb812280a701140088067018e00e41028057190630bc24b821509c230bc3588e8b0a2a12bc07c802101c21f4c39f805280af01140088067018e00e46418c9710361d3c6cb849709c23b0201cc20502fe0ce406a821501fe30bc5ac8b5704ae3a7400f881b1b421d341bf87411cda015c07e803881ff035424b83cf04ae138458c8bff1ae614547e2831e81ab03fc5b940c7808a0b340338045002203542958033018e44e4641823102b6265c4dd854b05bd0356022806706c1031e022806702b608c43574067808a0b3403340a782a605da033c0450a82019a04bc09d014d019e008804500ce3e6c8fa809d1d9e0584495826b190601dc063878d021a35d404b833308de34f469d80d5220a3322063cc830a4636d404b833308de34ec06a813f1991025e6418a970d62352468c820f05ae272c0ee8a2680f300bc88792171e3501de8548471011e1e32033c011008a01dc0638129012e019c3c18079030a11bc6a08c250a16095c501847f0902282c846890a830b2a3c4ff85b304ae095454b9111186901e66468045002201dc0638129012e019c3c1846f151e01e46188c350a162a2c0668a950ae2122c4e580711245033684d8db11a1501e62378a8f03b6092c3c1807919060b74012814d0116257c3a48159098e334c54b85a91c1501e616e8d4f16b60702033c045002201dc0638129012e00bc0668079037e07c40fa80670cc63e3a03cc079184a095c0c2407988de27fc12b8078819b031c12580cd184a34ec06a849704d2320c0a981ca819b011403b80c7025203341348c8317e6116c12582dd091a35220edc6710cda07945ae40cd8496033403681e2819b092c0668184839730940bbcf1d1d81033623781cb2136033204bc3d10a8a025c0bb81db0496095c12a82d1186a2b8c0e08c8283b70f442a285310a46076c23781ed01e644d20edcd41169e30945a8850b1d6e1e9c0ed84c883db11bc0e5892314fe369424384ca83b71a945668f6682ef05dc0f6825703b507b64ff89f908fa242c036889482ef05dc036824b03c70c540c2c41d184905de0f38523030a369434383bd04d2320c0bb846f124629fc5138a43090e0d345458723152d06161348c83039605de6128d3b01aa125c8ad8e091d81025e0388db703c2025c12b81cb184904a60178128818f01dc00880450b1e031c0f1818503da0a2411582190b4605da115cd3d00fa34420bbc58f0ac208ac0bb807d238634620f6c9ff03da11bc69e41858b1e01c40c28783203e0a0c10c82ad0512025a10ccd1d0432353a156c50b0d8e3c9a0c2c06f03090a0e69e8d110a4a24b2115cc31181e0866292846f151d079654a85631525078e8548782818f163c03b802f002201141e8808f08e2031c038806d03ca0612063c08f08e2163c0f180c703cb07946a78d3d0cfa11bc14489fe83cb07b4144867d1a823474237820f1395031e047847103c6079484d86530d0e0c6c2a382ef0ac201e42b0808f0b1e00940bb81ed05120c542918061162a3b943a880c70ff60cb40ab91630b7907962c7808f08e207640f6856103ca01e20f6c99713fe083c19941e5851200942b0808f08e20764291858f162a325c3a88749092e1fec3ed85bd0d4a0794330836f0a8e146c0a7856883cb108c0f283b90e6e1cbc26f920083c7163c0378db703c6025c14481e50cfa06120f2cd4108de03364918a7f019a) (ReplayFast.packedGroup 6 0x26ea04dc1650a161b1c1dc81b70c521ccc1cd817c80d7026c70f405d836e06d41e5805d1ace01ac103413f96fe05c45be41218a2e0e1208cc2890e3a225207ec5f30569026e4f3902080ef17cc0c7403b9bf638b2008c03b00ee0044029c007192500ee0ad80531566014c01d80770022026c27480fd0bfe2cd45f084291f6604fa07ec11917c22ebc87787c70ee62ebc082906b01ee322483f823101fa240a08cc4370f821f1c3a08773023203f47388a051a01046683f8c891ce241ac680409b8232058c274805717ca142c67b809a80af10dc3e087411ce2329201dc0531566014c03b8011084200ec02b85ff166a35445f08ff101f61f043e387410ee639b415580fd1d7a04ac0a590631911026e11880fd139d015e2748511020a24a407c80f7175d00ee00880770422004403b8053007603f427484370f821d047378b8e8077329402b828f09d2026c22d8c8909d2108401d828517b900ee274803b086d026e21b87c10e821f1439c878d1506148c04d846117b9026e10a8579091239b2029c05308061504029c4cf00a6004403b809b180e2de49128c388137014c0088077013604842ff8b3517c210a44fb813f9c1e3372090c4e9209e317a029c4cf002201dc0298c3909d239a43e087410241014e00880770136014c08cc5ff085e3552029c01100ee026c21084e915ba3b743df87c11d661d04029823101fa076c68f405380a635547388be480a7014c2c28c888137026c20185410137026c09f83fb047e004204dc07717f201dc08c8c890022026c21082530326494c5ee4193991210846f0907a8233064c09f8077013602cc5fc801100ee068442e8eff0a7a04645dd41a187f6108400f87f103420ee46f182a9116d068608c8d1e832712b409fc09b002201dc6508211084210cc3e0874108423bf4090cb791ce230e207ed1c112d62f8204dc4e9002101de00880fd013604fc03b8ecf039a44dc2fc8e450f8e1dcc00384f100f341ac640407781fa026c00885f900ee102403c85a7039901e607e813f013601dc204910f002242a40c9407781fa026c09f8011024201dc27481cd0bf214440f9835300f101de09f80fd0022026c0908077032717e47cd91f5013a24ac274817f11ae23740c981a70342143c43588bd1096136418588e90e2e371c1b488e6831f095481341218bf242ac0e6851109d2001c1358a0304aa320472287bf1c8e001c41988350242323a07ec15b01350356776897e813704fc01980110bf2026c06a818f01fa07342788e45000e1f1c3b981a3210241ac5e341a3839a17e472287c70ee6001c278803303c614f40d141e3839a17e472287c70ee6001c2788033079a068e502820d20d6420468640fd89d2001c0b18f9d0bf209ac89c8c8101fa2d8489c82e502c63e744b18a2b06860d54167823b154237ac8638062831f00cc2fc8fdb031e073472280070f7e1f146ed87750f12068c5e89081178e095474a9027051639345da41a38bf200cc0d181dda38228120d1c5f91c8a1f143c4800720fe09ac83e824d08aa3ecc662418f8a4617e421081631f3a092c757800709d2411c3df8ddb0b7a1a940c78bd30a1633aa0c7c00702c617e467b91c1139e03f62858c9481ab026c09f80110bf2035407e81a3039a001c0c78bcf2452344a0c7c1cd0bf239143df8ddb1c8e001c27885b5031e078c0ee8bb5178e1444128826f1405078e22d814508c50776003855f0bf2443c2c4858d0afa144454f89cf153a2a0c326830d04161f9c2a7418f8f1a116c288818e8347004409f809b01aa03f4210800709d2411c3e0874103462f3c1e08d12834717e421090470f7e376c72381cb000e44e4640418f906a20cc0c78a9a81fb14f43c6845b0bf2001c27480fd0a2220d44198a9b031e2f3c0e685f91bd1063e07585a9207103f600385f9051e063c69a825501f9063e2fc8fdf08c50356008813f0136035411885f9000e063c0e684f11c8a1efc7238ddb03c62f445e78bb50b6a09441078399178d063e0088007027e026c06a85f9227205bc27184350f7e391c6ed8775039634342368bc71a6e09441f180230a4a435a0b7c007191d035606a91ee824305bc81c40d5851e17e4210800701aa092c12a892b1f3a34d409581a509c6125c451883510663fca06ac5f901f9026e09f80110bf2048406a809b07f6443c05b8dab0986454a04dc0d50242068c09f803300220794840818f04a2026a0c7c033210213a42fc8421208e1efc3e28ddb0eea1e240c781dd08d9063e118818e83cb00440d180d503c708c42fc91c1031f02dc44140d5827e2acc09f812103460044210823109d2411c3e2878901aa4704217818f177907765c690271701035689c81631f3a092c01985f9139e0abc285828b19160b7c1f681631f3a092c3bf910f0a46119c17280d483b7142c4e74121802217e415181a3027e004455991390bf2108411884e902422ee482389cf11061efc3e281a51bb61dd43c48f9d049631ac64f90271909075e6358525193d048624b8231227200cc2fc8421086a1efc3e287bd1c8e376c3c481cb08da20bc41689cf11061e3c0d281ab033206bc2d08f9d127e240c4ba89af04960c2c1c08337055e1e8c1458793064e26ac11e81210ab507565c685251701068e09f91ef027e0a3c3f880110bf213a41358cf700ae06fc49581d70346)) (q (ReplayFast.packedGroup 6 0x79437486d702762a8204bc1e50dd200540ca80c9005e305c6958d2d0d5213d42f78677029e04040d38aad012e1b5a080c211214a2a7c0d2896e819300540f280c902021aa4297816e83df29d40d581f124710406064810103ca1ba400a85f709fe04620cac4090329065e0f78a0a8233025c08c410183ca17dc37486d711ce07942fb86e90dae032408083fd14ed040600386e90dae17dc27f805b154210cc0d787bf149a3acc1d18817183d03260f285f7002a00bc37481010192082c3548c2f04ae086420481a7044609a40cb42198dd206548448ee71a91082e064810103ca00543748097035b17dc47341a793823dec4e28da50f1505ce3a982691bba2834556825707290326064810183ca00543748101012e0794080817300290656112853d1be616747bd8643164505ce2fb86e9037e1d4c13481730d5230bc12b8197081206520cbc6e91bba20446a44195805e089429e868482e709a42fb86e9141a095c61784f50233143c55041018bee1ba436b8c830d560e8c139820a81b7095c44a40c983ca17dc1154097964e025c31786d0812f06fc1348859164e1b4431a863305b500560f286e9002a027476790690dae03242fa80970505033e2dc840f082a4144216409783ca005404e8ecf0dd241a436b80c9012e3b3c27f85f5013a41a402d892b04961ba436b802f085a1efc71885f5000e0932064cc7703ca02748348c830d563e6c37485f7074629340cf81a712622a84064840914ed03263c8848b1559005607080c9002a064a064c01518ed01c627a86a9201a1d3c6cb814f1bcd005607080710382005203ecddb01b6227a038c01503ca009465c401583ca17dc01786e902e60ff42048ccb002a303c6188395035a01f41e88071050900560b98409005e07943748ccb0bee005403680c91dce31b2064c1e50bee05cc1fe84090432065400a8071020201b40648165005e1ba408c83e1011e2694405829f1a7a11bc5138a7f019e257a08cc1e50bee05cc204802f0dd2332c10e40c98bee046200ac173081200bc0f286e904320ff40ca8ccb0bee163c0cb8165050a0a046368677125e282c4b780c900ca28bc81084a11c3e0b8c1b88015099a066403942858dd2332c1f0808f03b311c40ec8677125e2a1c23e8a948503102401786e9199617dc10ec3d1193206b633b85251551065e2c785f719060a24355890b141628342458489140613044fc41958bee1ba468c8d490cee01f4492828082e708642c781e50bee00bc37489f5051206545708ae3185e0f6c0cb8643146605cc1ca8a74832f27d4144816512b200bc1ed89170192288c17192390b8106562fb802f0dd206b40b283db12b2019481084a11c3e00542db8a230192245c3218197032a0a940b584cc835b17dc3748d4d0a1e29920b9c165005e0f6c2328df70a522c4c77086bd035606b40b9821c8433163c0f285f70432079435484a90b1e17dc37482390a2a13d453b8a592146299210cc40904320a1211cc5f70472380422d875107be1fec2918f22853f19dc03e42858b1e17dc3748c0f18620e5410785250af2247c791407d841e01f46d289d883e300bc0f840db81b63c8a141d18318e5093647386ab1a6907be12581ef14ea2a7c12688e4850301bc472426f8e363ca2126c06f035e27641538a4a847f13fc33b87c313f508f627f8190847706bc5264239829e1aa47008e030e9e1054182422b8dd2320c36b9182844301944a1421989ea380c20a9048842325c40d28aa084170e2c4b842079946313c64a8ca90932118420f8f12840b33cc62641fb99e6310a0dac45b036907ce12a85f90a8507c62e6901a83cb010401d41e3804e1a4a0edc46f2152297a0dac52300e900ee01d801118f906ce69781a3800e34a205cce671ae100ee01d80330366004405c8c7718a6068c05b809521d631020d1c007042e31d205cc011036602e417a81930a22068c05b81f3047e17c41fd8c7a83470ff40d1840318f506ce0088c7f18ee06cc0c9842f18f106ce008803b18ee06cc0da83fb221e116c07586b1228106de40c87bf1bb6391c2718497095e03ac095845b1f3a1e341258ed4836b31dc40c87bf1c8e138c24b8c7b0be244e463986b1036a12bc1259236836b376c72386b122560df20d9c19318ed00ee0088bed007602e4008919d18a5068e2f88a648327001c63a403b80222fb401d801118fe168c0c980b90076004421090031786007c274853b1bc61efc12e8eb31a120d3c412419382b6004463f803b0172064c0038c148327479c0c9867d055a19541dc86c71e1e05942858b132212423411041a184ba470a0c9c123204a15042af81a08247001c6928461067502e60088c768077004463f803b18ee048c0d180b917da31cc1d381b503261fc41fd81b28327108427481930be219940938147174906d61d3800708422efc0e6801f0f51068e6398007042e30540038ce70e763c5a0c9d2531789048e63b803b0246001c2178c148247108463984e913a900ee5f681a302460e9c639819300762f0a091c1230346157c6398007032606846924123834631cc0da8c1918361ac42f88122836b108463983a7032634c42f8895b178631cc0c980070a8234920d1cc17074e31cc695849709c2029a0c9c3a7032506862018d308327125c27180a6831f001c6398d25067e1ac4451417da382) (ReplayFast.packedGroup 6 0x11430584091f2601f402e8d2f1a0e0684695405d80fe014c02e4097812e138c04e409f8d523c9202ecc9b192e08e464e4045808a005403085a300f90116022822f0a810116022807d00fe01740e0409d800e027202ec0a70a5e005403e8061014e017404f807f0246011204fc0a70a5e005403e80450082029c03f85ed1632001c09c8421013e046a053c07d002a018402085a321ee029c02280071a0a349a053c045002a17b4003842109d2027676e8efd1a25011603e807f17e631dc03e801500c2168c022407f813a41a2022c0410b92095c022407d814e01fc767804100fa005463b81a318ee03442f6800701b6305203fc07d18e600542f6807f1f3604ac0208c7718fa31e4358800706a101fe020807d036600542f6807f002a01f42f6818e80ff31cc6958d2f182e13841d3807e80fb01f4053c04102b501f600a85ed019a3e4c02d84090c16029c03e8ecf13ae37dc0f581290a4600543058f930bda001c6498bf101d2325203ecf930dae04a42048f930bda01f404e8f9b23ea1dfc09581190b0e081c3af807b026a13fc1d1819f149101f67c98409009e04045fa8bfb058a13cc12a842d00fa1efa080c007192607cc64740e98d5606a2053c015019a182c2f68f93081200bc6418c9b193a029c76789d71bee2fcc1ed8c69004a06d2053c6ab04aa040464b823917e647d417084b080ff01fc20a80a6819b033408880e91d9e0702074c111002a17b4020805b024a47d408c80e903f6321208cc205194103a604e892b04963e6c09591f5005e046462480bd04d6046464f8c6b03ae00a410782d701d20d0487c87790f7e1d6c4c8842c824b03340e081108237350c6798cce82331ac427980ce822303340888ecf17e504460208c9b1906033400a85ed192e32645f9809d000a24ac1358c68820304ac7cd8e8a819b00542f6804100b6032c0668007190217b40a68126819b005403080cd020103a6292863a819b010464d8c830082032c2f6805b01d2053428580890ea21d243fd8d650f5a03343529109188e126c48d8325037e0a5c2ed8248819b32645808c8d052217b42de85230f06033414b90a90ba60d6c14683e50d6e158c54c40e9990601040658025010e1d440748c988203325c0208c83019600542f6815301121d3c6cb810108c20eb2080c041193501d6012807481d31dec3c487fb193601dc63440db874e45a2068c41f18e901760df802d05223ca43a982690bb20172065c25304ae322202ec2990536059428586c707721cc41bd866d0cae0e5c02e40c985ae053406840c1a0523dfa029c58f00a630ca04bc0071a8a344c2778edc800b095416b820f0a4a0012030c0410c55014e2c7824f1a350056020801480a30e8c129872a802b0144297801480a3005420190f7002b014400a805280a3326c00ac0152156025c10b81e500c217d40648097005e1ba400a89d719963bac06d816501961a9408c80c103061ba40cc800700a2349c6df8677147204944b7898d022232ea065c1e50bea00bc37489d71996060c37480071a4e13fc9068677153e04040368aad098224bc0658a8681b717d40c18c730d5617d43748007182a349c27f823f074e19dc080833d14162ab46f58a3880c300bc0f286e9002a275c66580c91a5a17bc33b88e5005e0794374801513ae332c0648d2d0bde19dc53a80610bde19dc69181bf003603a417b40c9812e085c08d81e501b61aac35280c90bee025c01786e9002a275c665812902ca046406082d303a62c9c38f411b812e085c06481e501b61aac35285f7012e00bc374801513ae332c08d8129800e320206dc097042e04a406481e50bee025c01786e9002a275c6658eeb027609a406d800711ca19dc614413b8bee239c37486d30d361a5c0df8e19048e0a2c12581f704d904a606481e5002a04a429780070bee00bc37489d71996108427f90470f7e04ec614867704d2065a09dcddb005e095c2de85231bee01bc7094129812e085c06481e50bee00544eb805b047a001c60f8c29074608fa064c1e5012e005406481290a5e1a943558c8302ca17dc01786e913ae332c181813b184a0e5417b413b8d5604ec641412997e6079400a80c9025204ee12b85f7077504a600a8097005e079437485f70192239c77586d30d36320c09485f711ba131426083e1037e091c0f38f868253032404b802f03ca1ba400a89d719963bac26f81290da61a5c160412983ca06b4064c1e50bee025c01786e9002a275c66580c90d4a1aac641811b82ca046406081af00a236fc134811a81831ba426680c1071e09fa08cc6a50dd2137c37f87070dde1334525838f155d032600a852f03ca17dc04b802f0dd200544eb8ccb0276065406481e5002a025c4eb802f0dd2332c09d81950bee04640d5817309820f8409481ec82e717dc3748172823317dc01786e913ae332c54f8119072906562fb8eeb0dd2320c1d181950c821b4c34d81ef035613040ec41ef948a0d9c6ec8342832b08ec550413b89d60792064cd3d184a19dc12b80c8823317dc0b2825704d22c6411040c984d2282a04bc015005e079437480c9032a025c2fa813b034e0464354824511c9060e00388e50cee349a09dc0c903ca1ba404b81830bea00540ca800702321aa41228d2507fa07bc5324119812e03240f286e9030617d400a813b0dd2060c2fa81188277)))) (q (q (q (ReplayFast.packedGroup 6 0x3fe06780e98102001c64840cf819e0404067803300ba02048e0829d046200742fc85a5085603fc074842f19960184578803a81d344dc02e808123820a741188033085602dc6d58095025604148f880e881ff033c040913700ba470400e85f918da321c1288a0518ba173c2178ca6819f10a402e829d085605dc07f8177019e017410a8081003a17e409481d7190a31ac12a815b1cd210c42088cf50fee1d043f68a311cd904a602e8177019e00742fc812900ba00742fc8c6502b610d20bbd13900ba0a7421582c8819f10a402e829d085605dc07f81770102017400e85f918da327c0678c8682ef05dc040913918b905de02e829d085605fc08cd1ef023105ce040805d003a17e46fa8c9e82330174040811882df008472a8e6c82b71f043a087bf0eea0854128802302ed055e4458df4819f13cc0674119803a17e40ee411384a233d2043c29d046205f2040c007010e02042678bf08103017414e842b02ae035c559842100ba00742fc815708621efc6ed8e470a7a165c22d842b02de044c08c81cb051e3f7c04041579566108402e801d0bf210c43e087410782001c633415183d2074209dc01d00ba17e482387bf0247391c6ed81ca8233199c02e408780ba007412b801f010e3acc3df801d00ba17e456e411380ba0a7400e85a508563aec6a680cb8c1600ea04ec05b01950076003801d00af10ac053401d82262e3c089801d00ba02742748056803b2acc0898bf90226133c02e801d02322c3450a8ca506be31ba08cc1132006328208bc29d238208c444140cb803e032c7f24101a0fe10a420d81bf04d63f64873409d853a10ac2f686010021026e307881c80ff184c04d405d80fe01745c1407f80ba10ac04e807f01ae10ac0208c7d000e31d42678c7b0be200cc2148c630046149420d90811fb212546398b451882040429d8c530f7e0a5c6ed919318fd035e67b826b2475027602e842b23ce001c03f804115ee31d45f68c7d0852133c63d853718c63bac2108665074e106c593849d1d6e3bd477d407f80ba01fc63c405d80ba048c02e807f013a045c5c5409d80ba479c5b280d71c862e342158041171e14dc5c0405d80fe017404e816f1da60734003803304ca41f4159409d80ba01fc8f3809d022f00cc85e8ed30852099414a8f1f1f92106c9248a73097a127468784b91d6a04143c6865305f6174204ec09d1c8631aa04ec0d70852099404e8fc9083649240958495064a312405e81170ec61d047b08c9e82230b94233911e81d3317462a8c51187a008407c82d7017a401c8e840cd94ea061448b405d80fe046402e800708560104649853b0f7e3acc80680e880bb10ac02091e701ae044402e8c5f194a03ec0ab81510856010412c91d119121cfc1658eb302b6033202ec0d700ba17c429b8e430275056e097882482773144280813a80bb31740ab8e4300b9055e280801f0842378a088c42b23ce035c0208111194a14ec3e087411ec205467218c6e8223479c06b81510222007c2f88e4309d210846f190c904961eec8c54111a3ce035c817811082a310ac0208ca11c86327c29b8c6a82630b5c48241198382479c215804117f2108406b8bf70be210c43e087411c860462080c4f102e204c4080413d88de123a09dd04f18a1039e70f90210526039a09cc26320590496861812481cf039c0bd412580ca209208ccf6117d501fe08c807f1705046603f819300fe04640928af723ce04e41fd877f13fa3ba209cc42b008231f463d85f1225231cc094c6b1036d04967798c408233400c5f6407f80fe0464091c007170d046603f91e70232035c21581231e0a13cc5bf8b8d0be204945c2875d16fa049e7198d3e824b048c06b8b8d0be21ac40a588a2824710ac0208b8e8233479c089812301ae0462091cb2516c9046e7218b8082332e3c2f88b8c822710ac02040c182ae0edc131832d02260dd432e80c10da1006619a80188227055c89241119c8631b2080c0fb03121db43b787610e82453c08940eb9f560c5c6da878c81b704f452040d788520fec57580ea80ff036c03f80d6819f1ac40a8825b019d035e06b842b0082400c5fc40d7a3ce400c06b405d84ba017206bc00717e22b6406b8bf701d7183c1fd821b1339035e2f884350f7e1d5c3e087410042438c7648e6f01f2118409581510012084c06b8bef17d60b5413a911d0d4a03aa074ce4318cd036e03f90e3029e05145f4407f9e0a3bcc03f40d1a1b23efc7d640cd80823132053c041192501fe03f8a01187901fe500807f0399027613292491f92047c20d407f84ca49247e4811f1dd101f60a290f3239101768688c6c80a7280c4a189ed060e2832022c20f0a4a449a00ac01500fa0114201805d00a6064c00a807d008a100c02e8c7700a70a442048df70a5214e42c1809d13ae05947c9807f0bda014c2108007014e070476e81911a29029e00384df09fe2d545894053881200bc1ed84651bee14a429c807f0522014c5718eb70d7a029a029c0531f26326a029c9d7081200947c9807f00a600bc1ed84651bee14a429c8523052217b404387510ff616f43528b011d6e029e3258b1f083502761dc86c7057e142c398866f1d6d0176022807d005e3cdc02e40978496470a02ec09700ba0114201807d00fe070204bc0450806017421080150c16064c2f6809680bb01f403f8bf3002a) (ReplayFast.packedGroup 6 0x29f20e0c42721c20fe40e041e78282095c01c41e5a16a3b620efc3a1229107762f781aa83b30a546dd82011b35028620380a1084e35a47ff8e3480b717bc02d41d788263b640e9c65f166211a20e5c461028a03dc0e541cd83122ab20e5d0fd1e0e3f520e4c4b51b25070e20181c283833ffc22141b7836e10ec21f8a58836f2a0c21e8a56836b10fc46640e781ce09020d9c263176101ae1fc8a7d00d60f720d6cef51d4506ae0d48917125210ec42541a98bda244c21c843d108d069e230831f1f7e12ca0d1d13901c9045e0278116808b0944022419f80423fd20ccc02d034d00162f9800482270fe4089401d806200720cbd0e9008106566c7804083271ca4020419184c201020c7cd6b00810636303804083133eac3684185a1ba36942cb41838a1a188a0bec44114d23eac6e486d10cb60f620bdc67715dd05de31380ff1e5e22ec086817384fa3cca09ed0c508c203e4270813c82db0db402c416384b218943a8874d0ef61d640abc6a71696055a0adc5091475055e60580c881b30b5c064847d01b1032601380c8827701944ab413784be022a098c4270081049e0ae817f01ca04c409b814305ae0e840938946826f057407285d702630b9432e8663225d04860488120825303dc2eb4127a266423a00bc525002d048607b813082333e4c20280b10c31044e21283f3219a003c53e41018c3a3b0a07fc4052161016e011805a81e318846cf401784b6005a074d10f098636aa003c0070d2103960038c8281c7001c58040e1800e311a06bc00718b103560038c98819f001c63440c7800e325a053c00715fd026e0038c8c8133001c5c44093800e2fca040c007193501e60038c9c80ef001c63b406ba42e03c202dc6770426149402c90950af1015e0158092803b41fc06a4001801600043ba818a8033098c924401781ee115a008c4612395001e00b8083019e001c0088056802f001c00c80110856007400b801502da01045fc805b014d0066008842b0102029a008c01d013210ac00e8017002a0734008809b0a0217e482740118856007400b80410136001c0e0801900d648bc6098c670a460944210832b192a182c008406b803210ac00e8017002a07342fc80070a0232446fa87bf0f8a391c6ed87890e72204c640806b18ce147c0938c4480d7001c2fc82510a4a083c0898e2b055e15d42cf839f018d00660038c8f0856007400b8015039a001c2fc850102da2bf403b840918262d8488785291d6e11947a690eb1dc231140ae806b003101de215801d002e00540e680070bf2324421b87bf0f8a1f1c6ed87750f121dcc03b8c6720fe01e203bc01d000e00bc03b80d71901031e0fc81df0aa1026e00b8192813310ac00b80150135016e02383fd102a1dfc88780c71b72422c04c4019802e10ac020805b0bb60062067c081003a011c1fe88150856005c00a80ce81af420464740d5837e09ac726907d21ce2bea067cfaf01ca02d40178df88137020402383fd102a37b429680b50efe038c8874081803a10a470a855908060ff4215804109f5005e7218017003a10ac020800701c2324a00bc01d0856010472180e10136033c0408007002e3242040c09b019e098c92483250596390c040801d08be31b4625825d222d005e0e680072286005c1658081003a1024114860f1c2e465c28080f3073a32ac4dc409b819e450c0e28e43003a10ac020855f1ac6026a067c01d019e10ac02084031c8643da067c081000e00740178e43013632046488c670812009c60981b507b5026e04080071c8614dc633409584c60ca4924407d88c20b5c07b807c8103390c2158041003a0384040407b881208a430791a3182614e4017852908be35ec6be807b008629547a682eb06420c642cd85df0135020600e80071afe2fc202dc42b003a005402d4063817a04dc55e405d9f160b94233878280b700ec37485050241007621084e900ba016c0c8801c80b7033c040800716e213a4040800700b62f3c0198ac51586007402e85f9053a10ac21090470f7e1f143e38ddb0eea1e643c4877302ee2f1c12a80d7176a01dc5e8902b0aa62d8420c809502c6018c7ce8bd305621f5435583a30516148c15a878d0392119409b864b01aa2e6204ac29d174e02dc0c680951731016e2798177000e020400e805d0bf216945e3805b0275033e067808116c9033e01980cf0102007402e85f9053a10ac56e87bf0f8a376c3ba8789099e2e3406b9081170201dc5c240cf8102108402e829d08562e2c271813b170a027689c82c881030174003801d0bf2169404080cf04ae03a429b89e9013a41dc63340e9810203a2067c0cf03820206040805d042a00742fc8421159d020602e801d0bf202048ba881a8103033c0408ae515ce0404215805d053a02cc07f801d0bf228542178061022d0406080801d00ba206c75987bf010217e421b84f3193d0406067808117ed03fe040816d01fe04045848a148203020462e80cf0102017400e81730f7e3acc40d8bf681ff0174040801d0bf247045028c5c819f0404067816319ee033c09480fe819f033c02e800708560a7408c82fc8203033c02e80ff042a0404094828f003a01742fc85a500b6001c7268c810516095489f4129819e0174003801d0bf21694633815b2272155a080c0cf000e10ac17e80ff019e001c647805d042a00742fc80f502ad)) (q (ReplayFast.packedGroup 6 0x2fa427080fb1cda1cfc184801317dd01c65fc8bf717d6012c5b2821301260fe45f682310be6021c308805597ee024c1fc820b24a22fea025c09300aa3b64876844d009501560498401084a1554804402b8002035c0678081020a04a412d8120803b000404c401781c202f407281430002026407a81750fe605c43b18d650eb21dac6f2818707420d2403b8277002e23e200dc4e70fe605c405c4017806206fc06f810b02060c7461540158b4a0872000c001002a031c8128092802b005c00a80d70002024c00d80e5028e01dc12983a101121d3c72784ed2259006e00b80150002024c06b801b01c204bc012801d22621d2200ec0170002024c03b80e3162a078c0408055019d006e00b8015000202d4049815f01ae01dc07b8141106e46d4083908f06260c7442d885107520a8403c88550d8e4552000c02b0036031c8408017002a006c063801d0002038406b8077019e03dc0934029a49e1fca000c017002a035c2768001013611bc21187688003100c00b801501ae0074067807701aa0104040800121ee026a000c49b02e23c2c3f080010fb90076917801b018e41fc0728017002a035c07b807707420354020808104aa17cc83f801d04d6242c0e789ec8037005c00a80d70036033c03880e52252038427b80f7005211840684071802e005406b80438082020427b807c803701040408017002a035c27b80771d1e0c9400d80e5043a01c200dc1bf095200ac07180a703f62c9c021801b018606b42cc407184aa052c0f7879d1cae1f5c3fc881280c71b5c1e389b0802f005c0314057828e1b7a00bc05d002e35fc049802704ba015c0178071018e37dc29183db01ee0504848845b0e9a01d43ac80e51f5a034c07080bb204101c66bf8093004e097402b814901161d3c6cb80711a060392038cd7f0126097401380570292022c3a48d65059600640708497064a045200bc0571afe024c1fe809b002e03941658fc101c1005e6bf8093081203540138057028e04dc3a8874d0ef61d6400b405780ae017672180ce80af035c02e805700c70104040405780f2018c063807300ae01c4049407381ca031c039821b01a901ce12d86a90a4a17bc2de87fd1ca6481c11e406380f202a40538ecf0126097403180e50d5600343a8807b0ff6368c06a4063876e3b3c049802f04ba169403c81c70152029c03d80d51996001c292801904c6450c6df8a09038a3f0c1bc405d81ae02a411c80410102017435f807e80bb08e40e380e500ba08e476780930a1602a4006874d0eb2018c07081590f4e45fc22d878480c700343a687590ea21dec2d2802f04b20b5c0a68029038e02f403180dd01b2032478a8a2508b603cc51082090f061024039808f08e908e602080810476039412d8239047b3c14049423b8082020402b809304ba015c0498239a386031a117c25b1fb904260c6921502120462114c271212d085e01a821682ef12dc0bb4225a1820032111c4950786172a10bc53d1cd5054610680230e821ddc0a841d99b26088c1148224802702546c984270c2a3c0434e9143059607640098216812b109c30a8f011b360a54539919f241e02546ad8e59235209247c0855d002629f204ac615084e076404a822b87f246020d6c1bf04d2485c16d403f9b2643542138e43006a2ccc747803f0d420fe45758a7d089e06b2114cd6f038a3c62112c24304920a24197832d1d71088e6c983db07b2004c6d9808f048609248b984a6822f018408b40fd84aa03f20fbc29d23ce07c413e819483e30ecc26d41b385e20a2c71c404587421ac402240959e020a5404a81b30dcd07be1d086b106b106c600e803a8287050c5d141af8c3a143422041a59b32164a0bbc16b0b8d042645d808d808214342848427031a106c7d5808d031e06bc0d2810902d605dc1ec416b8082109c0c6853503c104260c683010082109c1d98559021205dc59b41098a7e17146e291891ed23f2c75c8453111d0236020850d031a109c20d83010a120fe420281ef021207dc046923f0aba0be48084109831a010421385090a1a106c1fc840503de0654084838f06d605aa084c0410a1a109c0c683f9080a07bc0ca843b080e142408481f082d7023491f4109a02205ac17d82eb021206c20f8c1f1247d080e163847883c3080c13c8dfe826b02946d68715014a24ac6d58413080e38d40f08134844343746d2878c8247048c1d18e9a843b17b42fb803a81971ba4065421b88be005202dc0f900b5086690581b58cee06d40fa4207840e29ea10bceb914f908460558e48841743746d28b3680d701ac87642079b6637220fac4eb1d95047e2138296809b17cc2928f0d1aee456a01fc03304d639340df8e8f19ee0a6408f82bd06ba39040fa82ff007e14c42a2804d0586006a102caef14f5080633b85ef125d070672180b1038107ee3a9826e812302441bb41f9856e3cfa0fbc18d032a0dcc2e34177889e07b2048c041084e106c0c684b9097e064404885ca82330104213818d080a3d3c6c585350232403c45d82bb12e61c8c0bb41f389ba01020f8c271011904760208427031a03fc08e900e83df080c13c901080973b642038797009643b20f6ca37072211a20efc14b09ee03dc23081de83d70a2419141e983d607a443441eb887610f44c541e9887221aa022c5f3008902862138fe90141074e0198ad103a6) (ReplayFast.packedGroup 6 0xa2056c10f015a025c5c5804b171e018c00e80a516fe077c5c240ad867222c204bc063003a02945bf84ed00c6007405280970876483c0258b8f015217cc90a8b8c815300740ba813f03d1025e031801d014a2dfc0258b8f053a46045c885f70752140c04b8e73147a2e343c888ee812f029421f8e83078e0f240b3819b1ab225644c481810355018e72d8b81012e018c054801d084e03a422140a98132018c0e3801d171a07542f9842715f22e440198dad21022dfc3cf8b848133101400e40639716025c77b8b850d6202a45bf8b8507420264213804b038e0a746d58d8b01d62e3411885f3041e018c30889da815302a48348b84815302645c587c902f22e42043c499013200b400f80da80e701dc025808100f217dc35484a901aa01841108007010e2ab403986590f19029e35484f5034d025e0258b8e805305c40144091884e022455c8ab70122106c2508fcd1716024e04b81948123029c5c58509242a029c5c5850901222e140498b83023e2e345c884eb0cee17f40c68003153d029e0448091170a024c5c1825323860222049d099171602247d483d717020d8c5c840919b260224213818d0766024455b8b8b0d9e2d32048c065012206e45c84091921a2e04013818d09ca09c4111408980962d92043c6e90d5217bc33b8681039901fe842807d9b3245da03dc0f51cf501d66af822e807700ec03a8e5b019d01d601d906901ca0204782807700ea001406a403b800202640408429013600f40518077007601d42ed80d51c9a033c02681a280eb032c03c406f804203e40b6406d82ca1a240dd89c1211a19f2035c52308260752025c1310836012c2518e0f031a07b401981310836012c25184a5031a0ecc0cb80410f1a29f4034d01d1f95012e0c68d91031a0244098818d00963eac6c6404b831a3634025818d026201042e28dc50cf605a47ce404b945a063414385cb0d760f9c098841b1d720a1c0ca8fa5008200cc53e816a805f0004362402b81323b4c06b80f5006642f407282d7038e04442d28105005620f2016c093005e00d40168ad5009601ac049802f21aa2fdc0368bf900961e5c5f685f31db2101c037861103b62fc2025c02d17ea012c24b84df00d22fa40368bf9005e2d9403a8bf11a4243140b887af17ce391c6818b1917dd01d60348093005e00b40e0406f80d22fa45fd8093005e43545fb806d17f200b40e58bf4809701b4049804b2096109c5fc802d17ea2fec354806917d213f40be404b812600bc86a8bf700d22fa40168bf509ee012c3088bfb030a05ea025c0690126101c01784270096111a034c093005e43545fb8093084e01b45fc802f00d22fb42f9806f0c2214343e4921d209a0fe403a85230b2e2fc40168bf52152482203acb65042a024c0368bf90be601d43fb87410fda39b42bc8489091606dc1e88a9a80eb2d940168bf500da2fe4017915b17de2c643278be680df2fdc5fd8677005a2fd427a806d17f21aa40178093030a01bc2a281cd03120812037c5971d4601cc21c806f154901ce3608a9e80df196c0c4406d805a1484017402d805a01cc5b290cb17e10156213897b016235a2016c07317e201545fb802f012600b4237806d0c222fec275867700de01d42038a6123662b2c33c4075887a10fc533406fa13616440cc89c11b4a10f4591406d80ea2fb40398bf108de01545fb8093084e00bc56a8ad900f602ac5f484ed00da01fc037807d14be10ec545406f88e211dc31a82ef0d0d01b6049807b01562fa4276807317e211bc02a8bf70cee2fec8c0850700da01bc0438a8b125242a424481b6810f024c02a8bf70cee2fec283807317e211bc2138573058e271a03fc09300f602ac5f484ed00ea2fb402a8bf7084e00bc56a8ad90a3201f62f985fd17f22fec3618347083501ee03a8bed00e62fc42378093084e01545fb802f1d86405c5fd819917d219dc2fe83a9152a292c1e4847680eb01cc5f8846f0126109c02a8bf7005e185422580ad043e2fec0cc867700ea2a544e6856f03c22a4203ad1b308ee03bc413407380e62fec049842700aa2fdc01784eb0cee00d41fc818514fa42d453340738456024a034ce43005d015604990d5005d012e72180b0805f024c0258bf100aa2fdc5f5802f17da1e5c034402f80962fc402a8bf708de024c5f5820f00e63b642038df7005e42a44d9901b03fa298452e86770ace2fec3088a5e80e701545fb8beb00962fc4034c06916c901560258bf117d6024c6c5805516ca00f48628fb90f6a2fa43a380af1e1a2fb202ac09300aa364c2028ed91bee01c632f8ab480ab024c90a84df084e012c5f8846f084614245f487691c1e2f9a025c09307f201c4267918100ea2fac0258b6500e2133c5fb821301260fe48c088ff04620152038c07107fe024a038cbf501260fe40258b65084a2fac5fb821300e201cc1188055035e187405890e080e7012c5b28bf717d6084c04983f9084a2b543108445088202bc26f8be901f639b43a287430e72393c3e681131d0215245f380730cea124c5a5857680e701cc03d81f1136d01ee11989170ada07c448a407380e626f203ac04b16ca2fa407d8bf717d6084c04983f904162fec02a867700e708cc48c407180962d945fb8bf501260fe45f58bf90a4a01c4039820b17f6482c33b86a9040e29ba039cbf70a4a084c04983f90892))) (q (q (ReplayFast.packedGroup 6 0x2c063816704f600ba011c00b018e168c0208081019e149400e821301ca008c3bd822e8047007406780230016031c3a28ed300ee392c015c42f0135008637480410016031c00b81b08037432c04d40178016005c06340118082002c06380cb002200b400a80cf002f1e04018827720fe028c83e801701ad005602080810016031c000802a8023010406584cf0136390c067804101020974033801c8017008403b801b005a0074020808104ae00540088079019603546d0828b10361d340058f29019e14940a84021892e006c016800b008202041658e4300320384067832504ba0f4a00dc01b2272002a00dc0d70016000400e875d00360382005c00b1c860394067802100d600b2010c00b00ba010c072400b802201e4020800b01960352005c0770002010404080e5003a08542f9800b01ae08d4022802d23de033a005c041010201dc072800b000a033a005c0e5003a002c016801f00c5002e0058011008205540df803b083609ac873400b81ca002c06b814b00820204358802100ae013403f802c809b3f24010c0e50016035c0a5800100820204358801100f201dc05b82550742218c4298dab10b60a2439381bf10c239442f983650572085c06a400b8082020407286b1002201e400e8021019e008c12d806d00ee032c00a80d50a4a16f43fb87770316002c026406d80d63c84016406b803a008c24b804101220202010c0e5004233dc031c0410102125c048802c8043007400f8cf700590046010801101ae0104040806300ee01ac067826b1d1e0c947ce812b02c2039412a856a80d70004020808100c601dc128801d041a17dc01084e5013a048c07240638042004402ecf0501ad008601080e109ca000402080810d52021a010c4e5092e010404086a9003a008402e89ef0059017600880d709ca1ba400e82372196026c2148ab300e5004602e801102fe0004031875d01c1018e00e81450082029c040405d802213f402080810d52007401681491b9a007c520807709320b2c070401189fa007407283a500ba004403d802c80bb000402086e909521b5c0bf808100ee02dc1e38eaa802303941d2814b0002010437484a90dae05fc04086a9003a03d402b801123360b5c0678277121e0f144f8401189fa0104040879d0fae004202bc0410102096c02e4053829e25b2013c01d00a6025c283802700c6015c5bf80b1020a0e2202bc01d00a6047c04b4053972213ac5c8806b171a00746c9807d171e009c5c185f700c600b412b8057238619dc5c5849d00da11c45c38053237101b61fc820b14cd014e5c38057172201ac5c6801d1b26014c5c28063005a01f45c780271706095c05f91c30cee11bc5c58a5b151a483c21e806d0115015e5c8801d1b261254031802d00fa2e3c0138b8304ae015c5c8806b003a483c284808a80d700746c9849500c600b403e8b8f004e2e0c12b860d242a101426f805500af027c5c5405380fa2e3c0138b83172217dc031802d04ae007419c83a30d56015c5c6860d242a435426f8289029a014a02bc55f172201f45c786ab004e2e0c2fb8063005a095c00e8057001a1d443fd85bd0a46165c0354089a1fe057c35e8459018a03b436d405781122dfc00e8063004e02c4213845b015a015c1888b8b15f2362c707808a811300742138097052e007404b920f015a0194284845b01122e342138b9121ba13ac33b84bd12c9025e05780ac81130074213807d171e009c031860d0306101486a805517222e045c581a52019015e03e8b8f04ae2e0c013c07d171e0224013801d07ae13b45bf4027804e025c5c586b1170a007402b8012804f00747b88063005a009c04b814f1715025e00e80570129009e00e80570172018c0168097004e046a04bc063148200b2044cb9101122e2c27286a9092e015c5c68063005a01f433b80970fae08b42578e99170a01940608b7e812f2e440448b8b09ca1aa402b8b8d0bde00743f1870f0dba0a5430a91a08113015c00e80892132022e5c88b8d0cee2df4031802d003a2dfc0ba813f00ca44f45c3820b020a03dc47e40898942364c00e405780c600b400e862700ae02640448b8b02b62dfc86a8b8104ba009c0a0808b0e9235943f980e716f90226031802d003a43540d08b8080af018c0168b8501122e0401380571716125c048c15309c2192202bc01d0c4e015c5bf840502b5015e00e80891702018c0168b8504be015c3a8874d0ef61d6420280f702ad022686a801c80fb010403e8b811c8602a203ec07d0082063409880a9011203fc08e88bb1e9e3eac0b9408980fa022402080a900c60f5c283811881134854020407d8082022430e807d04522e12044c063005a010404b80911706009c044807d170a2e2c5c8827d22161a943ec81491045024605a8040811301f45c28091008203c403e8b85171a02240e38063170608c405884f881230244020407d808202b412c80bb0c3a02a41eb8b7f00fa2df409f880480fb051c0988ab703e2383c2e38b8b0d4a01f490340c3884a0fe422040bb972202b40548363017302545c540b5853a02a2056c063005902a60488b7f026202b45c1806301622e340c7819109da02d42898b911c1e17f405440b5811204c408080afa04a2e2a056c0631b160244058409781222dfa031c063003a48645c1406380c600740528b7f012e2e2c0568b7d0266) (ReplayFast.packedGroup 6 0x240138ed90826043490b865f1662192a004c003000a00248658c8e8013000c00280f9009e001c65080250002109c1fc83ff193e002462d810509da05047da80850352245c01b874d07e21d043e5846b1cde15cc2484009993e00041fc921d1946082c10c40078002109c00180051606012c0c68109005a327c0038c7900120034013803900ca050486581f118b6323c00985c6801b000c0f94009809600b4125824f0d9a31aa003c003000a00040258109193e1e5c7d4802718d6084c004873d0f5a43140088c8f000e0fe422d800d07b10046025802d031a0004213800300a607dc032400980021e5c7378026800f00040258109193e1e5c0138fa918d6084c07c802d004a0634213800700b201bc39f82d70eae32140cf81f7017a3122003c00902dd00160028011004e000c025802d01261484025802d000204240c6800d2386092c17985cb037205ac0038013811a030a006c18d084e477c7808267002607c486740058006000400a9025005a00cc0028ad100e229f2002d025005a0044013813d08c20004649800d18ea00fc633820d04a2005c64880050a4a32041f4913918ad005e01980011b161a0c052852307d2315a00acd9300010046000800303ad003e21381350141001e00083f9009e020c08983ff016243840c785d503b1000e0018001080a4854284860d21aa0ffc00b8ed907b2443c02a8529053a479c0008ed9004e03e4887802d21962bf462b8c670282058c0148c8101123112001c00f0002000c00c80110826009c00d84df0a0e00540038c93192a03e40ee401b800200640088413001e000c013801b020a001c6498c57003a03e42768597124e14946334007800200640088413001e000c013801f005a001c01e8124803f0004209802700361e34865801d88b600042138c571c1e1d54622401b8002006c732802c8037000484c801b042a39bc39f8eb31036432c649401ba19631d200cc00f0002109c00d82110031006e648846f084600042138c5d09da1da47078c4a8033006401340118006000400885090a0e005400b8ed9004e00746d2800f006600d41ea802d0002007c64a81b50035007e01e8fb518a2318402d8c5e803b000400780110a0e005c21383db0872078200dcc95192603e410040178392000200ac509084e07940824011801e000421380110c2a184459780150886101c1e88027002e46cc1ab8921042a31d457a8c7e802f0004213801508860f440088611165e003c1014015800200443088b2f0006003c21e801708e22aac00780010006004421e801708e2006c000843d0c222cbc213801d192a005470784bd08de009c6278953015604b4630401d800210f40fa401b800210f43088b2f0c2a003c76c910f020a0d5c595802d033a1e9c6e0813a802f1194047803507b500568658c94802300042138441080e003c1ea901d07a2111c00183b31c1e106c24e849f0b32004400a86530a8e1a1c28e82ef05da335200ac00f017e00042138441088e0f4400a899b08f1005600084270882101c22383d109a23f0c28d856900ca00b40528986802307e41184003801e0004213818d0766106c24e849f0022101c01380150322006400183d500d1000e00084271c1e012c016818d032a07fc2e38003097e12ec0328f51002e017a00cc00f2196324200bc2bb046100560c684270a0e05da008c427083646040c9816b096a0f62007c001084e0fe4575800f009606340c98ee9096e127424f8edb0b8e01548cf8fca801f003c00083f91d4614c401a8a7d2302082c2138aeb002a3e040238291161e2c2c5838889075e17bc066400f80020fe4213800f221e0042007c015001e01241ee8f4b1e3215641f7401595d60fc41f983af0ab23e02008c02d0002070c01383f92302082c21383d907b6023c00783f107e6089c2ac8fc3002a005c838801118a2317462f8c5300ca097401c4011804e03ec0084017812a000200ac02d0002142484c91710b0207aa008c0b11081003690c80008017432c0134007a41e000600080d5003a133c00d4001801a00b40008017002a033a000c04100220034016801d00ee085404080790016031c000907f01ca0e8c07e8f6d0f0d0006006802d003a01dc10a80110abe0184020808100f217bc00082310442001c4ec400d808202040088079003a00340678e4300ee206c12b87510f3a00640728b1900463a3200cc5f7029a06cc028400d801a03540208081003a097400f90d10136006411280e4803300ac16580190e92038489880d6803f0104040801d00ee206c3a487ad099e431404d400d8082020400e801f0106004403c80010abe17bc01080cf04ba084c292800d01ca00ac3a8877b03a206f48a180770166045a015c0410102007440d8f67059601da00cc00b018e04e400c802381c20c9488b402180820204721802b003900460208081003a004406a8021005a008c015c3f700ed008e721801101aa008401680230056033a006c075001900ae0208081003a097400580c7132a00aa011c04101020084016801101aa002c063801d004601dc309802f019e09744ca82130a4a026c6b08429037a0a547808e0f0e2500be72180768047008406b802d00220354020808103ce0072010c01101aa0104040800b018e007401080cf0426149401180d70062039412d8015005e05743b380e08063)) (q (ReplayFast.packedGroup 1 0x140008007001200b400581d3191d002e000800b193e003c01390c50f6a1d1c7548215042631e46ab8c6a8017102c0054009800600145828b030002) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28778 : (runProg 6 (evenMask 217) (s28778,get4 s28778 0) p28778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h10 h36 h38 h44 h47 h71 h74 h85 h98 h102 h108 h119
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s28778 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z977 91),Z5487,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1851,Z6937,Z1851,Z1851⟩,Z2879⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4794 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1138,Z5793,Z1138,Z1138⟩,⟨(R u44 Z2230 44),(R (R Z7119 u7 7) u71 71),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R Z3099 u108 108)⟩,⟨⟨Z608,Z4945,Z608,Z608⟩,⟨(R u91 Z1391 91),(R (R Z6140 u7 7) u71 71),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2453 44),Z7483,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3277⟩,⟨⟨Z778,Z5236,Z778,Z778⟩,⟨(R u27 Z1559 27),(R (R Z6734 u7 7) u71 71),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2681,Z3540⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3882,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1028,(R Z5610 u36 36),Z1028,Z1028⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6988,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,Z2901⟩,⟨⟨Z392,(R (R Z4828 u8 8) u36 36),Z392,Z392⟩,⟨Z1206,Z5848,Z1206,Z1206⟩,⟨(R u101 Z2311 101),(R (R Z7160 u7 7) u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z663,Z5029,Z663,Z663⟩,⟨(R u91 Z1430 91),Z6272,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7640,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3301⟩,⟨⟨Z816,Z5346,Z816,Z816⟩,⟨Z1620,Z6776,Z1620,Z1620⟩,(R u37 Z2708 37),Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4741 u8 8) u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5714 u36 36),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z2058 u102 102),(R (R Z7056 u7 7) u71 71),(R Z2058 u102 102),(R Z2058 u102 102)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z443 65),(R Z4857 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1249,Z5986,Z1249,Z1249⟩,⟨Z2367,Z7339,Z2367,Z2367⟩,Z3196⟩,⟨⟨(R u10 Z682 10),Z5085,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1505,Z6464,Z1505,Z1505⟩,⟨Z2585,Z7775,Z2585,Z2585⟩,Z3353⟩,⟨⟨(R u65 Z866 65),Z5383,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1653,Z6821,Z1653,Z1653⟩,Z2792,Z3691⟩⟩,⟨⟨⟨Z174,(R Z4764 u8 8),Z174,Z174⟩,⟨(R u85 Z1122 85),(R Z5765 u36 36),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z7081 u7 7) u71 71),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z544 91),(R Z4888 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1356 u74 74),Z6070,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u47 (R u44 Z2436 44) 47),Z7402,(R u47 (R u44 Z2436 44) 47),(R u47 (R u44 Z2436 44) 47)⟩,(R u119 Z3239 119)⟩,⟨⟨Z711,Z5172,Z711,Z711⟩,⟨Z1535,Z6690,Z1535,Z1535⟩,Z2648,Z3443⟩,⟨⟨Z922,Z5432,Z922,Z922⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6878,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R u119 Z2852 119),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,Z5496,Z989,Z989⟩,⟨(R u98 Z1860 98),Z6947,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u119 Z2889 119)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4800 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1147,Z5817,Z1147,Z1147⟩,⟨(R u44 Z2239 44),(R (R Z7125 u7 7) u71 71),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R Z3103 u108 108)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4959,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1399 27),(R (R Z6156 u7 7) u71 71),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2476,Z7506,Z2476,Z2476⟩,Z3281⟩,⟨⟨(R Z799 u8 8),(R Z5273 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1580 91),(R (R Z6740 u7 7) u71 71),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2687,Z3550⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4033 u8 8),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1034,Z5630,Z1034,Z1034⟩,⟨(R u119 (R u101 Z1996 101) 119),Z7005,(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,Z2905⟩,⟨⟨Z396,(R Z4835 u8 8),Z396,Z396⟩,⟨Z1216,Z5857,Z1216,Z1216⟩,⟨Z2329,(R (R Z7171 u7 7) u71 71),Z2329,Z2329⟩,Z3172⟩,⟨⟨(R Z670 u69 69),Z5038,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1475 85),Z6320,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u98 Z2570 98),Z7657,(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3306⟩,⟨⟨Z820,Z5357,Z820,Z820⟩,⟨Z1626,Z6785,Z1626,Z1626⟩,Z2758,Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4745 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5736,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R Z2063 u102 102),(R (R Z7062 u7 7) u71 71),(R Z2063 u102 102),(R Z2063 u102 102)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u10 Z471 10),(R (R Z4863 u8 8) u36 36),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6000,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2376 u102 102),Z7362,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3201⟩,⟨⟨Z686,Z5119,Z686,Z686⟩,⟨Z1511,Z6484,Z1511,Z1511⟩,⟨Z2594,Z7804,Z2594,Z2594⟩,Z3372⟩,⟨⟨Z896,Z5391,Z896,Z896⟩,⟨Z1657,Z6835,Z1657,Z1657⟩,(R (R Z2802 u102 102) u117 117),Z3699⟩⟩,⟨⟨⟨Z182,(R Z4777 u8 8),Z182,Z182⟩,⟨(R u85 Z1126 85),(R Z5772 u36 36),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z7087 u7 7) u71 71),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z554 91),(R Z4900 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1378 91),Z6090,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u47 (R u44 Z2440 44) 47),Z7426,(R u47 (R u44 Z2440 44) 47),(R u47 (R u44 Z2440 44) 47)⟩,Z3264⟩,⟨⟨(R Z720 u74 74),Z5180,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1540,Z6716,Z1540,Z1540⟩,Z2654,Z3449⟩,⟨⟨Z928,Z5443,Z928,Z928⟩,⟨Z1791,(R (R Z6886 u7 7) u71 71),Z1791,Z1791⟩,(R u119 (R Z2856 u117 117) 119),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,Z5506,Z1004,Z1004⟩,⟨(R u37 Z1880 37),Z6953,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u119 Z2893 119)⟩,⟨⟨Z287,(R Z4804 u8 8),Z287,Z287⟩,⟨(R u85 Z1175 85),Z5825,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z7141 u7 7) u71 71),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u57 Z3116 57)⟩,⟨⟨Z621,(R Z5013 u36 36),Z621,Z621⟩,⟨(R u91 Z1422 91),Z6234,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2483 u108 108) u111 111),Z7531,(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩,Z3290⟩,⟨⟨Z805,Z5316,Z805,Z805⟩,⟨(R u91 Z1590 91),(R (R Z6747 u7 7) u71 71),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2691,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4621,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,(R Z5665 u36 36),Z1038,Z1038⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z7012,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z400 u71 71),(R Z4842 u8 8),(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R Z1225 u8 8),Z5871,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2354 u38 38),Z7311,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3178⟩,⟨⟨Z674,Z5052,Z674,Z674⟩,⟨(R u85 Z1487 85),Z6354,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u98 Z2577 98),Z7674,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3313⟩,⟨⟨Z824,Z5371,Z824,Z824⟩,⟨Z1640,Z6792,Z1640,Z1640⟩,Z2766,Z3645⟩⟩,⟨⟨⟨Z149,(R Z4752 u8 8),Z149,Z149⟩,⟨Z1108,Z5750,Z1108,Z1108⟩,⟨(R u121 Z2100 121),(R (R Z7068 u7 7) u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u10 Z480 10),(R Z4872 u8 8),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6026,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2381 u102 102),Z7369,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3205⟩,⟨⟨(R u10 Z690 10),Z5144,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1515,Z6572,Z1515,Z1515⟩,⟨(R Z2620 u55 55),Z7837,(R Z2620 u55 55),(R Z2620 u55 55)⟩,Z3378⟩,⟨⟨Z906,Z5400,Z906,Z906⟩,⟨(R u98 Z1752 98),Z6852,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u119 Z2837 119),Z3743⟩⟩,⟨⟨⟨Z187,(R Z4786 u8 8),Z187,Z187⟩,⟨(R u85 Z1130 85),(R Z5779 u36 36),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z2217 u108 108) u111 111),(R (R Z7094 u7 7) u71 71),(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z560,Z4908,Z560,Z560⟩,⟨(R u91 Z1382 91),(R (R Z6114 u7 7) u71 71),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u47 Z2444 47),Z7453,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3268⟩,⟨⟨(R u47 Z728 47),Z5188,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1544,Z6722,Z1544,Z1544⟩,Z2662,Z3472⟩,⟨⟨Z932,Z5462,Z932,Z932⟩,⟨(R Z1813 u97 97),(R (R Z6892 u7 7) u71 71),(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2871,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,Z5600,Z1018,Z1018⟩,⟨(R u101 Z1895 101),Z6976,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2897⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z4811 u8 8),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5835,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u37 Z2285 37),(R (R Z7148 u7 7) u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z644,(R Z5018 u36 36),Z644,Z644⟩,⟨(R u91 Z1426 91),Z6258,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2487 u108 108),Z7540,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3294⟩,⟨⟨Z812,Z5333,Z812,Z812⟩,⟨(R u91 Z1597 91),Z6770,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2695,Z3599⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4735 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1069 85),Z5702,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z2054,Z7031,Z2054,Z2054⟩,(R u121 Z2935 121)⟩,⟨⟨Z405,(R Z4852 u8 8),Z405,Z405⟩,⟨Z1238,(R (R Z5960 u7 7) u71 71),Z1238,Z1238⟩,⟨Z2359,Z7319,Z2359,Z2359⟩,Z3192⟩,⟨⟨(R u10 Z678 10),Z5081,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1500,Z6450,Z1500,Z1500⟩,⟨(R u98 Z2581 98),Z7719,(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3326⟩,⟨⟨Z828,(R Z5377 u36 36),Z828,Z828⟩,⟨Z1648,Z6800,Z1648,Z1648⟩,(R Z2777 u38 38),Z3663⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4756 u8 8),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1112,(R Z5757 u36 36),Z1112,Z1112⟩,⟨(R Z2112 u97 97),(R (R Z7074 u7 7) u71 71),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u10 Z484 10),(R Z4880 u8 8),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1344,(R (R Z6032 u7 7) u71 71),Z1344,Z1344⟩,⟨(R u47 Z2401 47),Z7384,(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3209⟩,⟨⟨Z701,(R Z5153 u36 36),Z701,Z701⟩,⟨Z1524,Z6607,Z1524,Z1524⟩,(R u119 Z2632 119),Z3415⟩,⟨⟨Z913,Z5412,Z913,Z913⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6862,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R u119 Z2841 119),Z3749⟩⟩,⟨⟨⟨Z191,(R Z4790 u8 8),Z191,Z191⟩,⟨Z1134,(R Z5785 u36 36),Z1134,Z1134⟩,⟨(R u44 Z2224 44),(R (R Z7112 u7 7) u71 71),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4922,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1387 91),(R (R Z6126 u7 7) u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2449,Z7460,Z2449,Z2449⟩,Z3272⟩,⟨⟨(R (R Z774 u71 71) u111 111),Z5214,(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,⟨Z1550,Z6728,Z1550,Z1550⟩,(R Z2673 u36 36),Z3493⟩,⟨⟨(R u27 Z954 27),Z5477,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u98 Z1845 98),(R (R Z6898 u7 7) u71 71),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2875,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z980 91),Z5490,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1854,Z6938,Z1854,Z1854⟩,(R u119 Z2886 119)⟩,⟨⟨Z247,(R Z4795 u8 8),Z247,Z247⟩,⟨Z1139,Z5798,Z1139,Z1139⟩,⟨(R u44 Z2233 44),(R (R Z7120 u7 7) u71 71),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3100⟩,⟨⟨(R Z612 u74 74),Z4948,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1392 91),(R (R Z6146 u7 7) u71 71),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2454 44),Z7501,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3278⟩,⟨⟨Z780,Z5247,Z780,Z780⟩,⟨(R u27 Z1565 27),(R (R Z6736 u7 7) u71 71),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2684,Z3543⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,(R Z5613 u36 36),Z1029,Z1029⟩,⟨(R u47 (R u37 Z1969 37) 47),Z6989,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,Z2902⟩,⟨⟨Z393,(R Z4830 u8 8),Z393,Z393⟩,⟨Z1208,Z5849,Z1208,Z1208⟩,⟨(R u101 Z2320 101),(R (R Z7162 u7 7) u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3155 u117 117)⟩,⟨⟨(R Z666 u69 69),Z5032,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1446,Z6294,Z1446,Z1446⟩,⟨Z2541,Z7652,Z2541,Z2541⟩,Z3302⟩,⟨⟨Z817,Z5348,Z817,Z817⟩,⟨Z1621,Z6779,Z1621,Z1621⟩,(R (R Z2722 u21 21) u55 55),Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4742 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5728,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R Z2059 u102 102),(R (R Z7057 u7 7) u71 71),(R Z2059 u102 102),(R Z2059 u102 102)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z447 65),(R Z4858 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1251,Z5994,Z1251,Z1251⟩,⟨Z2368,Z7340,Z2368,Z2368⟩,Z3198⟩,⟨⟨(R u10 Z683 10),Z5098,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1506,Z6470,Z1506,Z1506⟩,⟨(R u98 Z2586 98),Z7784,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3355⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5386,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1654,Z6823,Z1654,Z1654⟩,Z2794,Z3692⟩⟩,⟨⟨⟨Z175,(R Z4766 u8 8),Z175,Z175⟩,⟨(R u85 Z1123 85),(R Z5766 u36 36),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u10 Z2136 10),(R (R Z7083 u7 7) u71 71),(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z546 91),(R Z4890 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1357 u74 74),Z6072,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u47 Z2437 47),Z7403,(R u47 Z2437 47),(R u47 Z2437 47)⟩,(R u119 Z3246 119)⟩,⟨⟨Z712,Z5174,Z712,Z712⟩,⟨Z1536,Z6698,Z1536,Z1536⟩,Z2649,Z3445⟩,⟨⟨Z924,Z5434,Z924,Z924⟩,⟨Z1765,Z6880,Z1765,Z1765⟩,(R u119 (R Z2853 u117 117) 119),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z995,Z5503,Z995,Z995⟩,⟨Z1863,Z6948,Z1863,Z1863⟩,(R u119 Z2890 119)⟩,⟨⟨(R Z272 u38 38),(R Z4801 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1148,Z5819,Z1148,Z1148⟩,⟨(R u44 Z2242 44),(R (R Z7127 u7 7) u71 71),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3105⟩,⟨⟨(R Z616 u108 108),Z4962,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1400 27),(R (R Z6158 u7 7) u71 71),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2477,Z7509,Z2477,Z2477⟩,Z3282⟩,⟨⟨Z800,Z5294,Z800,Z800⟩,⟨(R u91 Z1584 91),(R (R Z6742 u7 7) u71 71),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2688,Z3551⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4035 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1035,Z5634,Z1035,Z1035⟩,⟨Z2011,Z7006,Z2011,Z2011⟩,Z2911⟩,⟨⟨Z397,(R Z4836 u8 8),Z397,Z397⟩,⟨Z1219,Z5858,Z1219,Z1219⟩,⟨(R Z2350 u38 38),Z7298,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3173⟩,⟨⟨Z671,Z5039,Z671,Z671⟩,⟨Z1477,Z6326,Z1477,Z1477⟩,⟨Z2571,Z7661,Z2571,Z2571⟩,Z3308⟩,⟨⟨Z821,Z5359,Z821,Z821⟩,⟨Z1628,Z6787,Z1628,Z1628⟩,Z2760,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4747 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z5747,Z1095,Z1095⟩,⟨Z2086,(R (R Z7064 u7 7) u71 71),Z2086,Z2086⟩,(R u121 Z2945 121)⟩,⟨⟨(R u10 Z472 10),(R (R Z4864 u8 8) u36 36),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6014,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2377 u102 102),Z7364,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3202⟩,⟨⟨Z687,Z5120,Z687,Z687⟩,⟨Z1512,Z6518,Z1512,Z1512⟩,⟨Z2597,Z7805,Z2597,Z2597⟩,Z3373⟩,⟨⟨Z898,Z5393,Z898,Z898⟩,⟨Z1658,Z6836,Z1658,Z1658⟩,(R (R Z2803 u102 102) u117 117),Z3727⟩⟩,⟨⟨⟨Z184,(R Z4780 u8 8),Z184,Z184⟩,⟨(R u85 Z1127 85),(R Z5774 u36 36),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2170,(R (R Z7089 u7 7) u71 71),Z2170,Z2170⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z555 91),(R Z4901 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),(R (R Z6106 u7 7) u71 71),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 (R u44 Z2441 44) 47),Z7428,(R u47 (R u44 Z2441 44) 47),(R u47 (R u44 Z2441 44) 47)⟩,Z3265⟩,⟨⟨(R Z722 u74 74),Z5183,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1541,Z6717,Z1541,Z1541⟩,Z2656,Z3469⟩,⟨⟨Z929,Z5452,Z929,Z929⟩,⟨Z1800,(R (R Z6887 u7 7) u71 71),Z1800,Z1800⟩,(R u119 (R Z2858 u117 117) 119),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,Z5507,Z1005,Z1005⟩,⟨(R u37 Z1881 37),Z6956,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u119 Z2894 119)⟩,⟨⟨(R Z294 u69 69),(R Z4808 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1176 85),Z5828,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7142 u7 7) u71 71),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u57 Z3118 57)⟩,⟨⟨Z640,(R Z5014 u36 36),Z640,Z640⟩,⟨(R u91 Z1423 91),Z6240,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2484 u108 108) u111 111),Z7533,(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,Z3291⟩,⟨⟨Z807,Z5320,Z807,Z807⟩,⟨(R u91 Z1591 91),Z6765,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2692,Z3589⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4657,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1039,(R Z5668 u36 36),Z1039,Z1039⟩,⟨(R (R Z2035 u8 8) u38 38),Z7013,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z402 u71 71),(R Z4845 u8 8),(R Z402 u71 71),(R Z402 u71 71)⟩,⟨(R Z1226 u8 8),Z5872,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2355 u38 38),Z7312,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3180⟩,⟨⟨Z675,Z5069,Z675,Z675⟩,⟨(R u85 Z1488 85),Z6366,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2578,Z7675,Z2578,Z2578⟩,Z3314⟩,⟨⟨Z825,(R Z5374 u36 36),Z825,Z825⟩,⟨Z1642,Z6795,Z1642,Z1642⟩,Z2771,Z3647⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4753 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1109,Z5751,Z1109,Z1109⟩,⟨(R u121 Z2102 121),(R (R Z7070 u7 7) u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u10 Z481 10),(R Z4873 u8 8),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6029 u7 7) u71 71),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u47 Z2388 47),Z7373,(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3206⟩,⟨⟨Z691,(R Z5149 u36 36),Z691,Z691⟩,⟨Z1516,Z6586,Z1516,Z1516⟩,⟨(R u119 Z2621 119),Z7839,(R u119 Z2621 119),(R u119 Z2621 119)⟩,Z3380⟩,⟨⟨Z907,Z5401,Z907,Z907⟩,⟨(R u98 Z1753 98),Z6855,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u119 Z2838 119),Z3745⟩⟩,⟨⟨⟨Z188,(R Z4787 u8 8),Z188,Z188⟩,⟨(R u85 Z1131 85),(R Z5780 u36 36),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z2219 u108 108) u111 111),(R (R Z7107 u7 7) u71 71),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z565,Z4913,Z565,Z565⟩,⟨(R u91 Z1383 91),(R (R Z6116 u7 7) u71 71),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2446 44),Z7455,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3269⟩,⟨⟨Z751,(R Z5198 u36 36),Z751,Z751⟩,⟨Z1546,Z6723,Z1546,Z1546⟩,Z2665,Z3475⟩,⟨⟨Z933,Z5463,Z933,Z933⟩,⟨(R Z1814 u97 97),(R (R Z6893 u7 7) u71 71),(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2872,Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3874,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1022,Z5605,Z1022,Z1022⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u117 117),Z6978,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u117 117),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u117 117)⟩,Z2898⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4815 u8 8),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5839,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u47 (R u37 Z2291 37) 47),(R (R Z7149 u7 7) u71 71),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,(R u121 Z3138 121)⟩,⟨⟨Z647,Z5021,Z647,Z647⟩,⟨(R u91 Z1427 91),Z6262,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2516 121),Z7543,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3297⟩,⟨⟨Z813,Z5341,Z813,Z813⟩,⟨(R u91 Z1598 91),Z6771,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2698,Z3602⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4736 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1070 85),(R Z5709 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2055,Z7033,Z2055,Z2055⟩,(R u121 Z2936 121)⟩,⟨⟨Z406,(R Z4853 u8 8),Z406,Z406⟩,⟨Z1239,Z5974,Z1239,Z1239⟩,⟨Z2361,Z7334,Z2361,Z2361⟩,Z3193⟩,⟨⟨Z679,Z5082,Z679,Z679⟩,⟨Z1501,Z6452,Z1501,Z1501⟩,⟨Z2582,Z7770,Z2582,Z2582⟩,Z3341⟩,⟨⟨Z829,(R Z5378 u36 36),Z829,Z829⟩,⟨Z1649,Z6803,Z1649,Z1649⟩,(R Z2778 u38 38),Z3666⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4757 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1113,(R Z5761 u36 36),Z1113,Z1113⟩,⟨Z2117,(R (R Z7076 u7 7) u71 71),Z2117,Z2117⟩,(R u121 Z2978 121)⟩,⟨⟨(R u10 Z485 10),(R Z4883 u8 8),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1351,Z6042,Z1351,Z1351⟩,⟨(R u47 Z2403 47),Z7385,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3210⟩,⟨⟨Z705,(R Z5154 u36 36),Z705,Z705⟩,⟨Z1526,Z6614,Z1526,Z1526⟩,(R u119 Z2639 119),Z3417⟩,⟨⟨Z916,Z5413,Z916,Z916⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6870,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R u119 Z2842 119),Z3750⟩⟩,⟨⟨⟨Z192,(R Z4791 u8 8),Z192,Z192⟩,⟨Z1135,(R Z5786 u36 36),Z1135,Z1135⟩,⟨(R u44 Z2226 44),(R (R Z7114 u7 7) u71 71),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3074⟩,⟨⟨(R u44 Z583 44),Z4933,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1388 91),(R (R Z6134 u7 7) u71 71),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2450,Z7462,Z2450,Z2450⟩,Z3273⟩,⟨⟨(R (R Z775 u71 71) u111 111),Z5215,(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,⟨Z1552,Z6730,Z1552,Z1552⟩,Z2675,Z3495⟩,⟨⟨(R u91 Z967 91),Z5478,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z1847 98),(R (R Z6900 u7 7) u71 71),(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2876,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z982 91),Z5491,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u98 Z1856 98),Z6942,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u119 Z2887 119)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4796 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1140,Z5799,Z1140,Z1140⟩,⟨(R u44 Z2235 44),(R (R Z7122 u7 7) u71 71),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R Z3101 u108 108)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4953,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1393 91),(R (R Z6148 u7 7) u71 71),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2455,Z7503,Z2455,Z2455⟩,Z3279⟩,⟨⟨Z789,Z5264,Z789,Z789⟩,⟨(R u27 Z1566 27),(R (R Z6737 u7 7) u71 71),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2685,Z3546⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3890,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1031,Z5625,Z1031,Z1031⟩,⟨(R u101 Z1985 101),Z7001,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2903⟩,⟨⟨Z394,(R Z4831 u8 8),Z394,Z394⟩,⟨Z1210,Z5850,Z1210,Z1210⟩,⟨(R u101 Z2322 101),(R (R Z7167 u7 7) u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3158⟩,⟨⟨(R Z668 u69 69),Z5033,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1447,Z6306,Z1447,Z1447⟩,⟨Z2554,Z7654,Z2554,Z2554⟩,Z3303⟩,⟨⟨Z818,Z5352,Z818,Z818⟩,⟨Z1622,Z6781,Z1622,Z1622⟩,Z2753,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4743 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5734,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R Z2060 u102 102),(R (R Z7059 u7 7) u71 71),(R Z2060 u102 102),(R Z2060 u102 102)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4860 u8 8) u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1252,Z5996,Z1252,Z1252⟩,⟨Z2371,Z7344,Z2371,Z2371⟩,Z3199⟩,⟨⟨(R u10 Z684 10),Z5099,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1507,Z6478,Z1507,Z1507⟩,⟨(R u98 Z2587 98),Z7786,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3357⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5387,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1655,Z6825,Z1655,Z1655⟩,Z2797,Z3694⟩⟩,⟨⟨⟨Z176,(R Z4768 u8 8),Z176,Z176⟩,⟨(R u85 Z1124 85),(R Z5770 u36 36),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u98 Z2148 98),(R (R Z7084 u7 7) u71 71),(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z2998⟩,⟨⟨(R u91 Z548 91),(R Z4898 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1358 u74 74),Z6086,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u47 Z2438 47),Z7408,(R u47 Z2438 47),(R u47 Z2438 47)⟩,(R u119 Z3252 119)⟩,⟨⟨Z713,Z5175,Z713,Z713⟩,⟨Z1537,(R (R Z6713 u7 7) u71 71),Z1537,Z1537⟩,Z2651,Z3446⟩,⟨⟨Z925,Z5436,Z925,Z925⟩,⟨(R Z1786 u36 36),Z6882,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u119 (R Z2854 u117 117) 119),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1001,Z5504,Z1001,Z1001⟩,⟨(R Z1869 u108 108),Z6950,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u119 Z2891 119)⟩,⟨⟨Z284,(R Z4802 u8 8),Z284,Z284⟩,⟨(R (R Z1173 u7 7) u55 55),Z5820,(R (R Z1173 u7 7) u55 55),(R (R Z1173 u7 7) u55 55)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z7137 u7 7) u71 71),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u57 Z3110 57)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4963,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1403 27),(R (R Z6160 u7 7) u71 71),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2481,Z7513,Z2481,Z2481⟩,Z3283⟩,⟨⟨(R Z801 u8 8),Z5307,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1585 91),(R (R Z6744 u7 7) u71 71),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2689,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4297,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,Z5639,Z1036,Z1036⟩,⟨(R (R Z2032 u36 36) u38 38),Z7008,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u57 Z2929 57)⟩,⟨⟨Z398,(R Z4837 u8 8),Z398,Z398⟩,⟨(R Z1222 u8 8),Z5869,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2351 u38 38),Z7308,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3174⟩,⟨⟨(R u10 Z672 10),Z5043,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u85 Z1481 85),Z6334,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u98 Z2573 98),Z7663,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3311⟩,⟨⟨Z822,Z5366,Z822,Z822⟩,⟨Z1629,Z6789,Z1629,Z1629⟩,Z2762,Z3642⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4748 u8 8),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1106,Z5748,Z1106,Z1106⟩,⟨(R u121 Z2093 121),(R (R Z7065 u7 7) u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u10 Z475 10),(R (R Z4865 u8 8) u36 36),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6016,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2379 u102 102),Z7366,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3203⟩,⟨⟨(R u10 Z688 10),Z5123,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1513,Z6522,Z1513,Z1513⟩,⟨Z2604,Z7807,Z2604,Z2604⟩,Z3375⟩,⟨⟨Z904,Z5394,Z904,Z904⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6848,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R Z2804 u102 102) u117 117),Z3729⟩⟩,⟨⟨⟨Z185,(R Z4784 u8 8),Z185,Z185⟩,⟨(R u85 Z1128 85),(R Z5775 u36 36),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2172 44),(R (R Z7091 u7 7) u71 71),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z557 91),(R Z4902 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),(R (R Z6108 u7 7) u71 71),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u47 (R u44 Z2442 44) 47),Z7430,(R u47 (R u44 Z2442 44) 47),(R u47 (R u44 Z2442 44) 47)⟩,Z3266⟩,⟨⟨(R Z723 u74 74),Z5184,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1542,Z6719,Z1542,Z1542⟩,Z2658,Z3470⟩,⟨⟨Z930,Z5460,Z930,Z930⟩,⟨Z1801,(R (R Z6889 u7 7) u71 71),Z1801,Z1801⟩,Z2859,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,Z5508,Z1008,Z1008⟩,⟨(R u37 Z1885 37),Z6973,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u119 Z2895 119)⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z4809 u8 8),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5832,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z2276,(R (R Z7144 u7 7) u71 71),Z2276,Z2276⟩,(R u57 Z3123 57)⟩,⟨⟨Z642,(R Z5015 u36 36),Z642,Z642⟩,⟨(R u91 Z1424 91),Z6246,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2485 u111 111),Z7536,(R Z2485 u111 111),(R Z2485 u111 111)⟩,Z3292⟩,⟨⟨Z809,Z5321,Z809,Z809⟩,⟨(R u91 Z1592 91),Z6767,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2693,Z3591⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4659,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1040,Z5689,Z1040,Z1040⟩,⟨(R (R Z2036 u8 8) u36 36),Z7015,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z403 u71 71),(R Z4847 u8 8),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R Z1227 u8 8),Z5954,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2356,Z7314,Z2356,Z2356⟩,Z3181⟩,⟨⟨(R u10 Z676 10),Z5077,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u85 Z1493 85),Z6370,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u98 Z2579 98),Z7699,(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3315⟩,⟨⟨Z826,(R Z5375 u36 36),Z826,Z826⟩,⟨Z1644,Z6797,Z1644,Z1644⟩,(R Z2774 u38 38),Z3651⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4754 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1110,Z5752,Z1110,Z1110⟩,⟨(R u121 Z2106 121),(R (R Z7071 u7 7) u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u10 Z482 10),(R Z4876 u8 8),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1307,(R (R Z6030 u7 7) u71 71),Z1307,Z1307⟩,⟨(R u47 Z2389 47),Z7374,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3207⟩,⟨⟨Z699,(R Z5150 u36 36),Z699,Z699⟩,⟨Z1519,Z6600,Z1519,Z1519⟩,⟨(R u119 Z2626 119),Z7850,(R u119 Z2626 119),(R u119 Z2626 119)⟩,Z3412⟩,⟨⟨Z908,Z5404,Z908,Z908⟩,⟨(R u98 Z1754 98),Z6857,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u119 Z2839 119),Z3746⟩⟩,⟨⟨⟨Z189,(R Z4788 u8 8),Z189,Z189⟩,⟨Z1132,(R Z5783 u36 36),Z1132,Z1132⟩,⟨(R Z2220 u108 108),(R (R Z7109 u7 7) u71 71),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3052⟩,⟨⟨(R u10 Z576 10),Z4914,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1384 91),(R (R Z6122 u7 7) u71 71),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2447 44),Z7457,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3270⟩,⟨⟨(R (R Z772 u71 71) u111 111),Z5204,(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,⟨Z1547,Z6725,Z1547,Z1547⟩,(R Z2670 u36 36),Z3489⟩,⟨⟨Z934,(R Z5469 u36 36),Z934,Z934⟩,⟨(R Z1815 u97 97),(R (R Z6895 u7 7) u71 71),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2873,Z3811⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z1025,Z5607,Z1025,Z1025⟩,⟨Z1958,Z6979,Z1958,Z1958⟩,Z2899⟩,⟨⟨Z390,(R Z4822 u8 8),Z390,Z390⟩,⟨Z1201,Z5843,Z1201,Z1201⟩,⟨(R u101 Z2307 101),(R (R Z7151 u7 7) u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z650,Z5022,Z650,Z650⟩,⟨(R u91 Z1428 91),Z6264,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2523 121),Z7545,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3299⟩,⟨⟨Z814,(R Z5342 u36 36),Z814,Z814⟩,⟨Z1606,Z6773,Z1606,Z1606⟩,Z2699,Z3603⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4738 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1073 85),(R Z5710 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2056,(R (R Z7053 u7 7) u71 71),Z2056,Z2056⟩,(R u121 Z2938 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4855 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1247,Z5982,Z1247,Z1247⟩,⟨Z2362,Z7335,Z2362,Z2362⟩,Z3194⟩,⟨⟨Z680,Z5083,Z680,Z680⟩,⟨Z1503,Z6458,Z1503,Z1503⟩,⟨(R u98 Z2583 98),Z7772,(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3351⟩,⟨⟨Z830,(R Z5379 u36 36),Z830,Z830⟩,⟨Z1651,Z6805,Z1651,Z1651⟩,(R Z2779 u38 38),Z3689⟩⟩,⟨⟨⟨Z172,(R Z4759 u8 8),Z172,Z172⟩,⟨Z1114,(R Z5763 u36 36),Z1114,Z1114⟩,⟨(R u44 (R u10 Z2121 10) 44),(R (R Z7078 u7 7) u71 71),(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u27 Z518 27),(R Z4885 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1354 u74 74),Z6060,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u47 Z2404 47),Z7392,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3211⟩,⟨⟨Z706,Z5161,Z706,Z706⟩,⟨Z1532,Z6616,Z1532,Z1532⟩,Z2644,Z3420⟩,⟨⟨Z920,Z5414,Z920,Z920⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6871,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R u119 Z2850 119),Z3752⟩⟩,⟨⟨⟨Z193,(R Z4792 u8 8),Z193,Z193⟩,⟨Z1136,Z5789,Z1136,Z1136⟩,⟨(R u44 Z2227 44),(R (R Z7115 u7 7) u71 71),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3089⟩,⟨⟨(R u44 Z585 44),Z4934,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1389 91),(R (R Z6136 u7 7) u71 71),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2451,Z7464,Z2451,Z2451⟩,Z3275⟩,⟨⟨(R (R Z776 u71 71) u111 111),Z5218,(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨(R u27 Z1554 27),(R (R Z6732 u7 7) u71 71),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2676,Z3496⟩,⟨⟨(R u91 Z971 91),Z5481,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z1848 98),Z6923,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2877,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3839,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z985,Z5493,Z985,Z985⟩,⟨(R u98 Z1857 98),Z6943,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u119 Z2888 119)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4797 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1141,Z5811,Z1141,Z1141⟩,⟨(R u44 Z2236 44),(R (R Z7124 u7 7) u71 71),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R Z3102 u108 108)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4957,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1398 27),(R (R Z6154 u7 7) u71 71),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2475,Z7504,Z2475,Z2475⟩,Z3280⟩,⟨⟨(R Z798 u8 8),(R Z5270 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1572 27),(R (R Z6739 u7 7) u71 71),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2686,Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3891,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1033,Z5628,Z1033,Z1033⟩,⟨(R u119 (R u101 Z1987 101) 119),Z7003,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,Z2904⟩,⟨⟨Z395,(R Z4834 u8 8),Z395,Z395⟩,⟨Z1212,Z5852,Z1212,Z1212⟩,⟨(R Z2325 u111 111),(R (R Z7169 u7 7) u71 71),(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3166⟩,⟨⟨(R Z669 u69 69),Z5036,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1469 u21 21),Z6308,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2568,Z7656,Z2568,Z2568⟩,Z3305⟩,⟨⟨Z819,(R Z5353 u36 36),Z819,Z819⟩,⟨Z1624,Z6784,Z1624,Z1624⟩,Z2754,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4744 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5735,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R Z2061 u102 102),(R (R Z7060 u7 7) u71 71),(R Z2061 u102 102),(R Z2061 u102 102)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z455 u74 74),(R (R Z4861 u8 8) u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5998,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2374,Z7347,Z2374,Z2374⟩,Z3200⟩,⟨⟨Z685,Z5116,Z685,Z685⟩,⟨Z1510,Z6482,Z1510,Z1510⟩,⟨Z2589,Z7793,Z2589,Z2589⟩,Z3359⟩,⟨⟨Z883,Z5390,Z883,Z883⟩,⟨Z1656,Z6830,Z1656,Z1656⟩,(R (R Z2800 u102 102) u117 117),Z3696⟩⟩,⟨⟨⟨Z177,(R Z4773 u8 8),Z177,Z177⟩,⟨(R u85 Z1125 85),(R Z5771 u36 36),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u98 Z2160 98),(R (R Z7086 u7 7) u71 71),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z550 91),(R Z4899 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1377 27),Z6088,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u47 Z2439 47),Z7425,(R u47 Z2439 47),(R u47 Z2439 47)⟩,(R Z3260 u111 111)⟩,⟨⟨Z717,Z5179,Z717,Z717⟩,⟨Z1539,Z6715,Z1539,Z1539⟩,Z2652,Z3447⟩,⟨⟨Z927,Z5441,Z927,Z927⟩,⟨(R Z1787 u36 36),(R (R Z6885 u7 7) u71 71),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u119 (R Z2855 u117 117) 119),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1002,Z5505,Z1002,Z1002⟩,⟨(R u37 Z1879 37),Z6951,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u119 Z2892 119)⟩,⟨⟨Z285,(R (R Z4803 u8 8) u36 36),Z285,Z285⟩,⟨(R (R (R Z1174 u7 7) u21 21) u55 55),Z5824,(R (R (R Z1174 u7 7) u21 21) u55 55),(R (R (R Z1174 u7 7) u21 21) u55 55)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7139 u7 7) u71 71),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z618,Z4964,Z618,Z618⟩,⟨(R u91 Z1421 91),(R (R Z6166 u7 7) u71 71),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2482 u108 108) u111 111),Z7519,(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,Z3285⟩,⟨⟨(R Z803 u8 8),Z5314,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1586 91),(R (R Z6745 u7 7) u71 71),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2690,Z3574⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4299,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1037,Z5647,Z1037,Z1037⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7010,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2930 121)⟩,⟨⟨Z399,(R Z4838 u8 8),Z399,Z399⟩,⟨(R Z1224 u8 8),Z5870,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2353 u38 38),Z7309,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3175⟩,⟨⟨Z673,Z5051,Z673,Z673⟩,⟨(R u85 Z1482 85),Z6346,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2574,Z7664,Z2574,Z2574⟩,Z3312⟩,⟨⟨Z823,Z5369,Z823,Z823⟩,⟨Z1635,Z6790,Z1635,Z1635⟩,Z2764,Z3644⟩⟩,⟨⟨⟨Z141,(R Z4749 u8 8),Z141,Z141⟩,⟨Z1107,Z5749,Z1107,Z1107⟩,⟨(R u121 Z2096 121),(R (R Z7067 u7 7) u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u10 Z478 10),(R (R Z4866 u8 8) u36 36),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6018,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2380 u102 102),Z7367,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3204⟩,⟨⟨(R u10 Z689 10),Z5124,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1514,Z6570,Z1514,Z1514⟩,⟨(R Z2619 u55 55),Z7814,(R Z2619 u55 55),(R Z2619 u55 55)⟩,Z3376⟩,⟨⟨Z905,Z5399,Z905,Z905⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6850,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R Z2805 u102 102),Z3742⟩⟩,⟨⟨⟨Z186,(R Z4785 u8 8),Z186,Z186⟩,⟨(R u85 Z1129 85),(R Z5776 u36 36),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u47 (R u44 Z2175 44) 47),(R (R Z7092 u7 7) u71 71),(R u47 (R u44 Z2175 44) 47),(R u47 (R u44 Z2175 44) 47)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z558 91),(R Z4903 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),(R (R Z6110 u7 7) u71 71),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 Z2443 47),Z7435,(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3267⟩,⟨⟨Z724,Z5187,Z724,Z724⟩,⟨Z1543,Z6720,Z1543,Z1543⟩,Z2660,Z3471⟩,⟨⟨Z931,Z5461,Z931,Z931⟩,⟨(R Z1812 u97 97),(R (R Z6890 u7 7) u71 71),(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2870,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1016,Z5568,Z1016,Z1016⟩,⟨(R (R u37 Z1888 37) u38 38),Z6974,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2896⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z4810 u8 8),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u119 Z1183 119),Z5833,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u47 (R u37 Z2278 37) 47),(R (R Z7146 u7 7) u71 71),(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,(R u121 Z3132 121)⟩,⟨⟨Z643,(R Z5017 u36 36),Z643,Z643⟩,⟨(R u91 Z1425 91),Z6248,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2486 u108 108) u111 111),Z7538,(R (R Z2486 u108 108) u111 111),(R (R Z2486 u108 108) u111 111)⟩,Z3293⟩,⟨⟨Z810,Z5323,Z810,Z810⟩,⟨(R u91 Z1596 91),Z6768,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2694,Z3596⟩⟩,⟨⟨⟨Z88,(R Z4733 u8 8),Z88,Z88⟩,⟨Z1041,Z5694,Z1041,Z1041⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z7023,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z404 u71 71),(R (R Z4849 u8 8) u36 36),(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1233,(R (R Z5958 u7 7) u71 71),Z1233,Z1233⟩,⟨Z2358,Z7317,Z2358,Z2358⟩,Z3187⟩,⟨⟨(R u10 Z677 10),(R Z5078 u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1496,Z6392,Z1496,Z1496⟩,⟨Z2580,Z7701,Z2580,Z2580⟩,Z3316⟩,⟨⟨Z827,(R Z5376 u36 36),Z827,Z827⟩,⟨Z1646,Z6798,Z1646,Z1646⟩,(R Z2776 u38 38),Z3661⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4755 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1111,(R Z5754 u36 36),Z1111,Z1111⟩,⟨(R u121 Z2109 121),(R (R Z7073 u7 7) u71 71),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u10 Z483 10),(R Z4879 u8 8),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u10 Z1324 10),(R (R Z6031 u7 7) u71 71),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u47 Z2392 47),Z7376,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3208⟩,⟨⟨Z700,(R Z5152 u36 36),Z700,Z700⟩,⟨Z1523,Z6605,Z1523,Z1523⟩,(R u119 Z2627 119),Z3413⟩,⟨⟨Z909,Z5405,Z909,Z909⟩,⟨(R u98 Z1758 98),Z6859,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u119 Z2840 119),Z3747⟩⟩,⟨⟨⟨Z190,(R (R Z4789 u8 8) u36 36),Z190,Z190⟩,⟨Z1133,(R Z5784 u36 36),Z1133,Z1133⟩,⟨(R (R Z2221 u108 108) u111 111),(R (R Z7110 u7 7) u71 71),(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4917,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1385 91),(R (R Z6124 u7 7) u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2448 44),Z7458,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3271⟩,⟨⟨(R Z773 u111 111),Z5211,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1549,Z6727,Z1549,Z1549⟩,(R Z2671 u36 36),Z3491⟩,⟨⟨Z935,Z5474,Z935,Z935⟩,⟨(R Z1817 u97 97),(R (R Z6897 u7 7) u71 71),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2874,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1027,(R Z5609 u36 36),Z1027,Z1027⟩,⟨(R u37 Z1959 37),Z6983,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2900⟩,⟨⟨Z391,(R Z4827 u8 8),Z391,Z391⟩,⟨Z1203,Z5847,Z1203,Z1203⟩,⟨(R u101 Z2310 101),(R (R Z7159 u7 7) u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z654,Z5026,Z654,Z654⟩,⟨(R u91 Z1429 91),Z6270,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2529 121),Z7565,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3300⟩,⟨⟨Z815,Z5345,Z815,Z815⟩,⟨Z1614,Z6775,Z1614,Z1614⟩,(R u37 Z2706 37),Z3604⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4740 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1079 85),(R Z5713 u36 36),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z2057,(R (R Z7054 u7 7) u71 71),Z2057,Z2057⟩,(R u121 Z2939 121)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4856 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1248,Z5984,Z1248,Z1248⟩,⟨Z2365,Z7337,Z2365,Z2365⟩,Z3195⟩,⟨⟨Z681,Z5084,Z681,Z681⟩,⟨Z1504,Z6462,Z1504,Z1504⟩,⟨(R u98 Z2584 98),Z7773,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3352⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5382,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1652,Z6820,Z1652,Z1652⟩,Z2790,Z3690⟩⟩,⟨⟨⟨Z173,(R Z4761 u8 8),Z173,Z173⟩,⟨Z1115,(R Z5764 u36 36),Z1115,Z1115⟩,⟨(R u10 Z2124 10),(R (R Z7079 u7 7) u71 71),(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z541 91),(R Z4886 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1355,Z6068,Z1355,Z1355⟩,⟨Z2435,Z7400,Z2435,Z2435⟩,(R Z3233 u55 55)⟩,⟨⟨Z707,Z5168,Z707,Z707⟩,⟨Z1533,Z6618,Z1533,Z1533⟩,Z2647,Z3441⟩,⟨⟨Z921,Z5431,Z921,Z921⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6873,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u119 Z2851 119),Z3753⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4793 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1137,Z5792,Z1137,Z1137⟩,⟨(R u44 Z2229 44),(R (R Z7117 u7 7) u71 71),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3096⟩,⟨⟨Z596,(R Z4942 u36 36),Z596,Z596⟩,⟨(R u91 Z1390 91),(R (R Z6138 u7 7) u71 71),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2452 44),Z7467,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3276⟩,⟨⟨Z777,Z5221,Z777,Z777⟩,⟨(R u27 Z1558 27),(R (R Z6733 u7 7) u71 71),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2677,Z3539⟩,⟨⟨(R u91 Z973 91),Z5484,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1850,Z6924,Z1850,Z1850⟩,Z2878,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28778 ok28778)
