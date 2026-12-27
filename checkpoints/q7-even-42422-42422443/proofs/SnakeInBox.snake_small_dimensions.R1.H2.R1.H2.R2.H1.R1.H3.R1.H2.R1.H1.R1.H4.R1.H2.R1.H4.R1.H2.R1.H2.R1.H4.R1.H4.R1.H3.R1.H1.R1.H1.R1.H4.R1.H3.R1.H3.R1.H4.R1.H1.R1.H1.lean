import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s38725 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3391845) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 846751500763291656) (lf 1351717) (lf 1351717)) (node (lf 1459221260487139394) (lf 6936696422425988169736) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136354744303784) (lf 792721500716531744) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 1206988891270258698) (lf 878307491728326696) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1523874) (lf 120952453488654) (lf 1523874) (lf 1523874)) (node (lf 6510223433) (lf 5903651734897633214476) (lf 6510223433) (lf 6510223433)) (node (lf 16980549845) (lf 1071946879858491428) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253527) (lf 1026907586123563038) (lf 1253527) (lf 1253527)) (node (lf 319511) (lf 999889285216452644) (lf 319511) (lf 319511)) (node (lf 1794139) (lf 1071933685718958092) (lf 1794139) (lf 1794139)) (node (lf 8658083905) (lf 1071964472044535876) (lf 8658083905) (lf 8658083905))) (node (node (lf 18144022454287) (lf 1008893184392396830) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714816837451367415836) (lf 108860242059334) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332690051153) (lf 1071978764487606286) (lf 53332690051153) (lf 53332690051153)) (lf 3506479))) (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (node (lf 1026919682362613922) (lf 1112519958971924488) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486466154191170060422) (lf 738665114269679624) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735119) (lf 8781532972581023940640) (lf 8523735119) (lf 8523735119))) (node (node (lf 87970662154376) (lf 1026927930309902400) (lf 87970662154376) (lf 87970662154376)) (node (lf 16040468655) (lf 891797393312735258) (lf 16040468655) (lf 16040468655)) (node (lf 14295916741) (lf 720652911562194956) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710259515448) (lf 8191246178216592326704) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 32437673615379) (lf 900818891184865332) (lf 32437673615379) (lf 32437673615379)) (node (lf 9076653869361316282518) (lf 96765009854512) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 891800691847462926) (lf 14967070875) (lf 14967070875)) (node (lf 3227913) (lf 130850474541136) (lf 3227913) (lf 3227913))) (node (node (lf 122606218076311) (lf 900825483422728236) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592315) (lf 16576938064) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 8191093043734633545754) (lf 6913040483) (lf 6913040483)) (lf 3277117))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (node (lf 15503515783) (lf 1112497969007476748) (lf 15503515783) (lf 15503515783)) (node (lf 1646729) (lf 7305793433487435923464) (lf 1646729) (lf 1646729)) (node (lf 8657707057) (lf 1071944680835235872) (lf 8657707057) (lf 8657707057))) (node (node (lf 12147990681) (lf 1135024766928781398) (lf 12147990681) (lf 12147990681)) (node (lf 97318524493969) (lf 882793492458659872) (lf 97318524493969) (lf 97318524493969)) (node (lf 12618104422856248672278) (lf 792710505600253964) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846119099) (lf 8191237177614407335996) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143888236557) (lf 1144037460319125600) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526425) (lf 135802303152188) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218709) (lf 882802288551657486) (lf 139103322218709) (lf 139103322218709)) (lf 3522835)) (node (node (lf 10625756967207516225564) (lf 9371954901322555981888) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1581121) (lf 7231754255613330292744) (lf 1581121) (lf 1581121)) (node (lf 2007269) (lf 846761400931418138) (lf 2007269) (lf 2007269)) (lf 3342663))) (node (node (node (lf 110512261111943) (lf 116561319952468) (lf 110512261111943) (lf 110512261111943)) (node (lf 11342766217) (lf 98417028366350) (lf 11342766217) (lf 11342766217)) (node (lf 1679501) (lf 8781641045777941495816) (lf 1679501) (lf 1679501)) (node (lf 2023651) (lf 882795692287361060) (lf 2023651) (lf 2023651))) (node (node (lf 10671562903) (lf 756690508969213980) (lf 10671562903) (lf 10671562903)) (node (lf 1466515) (lf 1071944680231256096) (lf 1466515) (lf 1466515)) (node (lf 16711868617) (lf 8781532961585907662860) (lf 16711868617) (lf 16711868617)) (node (lf 70927023726687) (lf 999902479959965756) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 14832345243) (lf 8264925057125391384604) (lf 14832345243) (lf 14832345243)) (node (lf 16845856923) (lf 1071964470836232243) (lf 16845856923) (lf 16845856923)) (node (lf 69825364418591) (lf 990899676335603726) (lf 69825364418591) (lf 69825364418591)) (lf 3211553)) (node (node (lf 123708011454617) (lf 135804450734131) (lf 123708011454617) (lf 123708011454617)) (node (lf 7121298999747529801888) (lf 999873890375286792) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040911015) (lf 8781641055673546145818) (lf 16040911015) (lf 16040911015)) (lf 3473751)))) (node (node (node (node (lf 286739) (lf 3408231) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 891787497708085256) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 8117288043145546956808) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980418765) (lf 792721503937757216) (lf 16980418765) (lf 16980418765))) (node (node (lf 112160656195725) (lf 116561319460908) (lf 112160656195725) (lf 112160656195725)) (node (lf 33538393350157) (lf 122053777408014) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107619411) (lf 7231817308207136849932) (lf 6107619411) (lf 6107619411)) (node (lf 16443416757) (lf 8117414165925346115632) (lf 16443416757) (lf 16443416757))) (node (node (lf 12416458905) (lf 783718703803252776) (lf 12416458905) (lf 12416458905)) (node (lf 1564857) (lf 98417297588260) (lf 1564857) (lf 1564857)) (node (lf 6241869851) (lf 846761396367736846) (lf 6241869851) (lf 6241869851)) (node (lf 8658034785) (lf 108860241739846) (lf 8658034785) (lf 8658034785))) (node (node (lf 52229017165839) (lf 8265006123018195828766) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472891) (lf 135804450734160) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332689952801) (lf 6493974574551758274586) (lf 53332689952801) (lf 53332689952801)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3424627) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682362613892) (lf 1112477078286237708) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 40136939708425) (lf 792708306576998408) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324271) (lf 8191246169420499304480) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 792721505079361672) (lf 1144021520621748288) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16040583343) (lf 135800021450778) (lf 16040583343) (lf 16040583343)) (node (lf 14832804037) (lf 720652914783420428) (lf 14832804037) (lf 14832804037)) (node (lf 16712114361) (lf 999895880608383024) (lf 16712114361) (lf 16712114361))) (node (node (lf 85232590957988797898440714) (lf 900825488254632000) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639541) (lf 1071953476324278320) (lf 8120639541) (lf 8120639541)) (node (lf 1810525) (lf 1071944679626637326) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 1071978765695696990) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843104918) (lf 1035937872303685676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341871) (lf 1071978764487606323) (lf 8523341871) (lf 8523341871)) (node (lf 15504023779) (lf 7231916395095520575514) (lf 15504023779) (lf 15504023779)) (lf 3440961))) (node (node (node (lf 10134560903) (lf 3539325) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663433) (lf 135799081926668) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695949) (lf 8781532959386884407304) (lf 1695949) (lf 1695949)) (node (lf 1007733) (lf 792723699739787300) (lf 1007733) (lf 1007733))) (node (node (lf 954848893111255172) (lf 1135030264486920288) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 97318457376912) (lf 891800695136108576) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134471) (lf 792710508821479436) (lf 14430134471) (lf 14430134471)) (node (lf 70926889361469) (lf 8117459208518689669180) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 51129237069837) (lf 702645107706527768) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622809) (lf 999902479355985980) (lf 16711622809) (lf 16711622809)) (node (lf 8265136760400524181660) (lf 999895880608120846) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3473689)) (node (node (lf 106113677910173) (lf 9298167929425630068808) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862567473) (lf 8190984947447971807240) (lf 70922862567473) (lf 70922862567473)) (node (lf 16443547813) (lf 8191237158922709663770) (lf 16443547813) (lf 16443547813)) (lf 3260747))) (node (node (node (lf 6198790635083801870468) (lf 126456924602470) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 135800692178958) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449747535) (lf 1071931486695702536) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 882795695508586532) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429708439) (lf 900805697045331996) (lf 14429708439) (lf 14429708439)) (node (lf 12685090997) (lf 846766893926080548) (lf 12685090997) (lf 12685090997)) (node (lf 15101239449) (lf 8191246158425383026700) (lf 15101239449) (lf 15101239449)) (node (lf 140204578693311) (lf 8191246189211708604484) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 10805813389) (lf 9371846795140289593372) (lf 10805813389) (lf 10805813389)) (node (lf 68723839311931) (lf 107760730431556) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424395685918) (lf 108857020432398) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3457315)) (node (node (lf 8265006124671624773784) (lf 1112466082901360648) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 869299194036617376) (lf 6051225685288554807304) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16711999717) (lf 6493992592248802672672) (lf 16711999717) (lf 16711999717)) (lf 3195229)))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (node (lf 10773132750418941878306) (lf 98415418146824) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 98531217821735768226848834) (lf 6493992579054663139336) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2064588) (lf 8117414157129253093408) (lf 2064588) (lf 2064588))) (node (node (lf 9961593097067773902854) (lf 1135014320561684532) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26941189316623) (lf 12013535246) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 8191048000041778364428) (lf 14698602707) (lf 14698602707)) (node (lf 974951) (lf 7305793455477668479024) (lf 974951) (lf 974951))) (node (node (lf 1515673) (lf 105562780467244) (lf 1515673) (lf 1515673)) (node (lf 1564851) (lf 846775148047990832) (lf 1564851) (lf 1564851)) (node (lf 6107586587) (lf 990876586591076366) (lf 6107586587) (lf 6107586587)) (node (lf 3195139) (lf 8781650087062056714310) (lf 3195139) (lf 3195139))) (node (node (lf 52228882882575) (lf 9371954888128416448552) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472885) (lf 135804584968272) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313249) (lf 720660608143589402) (lf 70925010313249) (lf 70925010313249)) (lf 3506487))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 11342766243) (lf 792710503654096908) (lf 11342766243) (lf 11342766243)) (node (lf 13490512069) (lf 792708309798223880) (lf 13490512069) (lf 13490512069)) (node (lf 139654017630414) (lf 999887084515360800) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10109185075051814371347) (lf 1035937878545055816) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 3288719405) (lf 84670985691162) (lf 3288719405) (lf 3288719405)) (node (lf 1745093) (lf 738667310071709708) (lf 1745093) (lf 1745093)) (node (lf 8389615675) (lf 8781641067768174051376) (lf 8389615675) (lf 8389615675))) (node (node (lf 120409073885339) (lf 1116998270368809024) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825541145) (lf 135801498239024) (lf 3825541145) (lf 3825541145)) (node (lf 53332555767837) (lf 882795691481792526) (lf 53332555767837) (lf 53332555767837)) (lf 3162383)) (node (node (lf 1318945) (lf 1144050653250650156) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 130850474541107) (lf 17114341567) (lf 17114341567)) (node (lf 55531981545509) (lf 8781442897289941483546) (lf 55531981545509) (lf 55531981545509)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 107212585435160) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061833) (lf 1112519959240359948) (lf 31339370061833) (lf 31339370061833)) (node (lf 1794255) (lf 8191246156226359771144) (lf 1794255) (lf 1794255)) (node (lf 1007667) (lf 792723702961012772) (lf 1007667) (lf 1007667))) (node (node (lf 954862087519273092) (lf 1144039662764933220) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1466419) (lf 87968916832288) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 8117414146134136815628) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598973) (lf 990895278289190972) (lf 16980598973) (lf 16980598973))) (node (node (lf 51131384602653) (lf 7895918118056491204636) (lf 51131384602653) (lf 51131384602653)) (node (lf 67624193450011) (lf 103366106546236) (lf 67624193450011) (lf 67624193450011)) (node (lf 9298167940976408625308) (lf 891816085010481166) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3195163)) (node (node (lf 123705863954577) (lf 9372081032898448162936) (lf 123705863954577) (lf 123705863954577)) (node (lf 96718788228421268288241696) (lf 720650709317566472) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 8191246166121964421146) (lf 1892455) (lf 1892455)) (lf 3244369))) (node (node (node (lf 7379454317793767399558) (lf 878307490654584856) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12416589993) (lf 103362079457294) (lf 12416589993) (lf 12416589993)) (node (lf 5302181903) (lf 846753699786244108) (lf 5302181903) (lf 5302181903)) (node (lf 8389566565) (lf 891802894763343908) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143619768329) (lf 1116978479159509020) (lf 18143619768329) (lf 18143619768329)) (node (lf 16443154597) (lf 1112496871106445348) (lf 16443154597) (lf 16443154597)) (node (lf 15101141145) (lf 999876089399083020) (lf 15101141145) (lf 15101141145)) (node (lf 1148555360443547838) (lf 999906875724660804) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 121506840682637) (lf 9371954881531346681884) (lf 121506840682637) (lf 121506840682637)) (node (lf 33538661785629) (lf 108859637760070) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699579551) (lf 108860241657870) (lf 140202699579551) (lf 140202699579551)) (lf 3309861)) (node (node (lf 1335331) (lf 693629112828510216) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 7305604282303086018568) (lf 1614019) (lf 1614019)) (node (lf 16711983305) (lf 738678305187987488) (lf 16711983305) (lf 16711983305)) (lf 3162463)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 10773348927599370633253) (lf 990890333439754248) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 98531217821735768159698950) (lf 738665111048454152) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523735147) (lf 7305793446681575456800) (lf 8523735147) (lf 8523735147))) (node (node (lf 88520417976457) (lf 900827140743299136) (lf 88520417976457) (lf 88520417976457)) (node (lf 61027123585039) (lf 738675004706947098) (lf 61027123585039) (lf 61027123585039)) (node (lf 64327672045637) (lf 6493974566855176880140) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023655) (lf 8781532981377116962864) (lf 2023655) (lf 2023655))) (node (node (lf 12416393353) (lf 126453501706284) (lf 12416393353) (lf 12416393353)) (node (lf 2023615) (lf 891809487940640816) (lf 2023615) (lf 2023615)) (node (lf 16846135515) (lf 738678302235164686) (lf 16846135515) (lf 16846135515)) (node (lf 3514795) (lf 1071977664975962192) (lf 3514795) (lf 3514795))) (node (node (lf 105014166282395) (lf 864790088797028396) (lf 105014166282395) (lf 105014166282395)) (node (lf 1135012671898730652) (lf 135805658841168) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 123710025212065) (lf 6936714446720102334490) (lf 123710025212065) (lf 123710025212065)) (lf 3440955))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 11745419427) (lf 882782500765073420) (lf 11745419427) (lf 11745419427)) (node (lf 13490512009) (lf 8117414143935113560072) (lf 13490512009) (lf 13490512009)) (node (lf 1144045712428351662) (lf 8781641058972081029152) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10403111059) (lf 1008922877850550356) (lf 10403111059) (lf 10403111059)) (node (lf 4362477613) (lf 792721503333777440) (lf 4362477613) (lf 4362477613)) (node (lf 16443416773) (lf 738667313292935180) (lf 16443416773) (lf 16443416773)) (node (lf 16980599003) (lf 1071953476928258096) (lf 16980599003) (lf 16980599003))) (node (node (lf 981886983952629915) (lf 1008922874427998292) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416622761) (lf 891816085010481203) (lf 12416622761) (lf 12416622761)) (node (lf 12839366271999406669852) (lf 999889283538255886) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3293455)) (node (node (lf 53328528793625) (lf 9298113881832055013440) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819226783) (lf 5903588682303826657288) (lf 12819226783) (lf 12819226783)) (node (lf 15369789637) (lf 846761397710192666) (lf 15369789637) (lf 15369789637)) (lf 3342661))) (node (node (node (lf 1188989885655097350) (lf 13087408172) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 92919941079177) (lf 135799082319884) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679557) (lf 999873890375827464) (lf 1679557) (lf 1679557)) (node (lf 2056437) (lf 8117414159328276348964) (lf 2056437) (lf 2056437))) (node (node (lf 1677910023) (lf 1144052856904466556) (lf 1677910023) (lf 1677910023)) (node (lf 417811) (lf 1112510064977739808) (lf 417811) (lf 417811)) (node (lf 16711868629) (lf 7305793435686459179020) (lf 16711868629) (lf 16711868629)) (node (lf 139104664395965) (lf 8191345264005464424508) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914654638235) (lf 7379454319987958022172) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685107355) (lf 1112497972765573188) (lf 12685107355) (lf 12685107355)) (node (lf 69825498701911) (lf 1071960072789655566) (lf 69825498701911) (lf 69825498701911)) (lf 3326235)) (node (node (lf 123705863938193) (lf 135800692301860) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691323553) (lf 882780298318823432) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400242012120989734) (lf 999883785980477466) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3490133))) (node (node (node (lf 221195) (lf 963877533244899358) (lf 221195) (lf 221195)) (node (lf 12550791331) (lf 5369126926) (lf 12550791331) (lf 12550791331)) (node (lf 14966972615) (lf 990868890009583628) (lf 14966972615) (lf 14966972615)) (node (lf 16712114405) (lf 90168544067620) (lf 16712114405) (lf 16712114405))) (node (node (lf 1261038683667218440) (lf 864777999537930270) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 516147) (lf 90167940087844) (lf 516147) (lf 516147)) (node (lf 1117015867253227672) (lf 8781641047976964751372) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8658083965) (lf 8781641078763290329156) (lf 8658083965) (lf 8658083965))) (node (node (lf 14832607389) (lf 810734797835304990) (lf 14832607389) (lf 14832607389)) (node (lf 95507501207548606221221916) (lf 999907976914124870) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161129118) (lf 8590589966) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391789)) (node (node (lf 1351843) (lf 738665109102297096) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 8781343808202534502408) (lf 1613893) (lf 1613893)) (node (lf 136354878750920) (lf 738678308409212960) (lf 136354878750920) (lf 136354878750920)) (lf 3342687))))) (node (node (node (node (node (lf 155655) (lf 3457381) (lf 155655) (lf 155655)) (node (lf 24741763391523) (lf 846775145363636232) (lf 24741763391523) (lf 24741763391523)) (node (lf 8412670172896167502018) (lf 7231844327605877866504) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449960547) (lf 8117360113933724549152) (lf 7449960547) (lf 7449960547))) (node (node (lf 85771571798148) (lf 1116999921246863400) (lf 85771571798148) (lf 85771571798148)) (node (lf 12483674274) (lf 120958292295694) (lf 12483674274) (lf 12483674274)) (node (lf 1513262256791076936) (lf 6051225687487578062860) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980549813) (lf 7231970450385677025328) (lf 16980549813) (lf 16980549813))) (node (node (lf 88520954929289) (lf 1134993977180651550) (lf 88520954929289) (lf 88520954929289)) (node (lf 974871) (lf 1112511164757819428) (lf 974871) (lf 974871)) (node (lf 6376104027) (lf 720660604922314766) (lf 6376104027) (lf 6376104027)) (node (lf 8658067577) (lf 990900775847329862) (lf 8658067577) (lf 8658067577))) (node (node (lf 52229017165851) (lf 1035914782559272990) (lf 52229017165851) (lf 52229017165851)) (node (lf 95509714830349899516968988) (lf 135802974634054) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010329693) (lf 122054381387790) (lf 70925010329693) (lf 70925010329693)) (lf 3522863))) (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1026913085091496068) (lf 74775381041160) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466157489704943750) (lf 6936768480020026228744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523735087) (lf 882793496485330976) (lf 8523735087) (lf 8523735087))) (node (node (lf 96766755176584) (lf 1035935129564659776) (lf 96766755176584) (lf 96766755176584)) (node (lf 131403519221927) (lf 84667764465690) (lf 131403519221927) (lf 131403519221927)) (node (lf 1745107) (lf 8117288045344570212364) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583224) (lf 8781541988576371720240) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 85231410240267290920763402) (lf 1008905282241953844) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515577) (lf 135801497845808) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 87966299193358) (lf 14698569883) (lf 14698569883)) (node (lf 3326217) (lf 8781650099156684619868) (lf 3326217) (lf 3326217))) (node (node (lf 122608365592731) (lf 1135012667535654956) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592287) (lf 999920069864292403) (lf 4362592287) (lf 4362592287)) (node (lf 7181475939) (lf 8781388854094412939290) (lf 7181475939) (lf 7181475939)) (lf 3309885))) (node (node (node (lf 4764852231) (lf 3375485) (lf 4764852231) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 76971183071244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 647235) (lf 882780299124572168) (lf 647235) (lf 647235)) (node (lf 202318730346576) (lf 6936768495413189017636) (lf 202318730346576) (lf 202318730346576))) (node (node (lf 12147957893) (lf 1144031966183538774) (lf 12147957893) (lf 12147957893)) (node (lf 106114751783057) (lf 882793495881351200) (lf 106114751783057) (lf 106114751783057)) (node (lf 12618104419007622332438) (lf 8117360102938608271372) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1144052860663316666) (lf 8781532987974186729532) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 33537319477275) (lf 1144039659342381156) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711688377) (lf 990895278289027123) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 891809487940616206) (lf 139103322218653) (lf 139103322218653)) (lf 3375385)) (node (node (lf 10625756967207516225560) (lf 9298276011418640646208) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738222010417) (lf 7305541231908302716936) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876165) (lf 7305793443383040573466) (lf 1876165) (lf 1876165)) (lf 3162443))) (node (node (node (lf 92919001391241) (lf 117660831580246) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716705222821) (lf 135800423710734) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695823) (lf 990866693402886152) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 8117450188125295378468) (lf 2056419) (lf 2056419))) (node (node (lf 10671546515) (lf 85771571003420) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 135800424497184) (lf 1482805) (lf 1482805)) (node (lf 16711868569) (lf 882782501369053196) (lf 16711868569) (lf 16711868569)) (node (lf 115457138711704186634747966) (lf 1071960073998024764) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 103914386186381) (lf 8265006121918684200988) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 1112519962998456388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664186958) (lf 999906875724562446) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3277089)) (node (node (lf 123708011454609) (lf 135805658841139) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194305118384) (lf 1071931485486956552) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15503777959) (lf 990876589007536154) (lf 15503777959) (lf 15503777959)) (lf 3490135)))) (node (node (node (node (lf 548883) (lf 3424615) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 891811141637423112) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172895966150788) (lf 8191075019440519381000) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16913301708) (lf 7231970441589584003104) (lf 16913301708) (lf 16913301708))) (node (node (lf 112160656171140) (lf 138551552344108) (lf 112160656171140) (lf 112160656171140)) (node (lf 33538124849165) (lf 130849266098190) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839151123) (lf 7305604284502109274124) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 8191201142220318539824) (lf 2023543) (lf 2023543))) (node (node (lf 1319065) (lf 810740301567524904) (lf 1319065) (lf 1319065)) (node (lf 1515687) (lf 90168544387108) (lf 1515687) (lf 1515687)) (node (lf 6376087635) (lf 882790193923571726) (lf 6376087635) (lf 6376087635)) (node (lf 8658034753) (lf 8191345269503022563398) (lf 8658034753) (lf 8658034753))) (node (node (lf 17044242358287) (lf 9371954882630858309662) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021045) (lf 122052099571763) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329633) (lf 6936696432321592819738) (lf 70925010329633) (lf 70925010329633)) (lf 3408183))) (node (node (node (lf 13221568645) (lf 3473779) (lf 13221568645) (lf 13221568645)) (node (lf 3154452519) (lf 738667308125552652) (lf 3154452519) (lf 3154452519)) (node (lf 44535120453641) (lf 8117360100739585015816) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291503) (lf 8781541979780278698016) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1204243) (lf 963880284506996808) (lf 1204243) (lf 1204243)) (node (lf 1071961176731410598) (lf 990876586591281178) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16443482325) (lf 6493992581253686394892) (lf 16443482325) (lf 16443482325)) (node (lf 2039993) (lf 1071953475720052784) (lf 2039993) (lf 2039993))) (node (node (lf 85232590957989897410068490) (lf 954868683783176256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362543145) (lf 96765613596720) (lf 4362543145) (lf 4362543145)) (node (lf 53332555817045) (lf 87969520418830) (lf 53332555817045) (lf 53332555817045)) (lf 3260685)) (node (node (lf 999903581619609754) (lf 1144031961552699436) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12953575611) (lf 1112519964743286878) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 7305703371390492999706) (lf 15504007331) (lf 15504007331)) (lf 3522881))) (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061861) (lf 1112511163147206668) (lf 31339370061861) (lf 31339370061861)) (node (lf 1679555) (lf 882780302345797640) (lf 1679555) (lf 1679555)) (node (lf 958515) (lf 8117360116132747804708) (lf 958515) (lf 958515))) (node (node (lf 954862087519273106) (lf 1144037459110920203) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 105564995960976) (lf 1112497970349654048) (lf 105564995960976) (lf 105564995960976)) (node (lf 14967038151) (lf 7231970430594467725324) (lf 14967038151) (lf 14967038151)) (node (lf 68727329235005) (lf 8191246184813662093372) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569883) (lf 711652306961285144) (lf 51131384569883) (lf 51131384569883)) (node (lf 9150449853405299277976) (lf 1112511166368432188) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811344028) (lf 1071953475719790606) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3490073)) (node (node (lf 123705863954589) (lf 9372081013107238862932) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862567457) (lf 8781280757807751200776) (lf 70922862567457) (lf 70922862567457)) (node (lf 16443547845) (lf 8781532969282489057306) (lf 16443547845) (lf 16443547845)) (lf 3342667))) (node (node (node (lf 7379382255801213173892) (lf 136352529252472) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416524453) (lf 96760446189582) (lf 12416524453) (lf 12416524453)) (node (lf 5436465167) (lf 720652908340822028) (lf 5436465167) (lf 5436465167)) (node (lf 8121131109) (lf 891802891542118436) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642887) (lf 954848892573876252) (lf 14429642887) (lf 14429642887)) (node (lf 12416622757) (lf 846766897885577252) (lf 12416622757) (lf 12416622757)) (node (lf 16711852233) (lf 8781541968785162420236) (lf 16711852233) (lf 16711852233)) (node (lf 140203773386943) (lf 8781541999571487998020) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12684894365) (lf 8265105201110486532124) (lf 12684894365) (lf 12684894365)) (node (lf 68723570860085) (lf 135802840416324) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025195735) (lf 990900775847247886) (lf 123710025195735) (lf 123710025195735)) (lf 3178789)) (node (node (lf 8265006124671624773776) (lf 74770213355528) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 869298094524989600) (lf 6493947543058389352456) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15504023721) (lf 6936714450018637217824) (lf 15504023721) (lf 15504023721)) (lf 3244381)))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (node (lf 10773348923201055662114) (lf 74774777298952) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 98530627489893313900199942) (lf 6936714436824497684488) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16913301708) (lf 8191201133424225517600) (lf 16913301708) (lf 16913301708))) (node (node (lf 9961593105863866925062) (lf 1144021519816441908) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34637904994319) (lf 16576937998) (lf 34637904994319) (lf 34637904994319)) (node (lf 8043744303020015894674) (lf 8781343810401557757964) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974935) (lf 882802289357127728) (lf 974935) (lf 974935))) (node (node (lf 101715631349897) (lf 109960827043884) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466519) (lf 846773494955343920) (lf 1466519) (lf 1466519)) (node (lf 8255135771) (lf 999883785980035086) (lf 8255135771) (lf 8255135771)) (node (lf 3227907) (lf 999907977518104646) (lf 3227907) (lf 3227907))) (node (node (lf 52231030431759) (lf 864786790262095916) (lf 52231030431759) (lf 52231030431759)) (node (lf 139101174472861) (lf 130849266335795) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010214945) (lf 8117288053041151606810) (lf 70925010214945) (lf 70925010214945)) (lf 3522871))) (node (node (node (lf 1351813) (lf 3375481) (lf 1351813) (lf 1351813)) (node (lf 11745435815) (lf 792710508217499660) (lf 11745435815) (lf 11745435815)) (node (lf 110514274869385) (lf 7231970428395444469768) (lf 110514274869385) (lf 110514274869385)) (node (lf 139654017630382) (lf 1071944679627030560) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1237139) (lf 1117002671837872200) (lf 1237139) (lf 1237139)) (node (lf 3288719401) (lf 806234503990509600) (lf 3288719401) (lf 3288719401)) (node (lf 2007253) (lf 8117306059743079727116) (lf 2007253) (lf 2007253)) (node (lf 8523833451) (lf 990888683635441712) (lf 8523833451) (lf 8523833451))) (node (node (lf 120409073901723) (lf 1135012668878323776) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639529) (lf 882808885621522483) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057693) (lf 891802890870751246) (lf 68725987057693) (lf 68725987057693)) (lf 3211535)) (node (node (lf 18144022470681) (lf 9371810776238875213870) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819325103) (lf 135805658988654) (lf 12819325103) (lf 12819325103)) (node (lf 64328208785445) (lf 792718205402873882) (lf 64328208785445) (lf 64328208785445)) (lf 3227973))) (node (node (node (lf 1122313) (lf 107212853870620) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218145828) (lf 76974404296716) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1794243) (lf 8781541966586139164680) (lf 1794243) (lf 1794243)) (node (lf 811091) (lf 7231970443788607258660) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 1135033563021803622) (lf 1237015) (lf 1237015)) (node (lf 434227) (lf 135800424103968) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 8191201122429109239820) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067049149) (lf 999902477678149692) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569869) (lf 8264852999531353325596) (lf 51131384569869) (lf 51131384569869)) (node (lf 11585104751533025091634) (lf 103362683920444) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1826911) (lf 103359462211598) (lf 1826911) (lf 1826911)) (lf 3244315)) (node (node (lf 88521223381137) (lf 135798813253640) (lf 88521223381137) (lf 88521223381137)) (node (lf 96718788228420168508112928) (lf 738665108095483912) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 61029808365639) (lf 8781541976481743814682) (lf 61029808365639) (lf 61029808365639)) (lf 3342673))) (node (node (node (lf 7379454317793767399556) (lf 900827138058944536) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879653513) (lf 135802302988302) (lf 11879653513) (lf 11879653513)) (node (lf 7449862223) (lf 882782497342078988) (lf 7449862223) (lf 7449862223)) (node (lf 8389566549) (lf 990882084149657636) (lf 8389566549) (lf 8389566549))) (node (node (lf 31338296188937) (lf 1134992877669023772) (lf 31338296188937) (lf 31338296188937)) (node (lf 9002857885867424759972) (lf 891802890870874148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950489) (lf 1071933684510752780) (lf 16711950489) (lf 16711950489)) (node (lf 1148553160883421374) (lf 1071964470836330564) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 121508719763613) (lf 9298185919634883772444) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810925) (lf 135802974240838) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161194702) (lf 120952453726222) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3375401)) (node (node (lf 2617548835) (lf 806229004821676040) (lf 2617548835) (lf 2617548835)) (node (lf 1630403) (lf 693629114774667272) (lf 1630403) (lf 1630403)) (node (lf 16711983273) (lf 8117306070738196004896) (lf 16711983273) (lf 16711983273)) (lf 3211615)))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 1112510063367127048) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466157489772093634) (lf 8117306057544056471560) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960495) (lf 882793493264105504) (lf 7449960495) (lf 7449960495))) (node (node (lf 97316510998665) (lf 954870336271843392) (lf 97316510998665) (lf 97316510998665)) (node (lf 11142328850567662002214) (lf 738675009270349850) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1531287651155091538) (lf 6936696424625011425292) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2023639) (lf 882802292578353200) (lf 2023639) (lf 2023639))) (node (node (lf 1269787) (lf 136349106503724) (lf 1269787) (lf 1269787)) (node (lf 1368215) (lf 891809491229130800) (lf 1368215) (lf 1368215)) (node (lf 14832853147) (lf 792721498568917006) (lf 14832853147) (lf 14832853147)) (node (lf 3383707) (lf 120954869743696) (lf 3383707) (lf 3383707))) (node (node (lf 122606352326811) (lf 1135006070465789996) (lf 122606352326811) (lf 122606352326811)) (node (lf 1135011022429913244) (lf 8590590003) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15101321377) (lf 7231862351899992031258) (lf 15101321377) (lf 15101321377)) (lf 3522875))) (node (node (node (lf 1006706695) (lf 3506553) (lf 1006706695) (lf 1006706695)) (node (lf 15503515811) (lf 1112496869495832588) (lf 15503515811) (lf 15503515811)) (node (lf 1646789) (lf 8191201120230085984264) (lf 1646789) (lf 1646789)) (node (lf 8657952849) (lf 990879887542419488) (lf 8657952849) (lf 8657952849))) (node (node (lf 14161240211) (lf 1135023667417153620) (lf 14161240211) (lf 14161240211)) (node (lf 4362477609) (lf 846764694902824992) (lf 4362477609) (lf 4362477609)) (node (lf 1761367) (lf 6936768482219049484300) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 7305793462074738245692) (lf 16980598971) (lf 16980598971))) (node (node (lf 981886983818403986) (lf 1135023663994601556) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416622745) (lf 103359462211635) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861148) (lf 1071946878649925646) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3326223)) (node (node (lf 53328528777241) (lf 9371900858127027437632) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325167) (lf 6051162634893771505672) (lf 17114325167) (lf 17114325167)) (node (lf 15369789605) (lf 8117414153830718210074) (lf 15369789605) (lf 15369789605)) (lf 3162439))) (node (node (node (lf 1188989886728839174) (lf 107214464483380) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 11342766245) (lf 84665818103822) (lf 11342766245) (lf 11342766245)) (node (lf 13758931085) (lf 1071931485487497224) (lf 13758931085) (lf 13758931085)) (node (lf 2007267) (lf 8191201135623248773156) (lf 2007267) (lf 2007267))) (node (node (lf 5838675991) (lf 864774701003046936) (lf 5838675991) (lf 5838675991)) (node (lf 1482931) (lf 999887084515123232) (lf 1482931) (lf 1482931)) (node (lf 15101255881) (lf 882782498147827724) (lf 15101255881) (lf 15101255881)) (node (lf 16980353213) (lf 8781641074365243818044) (lf 16980353213) (lf 16980353213))) (node (node (lf 121506840682651) (lf 900805692213264412) (lf 121506840682651) (lf 121506840682651)) (node (lf 16845873339) (lf 107764152664132) (lf 16845873339) (lf 16845873339)) (node (lf 53332690001951) (lf 103362683437070) (lf 53332690001951) (lf 53332690001951)) (lf 3440927)) (node (node (lf 123708011454621) (lf 98417297514532) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171377) (lf 891787497707782152) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911075) (lf 1071941381092147226) (lf 16040911075) (lf 16040911075)) (lf 3359063))) (node (node (node (lf 1155085) (lf 1008913529518686238) (lf 1155085) (lf 1155085)) (node (lf 12483674274) (lf 12013142030) (lf 12483674274) (lf 12483674274)) (node (lf 16040714439) (lf 999876089398542348) (lf 16040714439) (lf 16040714439)) (node (lf 16712114389) (lf 8191345250811324891172) (lf 16712114389) (lf 16712114389))) (node (node (lf 1261038684137005064) (lf 900806796556959774) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 417831) (lf 135800692539428) (lf 417831) (lf 417831)) (node (lf 1117010369560772760) (lf 990868892426141708) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8658083961) (lf 990899678751719492) (lf 8658083961) (lf 8658083961))) (node (node (lf 121508719730829) (lf 837756396002181150) (lf 121508719730829) (lf 121508719730829)) (node (lf 95509714830349899919687724) (lf 1071965570347876403) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9371954918370892693662) (lf 999920069864292366) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3359023)) (node (node (lf 15235063971) (lf 806234502379896840) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 693629117995892744) (lf 55531042054213) (lf 55531042054213)) (node (lf 136354878750888) (lf 6936768493214165762080) (lf 136354878750888) (lf 136354878750888)) (lf 3490145))))) (node (node (node (node (node (lf 286727) (lf 3539301) (lf 286727) (lf 286727)) (node (lf 55528088969251) (lf 1112492471180820488) (lf 55528088969251) (lf 55528088969251)) (node (lf 7822338331541218279556) (lf 7305631303900850290696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8255299691) (lf 8191147090228696973344) (lf 8255299691) (lf 8255299691))) (node (node (lf 918820095555379332) (lf 1135014319756378152) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 33538393350181) (lf 135804450734094) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839167571) (lf 6493947545257412608012) (lf 5839167571) (lf 5839167571)) (node (lf 16443547861) (lf 7305757426680649449520) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893321) (lf 1144001176435408926) (lf 10268893321) (lf 10268893321)) (node (lf 93696104730989123072213014) (lf 1071946878650048548) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869907) (lf 738675003700232206) (lf 6241869907) (lf 6241869907)) (node (lf 8658067553) (lf 999907975236288582) (lf 8658067553) (lf 8658067553))) (node (node (lf 18144022421519) (lf 1134993975837818910) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187765) (lf 120952453726259) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690051105) (lf 130850474541070) (lf 53332690051105) (lf 53332690051105)) (lf 3309873))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 135798813884424) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 7231916385199915925512) (lf 1646665) (lf 1646665)) (node (lf 69826438324327) (lf 891800692518862880) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 96767761850508) (lf 1116999922857476160) (lf 96767761850508) (lf 96767761850508)) (node (lf 131404458762415) (lf 98416626106394) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832804051) (lf 8191075021639542636556) (lf 14832804051) (lf 14832804051)) (node (lf 1693423836756623416) (lf 891809491833110576) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 85232590831888008332066826) (lf 1135006071808557108) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543157) (lf 990888681219186736) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 990879885126008846) (lf 16846119067) (lf 16846119067)) (node (lf 3178765) (lf 999920072146010204) (lf 3178765) (lf 3178765))) (node (node (lf 855771900802187414) (lf 1144019866924613676) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4228341807) (lf 1071977664975962163) (lf 4228341807) (lf 4228341807)) (node (lf 7181492323) (lf 738675009874329626) (lf 7181492323) (lf 7181492323)) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (node (lf 1384489) (lf 98415686582284) (lf 1384489) (lf 1384489)) (node (lf 745551) (lf 8117450172732132589576) (lf 745551) (lf 745551)) (node (lf 202318730346544) (lf 7231916400593078714404) (lf 202318730346544) (lf 202318730346544))) (node (node (lf 14295670937) (lf 1026943873429831776) (lf 14295670937) (lf 14295670937)) (node (lf 106114751733905) (lf 1112496870838009888) (lf 106114751733905) (lf 106114751733905)) (node (lf 12618104422856248573974) (lf 8191147079233580695564) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 882808889648119868) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521691) (lf 1135043455203901560) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416524441) (lf 999902477677985843) (lf 12416524441) (lf 12416524441)) (node (lf 139103053717661) (lf 96762392346638) (lf 139103053717661) (lf 139103053717661)) (lf 3408153)) (node (node (lf 10625756967207516209176) (lf 9372062987713613070400) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222010401) (lf 630578719991365640) (lf 35738222010401) (lf 35738222010401)) (node (lf 1876133) (lf 882790194729222170) (lf 1876133) (lf 1876133)) (lf 3195211))) (node (node (node (lf 110511187435657) (lf 123158389719136) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318121808009) (lf 90163376324622) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465223) (lf 8781650052977196253192) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 8191237164420267802660) (lf 2056371) (lf 2056371))) (node (node (lf 14429642899) (lf 810733704497758236) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593337380) (lf 792723697793630244) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101239497) (lf 891789697402585100) (lf 15101239497) (lf 15101239497)) (node (lf 115457138711704186634616894) (lf 891820483728162884) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 121506572230797) (lf 9150449837458353291292) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548349) (lf 107760730013747) (lf 1548349) (lf 1548349)) (node (lf 105784551419033653416149022) (lf 1071964470836232206) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326241)) (node (node (lf 7084274890716363292816) (lf 630578718045208584) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 869299194305118368) (lf 74775380738056) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 131407143297191) (lf 8781650062872800903194) (lf 131407143297191) (lf 131407143297191)) (lf 3539287)))) (node (node (node (node (lf 9518817198302440800262) (lf 3457383) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 55528894308389) (lf 1112497968739041288) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 8781370829800298774536) (lf 1630279) (lf 1630279)) (node (lf 2064612) (lf 7305757417884556427296) (lf 2064612) (lf 2064612))) (node (node (lf 43433863667727) (lf 900827139535339566) (lf 43433863667727) (lf 43433863667727)) (node (lf 1351112876781576228) (lf 135805658841102) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 14430150867) (lf 693631313797922828) (lf 14430150867) (lf 14430150867)) (node (lf 991351) (lf 8781496952580097933360) (lf 991351) (lf 991351))) (node (node (lf 12416393353) (lf 864783497096069160) (lf 12416393353) (lf 12416393353)) (node (lf 1515671) (lf 135800692932644) (lf 1515671) (lf 1515671)) (node (lf 8255168603) (lf 891797393312530446) (lf 8255168603) (lf 8255168603)) (node (lf 8657838145) (lf 8781641079862801956934) (lf 8657838145) (lf 8657838145))) (node (node (lf 34636696870927) (lf 7379508369780556333096) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021021) (lf 122057803939920) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010313297) (lf 7231844337501482516506) (lf 70925010313297) (lf 70925010313297)) (lf 3424567))) (node (node (node (lf 1155205) (lf 3506547) (lf 1155205) (lf 1155205)) (node (lf 6912548903) (lf 738667312688955404) (lf 6912548903) (lf 6912548903)) (node (lf 44535120437257) (lf 8191147077034557440008) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452463) (lf 891800695740088352) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812127763) (lf 1008916280780783688) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 1071941381091909658) (lf 1450033) (lf 1450033)) (node (lf 1810645) (lf 7231862344203410636812) (lf 1810645) (lf 1810645)) (node (lf 2056315) (lf 96765613834288) (lf 2056315) (lf 2056315))) (node (node (lf 102815008792731) (lf 963875883037933632) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543129) (lf 98418102894640) (lf 4362543129) (lf 4362543129)) (node (lf 53332555816989) (lf 792723697592205326) (lf 53332555816989) (lf 53332555816989)) (lf 3293453)) (node (node (lf 999903581619609750) (lf 1117015860944044076) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12953575599) (lf 122054381387827) (lf 12953575599) (lf 12953575599)) (node (lf 1035953273856082082) (lf 792718202181648410) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (node (lf 26940786647049) (lf 1071933684510515212) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794253) (lf 891787498379329544) (lf 1794253) (lf 1794253)) (node (lf 974931) (lf 8191147092427720228900) (lf 974931) (lf 974931))) (node (node (lf 954862087250788484) (lf 1144037463741677664) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 864788446912512144) (lf 87966299349024) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14967038103) (lf 7305757406889440149516) (lf 14967038103) (lf 14967038103)) (node (lf 14020102025499227619388) (lf 8781541995173441486908) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 33537319477261) (lf 900803493190008856) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 1071960072789655603) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811278492) (lf 96765613572110) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3522841)) (node (node (lf 106113677910169) (lf 9372063005305799114848) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862469153) (lf 630578723212591112) (lf 70922862469153) (lf 70922862469153)) (node (lf 16443547813) (lf 882790197950447642) (lf 16443547813) (lf 16443547813)) (lf 3178833))) (node (node (node (lf 7379454313395251101828) (lf 138551552508028) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11342749833) (lf 103358119960590) (lf 11342749833) (lf 11342749833)) (node (lf 6375989319) (lf 738667307118739468) (lf 6375989319) (lf 6375989319)) (node (lf 8121131093) (lf 8117459195324550135844) (lf 8121131093) (lf 8121131093))) (node (node (lf 7895918115861830975622) (lf 963856091828633628) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058213) (lf 882795691481915428) (lf 12685058213) (lf 12685058213)) (node (lf 16711852185) (lf 891789700623810572) (lf 16711852185) (lf 16711852185)) (node (lf 1148555360443678942) (lf 891820486949388356) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14832378013) (lf 9371909845535072895004) (lf 14832378013) (lf 14832378013)) (node (lf 68723839311925) (lf 108857020432435) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862871) (lf 999907975236206606) (lf 140202833862871) (lf 140202833862871)) (lf 3195173)) (node (node (lf 8265006124671624741008) (lf 74774776758280) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 565315) (lf 6936669400828223897608) (lf 565315) (lf 565315)) (node (lf 16711999657) (lf 7231862355198526914592) (lf 16711999657) (lf 16711999657)) (lf 3277149)))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 1597573) (lf 1597573)) (node (lf 10773348927599102173218) (lf 135798813491208) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 98531217785703672605851654) (lf 7231862342004387381256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 8781496943784004911136) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105864873598986) (lf 1135014320964337722) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61026184060943) (lf 720660606197432346) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 693631317019148300) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 8117450194722365145136) (lf 2040055) (lf 2040055))) (node (node (lf 10805780617) (lf 123154966773804) (lf 10805780617) (lf 10805780617)) (node (lf 1564839) (lf 1112492473865175088) (lf 1564839) (lf 1564839)) (node (lf 14967087323) (lf 1071941381091704846) (lf 14967087323) (lf 14967087323)) (node (lf 3326211) (lf 1071965571556163654) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614550798358) (lf 900815587817930796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100905971869) (lf 130853897093200) (lf 139100905971869) (lf 139100905971869)) (node (lf 12987084341976450596896) (lf 720660611364814874) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3359035))) (node (node (node (lf 1613957) (lf 3408249) (lf 1613957) (lf 1613957)) (node (lf 11342766215) (lf 1112485874379390988) (lf 11342766215) (lf 11342766215)) (node (lf 1646791) (lf 7305757404690416893960) (lf 1646791) (lf 1646791)) (node (lf 131407076245678) (lf 87969520812064) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1269907) (lf 1135017070347386952) (lf 1269907) (lf 1269907)) (node (lf 4362477615) (lf 1112479278651703328) (lf 4362477615) (lf 4362477615)) (node (lf 14832804037) (lf 8191093036038052151308) (lf 14832804037) (lf 14832804037)) (node (lf 8255266875) (lf 8781650074967428808752) (lf 8255266875) (lf 8255266875))) (node (node (lf 837756402579759250) (lf 1144019868133081152) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120639513) (lf 882808889044140092) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 90165322481678) (lf 68725718556701) (lf 68725718556701)) (lf 3244303)) (node (node (lf 53328528793629) (lf 9371954891426951331886) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325087) (lf 630578715562180616) (lf 12819325087) (lf 12819325087)) (node (lf 1603345245797105700) (lf 7231970438291049119770) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3260741))) (node (node (node (lf 40134926082057) (lf 107212988088350) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218145800) (lf 98415686975500) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 119860593524930) (lf 891787501600555016) (lf 119860593524930) (lf 119860593524930)) (node (lf 811059) (lf 7305757420083579682852) (lf 811059) (lf 811059))) (node (node (lf 1677910035) (lf 1135043458626453624) (lf 1677910035) (lf 1677910035)) (node (lf 483379) (lf 990879885126164512) (lf 483379) (lf 483379)) (node (lf 15101255893) (lf 8781496932788888633356) (lf 15101255893) (lf 15101255893)) (node (lf 16980549853) (lf 1071960072789819452) (lf 16980549853) (lf 16980549853))) (node (node (lf 10805813403) (lf 9371657643955939688476) (lf 10805813403) (lf 10805813403)) (node (lf 12819341499) (lf 135802303545404) (lf 12819341499) (lf 12819341499)) (node (lf 53332690034775) (lf 990895278289027086) (lf 53332690034775) (lf 53332690034775)) (lf 3277083)) (node (node (lf 106113677893785) (lf 16576307214) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691421873) (lf 792708304429236232) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400242012121219142) (lf 891797397205205018) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391829))) (node (node (node (lf 106507) (lf 1135014318682636312) (lf 106507) (lf 106507)) (node (lf 12416524425) (lf 135802839924750) (lf 12416524425) (lf 12416524425)) (node (lf 6375989263) (lf 891789696731037708) (lf 6375989263) (lf 6375989263)) (node (lf 7852564565) (lf 999889283538616356) (lf 7852564565) (lf 7852564565))) (node (node (lf 1261025489527685128) (lf 1144000076923781148) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 466995) (lf 90165322604580) (lf 466995) (lf 466995)) (node (lf 16711753881) (lf 76974404534284) (lf 16711753881) (lf 16711753881)) (node (lf 9408965512754617893054) (lf 107760730112068) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12684861581) (lf 9372062967922403770396) (lf 12684861581) (lf 12684861581)) (node (lf 68723570810909) (lf 990900775847247923) (lf 68723570810909) (lf 68723570810909)) (node (lf 8265145767599913156766) (lf 122052099571726) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3408169)) (node (node (lf 10699552943005363372067) (lf 1112473779482869768) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1728707) (lf 8117261021547782684680) (lf 1728707) (lf 1728707)) (node (lf 15369576617) (lf 8191093047033168429088) (lf 15369576617) (lf 15369576617)) (lf 3277151)))) (node (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 999873890375589896) (lf 125906229469349) (lf 125906229469349)) (node (lf 7896134315035445444742) (lf 8191093033839028895752) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523735143) (lf 8117450185926272122912) (lf 8523735143) (lf 8523735143))) (node (node (lf 97317584773261) (lf 963877535526600768) (lf 97317584773261) (lf 97317584773261)) (node (lf 11879702695) (lf 792718200235491354) (lf 11879702695) (lf 11879702695)) (node (lf 1531287650685304900) (lf 7231844329804901122060) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2039929) (lf 891809488611885104) (lf 2039929) (lf 2039929))) (node (node (lf 17044376608787) (lf 138548129792044) (lf 17044376608787) (lf 17044376608787)) (node (lf 2023591) (lf 1112497971423395888) (lf 2023591) (lf 2023591)) (node (lf 14967070931) (lf 846764694902669326) (lf 14967070931) (lf 14967070931)) (node (lf 3178761) (lf 1071978764487606352) (lf 3178761) (lf 3178761))) (node (node (lf 122606352326807) (lf 864793387331960876) (lf 122606352326807) (lf 122606352326807)) (node (lf 1135012671898681500) (lf 12013535312) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 15101304993) (lf 738675006653104154) (lf 15101304993) (lf 15101304993)) (lf 3178813))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (node (lf 11745419399) (lf 891789696731340812) (lf 11745419399) (lf 11745419399)) (node (lf 13490495625) (lf 8781496930589865377800) (lf 13490495625) (lf 13490495625)) (node (lf 8657952817) (lf 8781650066171335786528) (lf 8657952817) (lf 8657952817))) (node (node (lf 12147957907) (lf 1144030866671910996) (lf 12147957907) (lf 12147957907)) (node (lf 11215908654132681343016) (lf 846775146974248992) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 52232641470535) (lf 7231916387398939181068) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114816731) (lf 882808886426894396) (lf 17114816731) (lf 17114816731))) (node (node (lf 981886983952621714) (lf 1117015862554853472) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622837) (lf 103366106153020) (lf 16711622837) (lf 16711622837)) (node (lf 12839492372788973043740) (lf 90168543707150) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3358995)) (node (node (lf 10625612834976808796184) (lf 9150593972437638709312) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325151) (lf 6493884492663606050824) (lf 17114325151) (lf 17114325151)) (node (lf 15369789637) (lf 8191201130125690634266) (lf 15369789637) (lf 15369789637)) (lf 3211591))) (node (node (node (lf 1188989886728962057) (lf 107215269789760) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 97318121824393) (lf 135800021008398) (lf 97318121824393) (lf 97318121824393)) (node (lf 1810637) (lf 74775381278728) (lf 1810637) (lf 1810637)) (node (lf 2007251) (lf 846766898489557028) (lf 2007251) (lf 2007251))) (node (node (lf 2080563219) (lf 900803498022076440) (lf 2080563219) (lf 2080563219)) (node (lf 1532083) (lf 999887086193197088) (lf 1532083) (lf 1532083)) (node (lf 16711950551) (lf 8117450174931155845132) (lf 16711950551) (lf 16711950551)) (node (lf 1139548161054572732) (lf 990895280705208380) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10537361549) (lf 1008892084880769052) (lf 10537361549) (lf 10537361549)) (node (lf 138001394393243) (lf 135802840023108) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701855) (lf 891820483057057806) (lf 69825498701855) (lf 69825498701855)) (lf 3490079)) (node (node (lf 106113677861009) (lf 135802302988339) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115557105825) (lf 74772159512584) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007367) (lf 84670985928730) (lf 15504007367) (lf 15504007367)) (lf 3408215))) (node (node (node (lf 147336437276682) (lf 1135014319085289502) (lf 147336437276682) (lf 147336437276682)) (node (lf 1425570) (lf 7986610190) (lf 1425570) (lf 1425570)) (node (lf 16040845519) (lf 1071933684510212108) (lf 16040845519) (lf 16040845519)) (node (lf 16712114357) (lf 990882086565675044) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805780631) (lf 954849992085504030) (lf 10805780631) (lf 10805780631)) (node (lf 417815) (lf 990882084149420068) (lf 417815) (lf 417815)) (node (lf 1117015867253129368) (lf 8781650055176219508748) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70927023808609) (lf 8781650085962545086532) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8117414157133615939724) (lf 864777994169057310) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 95509714830349899919687708) (lf 108860241657907) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 9371950412022486253726) (lf 1071977664975962126) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3408175)) (node (node (lf 1368227) (lf 1112479277041090568) (lf 1368227) (lf 1368227)) (node (lf 1459212463588810818) (lf 6051252706886319079432) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 126459139653800) (lf 7231916398394055458848) (lf 126459139653800) (lf 126459139653800)) (lf 3514795))))) (node (node (node (node (node (lf 548871) (lf 3359079) (lf 548871) (lf 548871)) (node (lf 55528357404707) (lf 1112496869227397128) (lf 55528357404707) (lf 55528357404707)) (node (lf 8412634141899923931268) (lf 720650712538939400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630370142700265570) (lf 8781442900588476366880) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 112159850864772) (lf 107215269134380) (lf 112159850864772) (lf 112159850864772)) (node (lf 26941055082509) (lf 122052099334158) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 6936669403027247153164) (lf 5704933395) (lf 5704933395)) (node (lf 16443547829) (lf 846773492338098224) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780617) (lf 92368640770088) (lf 10805780617) (lf 10805780617)) (node (lf 1515699) (lf 90168543830052) (lf 1515699) (lf 1515699)) (node (lf 8255152219) (lf 792718200033984526) (lf 8255152219) (lf 8255152219)) (node (lf 8658067521) (lf 1071965570347958342) (lf 8658067521) (lf 8658067521))) (node (node (lf 34636831121423) (lf 1144001175226777630) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187741) (lf 120958292295760) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329681) (lf 6051252716781923729434) (lf 70925010329681) (lf 70925010329681)) (lf 3391797))) (node (node (node (lf 1122437) (lf 3391859) (lf 1122437) (lf 1122437)) (node (lf 1026919682161262724) (lf 135799081385996) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453701) (lf 7305703361494888349704) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076833839) (lf 8117459193125526880288) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 96767761850504) (lf 1135014321366990912) (lf 96767761850504) (lf 96767761850504)) (node (lf 16040452263) (lf 84670381948954) (lf 16040452263) (lf 16040452263)) (node (lf 14295916741) (lf 8781370831999322030092) (lf 14295916741) (lf 14295916741)) (node (lf 2040053) (lf 990888681219424304) (lf 2040053) (lf 2040053))) (node (node (lf 85232590957989897477251082) (lf 1008908580776837178) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825639449) (lf 1071953475719815216) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675162) (lf 999887084514967566) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195149) (lf 1071977666184069212) (lf 3195149) (lf 3195149))) (node (node (lf 999887088878043286) (lf 1008916274136809516) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4228243487) (lf 135804451029084) (lf 4228243487) (lf 4228243487)) (node (lf 7181459491) (lf 6936768489915630878746) (lf 7181459491) (lf 7181459491)) (lf 3375425))) (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 76973800554508) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328519692063621130) (lf 8191237149027105013768) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 202317522141232) (lf 7305703376888051138596) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 810733705035399300) (lf 1117015865977405536) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 105564995961000) (lf 891800691847618592) (lf 105564995961000) (lf 105564995961000)) (node (lf 14967038163) (lf 8781442889593360089100) (lf 14967038163) (lf 14967038163)) (node (lf 70926889607261) (lf 891816085681651772) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 33537051025421) (lf 1144050654458658936) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622825) (lf 999902483382517820) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811344076) (lf 990888681219162126) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3424537)) (node (node (lf 88521357631633) (lf 9372081002112122585152) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738221944865) (lf 8117197971152999383048) (lf 35738221944865) (lf 35738221944865)) (node (lf 16443547845) (lf 8117450182627737239578) (lf 16443547845) (lf 16443547845)) (lf 3244363))) (node (node (node (lf 110512261243017) (lf 125357412974692) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879653541) (lf 98417296834574) (lf 11879653541) (lf 11879653541)) (node (lf 6376005711) (lf 999873892657643528) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 8781532974780047196196) (lf 1859795) (lf 1859795))) (node (node (lf 10671546503) (lf 864776900026302492) (lf 10671546503) (lf 10671546503)) (node (lf 11363716797751741530148) (lf 792723702357032996) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711950549) (lf 8117459182130410602508) (lf 16711950549) (lf 16711950549)) (node (lf 140204578824415) (lf 8117459212916736180292) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 121508719730843) (lf 9371810766343270563868) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026805) (lf 107764153057348) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664121374) (lf 107760730013710) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3391779)) (node (node (lf 8264866511433774596240) (lf 630578722608611336) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 869299194305052832) (lf 5903651732698609958920) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9076870067985174806694) (lf 1071941382300352538) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178845)))) (node (node (node (node (lf 1106053) (lf 3506535) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 74772159815688) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 720650715760164872) (lf 56630687899719) (lf 56630687899719)) (node (lf 1867980) (lf 846764696245076000) (lf 1867980) (lf 1867980))) (node (node (lf 9961448981879698046982) (lf 900827139937992756) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1433647) (lf 8590352398) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 8117261023746805940236) (lf 14698586323) (lf 14698586323)) (node (lf 1040503) (lf 846773495559323696) (lf 1040503) (lf 1040503))) (node (node (lf 1253513) (lf 98965710602284) (lf 1253513) (lf 1253513)) (node (lf 2023609) (lf 846773490995847216) (lf 2023609) (lf 2023609)) (node (lf 6376087579) (lf 84667764260878) (lf 6376087579) (lf 6376087579)) (node (lf 3162371) (lf 990900778263347270) (lf 3162371) (lf 3162371))) (node (node (lf 52228882915343) (lf 9371810772940340330536) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138589) (lf 122053777408080) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332555735073) (lf 7305631313796454940698) (lf 53332555735073) (lf 53332555735073)) (lf 3473719))) (node (node (node (lf 11074117765) (lf 3539315) (lf 11074117765) (lf 11074117765)) (node (lf 6912598055) (lf 1112479277309526028) (lf 6912598055) (lf 6912598055)) (node (lf 13490512069) (lf 8781442887394336833544) (lf 13490512069) (lf 13490512069)) (node (lf 140203773255855) (lf 990879885126402080) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5570256915) (lf 1026930679290298440) (lf 5570256915) (lf 5570256915)) (node (lf 26941189365801) (lf 1112519960179884058) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443416773) (lf 7305649320498383061004) (lf 16443416773) (lf 16443416773)) (node (lf 8389615723) (lf 8191345257408394657840) (lf 8389615723) (lf 8389615723))) (node (node (lf 102814874558611) (lf 1008911879311720512) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120705081) (lf 96765614153776) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057749) (lf 846766893925957646) (lf 68725987057749) (lf 68725987057749)) (lf 3326221)) (node (node (lf 999903581552459926) (lf 1144037459110920236) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 135804585246814) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 8117360110635189665818) (lf 1876069) (lf 1876069)) (lf 3178821))) (node (node (node (lf 13355901063) (lf 3441023) (lf 13355901063) (lf 13355901063)) (node (lf 31338833158153) (lf 1071933685114978316) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695939) (lf 8117459179931387346952) (lf 1695939) (lf 1695939)) (node (lf 1007699) (lf 8781442902787499622436) (lf 1007699) (lf 1007699))) (node (node (lf 954862087519223940) (lf 1135032463510175844) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 105564995911824) (lf 98417028759584) (lf 105564995911824) (lf 105564995911824)) (node (lf 14430036119) (lf 846753701128798220) (lf 14430036119) (lf 14430036119)) (node (lf 16980599005) (lf 891816088902877244) (lf 16980599005) (lf 16980599005))) (node (node (lf 51129505521677) (lf 9371810764144247308312) (lf 51129505521677) (lf 51129505521677)) (node (lf 34638710399003) (lf 103362683437107) (lf 34638710399003) (lf 34638710399003)) (node (lf 9298154428528259072156) (lf 882808885621522446) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3162395)) (node (node (lf 106113677910161) (lf 9372081019704308629600) (lf 106113677910161) (lf 106113677910161)) (node (lf 96718788228421268288241712) (lf 693629111150690312) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15369543845) (lf 891797393983979546) (lf 15369543845) (lf 15369543845)) (lf 3211601))) (node (node (node (lf 7379454317793297612932) (lf 139651064135806) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716705222793) (lf 103366105989134) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449731143) (lf 792710503452491788) (lf 7449731143) (lf 7449731143)) (node (lf 8121131061) (lf 8781541981979301953572) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 1008892088102420508) (lf 1253401) (lf 1253401)) (node (lf 16443220149) (lf 882795694904606756) (lf 16443220149) (lf 16443220149)) (node (lf 16711950537) (lf 990868890010124300) (lf 16711950537) (lf 16711950537)) (node (lf 1148555360443678910) (lf 990899676335702084) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 103914654638221) (lf 9150593952646429409308) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311917) (lf 108863664291910) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862815) (lf 1071965570347876366) (lf 140202833862815) (lf 140202833862815)) (lf 3227941)) (node (node (lf 8265006124671490523280) (lf 135798812950536) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 581699) (lf 7231817306008113594376) (lf 581699) (lf 581699)) (node (lf 15503794345) (lf 7305649331493499338784) (lf 15503794345) (lf 15503794345)) (lf 3342685)))) (node (node (node (node (lf 1204359) (lf 3441003) (lf 1204359) (lf 1204359)) (node (lf 10773348927599370608674) (lf 990866690986631176) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 98531217821732469624815622) (lf 7305649318299359805448) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960551) (lf 846764699466301472) (lf 7449960551) (lf 7449960551))) (node (node (lf 81605370723245044522893318) (lf 1144021520219095098) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61026049777679) (lf 720660610760835098) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132995625029) (lf 6051252709085342334988) (lf 51132995625029) (lf 51132995625029)) (node (lf 2089207) (lf 8191237171017337569328) (lf 2089207) (lf 2089207))) (node (node (lf 12416458905) (lf 125353990062124) (lf 12416458905) (lf 12416458905)) (node (lf 1564823) (lf 1112496871911751728) (lf 1564823) (lf 1564823)) (node (lf 14832853203) (lf 84670985486350) (lf 14832853203) (lf 14832853203)) (node (lf 3416479) (lf 999920069864292432) (lf 3416479) (lf 3416479))) (node (node (lf 88521357615255) (lf 837768490630152236) (lf 88521357615255) (lf 88521357615255)) (node (lf 864795044787683484) (lf 130849870561360) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 15101321437) (lf 6493992588950267789338) (lf 15101321437) (lf 15101321437)) (lf 3391803))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 15503532199) (lf 882782497342382092) (lf 15503532199) (lf 15503532199)) (node (lf 13490512009) (lf 846751502105542664) (lf 13490512009) (lf 13490512009)) (node (lf 139654017433774) (lf 8191345248612301635616) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1728659) (lf 1144024269602144328) (lf 1728659) (lf 1728659)) (node (lf 3288703017) (lf 792721498770374688) (lf 3288703017) (lf 3288703017)) (node (lf 16443482325) (lf 8781388846397831544844) (lf 16443482325) (lf 16443482325)) (node (lf 17114833147) (lf 999895882890199088) (lf 17114833147) (lf 17114833147))) (node (node (lf 981871590655615122) (lf 1008916277358231624) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526453) (lf 1112496872717058108) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861204) (lf 990882084149297166) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3260687)) (node (node (lf 35736342749209) (lf 9371954894725486215220) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325179) (lf 5682227753418909384712) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 7305757414586021543962) (lf 1876195) (lf 1876195)) (lf 3293509))) (node (node (node (lf 1188972293469052934) (lf 107213659177000) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 97318121824421) (lf 76974404853772) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832738501) (lf 990866690986868744) (lf 14832738501) (lf 14832738501)) (node (lf 111830139851395718072385586) (lf 846766895268331556) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2080579607) (lf 1144050657881211000) (lf 2080579607) (lf 2080579607)) (node (lf 417827) (lf 990890335050367008) (lf 417827) (lf 417827)) (node (lf 14430150857) (lf 846753704350023692) (lf 14430150857) (lf 14430150857)) (node (lf 16980549821) (lf 103362683600956) (lf 16980549821) (lf 16980549821))) (node (node (lf 88521223397517) (lf 756690502258327580) (lf 88521223397517) (lf 88521223397517)) (node (lf 105016045559963) (lf 891820486345408580) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034719) (lf 999902477677985806) (lf 53332690034719) (lf 53332690034719)) (lf 3293467)) (node (node (lf 106113677893777) (lf 135800423866400) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421857) (lf 846751500762988552) (lf 106115691421857) (lf 106115691421857)) (node (lf 13208400242012121219110) (lf 990876586591518746) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473749))) (node (node (node (lf 122891) (lf 1008913529384468508) (lf 122891) (lf 122891)) (node (lf 6789194545579406164104) (lf 108856349188110) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449731087) (lf 76971182768140) (lf 7449731087) (lf 7449731087)) (node (lf 16980582645) (lf 1071946878650286116) (lf 16980582645) (lf 16980582645))) (node (node (lf 1261038684137005078) (lf 86871082631198) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 466967) (lf 98417297195044) (lf 466967) (lf 466967)) (node (lf 1008923978503880856) (lf 8191345237617185357836) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70927023841401) (lf 8191345268403510935620) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 14832345229) (lf 783713199668428830) (lf 14832345229) (lf 14832345229)) (node (lf 68723570745373) (lf 999907975236206643) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918371161194654) (lf 130849266335758) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3457321)) (node (node (lf 11208532131) (lf 720650710592782344) (lf 11208532131) (lf 11208532131)) (node (lf 1859779) (lf 8191047997842755108872) (lf 1859779) (lf 1859779)) (node (lf 16711753897) (lf 8781388857392947822624) (lf 16711753897) (lf 16711753897)) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 810740302977712260) (lf 1071931485487259656) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486430125394151096454) (lf 8781388844198808289288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927727) (lf 8191237162221244547104) (lf 7449927727) (lf 7449927727))) (node (node (lf 97317584773257) (lf 1008913531800387648) (lf 97317584773257) (lf 97317584773257)) (node (lf 12819243183) (lf 846761396367941658) (lf 12819243183) (lf 12819243183)) (node (lf 14832804051) (lf 7305631306099873546252) (lf 14832804051) (lf 14832804051)) (node (lf 1693423836756623476) (lf 8117459201921619902512) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 50029859676187) (lf 139647641436204) (lf 50029859676187) (lf 50029859676187)) (node (lf 2023575) (lf 96762392371248) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 882793492458504206) (lf 16846151899) (lf 16846151899)) (node (lf 3211529) (lf 122054381387856) (lf 3211529) (lf 3211529))) (node (node (lf 122608365609119) (lf 1135009369000722476) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564735) (lf 8590909520) (lf 1564735) (lf 1564735)) (node (lf 123709958095008) (lf 8117306067439661121562) (lf 123709958095008) (lf 123709958095008)) (lf 3195197))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (node (lf 15503581351) (lf 891789700019830796) (lf 15503581351) (lf 15503581351)) (node (lf 13490495625) (lf 846751505326768136) (lf 13490495625) (lf 13490495625)) (node (lf 7449747505) (lf 999887086797176864) (lf 7449747505) (lf 7449747505))) (node (node (lf 12147990675) (lf 1008923977362178134) (lf 12147990675) (lf 12147990675)) (node (lf 106114751783081) (lf 1112492472791433248) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232641372183) (lf 7305703363693911605260) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114816699) (lf 8117450201319434911804) (lf 17114816699) (lf 17114816699))) (node (node (lf 1286173) (lf 1135030261064368224) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 103362079621180) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441811996) (lf 846773490995822606) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3391763)) (node (node (lf 10625756950164884652056) (lf 9298167925027583557696) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9371810785588751483038) (lf 6936606350433440595976) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369789605) (lf 8781496940485470027802) (lf 15369789605) (lf 15369789605)) (lf 3227975))) (node (node (node (lf 92919001325703) (lf 109964250185800) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879653543) (lf 87964353036302) (lf 11879653543) (lf 11879653543)) (node (lf 14832738445) (lf 8191345235418162102280) (lf 14832738445) (lf 14832738445)) (node (lf 2056439) (lf 7305793448880598712356) (lf 2056439) (lf 2056439))) (node (node (lf 5838725143) (lf 711654512695427100) (lf 5838725143) (lf 5838725143)) (node (lf 1466531) (lf 1071944679626792992) (lf 1466531) (lf 1466531)) (node (lf 15101255833) (lf 8191237151226128269324) (lf 15101255833) (lf 15101255833)) (node (lf 2089087) (lf 8781650081564498575420) (lf 2089087) (lf 2089087))) (node (node (lf 12684861595) (lf 1144000075715149852) (lf 12684861595) (lf 12684861595)) (node (lf 12819325083) (lf 1112510067393658948) (lf 12819325083) (lf 12819325083)) (node (lf 52232909938719) (lf 107757508788238) (lf 52232909938719) (lf 52232909938719)) (lf 3178785)) (node (node (lf 123705863905425) (lf 16576544819) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115288670369) (lf 990866690986328072) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911047) (lf 8191345245313766752282) (lf 16040911047) (lf 16040911047)) (lf 3424599))) (node (node (node (lf 147337511018506) (lf 1144021518340046878) (lf 147337511018506) (lf 147337511018506)) (node (lf 1523886) (lf 16576544782) (lf 1523886) (lf 1523886)) (node (lf 130856783569094) (lf 76974403993612) (lf 130856783569094) (lf 130856783569094)) (node (lf 16980549861) (lf 999889285820432420) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893321) (lf 1008893187614048286) (lf 10268893321) (lf 10268893321)) (node (lf 516119) (lf 990882085961695268) (lf 516119) (lf 516119)) (node (lf 1117015867118911640) (lf 999876091680899084) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8658083937) (lf 999906878006476868) (lf 8658083937) (lf 8658083937))) (node (node (lf 1302559) (lf 963857187447603230) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919622172) (lf 108863664685126) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1843297) (lf 120954869743630) (lf 1843297) (lf 1843297)) (lf 3440943)) (node (node (lf 1859747) (lf 792708304630841352) (lf 1859747) (lf 1859747)) (node (lf 1459221259681833026) (lf 6493974564656153624584) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 136354878521512) (lf 7305703374689027883040) (lf 136354878521512) (lf 136354878521512)) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p38725 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16e42e38668a137115c84cc3f10952102a84bc3f108763f3a83fc10720fd42561ef9084a127027c83ac44120e9424601982228127010c03b83ef0e3e1ccc3de805900b60244049841301b60e9c847c22b1e89423635d8280a11701dc38f873300b20244077908982fe079a842c0492109421e2e885fca10b012c190507fa0fe03227a2c05b00b20cc47a25083860a1e3441c877f0535420623e85150b3215d283fc01700d11c8e3d28722a0fb0fc47e7507b82b61e9a83cc18f1da541de147827ca0eb0454039c27300e301c40078072a0e70a8413e422984d60c82110c22900260882838c5170cd141be220806aa0db05f4471506b84ea0c82825d06b029a412a835cca1028e36423c9c3050f5a1e4a834c7e90a751d464208750a0cf419c0a581511b21419e71781431bad3e9e00e80cc99a3128c25986688fd33e9c3f4434589fe18041a285f88b5318042ff85a90bcd326e014826d0451321e6c58c9b190e05146684d8b9b1605040a78dba9b1738440a48d8aa0cb1c7c393c8410e4d418e1fa84549e630fc401b84069bbf0b7479847ed8fda20643da4c919bbe33dc0a58c909bbf051c0a98ddea0c31af4378505f8d5613fa1b1c2dd076a0d8a647d05f029a050c0a88c8ea0bf417c0a9814b1901417e65181471b251bf649a892f0dfa24c282ec4450d92164429d505b85ba0d8a82cc2e30199405e0a490171b71407e2cc8515203d415e0fc8280901720e4405505583d6079c1a083e2a0a70bac10f50518b2e407a413c8270cad413e00c8222a09b0f2471a475d8ffa1d72825c143191910fe1f8843f1f9d412681087ce8fbf20e43ef4fe78a2a3f9a3b2c7a50ec9411e1e381c09f3b0f9c47347d59f3a1f52822c51f08a9410e0b68548a083007c22a503f81de032281ec34d050140ee2908138a07307fc14150378dd615e27bfc4571efd40d6017808aa0671154818c3f70cd140be28a8454a05b0074063502b83f209ea3cfc8410f3d40a62c1853a84330b8c10c502780320a0a812c0110275408e24a853c8f4320643d0472f8f4a1cba3b1c8190ec5408642087e8a03f12b42a4501d8506008422a501b9ec214ea80cc0b50f4d405e05a90158a4204da809c44b089210dc7b8501183f2008a807c5df0c691d3e03e87250e4e20fc420874f0e3e0494001805aa01b05cc0f7500b82d607a2804c3590271401e064838f01991d5640c8754a00b07e41115003821612c40645001821612c405a803501913ffe17082df00453ff62ef8431083d1e163fb87849ff7120c22285389ff300447fbc46101153fd67f9826106413fce13a810d00dd3f3e01a84571f9d3fc622e84549e5708b4795457b88b6022a2bbc57b08a215da7ccc697076e3e62378c6970de13fbe256854e9fdb0164398c731107e1c727f5cc990292380a7f4c30d061206ba7f3c5990a991f2e3e584469fcb1ec43e74fe380fe120c7f0c72f0f4a1f4a7efc3b107c53f7603f872900b61c8641887209fb7053c6d74fd9861a0c240d2484b909a212a7ebc50f031e04927eac1d707cd3f4e7e4807e9fa31ccc3d8c8410f613f3e25484049f9b3ce43924fcb80fa0ff47e4c72f0f4a1ee27e3c31b03493f163df88310e6921263488f2a8f571eac3d688489f87043c0354795909a1e527e0c14917cd3efe2db86689f7b037c24284c29f7704540354fb9899615d27dbc11503d13ed624f86689f67042c06347db877618d23cbc68d0cda3cd435187970fb53d1612983051e8a1dca7b5c195060a3dac3ad4fb18d2e1adc3764faf908a1f5241bcc9f193a109c6504797909a20ca38bc7170f2e0d4a3bbc8230eed1ea63d48839106d3eb633f86dc9f571c6441d42e586661a34169866f04121a8c1728787106906ae1de81a4834f069c18b81aa9f531c9c7d3c8410ec13e9625980cc9f471a0c36e4fa187620fa23a3c8390e8d3e7e3f0880d904620327cec8450e8920963a180f68e371c6c41286569f373e243a14787908a1e1a7ccc6bf0de11e2638d87890609201e42688069f2f03dc7cac3051e8a1d0a7a3cf471e69208641188209f2719941904f9197e6052462b4a0b884e282a3a5c0ed06411c6638c874a9f1f0b7434b86bf0cd10bce16d82f29f1b043c037435385aa0d4a7c5c44100dd3e2642687da9f0f1adc3774f85978a2f042138bc29f071674085816d03dd3e060fc827c8f4f146c09b43eb860a3d143d343e787d60c241f34f7f82da12d42a44f7d83363dee05a81369ef300c40424f7787621bc27bac1691ee700b40424f71899610723d9c8310f65131634984c49edf117c016817701093db6182877f1ed720e43c6441f87e6107a7b4c03108b6021a1a2c345046d3d9e15086349ecb0cdc1f24f638e563d8640c87ec891f123c3344f5f83fe19a27aec7b70ee31fdc3b84f5b8a3a19a27acc357033204d27abc2951e993d5629084548edf1dbc03fc07500fd3d4e1268f5188523d3e01e805a9e9b01dc0494f4b86820fa27a4c4c11e8f195c3ee8845104d1eee41f87ba9e8b21343c44f438086024a7a0c26d00d93cfe1de86b71e653cf63928f3b907e1cc2081c10306413ce641f874e9e6f1d4442087328edf084c39488310edd1fee3fe87fa9e6b12142604f338d2e15bc37842378d3208dc1904f31876e1afc1b14f2f8c3e08bc14d4f2d84e2097c1904f2b8b42175a34fc68d0d3d) (ReplayFast.packedGroup 6 0x18540ea813f186e020439487b30e421c943dd8f3b08520ffc6a98c37007a2cec59f84711e863fcc8768f4f00b2105411583a701ba0cc488d8812a177333c8788ebd1daa075409f8c3701021c9479d872f22463b1c6a9816d08ee3ee4768828f04fa006430d90ba8deb0edc35f86f4a247075409f8c3701021c943dd8f3b007a10a423784151aa6187c7a1512190021d127dfc5c11f7d447e88a83fea1770fcc1f68075086a1ff4769847321751f162da88030f894476224860ea23720343b451198b8612c420141d582d2075288bd05b0d761842862c477218944562d7860ea20b429c1fe41d583aa354a87dc4a1095e19a20eacccf027e43c475e910521f60a1c743907305420064009827f222a027c16482cb03aa01ac2f786350c6611f47cc5115850e3a1c1508c3700fa1ca439087b322123ff476350fb827e395c87d807d0e4a3e040fc8f3b1e720a3c1408f43069a3b1c418816d015604bc7688db9221b142409450fb9cae04fc61b807d00761c9479d8f8103f20a3c14090fb1e86023c23184751d8e05fc769859b099604c62ba85770262377a882cccf21e23af409f8ed508ee441472b82871d0e443404f807d186e43ec392872900760a3c79d87210f66024413e91090032008476384350ffa3b4c809c18f2025443666790f1220a395c1438e871daa11dc75e90752219044e28185388207044c08151138f724446397807ca21f10947dd510d850e3a1c09f8b3d168230dc87d807d051e1c94394827d1e761c843d9801d003207f47f9817f22123b1c16482cb04e20f640ea83212217133c076510988523d3c883c20b07fd441676a8477027e3e040fc828f050243ec1d9910304ca096415551038052171411151018b8a183a87fc28f1f0143f61d9905aa1f730dc41c807ca1a700ac25890d2a1f31ef487bc72700f943d634086dca1e711e47f850f188b243be2e1860ea1db010c1f7807500fa1c9479d870f21d73d340f89076a1d3109486743638d820d8a873c32101cf038c0738022a1cb3cec04850e38eaa1cdc0484f3580761c7c3998f4d051e09fc7c08e5721ba3cd2870c01700d5437e04c8f749e6b3d4c79a8ec6a1bb11f41268f5300b63b1c21284cb21b7177c20d50d985c63eca342c407080a128434285b90cd13d5623e8f54a1af12c420250d5851e3d32869c43d0809434679b8096a19f132c20d50cd83e240f2865c27d04fe07c41a687130ea604a2864d0a707fd431e84280689ef3116c7bc50c580763d5a2ddc1fb0b75430e22084fea18305547bd50bf853e0c8231cc6390aee42f62e884bb083142ee28187caa17307dc01150b78a12049a85ac49501910fae0aa8f7087a30fac1e850b38876100a858c5d10bf142a601990a8a15f125429c50ad9e721424094800b0f1542661ef81e8a12b41dc7a1505d9ef636e281bc3d92129404e0aa8db8a023115c01a90989ffb11ec8074ff5853a0c827f9cc371faf00ec048410981fa042419045bb8b763f2e2ed85ac9f7b1ff47634fb980763d327b8c0b50191090e2f082429e6b3e642ef86389e5709b4037484d852a3d0a422c18f102a21060018090907f177c20f425d84ba09bc190483980761c9479d8f4c905f11e44174831809a0fcc808482f8a2a3ee2416c0271fe920ae03a8fca9053054482e4827804e3fca411c47d206d205e3498fbc902b01e47eb48138d223caa3fec4791ee1176634885d88bab1a442ea45d78d22175a1fec3ed07f910061f6840087ff0fb41ff44c18d261302352c6931e691a3634686a48d431a3435046a38d1a1a8a261c69309851b9634786e48dc71a3c371441987de1062095c0790255048e03c8122825301e4094412780f2049a208c3ef0821105e1f78416882b0fbc20a412580f2049204ac07701290b9e16982e6811f01dc047409780ee025a048c0770121104e1f7841280fb01d403e408180ea02023e3c04d20251eb623d8ffc8e7f1eb439f479b8f5a1e6a3c1c7ad0f051d363d6874c8f4b20e43e3476790721d9a38ac7a50e291d663d287588e771e9439d478d90821e32006c84100191db6420876c8fc71ff43f147d98ffa1f620fac82303e9200e4118802900321144134791908a1e4239ec8450e791c4642287108fef21144004779908a1de2303c84d0c0d02c642680b08ef721343bd47a38fee1e8a389c8310e251efe41887be8f1720fc3c5470f907e1c3a3f8c83f0fe1195e41786568f9320b432b47c79052195a3e2c82b0cad181e40986068f87205c3034791902a181a223c7c9088d1e3e3e384468f1b1f14223478b8f86111a182c79106091da63c783048ecf1e3418247418f160c120fac76903e91cf63b381f481631cf4058473f8e8202c2388c73f01610036388800c8e2b1c5400647138e260032387c70f00193d0e23880771e853e1e01584069eef1a5c7c348198d2e3dda211c3f30845106e1f9841a8ddb1a5c37646f58d2e1bd2377c6970ddd124e1fa8492880b0fc420246f38d2e1bca2f3c6990bcd10861f98420883b0fcc20e45ad87ee16b2201c3f10805102e1f8840a88130fc4204440787e2101a269c69b09a51fd640c87f4a15701340838027086e01aa854c32102120bac06350a78f621c7a852c2670445428e23d8454a0e314648384fcf87e610bc7e7501180524042850d0191b71427e23c8fb8a13b112422885488b8f)) (q (ReplayFast.packedGroup 6 0x456400e801f015602d46dc8509029204a440a834d1da63ef479d8f43051e0a0a8b7c491199e45ac0398e870d1209b472b828700fe1c9479d872d0ee209d412284ad22dd45c623d84791daa3b4c14a9166a2df117472b812f01a20b8c17982110daa00148a5854e9f0f1b3c33485dd0b5b07fc2d64689892245ac0398e87199e3e1c75e812f22de395c143807f0e521ecc013806f002e032406384950d12100417985af067a18028b7c0290b8a413c037516da2ba3d0a039c09f00e545ae2208490a2d30a7413e516788ea063c04a421b816a031c10d8022a2cb031c34480c8a2c70eb41f15161895a03428afc07f1f933f241ff515d8e661c9c03f515b816a456606380c90d120bca8a7c415051e174431a51498d8a14da8a2c6830c2544f624a83fb04320342897c5c5227941e62d783fe92d31e343f9480587e2116422a4491a0f230dc667812f167a2d046a9914f1da2201476383f309223a1c051896922921ccc393807f00fa0a1c0a48e571b7217140198f8103f20a041af80b5044608cc011804f215125a67988ebd186e00ec09788e9029236e405a89690e661cd439387b10e4201fc1fe8059050e12540778e57202f00cc0644969829236e461b803b025e43148978ed5202e11ec2ef8ed30c6a11d486a4491900a3b1c7688c37025e2cf45a090f11d7a25a424887330e4e1ec403e81491b7202d48749135089a3dec0cb81991e5a4514306860122af19dc36e51458b5e17042db84010cd212542648492a26b183c7d68610a1d314941b0813a8923124476a847b0bbe18d4874828f1da644ae23a8fb889230fcc01d812f08ee44d4048801d003205fc3fe81ff1da6063c6dc813708a2113424885c10c1d25a661b8ed1100a3b1c8788ebd007604bc59e8b412256395c8a28ed512d21ccc39a87270f621c8403f83ff22ab082c02d514588f6177c20f8635002e003c028804f054a04241908f2d018e0cf42ff49699da200ec097847701223d340bf828f04fe45542268f7b12d144ce122805aa25730dc8788ebd0076171413391330bfa03bc2ef80591daa1c7479d914489230fcc59e8b410ffa1074769849108ea19a404885252255454e7988ebc900b30dc7988ebd08523b444028e571e623af461b90131e860a3c13f8471007602440bf812f22aa112422691531ef63b544b4cdb91bbe05243118968a2ab184430786bb1f593cc622c9118900b30dc1008f311d7a10a4402515388e230dc01d8f4301220a3c0bf86351ef617446dc8415029243e2798c4591e61452686291491daa45461478ffca29f11740978b3d168216748a6cfb50c1d452e28a851b1da636e4098c475026145268628fb91daa118c23a85df21d23b4a8a3c01d0445451623b9143a1fe3d32798c5cf1e61426e143824d21363d3a8a0c45d220144fe20a8fc51e8541e621a907881a3034400880caa27b16ec891513b8a32146c82d51338b8a44ca89cc287049a3f7289bc1f9212144d623b90771f7144ce1f68033025e183c22691330192125441583fd02921ebc6dc8f3b218244be0bf819b225e3fca899c033186e00ec00e80b5044636e412281492263016c832807ca25f11d476945bd88b216f42e5912da0e21152895c18f1b7144a62918668a0f341e46a951278b4208b42eb8675224b20243fb85b4a247117430591098daa418e367907120c619a2881c26721e700cc111801d01913ed622e85c10b6e41c42a685490d9e3ed284cc149024d41e67638425186e333c21d8ebd100a080480990991daa41e474390bb850e3d4c84dd06500fd41e60858471186e00f4809809102fe08040979073003a004c83c509988e200f4048817f1e860a3c09790c51d0e09f400e8013021641e606480c70966139484c82f2a0271ccc39a872720071ec4390883fa21201fa402ce5721fe11c461b803d03623ee439987350f621c843df83ff07fa01647a78413082a168433a80db066216d407b874d100918e601a90028263063c0484037806e173c84d412f826204bc1e8c46121bd0c9604c8086825f04c431c804d2176354c0978ed503ab11ec41f412f8262075409f8ccf01021c9479c8639025e395c85d804d1e761cb43b8878503622cec59f84772026074c04f8e87052a02547a68005008200fc1928245004e01ba192c2bd042218f41d1832507a1404e0988107026218e402690bb224920c613982c8825f0fcc09f8f8103f220c414080ab025e0d341d98db920b604a4360850f0a123b4c8798ed08c733b1c31c8d528cf707e413691028c7304c466781d5027e020408a87250f763cec59e8b4108e2010c8918e8701223d0c0bf828f052a3b54220907903b2404c769847d0c7218d437385d10bb6106425d84f709fa15d433d848ea027075409f8ccf01021c9479d84710086404c0485079a2463a1c0ea813f199e02043928f3b1e860a5476a828f026211c4021844101220454038827520f24496013806aa0f32cf45a08019210a0a0c1db835f0c6e36e423e9078a247424c0984f8788b2170c7c350ed9e7a3d0a866c00d219a04a286ec25d00d142ee21b813182d204c279ac6c50c15102e01b85cf081504c666790f11d7a42ec6a98c3703aa04fc040872921da3b1c8078e8708f61c843928f3b0e4e00ec79a84751da643742cd84cb1cae3e040fc828f0502023c0bf8130a01f11ec150900ea1db) (q (ReplayFast.packedGroup 6 0x195e065802d230a354c03b91f11d7a30dc0978e0f00763d1c76984750312463439987350e421efc39b87630a1e1d440938815015602b405786570fea0fb43c686b523ee3b442c285650382130c1d087170fb947de06591f5805a05dc0454657825e383c214841500b2016c11680ef01e61ec41f680cb005a04bc7078b3b167e1e341fe83ff0d6a169424a86750192195c0bb87931da20e842c281c09e8f032c0168f47230b36e481ec15d01153d1e6a991f11d7a30dc7a38ec7099604bc707818123e63b44284847907e646143fe841b0032177c76a84771fae1ccc3a8903d024d46167a39184a3e741440654f47825e383c0c0855300760fb403b80cb16762cfc21484711fae1ccc39a87510f621c843df80590826105407890511da214248db878d07fa049c05786b50b4a12647a350518a2a05dc82851f1819600b486bc43b21ad474e25891d2a3df15948f6c4bb083947ae14a8094a3d301341f984370ff93d5e23b8f56a3cf025c147827ea3cb10d40ea51e387e610d43fe51e1892a0ff28efc6bf076e1bba8adc13d22b615f28eec3b50275476e8e880caa36306242c291b0a3b3044c8c691d78e761fba8eac1811fad474e2178404a3a3026c04351cf8f7e1d4a8e6c03108b612a421d8404a39710e40ea4433886641f28e4c5970a8d471e22e860ea34702d40b0917ea0d7098483541198232468a8e2c51508ba165c2a4854d0956127c3679032a38714547f851c188e61e2a7e4cfc9010146fe1fd88a0a37b14542cb85488227161408951bb82c2466605a813a8197032c6a9484390861b328a9c0ef037d1e6e3cd8656a04f060c28781249fe70f041634ccf88da0ea2289c415082e11b426045118a22144c24d87d90f911f5e24285a1093616d440187d687531214260849b1f5e1f721d2c45921a5032e66780cb1da204bc707814f00fa1cac7b087630e4a1fc479d83a516762cfc2208ff31d8e0fcc1d44ff3999e032c76883a5088204bc707814f00fa1c9479d8f43021e0e94097802711da006483b48ed80d646d403743a5825e383c6678c370076032c768814f00fa1c9479d918d1da61cac7b087290e421eec1d2902711da3b1c1f9847909961ff420d801722a605fc8cc8ff2a2a7132c23c8521027a15f41db86bf0bbe1bba476cccf01963b4461b812f1c1e053c03e87251e761eec39487210e563d848138b3b167e23b4214915291db00ec02d8059007611c4048818501e623b28dcc45921ad409e0978e0f0076053c59d8b3f084a016402d80f101e64614476d18d08e23d0c20980910456061c0dc87930fca130435285050a710e960978e0f199e30dc01d80cb1da2053c03e87251e76463476987290e423ce40508b3b167e36e40be8509030246540938853024a023c763834d015a0a3c1d284cb11da13143f291b9084a409a8dcc05900b603cc1158792875301343fe8ed308ea06242c28503231a15942b38095037e070429c8041007e0ea419684850f261f942615027a04e1ff28dbc5090302438c09251b584e602928d3c10d210945f600c8224a2b70d7c1b086eea297125441550a182220404190505d8f261f92268c02304df146c05a813b0f4e0ed48c483f309a1032e097845d04de04fc6678e0f028236e428d80b50f4e462409d83b5019513467f890e903fe11e433481ad094a134424940cb895a15242cb81ad061a040406480cb167b00cc179426f999e04bc03e87251e723cec59e8ec707e64174850914b0072000c01d87fd186e3b4c013810f102a01ac03791a71b720294137816122b5452e22e83f3229645f404850a387e6428a8d9c17f012146c68c691af837e46b63b18736a2f7170c20150a1825e383c0c0917b214146ae0878f709f1b009c7c651a982c23dc28d3c02900d601bc13280a4a34b02d48bf51a381fe0c828d0c0510641466623b85df1da9463623a818901212cf60978e0f199e463475e91951b72466459e8429186e467e05a919d804e45fe2568b41821e032259ec471008645fc0978e0f232a36e428d845d167a2d041ff83fd0b5e12542a785490daa1b3c8ce87350f7e104c20a84bb0ba202d42499186a33b04bc70780910312165c769517fa2fe1eba8ccc12f1c1e46546dc845d008611c459e8b41027e01f439287291e761ecc04881891da64664307519b87ee448a8ccc5970a3611742d785c10b6e100424a85470d9e19a405d9197898e124a8cac04308e2464e0c08141232302448c7cf3d00f9463683e905d886a41728c5c4a50925462622e86d5096e153a850c12f1c1e05fc0c090a0a2fb118c22a505d999e1174212812f1c1e2cf45a08ec708e2010c8be843b1d7a417439987350e4e1ec43df807d07fa0ffc2098415028212542d784bb0ba236e428d80b50a9e124c36a86cf230f16b4334517d9d8e010c2388ccf025e383c09f807d0e4a3cec8be8090a30b10d47635183807601628c0cfc900f945fe79d905d825e383c8a5809102fe060482e517d830245ee0b08db8a2f309f4140823309230ecc155412f825e12448bbc46122eb00b40454085804a026404251738bbe17f28b7c461206945ae2308689813a0222248c491022a1a227dec5e30841395e143807e8d13354c248812f0d1209d41368e57002e003c8ac4e57999e12448b580731d0e1a241368e57050e01fc3928f3904ea04bc013916f1da2) (ReplayFast.packedGroup 6 0x1eec8a78f4ca22f021c009827d05020a7c88b52e58a12051409252e3829a0202970c42d07f947be28187f11e7616148c68189007247ba93bc7bb1e76010c8478091097649da96fc7290e421c9479d803b01224a840dc92caa2ab00ec8aa82aea5bb07e41ac8280a5b700f420a52d98b8a183296bc14f222314ec88887eea5ab0fcc21787fca5a73f3403e5271a4e2020217bc32701ed03ee06f86a481eb03ec17b80f49f7b01447de51a1809e468259ec0d1016a19f419e8b3d01914b4622d8404a44f059491352cf908a1c92966c51508f215ca861c11521854b2e216803b08d61c943948f3b0e423d34048805b2542035c1d392c984564b1e1988f96a58b051c42252c382160342960c03b08d6487690e8058a57f00f42148058a57b11bc20952bb803a004c0664fa780663e9c11352b983f2089a95bc485093506a61d781a9061a0f9295ac03b08d63f5c39892a0a567050403e50db88f6436a1a0c34107c94ac6105820d07054106820813aa55f10b42414f8b819a005c7c542258066033400e8224a55b11c484752ab88d6120a954c18f1fad268e14580808113117c0b88088933f05e4068499d877a1bca0bdc45f02f6022a4cdc9150902244a4ccc03b2436016a4cbc9971346266c1b3899e932f265c4ce836b1331265e1b4836d132d4a9e2ad83a8a54b045405152a3a1924a823c1c78310214a862168058a53f11ac7a64fed80763fb47a6529d854e0aa419045ad8b72176c2d648459e723cec23a8844a5371a6c34a84f881cb039401152998076023a94bc46b01294a56013802d01454a4e778818f1abd4a467e983fca51f1a6434b8630a51b00ec02d528b889a022c0098280a513013c20f52878066031a942c0b3018d3f467e88f42a5073cec7a15281a2ce3cdc40a506f8066034406482db20dd49fe842806ea4fb004400780eca4f700ec872d0e50e4949e60ac925aa4ef05fc2ba5275866203da939c841024949c67b18538a4df142429d526d8a06119c3c6526b8e521c9c3d987cf07fa120c24a857f0a9549a62358fd6a4cf010c20a4551855e01fa2a5c54b089a154280dc06b00da08cc08c4447a036111a932cf610a7d1a7e012869ea4c71b842b3508f8086104a844c57f21110abe01d8fb90122016c02c83a701ae0abc8475261884e481a92fc10d24bb0ba406350dd813e437292dc44d24a549661c580d0a4af00f42095255829201f2929c0b523a30d6409d469f88c24742335c66b0d3d494635b856d1031493e0118fff04720c82926c6b908a9492e01a91b9885e46e2924c439009a0752923c4270905491622f81710a911a8e33786a2a4870eac82d4fab83b60e3c1f2466d8cda03dc7d586a0a4831a0c35d905b06120ecc7c082f2a47f1adc37850298a0640a28c2c077031e143c8c280908eeb094c14687790ee948f68098fb8a477145423e8454a47316042818562a467120c12380db246548de0218090a46b1b1430852338b021634918c645103e48be40587df0bae194c260519ba3361152916c7210ce1195e01e85030cad47768ee8f7a8fef094c3fb85b4a45700f41f6871f0f7a1f3c02c8413090603c42c481bb00fa20ac39483a90f6619d41ff522982b6489e28d85488fef1fdc3ba52258a42488e0ae8f7aa443487c7f09206a43f053c03e521da40a120a90dd0e50e393df60aa8f7ca207171488152198d2a17ea90bc267059d48563898728a42743943e652118b1e0604235920b0905483e39d87d2a41b02747ba520b8f9a3cec7eb520983020242903c58f0905481639187d28e2300343888740a4071db40068215015641628fcc46b23f148063df87d0a3ff3f8403e51fda09214fa8fdc5090f1947e62328d50a3ef1f9426051f3a0ba13028f8d1650cd1476e23a81890129472e79d8b3ea2eb005c03750d38a4206b2097c45b21a5032e0658461019604bc09f9174a30b1cec3e5517188e210a47eb8fd107fd435e2308f72a0df02cc190503f8222032281ec3ff0f6e1ee43b887230426001402d496992d215927aec10f20dd3d1e1ff853b1dab16bc79a4ed38d76416a768c02d1d8f11840434ebd9eba084a743c023017e089a707c245059136e63d883fe9aa7147c28e85c6986f00b422d90d6967f010c23880908f2b133c20e467187fa19c402c46578a0e1414214841300b2036c61b412f819611846a991f11d7a04bc32b4671892a40fa097c12f1b72032c016903c825f014c1f68077025e383c0c086711da611d42878b3f1da2161474387330e6e1d443c68763102a049c0df81c1015a1ad41d0832d01f21d0c3ca83529d0f04bc70781810ce23b4c59f8ed10b0a143c23a80cb005a463401c80030086409c76387510fe610dc8ed85651d0e12ec8b8841c967f19c476980cb005a05dc59f87330ea22054055917e967f032c7b7809b1d0e04bc70786711da646348b3803900860a5476391cb1da919c60978e0f03020fb403b8b3b167e47cc768850923d23b1c02184711e8e125404891b70e6602bc3a887b120421e3420081270a7214f435a85a30b2219c48a2c71b10853d1e238804323e63b442848553025e383c0c083ed00ee032c0168b3b167e02448db87330e6a02ac05680af0ea21ec43c687bf024e1ad41a6810f019a30dc21290570502006441382f30b82451261bc3fd07fe104c20a84990b423d2238bc44100e1)))) (q (q (ReplayFast.packedGroup 6 0x16248f48ee0a11711e422a4b4f800230fc35cc0251fed021631f8e8e80031ae466b8001010a385a35cd0f11d8a1ae42168ed68d731ae476b49c98076422a39ec45d0a911ae65a78ecf21e23b1439e87cf0f621c9c03e92e10f9a3cec0008e170d7227242cd92c8a38b113430949c9892a04fc2a58edd0a6214d421a89c88d7343c4762873d0f9e1ec497084950e4e01f409f80011c2e042c06886830d7216748e246b99dba1b7492a86b90d7646646e051c5a1e23b1439e87cf0f624b8424a872700fa04fc00087cd1e762d545a8909d238a4b2677092c91ab53fee133913696a702f40114b4fa1e23b1439e87cf0f620ffc2d792e1092a1c9c03e813f0fa21c8401e883f1e9e4e4c95047419e5a0b3a39ecffb21e23b140008b4f16a61cf43a08dc11ab611ac96f8edd26f716bc8e352df80ea0fb492a81490a121c94394882b1e721e2c3908675092e168c950805b263a0cc407b87430e921c6c40188210c0a16d412686448e831cf43a08d5aa4d3119c2c084828e83000470b85af08d6120c97a8f7d1dc216048e38edc8e7b43c476292a307fe1ee4391805b06621ebc79d9181027e1ecc1f68b4f16a61d0477084670906160476e8d5b0e7a02446e0817f20311d068788ec507fe1ee439780011c2e1d049bd8edc8e8343c476292a307fe1ee4391805b066246043d987af0002385c1f68b4f16a614547be8dc11ab61cf6397807f1e7601d42358fb901220e9c115818b023e04743a0878f0e2a080c2d3873c800343c4762800119ae032c21692df07fe46043d7813f029e050479d8edd1b82146c7bd817f24d2356a96fd0f11d8a032c216800119ae2d3c5a9939526e24e447708ee308d2481c2418edd0afe117425685150a9204fc03e92df1ab54e568788ec5019610b40008cd71ff616bc3e787d10e4e1ec4390807d00fe4b84950805b027e082c24a939381de09148798e5ca7233fec8788ec5019610b40008cd726e23b8423e9385240e120c76e857f0a2a356c9c78ecf24564bac393871d00fa06ec950538f899610d486d537188ce4dc29c6c03b2319429601990a4a717140c29d503187ea40c2000ced700023b748a2c45f23e900062c78001028a37049c280b5000204fc01690f11d8a10b495787cf0fa21ec439086711ff700ec6ad4001805a43c4762842d07da2d3c5a98ffb0932125c9c387cf0f9a1f4481087b10f761c841ff93850002451428185090cae3b846e08ecf23c6057405a9389807219c28a2c53b0f16168c357914480031f4439087cf0f6200b48788ec5085a01e40008dc102ba02d4338538789064e162358d5a9ff710b497087b50f663d843e88ffaa70743fc7a15381a66a1c72707c28f1c1d4d8e2359362a6ff0fbc281846d0f154df625890b2a6f7021466b807d029237049bcc5211ef942ce22c90b2a6ef14542cc847d25d54dd61f88f551dc246346ad522788ea47ba205c4590815482e235920b240d02160b480851ab53af63d787b91e761c8c7a682b300b50d8e22f9226826704cc1b146899d7a0ffa042c0850d1230fa042c0cb03620214212802501323de476284271d9e4dce0268fba8d13032c0d88085085a30dc76240859c2e11840428c3f08c21a22964c475007602440c88f4d074e2d3c5a987d10e42016c9648058a6e31624241536f8852423a985c18908ea1614281930aa6db02d409e536b899613da9b4c46b240d4d9e23a80908d13022c8b780311cba3b143448e8f049a00ec02d871f0f624da41439366a6d3093401d805b0e3e1ec4393807f26cf335c9b2c461223d4d8e86a827ca383140c8e041cd839a0d029b0c0b5026942e61f9805121714d7e2668574a6bb1bcc7cc83b1073118be3178454a6b70a847c04c87991e321a9acc55b01f54d5e117861f10914d5607481aea6a7036c07b535180aa09523d5c7ab0d994d3e19b934d8d060bca9a5c26504454d261dd86f2a68f345c0a48d7ea68b11ac93dd27b00f94d0e08e8090a683485403f533f8a9e16bc99ec495080144c601d9130a6770a3c16353398b5e4602998d33102494cce1d783e481b303649995337867a19f4179533588e2453a3d0c7a10e554cce06b931d2663111404842cd851e0b32997c6db0c214cb643280229fbf0d0c7ef501b8772406a7e1c0271f854cae11f82aaa6174c2c2b253298e761fe2993c02722ea45fa992c1810282463c04a532382ca022a8e8c51b23a11b6636c8668a013146c0b39008a6430bb4110531f86b204d298ec0ad01ae049298dc15f24a54aa623a92a8a05f0fcc817531987924c0a98bc4bb0ac9433e23c90cea62b132c966515b8996148400b915aa6270134036531186be09ea824d0490a754c3e01f818501214c360878070a437486c02c504f801e413a985c7f90e760242984c27b003a04ea983c0ef00b94c162848181024d4c0e364837ea01b0f748065301830207043b0875f0ea23cec04a808f088a000c09252ff8172065c09b52fd82a2411a97dc2ed043d07de12c81f7043d3d8e7b18080a5f317342df8668a5ef0e2c110522b88ca48aa97ac44d0c1d00ae015840885cf0ca417352f3831226620c3c1871fad4bc62d78fb5027e4602977c35904fd4106292835d20814bb61fa80bb0a4604dc22a817f08c60242975c47124ed1f1630287c4a0c3117491d906108a94ba62e292e788c2183a8a7c0431e76) (q (ReplayFast.packedGroup 6 0x1dc0218a1f85b20b5c90a807c8fb71f6c31849e380524d2a3e3c7af07fd10ce2198b928eaf02d498f4443851e4bba219c7c7174a3b745938757149a11ac21987250f5e1f342218aad13c64acc56f49e388862ab44f182d102da167450f8b6107e2404425a909d0b79287e03e8147169a287c1fe84950db6152a50fc42d2126287a221c161016a146c2218adf1efa2ea42ce8f7f16c23b3c957919d143d110e22185931761110e241842520fa2d8403e92af2032287a219c7c7174a11ac79d8b0516c241f42198aad02c2146c7bd817f246e10bc5bd44338f8e2e945828b61096a115c79d846b0866287c01d91d508862b7c0c7816d17521454806c5990a9110ce5828b610f8e2e9403b82d905ae10cc5bd83ef00861c3a582cf390f8e2e9476e8b270eae293403b82d905aa0b5c1f6870f0076287c582813f20322ab40a0814715be2d3404f810707ba40340f2859902fe2ea4287812aa03304fc8cf4e8f816a04ec7bd83b5004e041c97f90dc960b01dc16c82d707da1c3c01d8a1f004e1f1c5d28b0523462ab2582cf390f8e2e9476e8b2705b20b544228123175205fc0c08adf013e05b4083859903cd1f1e3e38edd164e1d5c526807705b20b5416b90f116c20fb47478b0505162d3480c8f390e1e00e4021803b16f6287c0878437004e3e3403582c1013e4bbc56f8aad029e4c1280cc7c70eae29347478b0505162d344f182d10e4a01f492a813f155a3eee92d80b526360d64308860f21d2148c140867f1ebd3a3e3ab8a4d21e22d841f68edd164e01dc16c82d700663eec006870f0e3e1c943d7807d24aa04fc5568e8f016a287c21686709f7700e4021803b16f6287c1328f71886e3e32770c03325f53a3e0a48153029e2ab45a68adf016a0bb408392868f8f3b843928f711dba2c9c3ab8a4d08d601dc16c82d70892116422e8b61174a0fb4747870f16f600ec50f87c7086e2ea48f7909315bd3dc639687710c1e16bc7ac910116093d6616b82d3042d3b8e258840a9dc31d5c03f8a4c9dbb19045d84ed787da20aa767c58717611d5e0168ff71d9e2c9c16a82d3027e05a40ba815d02ee2b7c5a68aad174a0f1c98287570f460df43648bb09d9f2e4c767803b0d3e287a767c46b1dae287c04d80251d9e020a2bdc0310af53b5e235807705b20b5c0168ecf011615ec041845f16c202745d283ed085a2b7c38787cd240d3b3e16c813f02d205dc0ae8adf174a46dc5564ec582c24062747c04307de01dc16c82d72681385e16b82d304210de616a82d3029a0de26e0c5190b8d0de61e38378888701dc16c82d71e761c3c22180909ab700f49504c3f88ca10ac96d4b558a2a47225a8c51b02ce153a5a7c1591eb10d560cd8b4e84f70d5414f827a969f14840ac8136810b0d5413f4063804e3eea000ced7000230fc042909300c6000461f8e8f1ee23b142138dc11d9d02160318001187e3dc476284271d9e49247718b510e4a2d3c139808496a3356c70b80631ee23b140008c3f084e3b3c8f48ee10312492477192c9009a11ac2128b5516a23cec3f88095051e0a5474782730c4615a425d82c704fe09f47de83ab0026335e08c806e969f018c70b8b4f19ae10940008c3f00fa487c09f8edd1cbb043c9934dc1a4924e42031c0631c2e000461f90931b821f3c0008c3f1d1e18fc7718e5d0e4a423c76e92691dc211f48f48d5b1d9e11ac8a7508f9d1e356c6e087cf0c7e3b8c96f87bd0e66018c70b8001187e11ac9248ecf00864ddc84780910ab63b8272ecdc1169e335c31f8ee30e66000461f8e571cba3e046ad828f1e86466a6e0cdc11dba2d3c66b80631c2e1c9c3d891a51d1e395c72e92f1006e3b12978c001187e00a45a78cd716aa2d4403e83ff027e16bc22e8f8103f20a0411182270c2649041d9826904b2146c97f8320a34b018c70b8001212630fa6e0c001187e018c70b81071b823b147b8c001074a30fa6e0c001187e1c9c5a78cd7004e1ec403e925507fa04fc6e08067892a3dc2031c0631dba469403387cea34b018c76e9385240d019e5a78cd7029e43da031c001187e009c03187cf0e4e2d3c66b8001187e01f409f8141234a3702031c0631d1e019c7718469169e335c0008c3f16aa2d44241857f25920e941398ecf1d8a110497885fd0ba2356c02192670f7a1f04393873b00fa06d404840679ab611ac98b806709054c5e0008c3f1ab611745a78cd70f9e1f3479d901b1d8a10cc7678043232a4dd46e0501b8f62447a033cb4f00ce335a031c0630f9e406c96fc63f1dc6000461f848308ca466e9248ecea0372d3c66b863f1dc6019e96f8ec516aa2d442bf92f126e23b8423e851508ba2d545a8919a80c72d3c66b92df1d8a000461f8b5516a21c9c3d8807d1cae0ff41ff813f0282397424a85af1b823e040fc851b016a088c7bd80c900be019c031901aa5bf000421f8c3e969f2d3c0008441187d2d3e5a78001187e00947634b4f800230fc04c8e1701962d3c2c4858f1dc23b74828c45f20a12d3e0008c3f0196356c2358b4f1b82026470b818101363a3c96f93870f9a3cec3f88091012a00e402182951d9e3b8c8f4847b1dc210742879316a5bf000461f80cb25be026c7479393025e3b129c9c001187e109c767804d03aa4e4631f8ee2a5bf032c0008c3f004a04bc76284271d9e01347ae4b4f82ba2d3a964c001187e) (ReplayFast.packedGroup 6 0xa2c57e878f83f21714852426f85fa09cc3c7845d0252048c168860f220218442d785b70b821b3c4168a9915e6276433480bb009a009c0b083f30a36008c747826e905b0a2c416807e8f1f01cc3a98b7485fb04a417e83ed00ee0b6416b80430e1e1dac500845d05ae0b4c30791010b5e1e3c57a4a0185fa01cc5c249dd9f022bf2094c129161e277401d8a0100e62d0c0918a9f143b05848cf4a0981c206b24eec073168611741f6807705b20b5c38787251cae183c2e28ae8825301cc5a18123153e11744ee83ed00ee0b6416882d70c1e18442d7867f0b6e1b3c3348129140200ec3898a1f0e6a04fc976412984e604a459c8753809a3dc2094c3ed00ee0b6416b80430e1e1ebc1ff84270195048e03983ed00ee0b6416a82d7024604fc0a38b4302522d140c7850f02561d4c3aa87130e6e00ec500802722ce0a3c13e801d22fd04a60398123028e2d0c22e813f203e2872091c07307da01dc16c82d5143e01f401d87251e7221140948501024628245d1845d1716428c219863b175928260398a0f23d2285a091c2d905aa01f43928f3902521404091817f108a1cb43d1807707da287c01d8043143a01cc1698b3916ea28245bb845d0b32041c0b681e90a9a0f04362837c943b0b6416a8a23143a2a760c0807d1f9a048a50eca1d1599288e0a081471575287617e807305b20b5403e87251e722114091818115aa2b6c5638a0f88f20fcc8e149ff8c7610ca4fbc51b02b615324f8c3ad0555274e36d8b508c971b6c30942fd85ae01dc1f682d9008600343de87130e6a1c3c3e687af08e201cc17e864b084e48dc1fe92ab254e104a416c72d0ee23d623fec45d265d1956168821a8ca3140c2b246298c52159a221c7250fe2159a210c6230acd0be630d8f4c80e701cc22182f9086611dc1f6807705b20b5c087842116da010c3898a1f0e6a04fc0a9814f1eae024459d8acd163e05fc1ee809f03c910860878b271546009c03d82d1009a10dc10d88ec80e7110c013807b00ee194408780730362053c32a8b6111d901ce0878651164e0be42198421158e1104039863f1631108602684371f1a043c013806b00f60b448da809f043618fc54e421b809a10dc7c683f3021e009c05a815522ca086c063882705e62d3c21084cf032e03b2210c04d104e20b411b869b0841110e17c843308ee0fb403b8443141e274c328921f029e163c50487250e4e1cbc50f83f31e761f3c01c8483084a1ff450e850303121f2c4efc61b0129110e59382f9086611dc1f6807705b20b5c01d8ba50e26287c5518735027e054c05a809108862cea4e9c9ff13be2c9c50789f113ee19449bc8a09143a160428189d31402054c03e872b1ec214ec3648a2293a70fcc4e98aa1816a2d3c1ee815506b24d84140839704fe065c00c801305d2493a4ffc2f908660fb44ff8a0f05f218fc21949ff80ee0b6416b803b218a1c4c39a49df963e2e944ff48438b06498a3ffc0271eb91e46088925c86f30a241bc478f8516085a303c2a105950d5608480c685f32c9c1aa89df0ca20be49248aa085f30d5432889df00ee0be432a86068efb0fcc3fe465587da00e40268a1f029e2b1a328c46b07da01dc16c82d70086109c3878a1f0f5e1f341fe85310905181e4ef8027155a01ec08788ec85f3277c1aa846b155a18541f680770ca2192c32a8107169a4de424a82f90072010c031809f0efa1e3c395872f1ec21e442c085030a6e1f2c29c86410c0e054c421479183aa2dda3c7c02700de1df472b81d504da2bca3bec1d516310be623583ed00ee0b6432882fb05f2192c32a82d70e1e1c4c39287af0e6a10047a6809102fe4304280878f0c0e1e443ff877d0b6a395c14d49df86aa2e945938b7b13be27c25d2c46b07da01dc16c82d700761c3c50f87af0f9a2e925bdc35508d60fb403b82d905ae2dec3878a1f0f5e1f340a789f7174b4b8429892ae96f70d542358aad0072010c01d8a0913ee0fcc23d921f0ffa1c948f78a1c93bf2ab41f6807713be054c5bd8a1e93bf0d545568b7b26f20fb403b82d905ae1c3c4ef87cd14022d14216926896f700e4021803b03aa28224efc155016a11ac1f6807705b20b5c38987350122110e0bf931e86ab2c9c55683ed00ee0b6416b8aa3016a2dec09f8153029e2cec5668355169e2e2c23a89df141e00ec389873508863d324efc9df05a2009c083925f018e421493f82ed00c6091457a809f163e395c143872d0ee2385a5bdcaad07da01dc50f8039008607545b64b27829249547e68b04955b2ab45bd814f02a6052409f842507da01dc16c82d7174a2ea41fe84950a624aac3e7800d00862c9c01391aa9753109403b82d905ae1ebc3d9870f0fa2010c9348b27016a10dc59c8ac706aa2dda5d2caad16f6053c0a98149027e10945668aa31676041c01380b5169a031c24a82ed25222bd41438b1f17270a849774b7b829204fc21283ed00ee0b6416b8b7b0e1e1c9438e87af0f9a01fc1fe83ff0a624aac5518a0f016a19c402d803304162bd25bdc043007610d45044aad884a0fb403b8aad143e01f401d87250e4e283c79c87cf08d649a49038b05143a27dc9bc89f0955b2ab45b0c42516c2487c39387cf26d210dc5b64b61884a0fb4415807d092a1c9479c8b05164e2d3421b8ac6969b009c08383ea964f10dc5504b0585b20b548864aad87da))) (q (ReplayFast.packedGroup 6 0x414a10fc01d043d267e176899ea15b050c82350a58a124292854c5911e1142960a285388f4f038405c87a6a11f117c991424383fa090a12dc3cd0b160702114c25b0451409605c813ca03f03bc27d50198306143c2b2501786b2058c92d928b204a022a7d5c0b502ba03227bfc0b502be4a1a7bec51b027125a6281858512d12ac603c8ab09ee314849b64f5d875e0f827acc14d03813cde28d91ba9e4b164476ec3cb03813b5600891469b1700e4899904e991f01ec6478d8a9d9f4db40be4e8f82923d8c70bc509029214ea1cec3dd07392ec62268610975f38540a98e38975b14242818bf6975316042c68c66974b16042c68bae95570b3c55581ee97470f740004b8b87be09c41674b85981e16346044571981a18ec607456f8ade15c427c4b7b8b02163471f4b778d32108a5bac45d22592d860a78112968711243084b3b88de495a593c9d926e12bf62338ab18a1e1e2a555c0ef048a0172543c53b150314242818dd894db143c0c1812694d714ec29f844507f6120a52dc2e105ba04ea4f5c0e301c24a1a1bdcdf30292361a1bcc5890b263c92168c641000101ce168807314d62cec536828906f201fc39687a314b62a0422e89eb06f618424f5ca5b150229ac1448a7900fe1c9c3e787290f6601ec0ad851b26f22aac54380a313d6119c42c92e1255e115424a857f21392aae0ad919e94b729ac53c828900f6054c5938a5b02aa4de44718a870146140c2c08a5f969a1254938437985a201cc5358a5f06f22cec5364a9f8a364c6a547c0b502be00cc17680ce87031494894437b85120b5416986c507020dec0a383c9156129de14090fd04f9192e22e864a94cb10943be437985120de43d0807e93ab00cc17692b8905b00cc11342d180e629e40398b3b14da2a7c4f589d505b20b4416b83ed00ea10b454785af07fe460441687af027e05340a9814714ca1c3c52f8a8114b600cc01e851b016a3b1497f8a77033242e48544a8f80e62a3c8e38a80951f01cc54f89eb167629b43068a8f14be10b41f68b2702a6296c4158aab016a055424a8a650216405a547c6c500e60b54169814d00fa1cb454787a315f92cee03989d505a21ff45408b2714b62ce60af8fba964b1a1c1794b19893e153a074c69b01d20c82583c69924312bf61e5837c95eb0cdc9994af38e1e1c72574c5eb058d2aee22e86db02e63f9a556c3db059d2a7e0398a9f155a45045324aad80e627545568a6d05b20b4416b83ed00ea0a2c4168aab00fe16bc09f8147029a1c9497a8a5b14be1c3c01c8e8e955b1ff454fca9f155a01cc536807302a62aac33d8a64953f2ab454f8b430c1e16bc41685c515f92ab655d8aac95b74dfc3e64abb80e62aea56ac3ff1fca49a255dc3ed00ea09cc4eb8a5f029e487c50f872700721f3c53c89f91ee229da556c07315012a7e03983ed00ea112c54f8a81164e29b452d8153016a009c50f80390046054c0398aab03f22992555c07d0e5a1e8c16a82d3051620b41c085af15471b143064a9f80e611345408b272636296a54ec47124792a6623a91848d0b10ec3424a8b828a46da511c0792159285e7d8935c940311d497949f988ca49824f0c42d254519b619a866c93bb11c49b74775828a4c1239fc02724bd1c4e19b8faa81630b6405846a385b21cfa0fac2d703e907361d781cc83ef00a40fb466f88e2499a173c66f05cd19561c5924086530ca435142fd8a3a465a17dc03523a50bd61c8934e806300c4968412388662a2a039c1230ffa0bd417e812300e60fb403b82d905ae2c9450b803b0e1e1c9438e8e570caa2bf402d85c520ae091497b860c85eb048c15687fd05fa048c1b2807307da01dc17a82d905f60b5c50b803b0e1e1c9438e87af00fe19541ff805b0eea082c02d8655885a2e1217ec1230ffa0bf2268d16702573cdc09542fd8cf60bf40398b2509a219545ba804d249210cc57e8e57052a1c9479d916723c62e8a32ac07307da01dc16c82d7008611c438787130e4a0a3c72b89dc89a30bf40398b2502462aac96e835925de2bf4140828f0472395c3928f3b1e862dd492482ab0772057c9b042fd82461ff4091827313ae01cc17e8ad516ea195426849d7813e0f74167465585b20b540a08a9c89a310e402683f300e62784139812315560d649778027104e02d40af9361053e01bc070924e85fb048c03983ed008611c4389828f25de20c4555809f232a2b52137c70f0e3a016a091c65508ba4404091412987660aac12d90908247048c32a845d04de04a41f6807705b20b5c511807f0e5a1c943b8870f007627e488a8f58824719ec17e865508ba09bc094812307da01dc16c82d705a62804511807f0e5a1c943b887a30e1e00e454f8439004e209c268816d020e01bc8ac8245016a084454c44d187e60b444eb8a9502c202d42684a9f94460b541698b1915e63d642d786130d8a2df41e4837a94470a241458ae494030b54169814d00fa1cb43b887a306f22b941458f591daa0e0232ac26f0252048c03983ed00ee0b6416b8aab164a0a2403f872d0e4a1e8c3878379008600ec56a8b750caa285a4ffc4771f7127667f283fe8e2701dc16c82d70e261cd47a6426f825209bc4ec845d05fa440430785af13fe20b457a49ff88ba04a4091882d15322bcc583851b214627fa4ecc07307da01dc16c82d7142e00ec387872500fe) (q (ReplayFast.packedGroup 6 0x2974a0083fd0f6a1ee47b087231556500c2bf8d7f1c2e345a1aac5af223a0d549fd540d80fa1c9c3e7940d1842306460d940f8b1a4aaaa06c07d0e4e1f3c3958f610e521c843928f3b2262460c553824501de05fc16381e9051e15fc7dc92ab088a14ec73953ff9a6a34dc69e858d14d54fee1f6882b0b5e01ec0509407092a05ac9ff860c954f00ec94c805b051e09141634355954e4fec03d80a102d60f741cb85af280e297430686d10dae2a6c1058af306aa05245fc89f505424f548398085247e07fc9c8d1d30cd10d560b583dd072e318450d835495e700ec02d871f0f6250041fe4a9b95e616bc30683dd02d62a6c2358e73272239da54dc07328020ff43d894092756052454d4a5d82d60f741cb860d0caa052468a8a5d06a919560b583dd072e35f45428355854241cc13f8085003a004c0fe865506a9501638e8f4e95e7306c0a48be8954f01ec050816b0b5e4feca028477280e18345539155040e082c5798bfb1fdb00ec7f6805b092a4412579c3ed00ea05245798c62a2ab36940a48e7c954f01cc2d7860d08ee502c103820b27fe12541fe87af0f723cec391863b275a2fcc5539154a75b0fb403a814915e6315a7f6d3f901de0fb403a803b23063fb438f828f001a09fc13e80ab0caa4eb2a05c07308ee50041fe87b12812052431d8d9ca813306c57f93aaa80f2a8497786990d2a0b042fd54058b5e4bd498d9347a68e500ea01863b1ae5500e0a4863b1a1d500624a93ff82164fe60688655050200749fc53fd9a0a052469b53fb8b5e192a931c4770a1e063c9314af38076266402d811d15e54fe600980c8a7ef062459f51a780da469c03852418ba249029acc66f255a2cfc7a1822f10923e7c9ac53f5876218da986c44126194fce69a866f1cd54fc6238847d229d3e2e0878f8aa7cb4cdc06642a385464f929f7c15f1ef54fb634c86950bfd4fae00c90fca7d309cc3a953e7851e02529f2c2a506414f8e73b93e185420b229efd3691fc33f8490f53dd84e62ad455990fd021e0064025804904f60c8417483db069547460b391d0a7b73d0c30f866ea7b305340a78c38a6970b6c9a553d780fe1c9c3e787251e7611ac9cf8fd703724aaa9eac2a10c6d41e683c87cea7a7403c71953d181f61f844069356a0f31ec483c53cf88d61f3c3e687d10e4e3cec390807d1fae06cc8c153cd87960e0a9e5d3cb1e1210a462e53cb884e10b462a53c982a6051c6eb53c796de10a450853c59542376a9e1c19b213d4f0623a878aa77f0064009806aa77b067c2ba4f459e8a01f29ddc16d26ed486e01d921aa7731a5c3194aa1a636114c55042af8f9a1f4479d8721055d4ede2388e77201e39aa930c2ed24c14ed6133912ca767042427e93b18d5646829d7c01d275b004c06753ab8e3e1ccc15753a98b3a4d3a8a3d147101d0e5e16d82dd072d0b3603f872705994e9e085816d095a4a9c9bb5261a4c23b829d2c16d20fd4e8e05a92d2a2e710d48b953a1a6f2355a3d0c7a106fd4e7e03f906523054e7624a83ea811f0b3c1658245051e023a9cdc28f225744ac73a503b833605641ac903a9e8b11dc01d87250e523cec39080911e9a3d1402c41eba3421df2047c03b2262016c09f871d03d63cec0474aab827e2aaa9ccd12d1ab14e5e15082c6a72b0e0409e531388724c4a9c9d09317b94e4615082c7172609146ce8149226117262e4868304414e2e0bf81e89e8b035c1d382971e890b3601d871f0e66016c7dc82450599023e0bf808e8223044425984fe84b705040c1825a9eff0bb47bf5389802e4e229c3c58527154e162328fe28a2314242884f7d82b63df29bbc59d095a152a9bac10b0b3a05b42a581e925e70bd4068434b8d560d2a969c10b095a4bca813c14125a6409a9b7caf715f641aa286c6050a1a1e2a813c141204d4db6087899ea5ef043c97b5127848a43f2801c7cf0fa2400c893535d82da152a9a7c1730a954ade06d80f70faa4ada9a5c33706414d0616e82df05053d060148f40a64f1aac27e532385d2034298fc6ab0bfd0bc625982f101994c5e31685fa85d70bac06853058d361a5c2bb52fba0d6040c03852f7895a13fa979c16d01914bc6085816b05da0342976c80f0e3203da8e4c7e50e9a03da401c03d239116d63f088030b694b7e06d83a8a393472402d47d9a56e1f6440952d18d560c82964c0db0d49472692b84151ab6036c8e447c58c061f12074c261088241ac07492b98d2a13f2953d34d01a14a8e0bf8ec4a51703bc068526787da1eec32b878aa4cb4aec1415261803a4a1a7a4c499092e3d2292fc7e3098149761d886f2844b016402d80ef048a08928e9c4a323a5267e256899ea4830a3c319523da4ca1ed291bc4c70cd148660c1850f0acd485690292aea24f00f423287cf0f9a1f443d887bb0e424b841ff92db224e016a8f7c63f1bed474e05b82fca3931a947cf8812a3771a3c3498568a36f19d48dac249224946ae2c08c0aa34b0d341bf402f805e40128d1c0cf003a089a892c5a1224a175a8cfc8011012204a3ecc7d9101d3cae01484411e5502e605c8022a3370b8416d80cc8c4b18942b35197804e03fc05980c8a30b41ac87e42698dbe18da12cc26904b20c828bfc15f0275451e3f186a499af110466b512d83f23b82886c26d21fb11047c640ed81fe02cc07650dd830642b2829c02904d2) (ReplayFast.packedGroup 6 0x183469286c514d6163469543d384e6275c1e94199954629aa02ec19900ba032c4f78a03143301f439387cf140b4aac2c98000940704fc4ff8a03140a1d3c9ec49ff88d64f3c10a92ae93df27bc8c0807d0b5e1cac393860d0c1e3d843e786c508ba1dec6aa49ef94de29cc09f814f1aaa1d3e22e8921073b41e4307405da76a01ec0d880a100ba0e743a787fd18ae053c90f91810e5616bc7b092f50c1a4c6c3628bf318ba164470b474f87da1d3c8c0807d105644c42d78729092a09143068721059e460c1c9839125151d3e09f8141029e1ff4303cdd717122e1c7dd439d873a181c8c0807d0b5e1c9c32587cf26d24aac2c98c628c0f04fc0a0814f0c0e2fd450c8a1b1f75181e36d845d17623fba1cec07308d64f3c910839d25560ffc10a85af00fa44c432587270416502210ac1b5037706ec90d405d80ea181c5ee8d35042a04fc0af8179230201f46878d730b5e082c394872b0a1218343908f610e9e1b1402e88f1837214ea303c607042a1ff41038bdf230201f42c785af0e561c9c3068f610f9e1b14535460780f606c4050813f02f2460403e85af0e561c9c7b087cf0c1a1b141c986070d421dee2c78a6a842b1ff4103918100fa16bc39587270c1e18347b087cf24b61b14983820b27fd081e0a0814f1a222a145418fba83331e3c10a80cb00f6066468e80a11bd63004235839d07fe082c103813f22610e763d787b91e761c8c3bc42078b5e081c10592f511e218320ccc21501960e743bd8a03140a06641ff91810f6604fc3e88921187205249348bed26f230ea490c45d0c1e16dc2e0881c8333304c2d7820f04164bd4306860f0d8a117461c8199027e01f439587271ec21f3c53587b58b1a00020ccc10b140a280c4908f7b25fe1ed40cc8b8b1e5a4d34485492187da2fb49fc814922951ed65028a0308d64de47bd92ff187605fc0cc81cf24d23cb43e682c71e764f9a3bdc46b055a00ec3da83ff13c21ebc3dc8f3b0e463ee4048928d051e08ac1d380d7048a0cc41638ba30c7603dc3a1877b05351ed6039846b0f6a04fc03e91310e4e082c57593aa8f6b16bc30692f500e611ac9bd87b5040e082c478c99902fe3dec7f647b5807611ac5758e5927561c9c3d8807d24aa0ff46cc853115e63dea1cecbd71a5e0e745c587b5027e460403e85af041e082c394860d0e424d347a78921086a35423daca6f14e623c42d785b70b822c941ff87b30fa220743da48f18c1a183c9a6845d0f6b35543da87a9892a4b0a1cecd2f073a04fc0e381d902da460403e8d550b5e082c394872725ea1c843e78f4f24d2354484f8d56873b29bc539839d0b5e16dc2e083ff23021ecc3e8881d1aaa05243d4481d88ba41c430886cf0cd240c42528ff10a92118c2bf8482873b183c22e8d55073a1ed61f683fd10561ecc0a487d10f53342493493a0873b183c22e860d092a042c06893f90d0602d487486dc842b4ed410a4355a30611ac955809101de0cbe2bf938a842b0cbc1aa839d042a0ffc3d987d10f721c8c3d78f3b0f52301c9d687788f5311ac95587fd170a1de69468e0f1f71195601d928d08d6383c7a6439da3020e741e9ca6314c21ff45558d2525ea2ec40a485b70b821b448948d02873b1ff447883dd027e181c32a839906b21ea21aac07b01420d5410ac7fd04290e5e60c8af91b3a4eac9bc84751ce908561ff918107ba1ee439187af1e7608541ce8397048a4a347c84397858e4e5c147828d02920e5a1cec3dd02d61ee439187af1e762a843ab8a1502fe2a9a1cbcbf313fe376a146cc5713fe3c6210ac07302d60f741cb918107fe1ecc3e887af1e761edc3b892ab051a0e74163827d048a00740f8801321b208521cec57f08d60a3c14e829f1f7202540bf81e90212286c9828ba4851b1ecc3e892ab08d61ebc79d87b107da01d4156828d28121de40a4858d0a5a20743c586450c363ee44fe8aa117d10d568c0807b01420ffc3d987d106aa1ff447887b504be0b04122807b014205ac1ee839723020ffc3db877107a6021413e85eb003a07c4009821505c60e74063865527720422478ca7f1ae623a655081491a1d1ed603d80a107ba1ff40b593970caa184492d87a98f521a863508d7c8cab19545508a8d0c762a4a32ac6550f53052468b94031a29195632a86a18c7635fa1e9c07b0142501c9a38a5c86ab34d43fe93fd1a6e4de49348d38865f16bc1aa87b513de183432586c527a6082c2d9913100fa1c9c3e7832f181e3024a078c06865f0ab40b583dd11d2238447385f711e20cbc38586a10f520f4a9e9c07d0e4e1f3c9e98df127f737e4a078df2a7a705ac1ee940c93df0d544f787b495e74aac0bf921293df16bc32592f50c1a04fc98d89ef040e082c57993ad1fda3f067e08c08a75b11c4235847727a63892579c13f07ba181c57993ad18c205245fc53ad88ee4fec9d68bf2a7f72a6c0a491558c762fea54dc63b18c527be2d792f52636183409f837b1536502c8aa47b58f6a27bc10593fb17ba2f945e883dd0c0e18ec5f153fb8b5e1834362864b25ea4c6c9fd8d031a463494695807d0b1a1cac7b08e16a7f705ac98d930787da01f44158729092a1c8498393f893df346469a8d3d07ba0b2c150863b1a751ed62d792f50c962aac3da89ef17be2a840a48bce955734940a4931b1a051ed609f83dd0c1a1b1432592f52636))))) (q (q (q (ReplayFast.packedGroup 6 0x154c9bc8d0f0a12052498e80f70e86201c7c485130d4a08b459d884894e3299c0d8929100fe1ca43d983ff0cea1c8439287bb103a29a45388bdb08ca3f8c2c68be494e301fc39387cf24d2042c39487b307fe1c8439287bb252201cc03a8aa314e235b454489fc9007185c4014a7180fe1c9c3e792690e521ecc1ff872b1ec21c84392929100e601d49bc8a8514e229ac68b807500e64a4403f87250e521c843d983ff0e4e1f3c9348a8514e21eec39783ed0a122aac2328c3f1006185c3e54aab80fe1cac7b087270f9e1ca43d983ff150a35c4535c58d0d9229aa538c7bb1e72354453891f91a12356c61f865724ae499c401931d0b4218147a44aa380fe1ca43d983ff0b5e4a4424a816b25ea1834068838b233201fc39487b307fe16bc3069291092a4fe2542d291029214c49c28d0c94d32f7c6b584651e9e356c92b8331256d299e085807f0e521ecc1ff85af0e563d849488495103a10d45018a671aea35cc53480cb02a62a0e6bc8a6f8d9240a2534c16b25ea18344ad80d102920e2c8cc8d0e94cf4a4424a810b086a280c03f87270f9e20745338bdf24d22f82533d291092a042c21a8a0300fe1c9c3e78a6724d2403c6c0863b1b05299e6bd8467255e161c6bf4a038b364daa4fec465187e200c30b926693f7164c7f149db9a462f446908d2b08ca18ec40149218306343a415c05d103b01fc39487b326f60ffa3eac4691b011dee2d790868a2301fc39487b307fe1c9c3e787250f763cec94889ef2555121e79d87bb13dd0d46013809f274902c624387430e8a1e24058871b1f5e063428883512132126a3a7c07f27ae4b2a345c0d7074e3e5a1cbc1fd05050cbe24380d509361f5407b420f88d64aac197809080bb01741cb867b04e60a2c1f6868b041e0534415918100fa19d42d787250e561c9c3068f3b0f763d843e786c50ef6471c3a7477ba6d24e1c73a91e90882421c9f9474f9ce611ac9b8930f075239ec95691e91cd9083e145820f1be21d3c8c0807d0b5e1c9c30787cf08ba4fea3a7c28b06ca04fc0a38153041e37c45598ab51b0e37cc5378fe51241083e1398027013e083c989847108d639aa345ca6714d234d43458d19029a460403e85af0e561c9c306860f1ec21f3c3bd468b804e280a1cbc78f00ba0a2c3a7807b072e06c40a680a100fa1c9c3e791810b5e01cc156860f08ba1a2c9b48c1915f244c47a2824527c50e5e02e828b0e9e0e5c03991810b5e183c22e807d0e4e1a2c3e7881d18324aac2c68c20903b01f439382ad103a2be49d58f45276d207639387cf25564b2c2c68b0a8d1739cc2359408872f0a2c1b2813f028e054c0398a830b5e16dc2e083ff0f661ec43e8868b072e37c2345c46b28121a2c9d589fd13f62072345c68b13b62072541c07325ea1834307845d183639cc57f8d9f08d602d47bd90e9275605fc3d8921b07fa03bc24a8fa301a11dee22e86c50ef634da3a7c78f1a6a1d3c03e91810e561c9c2d78f610f9e183430786c508ba4ffa3a7ca6914ce04fc0a9874f1a6d14fe364853e94e700cc9d14a19827e4ce2103c0b5036b0554063406583fe03848f8405d80ba081c0da8064940b06049724607892a2d020dac607019606d409f8a18836b4f7c50281b500fa1ca439387b30f9e29bc9b88dbb1db2465453941b5a7be06c46478a6f0f5e1ecc79d87d126e24aac76c81b5167e29ce8f48ec894df02d401383ff07fa16bc24a860d019e032419d867b2699281622e860f0b5e0ffc3d987d11409181e139802707da181c09f882b230212542d7860d072a3e2a303c02707da29cc3fe86071056460403e84950b5e1ca430687b3150629ba303c141029e181a539c46b0ffa29cc8c0807d0b5e1c94393911d25ea1f3c9b492ab06f215fc2c9927723d23c3a539c141029e29ca541c0b507fe0ff42d7849525ea183409d838b019d29ce3fe846b14e61ebc3d98f3b0fa24aac2c981b5012a0a3c9778de294e70ffc1fe85af092a4bd4306931b14df043c9fc4a5d88823972032c20700ca01724f7d3db26b1256614f808487a7148498d406584e60194065846b041e0f4c8c0807d0b5e1c9c3e792ab0f6a471c70843d384e611ac107813f07a6256470843d3957a2afc3a7420f804e027c08382c900d20a3c01c8f4d0e661c9c3d8807d07fa04fc24a907e80cb09cc0138065225a275c6f88acf15a61ff471783d3041d238607f90c687a72b4c567813f02923eec6c8406584e644b44eb83d3230216bc30688e127ba0e4c03282ce91c3460413989d7225a4f74032820b11c10f4e13983d308d625664c68959051e4fac13e498d8e663cec3d887cd07fa14c495549599e9a242e01c90fc87a71ff413989d715b22b5c1e987fd04e6275c9cb8e390c7638ea1e9c3d507b6421487e420780ba0f4c10389ef0195083e03282cf14ba0b22032c3ed230220ac2d7820f0416125497a860d26360192103c27307da44b4103918100fa20ac2d7872b0e4e125432592f50c1a3d843e7931b0d8a4ffc107820b00ca0b3c1c8890a80cb25641ca838d131a0a0403292ba92b34fe40328958840f04fc3fe820687a70174013827307a634745398a6f1407027c0838069206e0b3a1e9ca83013e348c1e98a02950709cc01389d7059e0b245318a6114bb0f541ed90c701fe3fd2501c273230201f42d7872b0e4e3d843e7864b13ae) (ReplayFast.packedGroup 6 0x119c54490270282002c05780ad00fa1c9439587271e721fc455887630f9e29b480c85670d6a07049b883a10e021b8c215884f0fbe130a6e0c59f09ed36660b28d989b7701347e142df85be0b741404d9f82ea45da6ccc51b14b50e5613385c525b20e541104b758b822dd218ac30b062a0f9259dc75f037d0d7605a835d22fd2c1e78f85851e3515562648b06891301d4215803d08de0fbc7ee807f0e4a1ca439387bb0e421f3c61f8b3b00b2120c30b80db06621e2c07b84890aaa1d0c7c484c094270cd450946658f62199268bc63b1799344605a817c991f10ec2044c138c763bea5d4c63b19c516f622c83f102f21b6c25a90110b7a2e96228854e96e30bb4019803d1e9e016412280ef205a3b825a0c63b19f518960c18624961710a403f872724552c1e05d918a950f2a1c3944aff81760bf257ec03d084e1f3c3e687d10f621eec39083ff187e016c2d785d1048a17ea579c43b0bf92bae28b8dc095af18ec6544acf869a04f255fc495157b116421d917a95671ff47054aab8c76312a107c0b522fd059e28d8167041d2a9e0ae8f789547051c4d14a898a1e060c0a0807508e6409c03e800b0e4a1fc457e86190acd2a1e3d98400950b163c2c08ca4943305e48ce44458f621112509c0db0f2d278e22e91bc93b72c949a6860c8db33f844fc46d38da61b621bcc58f06f1269e2c88f1692b7197c7c948f1894a02dc064466585da1992420cfc1029e05045fa482b88ba410a332c0330cc920860b586db26ed1d26869813a84c711dc90d425784c6095c1904745853e4c42345c18110824b92332c3ff07fa16bc24a91a28bc73b5433845a38a1214f2267c63b000111161ff85af0c190efe2c9835588ca491a181d24f047a0c82166c45d0c1a2ec450c854c851b1194957822588ca01d43e787cd0fa21c9c3d88721107e400c1ff83fd24ce19d424b87c4841f0d6498441cb80761ebc3dc87b31e761c8c3e8835481b3052442240b1a11a29da046c2e325750176046805d13c50236112805d00f620ac04680a1016203646038c57029e01fc94891810e4a1cac79d87bb1ec216bc30689130d8a10d49c38c4d0cde4ab459f93d11e850366058807f0e521ecc1ff85af0e424a34122872b1ec21c9479d939f0ef2183448982c9088a11c43628435051e38947819299029e23c2058c073055a144405885a3180a4f7c62740b1a7ae0c0a046c82b044a01741079291011a315c24a807f0e4a1ca479d87bb0f660ffc2d780b1189a19bc9568b3f0b42037c0bf860d18ae042c24a84bb18ba284c03986c501b2032c2898c591e92166c356915709f103660b583dd25ea07a4860857f1d1e2fca058c07f0e521ecc1ff85af021610d45358c5918ba160c28980cb02d6244c97a89a712b607440a490c117e5023603f87290f660ffc2d7808d0c19023e198803b1f720244115868a811b4e7c077929100fe1c9479d87290e421ecc1ff85af0e8a032c33a928d06621eec79c8727007606c403983ed00ea0ab4046808f01b211c44ee866f1e86024c06d85a1045e081407b80b10e1d036603f87250f76023c394939f0e424a341988f391e7606c403982ad1e063c240a985131e0a4de46e780d901ee1d0c3a48821039611dc32341cb80763ee4048822b074e1e22047c6910cde2dc2046c6c5273e03bc948807f0e4a3cec39487210f660ffc2d78745251a091458384950e563d8421a8a6b22e618042fe8fb10d4e1aac2f186dd13b6199435d813f02aa023c2bf81cb03b2076c54388fb059a0234146408fa52212549cf80ef09ee133c19083d9011e071c14f83be8e8b4a34122816b07ba0b1c553828f02fe3ee47a181e908ee11d42cd8f0522e63c72107c1b110560894039805d055a1444181820f00fe1ca43d983ff252212542358fe30e4e1f3c3958f61021619345358745186929ae21a8a028e8b3154627815314d519365d48c5f0b0e318a24dc01d00264aec0e980ce841f01fc39487b307fe16bc948849508d63f8c2bf87270f9e1c9479d872d0ee206c40b583dd0c1a1b1408580d1041e07a4171800502fe025414782c7048a08448818c1b0a624f4a181d29100fe1ca43d983ff0cea1c843928f3b08d63f8c1f68075273e4a343a78fb906620c0c32680f70e921d144108faf0936163429586450c361e2a538c0010b26161c709422580ba278c11249d784e6275a4f1c07f25221ca424a87b307fe16bc5388273004e110408790fd0c02005c00c80cd13c64cda538d291092a01fc39487b307fe16bc139860d004e043c87e8017019a0e540644a698b0e3f8a533c51502da40324edd103254d144e0a98f6314dd089602e881d00f601fc948872d0e5212543d187210f660ffc28980a114ce276c5ee8d691a4635cc01e8f4f029e16bc1228a690196183416786c507820e0c95882e3044a34d2534c60d11c60e4c16749dba52201fc39487b307fe19d439387210e4a1eec534807f0e4e1f3c93487290f660ffc2d7872b1ec2276c2c7814f0331276e03f87290f660ffc39087250f76276c9484a6997be35ac9158a6894cf01ec05085a3886a244a289c05d252201fc39487b307fe19d439087250f763ce440e807307da01d40d88a6714e22f7453e8d691ae600f47a7849700b20cc42898d7508da4dfc92b92db0b46036c11680f70e86201c38d850d1091144e198803d0362)) (q (ReplayFast.packedGroup 6 0x1ec492a83fd273a36ca988d2e51d36109c03d8d4d087a06c45978b2b00a64b2c03e80a3027e4c1c7598225844a49a2983c10b20064eec2ce8f8303ce0e4419b83af07c54b966a6807b087a042c01a84b107d636cc0c78b3f0e661c9c92a807d1d66051c9dd86db000110f66a680431c120294909842708563a6c618843f021e10f475984bb26154b3e2cd852127854b0e01e91f8a56f0f5c83549df9e76119c28189df1a9915a621685691861405e80b80008ad3109c9534487890e1c92285c7930f1615a43f2850b09854ac62558b548d0b1134342413d8506007409e468587e2411434252a7a3d23a92923d255245705249674e519ca200bc664521d86724d324d5c361050525fe4d5897f0ab2261a4d5c55b0aba26aa909d371241e4632137c3ef007a10ac13751dd82e2029a8a7c4950a6d1aa61268f4e896b115c25a41118d520442178c03305e12dee256937484870a9c121421b8b1e2dea0dac1b504353b062cc8ec0a27f02d48ee45558a461552076c04901d9024e2388092a19701e486550d58db248aa743c0331d0d428e392807ca0371ccc76fc7271cad3b667d4807c93bf06244ef8b44940710bc08584b11405137e26f857c9d9700d408584b107d53b0628a92449d17161c0004e5b9e761eec9ac4e138302334a6dec52102fe04da6abc4371f85334e235803b24264aba61dc09d16eb05a486b4b4b8ab6047a5a4c6370c620a3c2e8913e968f16bc1229172968b11d403b8f3b0f16001c8c6456588ce1cdc79d87f50f9a159495584bb084a1072585c1a306be3dc2192d3791b69047e08f8325074a3b02192c32519a649dc76f811f01964924765842700ba0b447454a7184ca1d4a288c4270a210c960658325023e1a7c31f8e8a931b1f3c85187cc864b3b7c08f802508c20c940658d5708d62634760811f24923b2c5859247036229c2585c0cb084e11ac3e787cd0f62453c1ff85af223926361d2811e864b0c947094769849a016a08fc11f1aad169e2db8b748af70ffc3f6853a84071ed424141f5a0222c2a08fd0d51b7a02840d880cb19a630ec01d846b00ee2d145a4921d0af61f3c3e687d10e4e3cec390807f00fa3ee4048805b00b20e9c11580d706621d9c3b4875b032a047492a811f1db207d41f683ef1d823f3c76541f5845600343c582030b4e07d22bdc00121aa30ec2bd921d019636f466992ab01422634235813f03ae01f48988725048a3cec99d8fb8931b163476c8c3b243a032c4c68b4b168e4aac2bf914c9b7b15ec86a809d1c2630ec90e80cb005a3fdc0ae91451b7a484476c457ba1aa028c72d857b1d81396e86a80a71d16028c61d898d0076032c21692a71cb6093402d901b0e3d4a9e0b4916ea51705c481a521b849a4a3286acc3b21aa355c4c6c03b019611ac2268b451692117423084591db2334c760842d24424b2c03e9255027e36f47bd817f131a024286acc3b24363a2c8788ec10196487493b8edf0c1e18442d783ff0f5e1ee479d872325163b2c01e846500b6091416490d51aad4a2e7fe847b0bbe0a9491f8630a4ef133c06551078e421ecc883928ca43b032c21690f11d81486e16880ca8f5b1eb400791b8a3f31194215921ca3e310a49c047c587de10a41fe83ff1ea6195c24b84990f8a1f2a8f5c3cd0001472e2149334a37b07542ef8ffd009e0b0498f82a28943128420251a3869a415a8cfc1f90161467623b91eaa1c312b42a4422588520892800c46b26f22d1c8ce90011d82086c87087b5248d46765a6849526f22d1c3e787b120023b044e5821b1d95438676593791c19272e21383fc9377004487049b9937226ec38389ca93731be438089b8a3333f14956518b9b523a5c0c78d40a2ff0ecc14049d18e1627424e1c6fb0e021be44e149d18e0e27428b1c2bf067e458a543ca870101444e8898400a2fb016c0479182933b162c37088ff133a25022a4c51b02c215228bdcb610fde1cbc90f435d8a4a0d728a5cf8302da400c17a9376a29312548a450d9a652158a2a6cbb10a99422e29083f32115434e01690c782d23fda851c7511e761a2a843c3ed00ea142484350998e661ef49ed44b5896a299a843c78b20ff1c9492a5079810e004c53b504383022cfa7bcc1691ef110f6258843d09f600ac2f980709ef302647bc50378d2216848cf502da05a0a241438e52a05b3a0c1458e44939b2d0c31b49bda05a40dc4de87011399265e1428996a06f1bfc38689c4a05b1c2c38486fb1381089e01982ed044d40a61a391a09ed300a48be806e8af73da42bd8169014d409e0a38289010106ee2359345279e06ec955501188561194910490d80764d9a484c90d056a2422806c3b107561b0a801c16d021645827fac751024906d601382db05c2041c0da4fb385b60b847d94fef88d63ee27f6c2670b8a08827f0c4351fc13f9636d934e9fc3177c2ff4fc188ba48ea7cbc44109ed3e4e22d8f7495e7170c5794f9188b2170c3054c9b8b8a326a3a7c42d0e9d221e1e388869f1709cc87e4f63804e09cc0374f45884e01723bcc07b08d6014c21580a1279e1de4241821500f900c6258803094b7116c17d431386220c4c16e82e1026a434c52d4e8fa3961c9273dc17f1ee11de623587250e523cec39087789cb310b402e4e0f8e4e1ec4391883e941710b45054ab18d8a14ea427c45d21451ad628781830b12) (q (ReplayFast.packedGroup 6 0x12b42d7824521e6390a112c0cb08522c4c5878e890cae32ec112842908ca047c9bc8da724aa052440147b58c2e4b6a32bc0cb1d1206c432b87b51f2f1194214803d06aa47e43e787cd0fa21ec43dd872107fa495c02d849701b60cc44ffd1c90981195e0d88465085200f41f78b13161e49a42c087cf0f9a1f448fc87b10f761c8407783fd07fe4b6c92b805b092a126424b85a1097e08b4198802d01ee0fac3a18da7100e1c6c03c850d0bad18960658465184610a401e8b13161e37ec4ff8e89202227e42c78cbb0f9e1f343e891f9005a40843d887bb0fe21c8407780f107fa0ffc96d92570cae016c24a8499092e16847d58da700f20514933853b0d5e40dc3128f4893ff308c6fd80cb0852451465d90d50e4e01f44ff8d3e8b9b1f6c91f45bfa0ae07e430786110b9a16fc05886bb206219a429184549693010c2388b489ef3004c8394eb99f7a4eca75bc109264d3ace0c4919c9d5b03bc27e4ea588d61ebc3d98f3b0f761f4459f92ad0ab6120a74dcf3b0e42023c02d4e5d9f3218ca728c2a104fd3826118802292130ab4186831b07c209dc4844db3827e3fda6a9c1531f91353611982aa9993163c8fe92068357165c28a84cb0efa427c966804f035530c60088017075641ac0374b2f822a12b40b6900309fe3974136933694ef1b0453b4b2b881e314a535c18f1331181e9748df88ad30fc46a98454887b3ab4060c607084a10f40608eb70ad23e5a303c6071d59277e235898d26d1181e3038e9b186e10f2303cd4d087a030475b860720a23aca303c9df0c0e38224efc46b087a030475b858f26d21f3c3e687511e761a2c6d98521244605fc6698b3f254e30c2303d0d30879177626584790216166c8e9843523c629ac86784fd0966177435586692342147c9de443d81823adc5978b2b199243c474d8ead0ad2181c759843d1ca23a948f48c3113be01f2728ccc90c0e3acc21e80c11d6e3ab48788e9b0ad21b6470493791b662cc46a648039dae460484387250e521eec390880325b52cc692a89239dae460439384871245277e6a693df2595181e22e89df0c0e3a924efcead1992030475b84ad14ce38248788e9b1a9a46546d98ec50a9205fc2bf8927967e483c1aa49238f9e0d52303c3f301823adc23c91c28acb11e4817445b895a299a21ec0c11d6e053c704814926f236ca17dd0f90cdd030621e8ea516623acc75685811a9a159417d8db3031e03046188cd31ca103062b280c11c1210f4752809921550bee05a80c11c1215940b4802d1a9a2cc47598ead0b02119c21e8ea508b6113486f8c3100760bec74d92af085a1f3c3e887b12459116e2b280c11c1235345988eb31d5a160421e8ea5218205fc22d90df1862334c17d8e9a88b7030470490c102fe15946a68b311d663ab42c0843d1d4a116c74d8cd3036a30c22b2ccc916623acc30381491b6610f47528153000204fc6a68ead0b02119c281875726360d64977817f08a20a0414780190aca0252303d1ff0c0e3ab40608e0916623acc2c084670a06248c6d980b500fa1cac7b08539092a2d3461892af0c723a6a491cd4d16623acc422907e8c0f35340608e0902aa36cc42290a2818335345988eb31d5a1604233843d1d4a154c0d881890b3e3de46d98607199202940a7934523fe23fc4778c31240e057c0968027009a109400083e7124e01ac49783670182248a303cb311d663ab42c08d4d0aa606c42cf8f791b66181c0a890168c0f2cc47598ead0b0235342a981b10b3e3de46d9815d005a02d447780a713be181c08949df9a9a06247568b311d6616042338503087a3a943f38f3b0fe2277c04a85671d720a3c36f847b0c6d3de60c481b10aa6046c0a28845034e1d7c3f388ff12a607049c380a502ea26041b780009ca3296c74d4b31887a3a948a28b311c1239440519295020e013421c806f104e09b441093a69ca305b49834b3196623ab2478c14111e12cc65988eb9087a3a94728842520fa3a6c21692491861394621e8ea51ca2119c2c48f791b664dc43e687f1203212ec3e887210f9e1ec4393843d1d4a2cc475c847b2566332401681772492177c618938908452cc65988db31d5a3de62c4843d1d4a3de450e8c309ef33b147e78e9b02fe3ab46698d4c9ca33f3c74d4b319d5a2cc4544c589151123c64228725256510f621e8cc911e230dc74d48f19d5a3944759842711e23ae493487cd1a9a1eec79d80771e8619bc313937e9ca310f4598d14519912cb60bb8ff691e323c43e787bd0e663ab47288c31165a38249fb8d4c965b1ef421e8cc908da2cb45988f790132437c6a68e9b0892010c21384150ffe4c342e887db009241aa728c46d0856495c241855b121a3532478c43d199200b423683ef0f6223c421292e51d364c4470481691d5a353403b804321ae026461892e102160ffc24a85af07d603246d980ab031e00344cc8205048a3942988d311088223c2988c8f1084a30c401e8ead24263532972c43b11e310f466488f11f2f00c474d48f18f6223c46a68043087a3324756842724262dd470448f19a9a3ab4021843d199200b42068553084e484c70481690216026461892e1092a0fac0648db3016e02cc0c784d319a615fc27b443d9d5a01ec2068553087a042c9728e9b084e4c44618802726263acc256816d0b3a465c47884d31f2d4c4e93487cf0e4e) (ReplayFast.packedGroup 6 0x1b0c8184061846a0e440f0833b00c21ff45d88b43070a137c1f48aa7857e09fa4a8c521041d0186278833b03c208d49f68951046a0e441ea934b1406018405e85fe8b330eb416183e8817b02f4061c235070a09fa05ec23507221a5405e8a0301860cec1d68599249d280e22586108d7b1af47ad44df875e0ec426f496d841e0d74894496b83fa0a0211bc601046e17e22a5c235071e0e44062854a92a70eb41f4495192760fa226fc4df0b3d24ee1d68084839706ec0e54939819630cc2158eba91d71184305484788922e923cbc1fb0cd10cce3cb83331c3a050c6e347979d7e36d40a28e0a866705440a58d8c837704fc19981ba8e932fd45e3814718711b36224844d0af11a1e648811e8b5716ac21a85e68b330eb411e934a8acb0a741cb45339ace017463f452f828a342228cd04b019512367968600846b08d434386830c1908d60858341075a08d419d902b05e504d63a4813480c308ec1208060866714d42998938846b0eac0858340844b089411a896b0ac225c211ac55d0ab625b2112c95312a215644aa42038d76490a0e5c1bb11de14bc47541bb91e624ec298893e81070ccc3cb40638c3e4492030c0c316a500c611a8e0880573ae40158cbb006237ec0e58b74805700ac030811f00c63a240658581184610b423380311bf64abc7f1810b0f9e1f4439387b124aa0ff46d3849507d600cc72191071a7d018e69f802b044a3a142b280ca80c300ac0308e83006237ec58a8b11044a17747424061819601842358d3e80c300ac61180311bf64de46d384b51d12072c7c98cbb24aa1c9c3e78a0304063a12015c3a50196020c65d8e83006237ec0158d3f23d23a1421393790a32369c744805f82922cc2015c02b006237ec0e581150e2d00ae22081cb005600c40318dfa805700ac93b8e8c805734fc0268e8500c2017c024800f023e2c54588802b1d06123406581bb1d4a0ff41ff84950b5e13ec83585ed223a1f6a246c02b1d06047c25d80cb1a7e0134742800f03764ab43df8b2d0fa249a4744402b80c20124026800f0056134c246840588b21012015c4b100c2017c01585f309f5020e0188dfb004a072c0b48082837700c46fd81cb084a109c9b98e848063072c2cc8e8303763a1411280311d12211c65d845f0d99211e69f85991d0606ec742822500622cbc74446cd804a021a2ccc43b006241f474441bb80623a240dd8fcf1d0506ee0dd8c23086e16620ddc1cb00623a24065842d03763dbc65d4599839636ea1b1c181108a2cea018c0cb1a7e072c1b18e83006210949b489df0f9e369c3938aa7243e32ea018c3631d06166461180350d9a00c465d46cda02246e4742459986c63a0c01a81cb021e01c44dd827504da12c49be8b250199145e83591a686c711ac28b8e8506c627e228bc46b0b1e072c1b192af26d2308c2128dba86c7072c3e787cd0e4e1d4479d921f0d1632ec6d3802d02ba020a0e5c36303963a1421b81cb0a2e3a120e5c3631d1632ec0658d3f013237ec0e58e890b323a0c21389f90086277c3e692131b4e3cec08f815d016a36f459f451786c63a2c65d8d3f013237ec065802503963a2402681d51d1a3b04037826d04ea47a408f84210a2e1b32210c1890a0611ac2c787330fe6108404a46cd86c63a2c65d80991bf634fc0c481cb1d12140c065846b00ee163c01285991d060fb45898b0f204249b429c853b0c0a180c30d84950932125c3d280951f56211c39b8da70d9a1fd4931451786c63a2c65d80991bf600940e58e89027e051428b91589d83043c1b14e8b81960d8c7458e85009a47942678e8c9d1734fc06585991d06109c74587250e521c9c3dd87b30f9e42641fe83ff06aa3cec9ac4e8b8b323a0c0e58e89084e01ec05286d906c6495403e8da7027e40045a68ea523c116661d283628a2f02d46d3436386c6028a101c42b04050d8e86980a68397072c7418599239a32ea0e5c599197641440e58d3f023e2cb406541cb8196166465d8c23202e37ec69f859d03963b041b18fc9023d072e80b8dfb0b3a308c2cc8cbb1a7e05c41128e85019610b4745849525c21ecc0e587d1039e4abc4178516a02f06c405345998b3201ec0514b2fa32a2cba2ccc59901953ae68788e829d1711a423284671d1a3a1408f83f31f81166603d80a5212e3a0c69f845d165a116c08f45199d064de42cc8518965f28746d3462589961df4312909e965b15942208e85084e010c9098b2f1bf515962b28c23009a3ae401387ff165a02922b2c45d1d16159408f4e8b807610b49098dfb0b3a405c24a92e10f661f4474592aaa02f10b401d92131bf611749148fc99b4e063c7458cd29d7310d4597c59d165d146606584270196369c75c84951dae052428c4eb9820e369c75c8e8902922cc469f4eb982da4fe49ae465782fe4302312c19f1d7113e68ae918c8377032c3128e891a7e06ec0bf818109f118969ef8d3e8a3312b474444f99d8a369a112c62501961194611842909f2120c11286571976032c82885179d16047a27ccc230c4a089432b8cbb01961194214803d162a2c443e787cd0fa21ec43dd872107fa0ffc96d925700b2167424a85af0ba212ec077924509f2146428b86a7230d195e1128657085208940b680cb08ca120c2bf8b151622200e22e914c8caf10a401e87cf0fa21c9c3d8872107fe016c41f816d0216)))) (q (q (ReplayFast.packedGroup 6 0x1654128886b265a1a3426d883b10c61c649a945f1848a17d411a822713d5165642883f507e6215c128822310d61a3441d87190ff64d4c07b859510c6034c2a984d28447008400a85f104451e5e3bf844110bd1dfe00a801b221d1b4e1fb83f107ea2d9c5b586d28c8f0a24872807e85c300240028f391e760b82115c615007a10a45908b1f04561ccc39a87b10e421efc1ff805b0cde204c403881b0c8d08ae01e84291e862cfc1d3877f0e3a016c11580588eff3d0c59f83a708521eec4ee866f01be08bc14d877f10161d9c3cb928d0e3e1ec442483fe8f2f204c19887969fa73cec84a484f8a36213a7e7c17f1b7514fe2c6853e9f9316742a34f9b88da010c0c480911f2746b48234f6f82a229ba56ac42d15a90b860c0933081770b8405d92f8832f065c81249b18a06160c88849ad936226bc37d89ac93d70004144843c93631bfc38489b08fc733ec64a8145195115162a290f48a831adc1c985408173012405c47a1a43e0a243d043a381ae0e8c3c444c5875a0afc1f44063845e018a13bc2bf04ed08a64f58228876b04b41da8b30860b1a4c18287e309893dae2c185811bb93d76835844124fd0e5e1cb83209eaf03b48c24f4b83ba3d2a194c83306513cf600f8015018d3b4e7ec8f5c847f18c411f86369d130a2c03f49f58a0611ac03b858f084249b430d8619012a4ca42b349f389fe13dc35392369203164429f44b7894a12dc81948fd8e624a32121c24319ad23ee193911a90831a6c95c479787fe429c8c142f385e62fca2dec5c513a90bce09f82f3152a21040a68bed00f602844fa89f30db616f45f78797095a11745e78a9513ea27cc2a784530a2a069c5fb818911fa23ec1fd8e8912011e5e21286db179e11ac935914100fe01745f4828717d5173e17693af044d129e36886d70816173c2538797044d0bce1798bf502a62fb409f8f3d1da616345fd4f3d9e7a2fa41438beb17f618ec5fc90f1201e2fbc7a28bf09e7b2fec32093b517d53b4e5e7846b13ea27cc03f8fe30e4e10943e78bfb0c8218ec5f58bf907ba43c45f7835517e2042c7fe90db237a4e3c0f282a526a90bce5fd82f30c822faa179c45d027e042c80193bb104212b422d868322060bcc7f48b7a9d8312a49d440c18c76030258ac49516293af634d869908352bae57591c49d733cf47ab46258b3a14543124e8d861a0c240d64e8b8c121152744c4510b4d3a167218a02843308640664a619406112c1fb802107ea298c530860f0b8242343344e838e062292721c6d10dae40c2704c42d13fa447a640c24d190137ee232842b240d15ee308860f0d8a16bc2bd4deb8b16498a6dec22f0c5621226ddc1590ead369e2358091241e4da232ac7b90e461ebc79d86549b27408491a853a9b23047c6c7c47d266a1eba6c4c2871fc5361e0b0851b1d8a44fc0d642698ace0a3c1344b1982d240d255ac42b213527f601d846b085a3af24a9c42d24d21eec4fe466781621842249c15d22ed0e6e230845484ef0cfc11982768257063c954850f02550e667fa873286f7109c3d787b325d61f442bf83548277039407640b785120a1c6c385c3055a36242e28deb1be202dc09d813f156a0b7c2e085b70cd20d6c368827f07360e6419b8952827716bc8c0842d084e2ff46f7924923dd02de16f85af02760dec05b9181085a2ff209dc3590a4602ec140813b003204fc24940b78b5e02dc1bd91810926109c0268dee86f7199c32e8ab5027e0dec22e86db20e22c62249c07d23021ca421284270f6637bc20084c9083a125422884929b1317146f64d878c1a36241438289238e361c6fc86d70d8a37cc55a82df1b1a2a541bd8509222216346f84d8d86b20a040ff896c9b130a1c14491c713aa361e6f5860d105b07e441690570d763e8a69fc42d0076441c39a929e9a1308e41554d03a1924a322f2c0510bca107a65dc63f224a30fa54aca951b21323e8f8928c952b2a546478d88990300ec94687311ead08ae06b822b17cf0cc48414a97807a4e0402d4a95952a2a5c6c88d3f17ce342465d8c811a06451403b846b0076364c87884611b1a4404307861107da10b46c385af016227841ff81f10f5e1ee43d98f3b0e1e1c8c3e88091253e03749469269074e0cc41238f6a9977364469f8cbb17cd34fe139869f190243c46c6805d084e1d4c6c74d099976367c6404cbba1e239646c64c8f8c8236522b4c459006a15a4647471b8da219a2371c07727811ace42586b30e36180c3714c9187560e241f24c2387761adc91f8f771f821b722a0c54121e92e961f29333075604e25a9c033266d2cee1dc90e695eb424499b40eb871e2bd2072c0eb01c903e606d848509863e6c07c4b31871a3b4a597cfb10c21153636d854c965b2cb4025804925f52cb6035806d04c2040a58ac5af161d2c4e214805c962310a496d4ad98312237a4e3cf3b23a924fe2818581222124f679e890c92771b1481148398282060446f41cb8076072a37bc9c313a2271a2a5c83900fd0cee2c28650846b01fc8328f5083973cec94f40c5874e035c3c440c38076278205ec58d0b22386a030c33b046a018405e893b03ba0c641f440bd80c20b0c06140618a96018405e8235071e0e4408580c503962c4434b8ad9174e2e242c9893d127e1bdc4a04b11846a24ee1c2896b12764d2a2a5c0610a952c3e7e9840089bf) (q (ReplayFast.packedGroup 6 0x1eec9ed43b7a0ca3d3a1bdc8690c3a21ba069c0d31b3e2e745d0844b07ee0084227860f0c2219fc831908d0db90cd68df889a81a700bc1f8801507e6034c21e8ff70d3e0cd47768e231896359c215914502ba3bec9088dcc866b034c21e869f07e60cd41bd8d71076e1ecc3e889f9228a35fa1bdc0d3087a1a7c19a83f3279611ac1bd8c55076e1ebc3dc87b31e761c8c3e88fd7230606e4957437b81a610f434f8335076e0fcc9e580432426114c22787af0f721ecc1bd8f3b0e461f446338b3f06aa06e46ad43b781a610f434f83f32796112c88f433587e64f2c017844b14c2447c01783f31c5a114c2278ea506f638fa173c02f07e20fcc71684271c45034e31f80d304470b7c1114237a66a1f32111c44b00420fd410cc60f0c2242347df40f59f7e1b3c30840d3889e088a017c44b07e6034c07a8219046e10f4173802f066a02645488a9317ca4ba47428d3d00020934142911520790cd607a821901a60fcc173802f18fd0b9e9e5809919ea109c676402f846e086407a80d30896113c1f983b7005e0b9c52a8a5919da028c680833507fe0ff42d78495266a2d2430587cd0d6e0d54818857f0cee430a173c02f046e10f410c80f5089616fc70482e68b7f16fc07a80d3013200bc1db8237087a112c7048c688b7f03d4225844f266a1ebc88f402f876e08dc21e821901ea034c22783f31e1233d4790809918ba00bc73c824d191d00be07a80d3043233d404c8c5d07e63c249c187330e6a1ec439083ff251a16bc1228219005e33d21dbc077046e10f407a80d308960fcc23b83b700a6320486280a30e661cd439d87b10e421efc31f8b9f1e122e6c73c87c525163c6a1dbc237087a0864069863f18ba026467a4237843203d4069844b07e6027404f8cf5279631fc19a911e843303d406983f30432027c9e5805c843308dc0108219076e04fc2df43b7846e086401083b70b7f01f42cacfd30e490ede2ca85bf01962e745d083b7002a007c96991651e3640c40a4835d1bb916fe2ca8015003e054c9698f1a8b2b0edc10c843d046e03d400a801f09ae15bc09f90b48adf109c1fe92910f5e0ac494144d7884e248c03e43b780f64a94069421980f6034c0518115043201ec06983b70145086603d823701a6028c1f9843d01ea39c400a84d7084a006c08a806f04ea091472b872d0ee21c941438b8316fe112c00f8219161e16bc44484b3206215bc8ac8e430c2515be0698453089e0fcc09f81c702aa37544228f1303b215d41f98b8316fe034c229844f027e071c0aa8dd5108a3c4c26685790dd241aa299c1d909fd086600a801f092a0fec10c44d787e610f407a80d31ce20a1c5c18b7f00f6028c22580150036007c8af92910b5e12543058e43020e43f490e80cc846f0fcc6b884d7087a08dc07a844b1af234f4213828705e1135e03d80f501a60fc41f984d689c319d412487bb197508de07a807b01a60fc41f9823709af027c9e58532846f01ec11b80d285e344548af42378cf6028a07ac2f101ea034c0518237022a0ede00d8f2a85e308dc2258b18846f03d421e83f307e23bb477a80d3004239a411b8ce30132359c625804308561da47e9871c846f0fc473480f5087a0fcc7768b671dea114c22580150036113c55a8e5718961c9479d8d671e862cfc426828f02fe3c0480e82f1084a045403782750c6a18dc2f685eb1f320edc11b859b26bd0bc6227933481eb0fcc1f88eed1dea034c04e809f19c6312c6b3842b01ea39a41f88b6b07e63bb45b3844f1d0a000474487250e4e4cd484c8f0081eb112c88040d387e2034c22580f5220239a207ac3f101a6021c6718b6b05be3a14000828b10b1034e07a82f101a610f400a805d1d8e31fc26b833507f9135e069843d05be03d4178805d002a3b1c52c8e85092a135c67d8a5908a6112c1fb844f224617048318fc889af125407a80d3087a0bc402e80151d8e31fc23583f319da112c88081b1003e042c1f59093019a032464a8bcd266e04fc284886b10a219b406d931d239e495a19ac3f319da114c2278ea506f633fa180c109069503d6069843d07e6021c67a80f500b90bfe0008ba10896113c14585bf1cf103d684993ca810f112c00a808681a7112c07a80d31eea33d2069c44b1eea03d4069801b0ffe2f32173c44b07e633b486f8c5481a70bc442f80f50362034c17f8cb9049a042c42b82e710a10bfe2258f7481a70804178885f0362042c42882e710ae094406942f187e20fcc3bf82f081eb0fc41f987970b2a03d4178d3cb1dda10ac6254223a51e2eca07ac7970b2a217c0d88021002a006c00f92d302162144173885704460cc407a8c630e861d347c4883d0d1a21ac27784e109d64cb443188610b024b22173c5f50bee17bc433886b10d219ac19a863f106620ec403871910920c0407b422390a2217c01080150036007c1f9885704a209340698e711cfa088c06d80f70e861d347c4883d0d1a21ac27784eb265a21842c086a48447119442f8021002a006c00f886324ae136c26b87bd265a2184393853100f9034e42883f5003e0fcc178822310d61a3441988351076212c3c3871905ce4d4c07b885b10c6034c17f80d705b61a6c26b84d310aa40c42a9856f0d5a1b9443745958f2e0ab40d883f10042005400d801f07e63bd47848c5d279642ec42f8e79021621442f888570446) (ReplayFast.packedGroup 6 0xfc403647898ab6230a1e7c3a106d20f3a3bcc1b10ef11dde21490d48da715fc45442e182820b8235ec6970d79072638089d081d7072407545ab847616aa33ec597105d19ae0168faa8bcb11ec2f245a987623dda0edc6c503b50a36213828c81d309d4074456584da4dba286c3ed143d12169f685a887b311cc286432782a23c920efc86d03b700bc3818797064e077c0ed82c310d5076e19381df005e03e41ec83b10d2e076c1f383e9060e3a121ecc70311ad0dae1eb8222864f0dac27381df06861a540ed80f904460c9c36983e506220ec4818867909de1e02193c695064d0f5e433885f07f621821b5c02f03b6077c1a180f90f121a541d883e5064f0b7c7424219918a22e20f0c18f1529077e41e80d3044600bc382889f09ce137427984ef11362274438889907f6121406d88a10be617a441d88811146130c198822d0fc220343bb85d90c7a4d420edc0d3005e076c54880d303b619ac0ed80d30432139c0ef832a83b7086419381db003e139c00a81e101910c9e10c80f908a60fd422783f307b20c5c18883b1075e0eac19383d7119a225c43f85790cfa134c44988c306d62d2a1ecc3d904320d0c1f1802105020e1c010884b11110f66429802f01f21e241ec82190686220c37786f310ea15944ad487588a6113c0ce935e90a700bc07c8789004241cc8ef47898e0a2332346c42d189d19ae0ec885c84330864381802e89bf137c0ed81e310a5137e01080150036007c43b81d726590e161d58337070a0f8a207c68d005d086601780d3114a103c34640f9805e03e410c440f83c621aa195c015003e0322193c45306320eac26f425583c60fa210cc6fb0df2235207cc6df005e086419584e70cd6095420788910446137427784f3118222d443a83fb064e233c2f985e9110a03e4469425589ce0b6c12a440f8df200ba07cc055081e03e2335c6f911750cae37c86ff1191095634a8453002a007c279867d20621b0c1d5871301910866069802f0df2229a069c02f01a61b7c33540d3805e0f040698a0311b200bc1fb83f5117a17cc33c85e9110a3e3c469892306560aec11688950d22137427982d50742230443a80db0f121dcc12a84ef043122f65018223005e233c49184ef116a0fec27388ba8f0322dc46883fb11791d763ae878095270ef479948c587f62312454ca5511512a46382889e94c3005400f80cf09da031a491c7071245077e0ef885c94ab1c3438088cc91531bfc4544a038e0e00ba491c70d119123b627380c8911300bc00a801f018e033c0f084ed0d190e461c88f64910f113c1d693f491070084839485b802a007c06384e9019d21662cc827c90970e14140483d81a600ba41dc8a7005e034c2f487051146227c20784dd1139086610c88b48ff7390c3fd9057266d20d627980cc906717041fb802107ea3e3c14047fb8d2a112c1fb844f0d7644248ab47e3877a3dda3e2c3e307120a023c3c78711091e5e010827c8f0f1c0c441477f8d2e1adc818474da05a332c65e828519590fc627a8068844700bc1f8844f04462d74947863b16c51cee215807f0e4e024a05ec0bd1dde164c70e46d388a60d0c80683e48d1b1a34463870311911a36382870911a90b9e17387010e16235a336cfbf0c1d19ae380870711b10b9e45486fb1149086602a887481a7034c74188a681a71c2c38388d4805f112c1f8802107ea00bc5b38b6b043100be017844b07e6183c2d780d30e521ecc9e583fe81a7034c173843d0896183c2e286111cae01fc5848b0d1c8627aa173c0d305ce3d1406982e7162600bc62e40d381a6112c01083f514aa296410c44b78312464217fc2451dc10b9e1f980d319da0fc4776844b05ce01fc39487b3223e0fcc1f88eed005e4f2a173c3f31706034c6768b7f0896280c8808e431ce20a2c000402f87e6034c1738ced005e38b417f868d17062dfc74242ff87e6034c1738ced07e23bb4017866d00b90b9e17f83f101a619ac67182e7004231fc02184b719f61d344fc44b781a619ac17f8c7f07e2338c21382e70086484c67f84b70896008450e84ad01622d52335c3f10da60b9c6b3804305fe1194010810f0e763bec2c7866b09061d363e68f3b26c519ae069802f084a19aa346c9eb0d191cee1f88a1d0da6373417391951acd1b4e17384b70002053417f844b084e1cea173c4b70002034c0178ca905ce051c6ca8153143a38ea173c0d3005e32a417f82e707e2388c225873a896f00bc00f84b70da6286471d46d385fe034c01784b719520b9c1f88e2315c60b7c22586d3152a052439d44b785fe00bc06982df08960fc425b8ce314b2109c3a68cfb0b1e27e43e786d320421ec464a87e30a123d1a3a6c01f143112de00f8a1905fe12dc36c842705be112c5d386d31bc6050439dd115230112de17f82df07e2007c5b584b70da6373450c8efb0a12163c22586e5a46a4442346c43d005e1a3400042ff81a633d40108d7905fe16562ca807e85ff034c67a802f1c6a35e48ca8ddd173a2e8417f86d3802a007c087815f06ba459481842ff973a034c17f8cf48d1b0f9c44344c5867e1312336c425021e19ae00a801b11d912de1f880d319c62dac0178e2316ce114c225844f029e05043358efb1b9a12dc3698b508cd70fc40698ce3005e388c225844f027e05048208dcc8beb1c9c72b8e688be33efc30545bf9e76))) (q (ReplayFast.packedGroup 6 0x38ea1b5d2e9069337a43208df8868316bc19bc3ff0b7e1eba195c32b066b18fc060432b9c0e190472040ffa40a49a2062c0c521e23862062c0c5193e396418a40c5802a03fc18a8615055a0cac6f78ac9158e118430790f10b5e348470c80c308d600ec21683ff1a061ebc3d98247049e3cec3e880911e9a4aac062881b0c8a16342c38e271f8238a207fc0ff1c550cb631f8e2a86570c547718e19085a4ba402e8c9e862b37fc3208e2c8623142454a40ff8c7638b2030c0ff00c10b9e05088e285cb11f49ea42db8b8a089a16cc15526c10b5e16b82d90e1d0b4e21f8d62857f063c23a81492321095605b807e84830fc474e842d184d08ee2a981891339088e28d873c843b0dd41b8891c84330ce410e8b2483c7005411d82410045077e19683a31049076e21586a883b33e3401c919083a703e40a08fda81f33fac54a40eb851e45b2069c14f096d005600a8222803706244fa40158036005406940838b02249a036c46506aa480420a402f88ca2bf4241402188d211ac6ac401f80864c2a00ac1db002a006c00f88d509d6006c16d401f8d3a008400a84e709ca0c5200ac01b00da007c1d8801505a6020c0f1825507ce00bc0ed888b066e0cfc3c3836511aa0b944484083802a008600d840e802b007c0368021073e0ec40368fdf1e96005200fc01b01f1005600a801f200d006e0e980eb00360d04017401b80360e4c03681d705a60f9a00dc0eb03a6006c00a801f005e020c27584f5019103ae00f80eb003613c400a84e5019103ae0e9802f0036150c03681d909de077c229844f09b6167c2be80eb05cd077e00d84f1002a007c27280cc83a7112c16f836b0c1d006e0ef8315003613cc00f81d3002a23b418a401b803e0c541f982bf0036074c9e5833500da005410c83f5068207740e7854109b2032210cc06d08a6113c2bc81cf0681006e19a8315002a006c10c806f0be60c44017831500da139c0f1856086230c5400a801b043201bc22785ed0c6201b419a809f0cee1a5416f90310d760084130802f068227c41414219822a0cd20efc31503be0b6a0e9c31505b619dc19a82bf00da005400d83f303ae074c0ec802f043217cc037834109be1dfa10cc33500da07640e381d705b600bc18a8677057e114c22783410efe0c4491f857509b2086216dc0d308a60cd403681d7039e078c0ee83150d2a0afc00d844f07e6076c07c88c910fa0ec479e82db065613647ab88c10aea156c1fa43358896184418a806d00420cd41a18858866b0d24017831503be0d04273833483bf19dc0ef4335802a007c2ac80cc84330864386833486930c5422583490cee19e430943498b320c541a4855d057e112c27984e30c220b7c229844f07e60e4c3bf83e526660f9c2b983f70a821a7c1fac3f5084e10b462843f587ea3c122ccc315005e034c33b84f305be1dfc1a0455d8aba298418a4561857e0cd438087808abb0c540368021067a157442c80d28abb0c542acc2db0d2a1fea1bdd0670195058e0b18ff6862b0dec036802f01f20b9c04181e305be0c54162833f04aa0f9c18c8e42862b0dec16f802f010601b417381e301f2113c1f993ed1c860f9c1618637062a1212043c29522d9020e043808311ad15062a088cd0f1221fa2a0c54110f6156443c45418aba158445f44df94164f1a262d06b0c010dee419844b0c1d0dae33f877e857f0afc456854106d60b7c1bd436b916e0afc1b588ac85a70b4c036439f858609f21bdc77f005e19dc38488b285a70b0c3cb42bf85a622cc15f88b70df600ba15fc2bf05a622cc036802f0e16226416281e3067e3e82169c2d3116e076c27388b509e6137a169c2bf0bda22c4348834700da076c45a84f310e600bc2f984dd0e0222bc455889901b60b140f184c506f60fa4446888f073e08bc6de82d311f50afe15f854183b622d215fc2bf116601b401084f3005e139c26f88b70e0222640f183430b32324414144df8cee00548cd877e857f1a74300802f03b61bec45a88b70cfe077e16f877e80db00bc15f806d002a007c0ef885d0e1621ac273883483bf077c16d86830efe00bc036885d0e0221ba1ebc6b722ad0afe01782bf10c90d063698a55113d0afe036870d10b9021e37f86fb118d01b6043806d005e1bfc432408785be077c26f86810efe21ba036c06d03be112c15f885a80db077c00a801f07260f5c01782df00da021c1fb871306820f9406683430a8221bc37d886a80db01b443243f78726114c22583f7089e0c641d583af22123b3a036c36b03be0e4c036886f0d6e151443044df80da21821fac42918b10f5e0ef8393027e01b443084df005e1bfc2a286b710dd0dee22582bfa2020bd2041c6fb0e122332036c1df07ee008400a83f50036007c017806d0d2e1adc041932d05be1c24334867710d5020e0ef806d1e7e2154928886301be0ec491f85530d6e1a5c15f83f707ea0b7c3348677010621aa036c223005e0afc1228495089e0fcc437836b10ca1bec43584f300da13bc26e885107ae217c43180550bd218c4434837b16550dae37f802e857f12540ef8857057e16a4437802f04461bec43585f70be60f5a15fc857092a221c15f833f03be00843e242bf889e0afc31a85eb0bde0daa1f8c429084e30a21d0c3b320ad0d4e35883a106d20d4a069c0d303b6229a07cc1db01f22362036c0150036) (q (ReplayFast.packedGroup 6 0x20a18eca950a12118435c813f063a0a141f9431d9c16109c307857b0b5e16046c883fe8637347c2138a6308c2009416f813b1a3215cc308860f016216bc0f88019224e1a2209dc0151f0207e482982a7253a2cec09d42399c3a34942138e1108c219ec6f982850c22183c05885af03e207de34483ff05663f42099c0a7025e103c19682df004a3fdc0fb81330ab107de00a8f8120ae07e482983b320b60aac32f831b03ee02fc1814133802a166401282df0b5204cc0bf83b5073611fc2e6828f04720eec18e804306d64a7c39a8f3b0f7e1f3495692ab097615fc2bb4239855608e40588b428b9b16a454a80251fee09f413f81fd03fe179c2e683ab063a062c1b5863f15be2b840878441129a26844d48995045e077a2e6cb3116850ed60bf8a950b9a07f41da828f05560eec18e8043031e0dac94f87351e761efc3e692ad255618fc25d857f0aee38f21dac5cd03fe007454a827f0d82416c18c8309063a063c1da8b25269a47121b5c42706d50ed616f863f1c7a14740878fa50cd10c7631f8d28826700540128ff7027e04cc1cd83b50b920c7418483ad076625f42f7897a863b00542e482ab06360c74185823906060f8405880bf12fa26141b689788b930ee47e382aa876b00947fb813f04fe17241da8b42826704cc2e485cd03fa09e44f882ab12f625f418485ef86d20d9c4c2934d12f1173653b82808b932a5413e827f12ee07f40ff834d1bbe179c85b898713061d543158737167e34a22d4c599050a47ba2ccc63f1c2915e687190b68ae734741428d18826704cc13f855d85020ee468445598c7e38e2229c5cd0c61113e36288ea873f00f41f787cd05ae0cae3e684f30f761a4461f42f58d324ee205ec7bd1c1e1f0201bc0bd065600dc062842b05ea1ff41cf805d21e211942158e0b0516113c7f1439f873e02f417a8c6b212e00541cf8c9d017a32a4229858719a605fc0c784eb9d8a2a5217ac0bd073e0cac01b80c508560bd4275855d00fe1c942df90970ab11576275842b05ea017402980a1051615742b085c315651576878855889d710ac84b855c85eb014c0508c6b194e10ac32a85610b5e170c1ff8c9c817b43c405e42cf950a328a05ec037073e0cac06285730c2a119421580530142156432a82cf0b5e0ffc5618ac11c3a13cc05e8482859f080401e842b0c1a447499a8b490e3a016c02c824501de0b24167862d262e0bd42fe83d709d60e4c06840bd817a388a2b9c39f065600dc062842b00a602842ac855d08560b7c32a85610b5e17041ff8ac51c3a327484c872724aa2a54244828b1b1a382a2b0c03d085618342df871d00b6091416482cf051e16a494f87350f7e30fc30e891f0416250a2aecca700ba38822accc6b00ba347a1cfd145073d15062ad925689eb10ac2df87cc89e701dc01e846508560fbc3e787cd0fa23cec3dd87211e862cfc61f925700b608bc1d380df049e1d9c3c9875b1022175c2d2878d24da14240ca439fa1e2031401b832b073e1854156846508561184308860f0b5e13d42a08d1f09be120c2c68e2289bf005401e842b0f9a1f4499a84df0e42114423e862f0d6e016c12284f28a8300f4232842b07fe27843d787b90f661eec39187d1187e495c919805a89eb118430785af1c3a0ffc6928d8f1d4a38da1cfc0c509ea0314232842b08c2183c2d78541090616347208d2b0b7e1ebc1cf45418f9e1f343d88f3b0f760ffc71093db1a3d13d62158e1d1c72118469283418682183a279c819058d138e230911487630ec491f432ba1e20caa26fc03d1e761eec94f9241187d0fde3e68f3b253e08bc3e8872100b6016479783311ed90cae19583f7006e03146f6842b00a6137c71084e18c76388a26fc0150b8a447413392d90b92028468f82c916924ed461143f787ee0cac01b80c5228210ac02984e109be18ec02e8ca889c3171488e92d904ce028402e82c918d64ed45a483d7262d137e6538e3915be2b84146858d1c810fde1958037018a10ac02e8c96865745142308037018a4ba46f98ded08ca0ab401e842b0c1e16bc4f083ff0f5e1ee43d98f3b0f761c8c3e88c3f24ae016c93492af01b608b42c6923127b6346201bc3f7018a0cac01b84df212e37f226fc4df19321ff4015828b0a22346a26fc4df186e37f226fc43d002a03047038fc11c0a1174232842b0b0e0e7495743f78656425c1fb44539f8232921fbc03707ee0312227c0151f82387c2c38e2287ef076c38e87bb0e421f4479d871f0f621194215863f0906190471183ff07fa4d646954037865600dc8a08de8806f031419583f307ee190401b8df887ef45041fb444b8a2234aa1fbc03d085637b41fb8c9687e71904303432ba1e2031419583f3089632646fe8ab9156e0e8c146444b865619042258725089d112e32080c5007a10ac79d84530e3e112c02d44538e4e113e12a8ca888971904159929f1a550fce01e842b1c3a328c7018255016e457c55a83f2881f030470343f784aa02dc8af83f38e4a3f74270929086eb092465d436b8c7e3882195cc37065603141b58615007a1194215837106ea37f41f887cf0f9a1f443d887bb0e420ffc61f9257257e016c40980db049e4bb21f8c4830747163421e437586d6119421581db0e3e1c7439087b10fa219041ba8482873f0ffc71143759c4618541ff83fd1cb634aa1b8ce030c82) (ReplayFast.packedGroup 6 0x3732406c3a50fc11fee6c987608fc319046b3466b9b3e043c0128d4f1b66010c6cf84610fa636d41a0866b023e12548ec47d38b1e14241b590428f8319047344797874a1f146b08e9508c2367c3e087971d7d1f162c98efa8f8300946d947979f363bdc1a08dc7208606047c947818cf21aa43c090f117821e5c65647b78c823bea3cbcdfb240a076a1cec067073a0e9439e83a50c7e1e263208f008eab18ec6b3439d80ce00dc1ce86d30eaa37ec5e587878c7e2ef23aac7550f0343c465e477fa1e22f023aac7d10e421d540ed863f17951d568788cac8da72d0467c439d806e30dc18d86d31bf60e7461246d3986e0c6c369873d81823a62369c7d10e4200dc36981db07391b4e3e790210b1e11846cf8e5302a2124c3088d9b0d8a49ba1cec63f18910c6e6098ef880cf00dc03386d30c2a109c1ce86a913f21f3c3e687b107fe0ff418d8c6f0086484c99a847d19890c6e18d87178c8231fa1d8c7cd18da010c909933508fa32d21cec42708c20ec41ce89f88e2714bc29d85010a120b3c23e93871a2514be0a8852e8763109c1d88d470086484c757847d266a10f43e683be8763110423084270c8235fc38987330f7a3d0c337828f056a0ac42e886350c6618444d0847d07611c4e3d88461084e447a369c0370cf202a421386890d52163c4fc87cf0f9a1f443d887bb0e420ffc2d786d3177a00f40178c3f00b61744122820b0bfa13bc48a46d393f21f443908f530d6319045e646a999861a763208cfa8d132eec19a8cb28d0705440a28bec8cf300b433bc0a71d8d197e230844f884e0e7219ac42713f21f3c3d883fd07fe19d43e887210f9a1eec2c7855880cf00dc0338335084e27e43e787b107fe0ff422780c1006e019c19a842713f21f3c3d883ff07fa18fc227c44f0cab331c317c6411a01113e24a89f908ca043c335844f1b6226346a5444f892a043c3358d9f08c227e43e7831b0b5e40842c78d591a2a05442848f350a750c6e4fc87cd0f763cec21380432426369c7a1866f06364ab219ac335089d18b62c98cfa8c27167c49b444f806e33e42138d7d0086484c791820d124e164c793420d82fe06049128de080cf109c01b80670b1e27e43e787cd0fa21ec43dd872107fe0ff42d784990c260834227862b818230ba227c49513f21f4c3b287cf2042163c31f8bcb1b3e30f40a883c7038a03bc3358bf90a12113c29d420d884e00dc4fc87cf0f620ffc3e88721007a3d4c02d80c1006e27e43e887211ea6083466346138ab2304431f8c1e8ab3109c01e92c3187e016c07985a1045a449431f87f6841b00dc4fc820d04161f443908f530b5e1f3c3cf84611b3e00ac0a886130d8a4f3421e431580f247ea033c06701823ac2033c63f0c823c9a01bc067062a00dc6028acb0ab1187623e91d30c6e18d437386eb0bb63efc33486a70989181e23e8370862b019c18a45f388fa01fc99a872481730d6c1404015802a02e22f7c0151d15039e00a80e68b53005459d4303802a0c0a072c01501c90e6e00a839a8063005401845a7802a169a2b9c015238513ae00a9060890f00547ff4455802a4932225c0152475111600a8e8686e300548224341802a3d52178c0151fe10b3e00a8454804700540114067a1e2019a166c17f09d507de13680a52619019e01b81f7180617bc03342558db603e20fbc2551e8a019a04dc21b1c75019e12a809b03ee00dc16787fd00cd03e622287cf06aa15fc166406786820dc41788027021e0e8c1aa87cf0e4e1ec403e89cb027e019c07c42f1816e190422542cf8ae62ffa12ac1f70ffa0952082c2730be62ab416481050545095604d8c9d106e328c6358ad7194e16a41678ca506aa3a943e682f107fd07de01b81f704aa19ec601425583ee00dc3038f450cf6109c2328bff016e4a447f1825522be121c5e8460783ee00dc04d867b177117de09f8d928be709cc38b45738c82303a0fbc1f70ae600dc60185ef958a15622e6c0151f8116a6213847d1952166699a858d0f9a0d522b9c1f71e8a07dc04d8037177228a42acc2df07e709cc2208f8d0032012c13e9073053e1214355908486931634036431d8f9a0bc62d7911d266907de1a4809b006e0fcc1a081f705e2156440e8559177232642208ca907ce0c72178cde9192e37b405b845d084e0bc21f9c42706810d2604d8349006e07dc2ac83f30ae61094213883700fe043c3928f3b014a347c9df90948ae707dc1f98559014a1104489455985160a1464c43f388ca2ffc6018bb9050a109c5c28fe2868337f43208e2285a3321c83641f785a200aa097c1f71c81026e76890f108c204bc04d8037180a2f44601842707e60d0460643f3884e11845e8860f0b5e0ffc2138d8f1d4a302a097d145025d0ed62c38926863b0f244d0412f9b3e04ba18dc0fb05223e7c4244133804a057405a810f104e4562097c493014e04bc0994239908a1f32099ca95026637fc68d8e03005637f4284814b084e10f40fbc6c90b1a412495541338266029c0fb8e191c1a4ba46f7828508824ba423080250c22183c05885af021e07c400c806f048a487410992bb0ee212543db840083ef029c11c831b004a0c747fb813f002a010c2308a9505be0fcc308860f016216bc0f881f7158a0ed470f847d07364114207c51d1f7d0ed6284858102620dae6c9873283ef109c0fb432d831e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eec61f803d0f721c8c02d822d2542119492b80db13fa16fc918486783f2199a432c7330f7a27ba253d145094d218e9bc803690bb117c016817b10b7116c42ccb7b1fd24e9a42bc64118d121460c789268fb30a847288ddf0c651f5e01686779fee05a433b42eb85d641ba1dfc9fd077d018e03b87cf0f9a0e7c3d88f3b0f764b841ff8f430cde12640314781873e49a2335c6070db90e8e0d8855307463e5a316c427085631122accadb24d1129e016807b081a431c11b444f87ce20f449443a99a020e4631f843c866b109c2158bd8846f08dc33d8066846f00dc1d4833500ce08041c892e91dc6010c2278bc11f0a277c9098bb7179208dc1a0444f8086163c2158dfb24261f349f88558866b0ea403392e90402119401b82df144e2ed4215833518e63e4420586c5094e1254664815118e10ea6033839125d200dc63c83a9178e0e943168cdd084e0d543c087cc8753019c1c892e918f200dc21582010cd61c743d7865f0fae4b842278675075119ae79d933527ee19aa11bc449084e08dc4fc40e581ca03b22b0c49923690ec689f83208723019c771806725d200dc1c8867b0b1e171410085610c7e3fec5de83b11979158667083b117950e4667c863f198619ec1338fed25b2028490b82c9075a0e422acccdf07630d543e887210f9a1eec3e787b1084e1f5c97083ff093215620c2c6df0c65019e01b806710a2215c0c288590b9a425c6718cdf0b2606249fb87370ec60ec45e085610ffa332a2b0c3cb0382050c50e8c888763010c2159212830b06142c985890b9a33fa1d4c589084e460c0dc80f1167e0ea48cc41858762109c30a852908ca0d540c287d90f9e1ec41ff85af176a1174220860b18fe1b6c63883cb0ac2212e052884a8763109c65c859307620d5242bc06710a2215c42d90971751215e42b885100ce217401b485fa22a0cda42ec85d10be21869bd833690bf06142c98d0090bb32dc31d8cb890b7425c670485790a2215a42cd09718e5215e63e88558c7631fa429c5ed0fb641aa428d14500cd212e1f38928866f109c19b4185884e010c909892706aa01b40c287cf0f9a1ec479d87bb07fa0ffc7a192ad0b6208bc3528f9f0bad20f61ce843d079600aa41ac1a71311069618f8319034a4c1240dc5930b123ca23ecc03d0856119403683550f9e1f343e888350f621eec3908b2725c2495c02d85b30fb11b5636a92b08faf00f4215846506aa01b43e787cd0f621eec97083ff082619d43eb401f9036007a09ecb3f1e8605fc147813c906f09fc14082a9054e20da41dc01520d520de08c93be8fcb133407647d3a3ae429226fc0430b1e109c26f89f9124e01b490987cf0f9a06143d88f3b0f760ff47a192ad228e4d5a247c47d059e0dc424746d38d221a4c208468983062602227d1710372030a1dfd2e107fe076c72d871c80cf019c1df844f006e1a2436947c7821e37023e2cf3b0f762cfc7a1817f051e1c4e31a85d1083212ec3894793802245d2389c44101da1872369c2df074a1a7c51d83f28d1327e421384650ac309cc220890b0ac1113e03383bf089e00dc344877f085600f46fd87cd0fa23cec3dd8721187e174402d824515e602846398f43051e0b22344c037077e27e43e6842700ce113c2c7868909be1c4c3698bb50086484c99a847d17911b4e3e88721084e1b4a389c03713f21f3c3d8842707fa137c2d887cd0f763cec23283ef0e2627944f38bcb176a01dc02192131e864c3c33792ad1e92189c283878c8e2700dc4fc842709be1f44390858f0da7119401e802f0da6016c277820b01422452369c7d10e4200f48998560889f00dc22786d289bf109c4ec89f8889f118430786110cfe0b7c2c78c37089e16dc22a84df17b2311c28193f70e66364c09f917689bf118430886c50b1e37ec3e7902109be367c24987128da700dc61b844f0da61dee5558c488da711842c7846507de10ac01e8dfb0f9e1f343e88f3b0f761c8461f92570d221b4c961805b01e603c4123877b00ee369c909818705ae06cc3c98d930fca1414260477b8eaa3592369cd3113be124c6cd444f88c2113c4fc43bf80ce00dc1df869f074a337421387c50da515863e787cd0f621eec1ff877b08290efe0338037077e32cc5e3842b0ac2197c3e2cc790f021f3431683548ac32f1c0508c790ac2197e8788cdc8ac333e421585bf0f5e0ffc2d78560877f0ab401b84610cbe183c2d783bf08c2184461b87c5188a358421584df2555115623e84550fa50efe2138465077e010c90989d906aa164c41b87c6877f109c5ef8d37164e20d41df8d7e8cbf197c61b831a8cbf00dc41d865f06f20d5241dc427055a11942a986a10cbe0d542c988370f5e4d9241bcf3b0f7616fc7a1930f0cde4ab41179230906b109c23287cf0f9a1f443d887bb0e424b841ff92571ab616cc96f48338b7e1c72417c7cf0f624d92408c15112011e060219213266a19ae23e8cf6821b465c190810d264508361068f22873b0f1c8f5406780ce0e7401b87810cd62042412c4410ffe4c340248275253a1872408c3a50f2f32f43208ce28cd711041d287970cd635044088d9f00552046021815110223a5c40ed30b103746c48ec84bb092a204e0778dc0902311841a08da9087a410c0c0880da35a0c9a3e9c47d251e3d6c167466b8f2e11841d2866b02a220343e984930c82) (ReplayFast.packedGroup 6 0xdc26f921307a63aba18ec0df03b60114288828b063a00aa1cecfcf124d0c760d880df008601142138115087a18ec18e805f0b1a0d54493806d0f9e1f343d88f3b0eb60ffc7a1819326ae1e0c797431d84aa109c758839d1d5e3a942c383ff063a0d521cec4d7027e109c81d8d8f07fa0ffc24a85af27f2183212ac42704a9076e02280df081a076c01b86d901f2351a1bac5af216103e6213846501f21b6c015843d051627ea0edc04503b6037a17bc42708ca03e436d802b087a0a2c53441db8f8a0b7c2138465018210f46a58d470b1a3f8c1aa828b0f9e00ac39387b124aa0ffc2d7911d0c1a4a3c36b8d8d1a0d0116253804503b6190465c41db81be011431f864106ea129c17b8bcd084e11941df81da86eb18fc06f840d008a019c32082df05ee1f143578427094e04542208a5919f60dd41fe8495004e2d3464a832d19fe11f42cd8b4909ee13fc37584cd0d563d721bac427094e3a946c78cfe85ef129c63f404780fe1ca439087250f76109c948915f0cea0dd47a84045808a037c17b80470a22190415882b71e861cd43908f511841011e02382f7808a037c55a82870a2219045f240458c7e037c1ce804505ee10442b784d70c820ac47a18f3b0f9a0d542988e7c8823037c31f839d008a011a17bc0df0c7e0e740228511008f190469e404588ca109c14385111cae3f8c320915f0e4a1eec396877105be011420680370b1e35fa022c0730a22109c94884651fc606c42d985b10b5e12542bf842708ca0454220929b09ee12ec2098411000a011c02285d10d2221242fe8809101e091438c821105ee0b8c46e8d7f1b0a125c2c088011b06126c3568fcb13e50e7606f8427094e103407c86db0f8a00dc1ce84411095037e87880de8e9b1e2c3dd87b481bf1d3406f873c8f2f221403f474d8c7e037c3c4863f0e9a1e5c06f83a5156a215a3cbc0df21e21e5a3e2ca1d08ba208442d47b78c7639a23cbc63f1ccd1d3606f863f094e18ba357c4a71a01037e87880df1a82037c87887e08beb21fc93440df8d5e037c21f87970bea1d342e68e968e9b17d421f840d0e9a00dc22e91950c823bfc1a08dcc8e9b17d421f88870f6d17d616f843f081a154c2fa874d006e465450e8da88e9b10fc58b8441094e04542ce887b0e9a01fc3928f3b167e05fc8c5851b02b641ec7be92ff110517d621f840d0f8a00dc9fb86410bea1cca3e2c2df088210fc02181150b3a21043208e691cae1c9479d8b3f026205fc3e28dcc910f395c442c7251e762cfc0bf8b7a910730c47db479781be1abc21f84a70f2d21ee22e859d0db605cc7da860a90ef004c037481d88fa010c79d87bb1e9a2cfc147817f0c6a42f484047c58a36056c83d8f7d25fe1e4c1af906a8be717cc62347b78b9a3992357c4a701be1abc3db9097184a10ac21e87c50ffa1d323e2c4651fc617cc43d47b7a12e1edc55a87c18c82312a3dbd0970f811abe06f840d00ce129c24ec0a32295037e24e80df074a12f63db8e94893b127425e80df0d5e0e9474b847d162e0b7c0218465081a20743e28724903b495490f88631b511abe24e82df097a037c02183a5162e391415f8da90d5e1c94744807d00561c4e09f8027021e02d48b28d8c8d5f10f402182bf1b52103479d8b3f27ee05fc01b87130e563d8435787c382a629ba389ce890d5f36ec015449d81be12f424e83a505be010c23286af1cae19043928f3b0f763d3459f828f02fe3bfc5b586bd88fa1c4a357c0df074a1f02327c52510ed127625e855301be010c30a840d074a1274212864f0d5e1c9472b87c08d5f010c79d8b3f026205fc32085810a0639a46e682871b7600040a98a5e8c9f00dc0a7881c897b037c25384bd074a32f225ec4bd01bd193620c84bb0c9315d427e86a70d7912f632084a7074a338a0c2c7bd0fe6061224ec5810a06010c03b8465090615643e787cd20423cec3dd8f4d0cde4ab414887c30b4a12f432486af0bae14dc4048faf0939061620c85630ba2061206fc0df0c9a43c4612464d8c9e037c32684250c823cc4625488188b2170c7c891490805193644084650906190461082870be61932440c7cf0e4e395c8788c148c9f037c25386b11779037e02180770c2a11941f7842b0c9e220409f807d22620bec8c887250e521a441168f3b0f760b5c3908f4d24ae01641d382b301be2f9a440c64f094e028c30a83f1110243c474a4881956a43c47314551856643b21f8c42b08ca22041f890110856010c03b846507de1f3c3e687d1073e1c9c79d82d70e422b9c2a84881881a404401b842b0086119443e887f090615fc4e4872724aa01fc3ad82b7280921fe3e787d10e4e1c8403f82b700b521f693485810f9a3f8c79d82b11e99193e2158615094e119420680670362193c6558cc3146228cc27983f08c9f129c3548615081a019c0d8864f0c8221f2327c42b008601dc23283ef243609341cf871f0e3a26649348f3b0f761d6c7a692db24ae062c18a82910b4a1f0c2eb864f24be203a43ec4a71971022e7bc808a90f7161c74b43bf877e485243cc02300960aaa43bc36102791d6e79d87bb0eb521d63fe866690e70d347284871869a09fa3e1cf3b0f763d0c33782910b4a175c40587c2847308e4934486f85664a32436d2690eb72cfc7a1866f255a0e9c11780df032a48bc3ad486b9e5e1e0c2eb48698f5e)) (q (ReplayFast.packedGroup 6 0x1f3c3e687d100da4b0c3d887bb0e420ffc92b805b097e093c12380f718fe1d0c403863b109100be13782430856103402f806705be129c5138c7b18fe161c43d802f266e400a195c4a710a909be02f826e863743c42538ba884df129c8788c728487090c213840d00be019c253826f06362ed41958bc7066a2f2c23e859917990cd62538d16865b3d7c058432b894e21842e68bca8637109c2538bc9176a01dc0218ea507fa125418d8bc724d21604041832d0ab21f34036817f176e3cec8608f4308a2189c99a8bca8637129c22e859d179a48a42c38851176d09be206805f04de019a172c5cd18f90b4e15088308207040c3a54243808a017c2068067094e424c3bf405f808a3d1402f4093884e119439287290f761c843d992db1ea2356c1fe83ff045a0cc42d086750fed017e02f8045012643c412142af829e007a121c2430ef234c200fc0430362154c00f4243982a2bc416f840d07e5024e878840d006e017c02282ad15da2bbc69882d31cc6090c73282af182a10ac049872724aa4de46cd42af881a09bc01b42438486017c5778aed008a11948498c1508560abc93442d380be011420680371a622bbc5768af1055a0b7c8498c150b3a10ac049872700fa04fc401426fa1260112121c05f15de2bb402282ad0e76424c60a4173821227ca02fd0f100bd04762c085031101037e0b5896280bf05cc02f8045055a1194206824308561de401b80df05160474137848324d216345d182d31e020b94122939685cb44c47a781490eb61c72169c42b00ea11941f790990e4e01f4296878d0c36185c7a18fc525b509be03a84f5073d0476145840d0ef200dc215807508ca3afc1ee8efb0c763be45c99073272e371c0f882452262266408e826e848701140b9805f04860b4c14582e506350c7629093ee85cb0b7c0218465081a0a84728907305ca0d340fe8a0718662e4c0428bef0292465415f8579006e311c0bf83dd0212166c805431b85be1dec172c40d04e6424c22093ed006e487c3928f3b1e860a3c13e827f058e006400981fd06350b4e2538465081a01fc39287271e761f3c7a1828f05a60b9401b9195240e109416f827d04fe006400981fd063a02845f782cb05922e4c1af82f7867e0f92172c2d300fe1c9479d8b3f02fe3d0c147872b1ec21eec17b84252126281c16f804308ca09f40fe81ff0656311c2cd82e508fa1bac7b381090ba21932195c043057e2fbc6dd8c330f86312a169c07f0e4a3cec7a187270f9e129c232840d05a600dc9038425051e0b7c13e827f0032004c0fe81ff0bce0c7462480a10c3e246218ec27327da0b1c18dc3ab19ad0b4e849877a84870b7c2068b5f188a424c01b91951b8e090c744807d0e263afa121c40d212600dc5af82df008611943928f3b0f764fdc7a18b3f1dee0a3c0bf86bd063505ce878805f008a05cc12190111ac1090e3aa82df14ea2f640ed8d6483eb053c0d8855316c24e1c28184950df21c1c2b181c50976204a0edc273054209f472882c70032004c1d5824282e7017c022840d006e076c215817305161d546b28d611a9e0a841ee8b93058e342c12283b724a905ce206803703b61194215807f0e4a1eec96d85d10e4e1f3c0b9840d006e076c21584651fc61224780858d1df1076e8498bd882e73d9c23e8d6124d2358a02fc05f008a05cc14582df081a00dc0ed8779232a425c169845d265e07d459b8db504e60a84839827f0032004c1af824285a70a2c3fe84cf1d8509562d391c683b7425c3fe8d4e82e701fc3928f3b00be103401b81db232a4fdc59f817f212e05cc2e68ec51b9105ce84b81730c763b146e541dba12e017c206803708ca076c19a8fe30b26425c6b341dba12e076c1698d670c7617346b241dba12e01fc39587630b121ff46b38d4f029a0f2c0e0817f03063b1468541739d8a373202fd0f103b6011402f82ad05be095406f845d0b3a0c740b9854c863b16741458b37238e05b47da425584aa0bde84984651fc601fc3928f3b167e1eec956855b0b7e17cc62441dba1e210ac02281db04ab0a2c84981f58ffa30ca0edc79700bd03e679d808e81bf010c03a83ef00fe4e7c7ee87250b7e093c1238f3b0f760b5c7a18b3f0cde0e9c06b86912105017e02f82df08ca425c53a8d670c76359443d8d4f05163f8c2c385cd1ac5017e022842b2126425c5ec4045894e103406f804500be019c6558a31036231bc07c8cc303b62ef421e858d0c760cac1aa41db894e109c21e858d0c760d5466387cf0f9a1ec499a83fd08fa12546628b4d065a321207cc4a70f8a127205ec3ef0e99017e02280df084e103405e8ae715ca34b407c8e4b27be017c01b8d9726f2393421e8ea50b0e0ff41468495169a304207cc4d7081a0954015843d029a051c01b8d9726f23b14726817f076902f602280df01f20bdc288828b0056135c09f84a703b6028c213843d0c7602f402f858d07e20e745f540bd851600ac12a842708ca30ac75880bd153a4b6c14785d10c6a09fc042863308fa0d6c37840f983b6011406f8427094e103401b86d901f230ac0fa877705161c9c3d8802b00fa0ffc09f81d30b5e496c30742f781be01140ed82f7087a351c2c683550f9e1f4439387b10e4220fc5ea42f785ee10f431d8d490b9a352a0edc04501be109c253840d03b6010c28884d7051600ac12a831d03a6) (q (ReplayFast.packedGroup 6 0x18c03e80bd0aa244c2036c42b08ca018c021807507de135c1d182531e760b5c7a1806d0562024a146c0470536018c1468c450c5a017403184d7027e0a6c0068c2b1f020a3c8b68f4305121ccc3328c38851b0a6c023828d18960cdc31d8c48866f0a6c146800d066e4d6c6124337851a0a6c3e0428d80c6135c1298f3b1e860a3c7c0800c84a7109c3d787cd07fa14c41aa4047866e3584031834908560cdc02382ad001a11942069221006e02f40a981491a9e0a3468540bd80c600f42158075001a0804232807d0e4a1ca439387bb0e421f3c92b92db00b60164934822d0662036c1298773100e3e2426086530a0a02f42eb4349866e0a6c5ec4337808e109c02e80628127018c2328337084e01d429685310b1a16041fe87af0f721eec05e872324ae4b6c7a88d5b01b608b49184047808e358402380630716024c14d840d029e054c01b8c33005624e4192803d0be9024e02384bd00c6024c215846500fa1c9c3e78483008e16346b34093876e011e1a480930716018c03983bf1a8e018c0068201008e0a246aa43bf884e018c2328153074601b401582b70a6244147a8434981260e2c031829b17be054c5eb409380c601f414d800d04020d240498bde8693018c03e87270f9e0d542c6833705362f92049c34901250ede14d87c118490a360858f7e80db00f4031842700da1a4414643a3a52214c47f14399866a007416d438b8b7a0032049c04701250d46615864118c50d26031807d0e521c84213800d040200f402d82b701250cde232842700c601f439287bb0da61c9c3e787290f661c848c08ed700ea00f42868952866b0bb40b5928683c7078c2f3432f895a0d42195c14f029a3b6a192c15302920c9408f423788ba0d0411b431b8b8a0032031c2a700c508de019851b02c23b1489f81ad03f2039a031c0630362103411b422f81da0c82031c063001a4d6c117406380c60a9e8a0800c80c7129c0318cc3094e1a72031c195094e0cac18d82a7197a129c215822f0c2a103401b806324d20e8c66242a7832a0cac18d82df045e00340fc842b081a00dc25385c51f02447415382a9266a4a3c084871d0f5e190467192e11b16125422282ea8637129c35481950656010c00684a7065e2ef465e85c504da110421385fd063610f2197c00d094e19ec358432b894e1c5c637431b8ba20d2209dc02902750b961368029022a11043c992d2845f08bc2538c7d001a0b9433d826f17950b9611784a70ca90a6e33d800c84871714094c1f91f0204a482b422f845e090c195826f801a099c96c8fed085617142328f8120ae4014147838b16a63d0c2fd87350ba21efc96d4243845e00f4215800d0b8a090c1da805b03f209148484243894e18fc637422f801a17141178267226e0032117c00d0cf6129c3c341959dc6003206ac08502d609f400e801903fa1cfc081408388b20d02033c29b0eba065202fc45d095a152442d40458542394422a8e5c805f0e6459f400d8486103402f80670362129c006802f0aa601140418cb31f2e163465c408385ca00ba022c4a700be003418d8cb7195a00bc16f8406805f129c02f800d145628b4121803d085601141568cb5005e31b406a8cb324d21604041806d032606441fb40d5805e090c253800d00be32d42158c6d1d4a4b8424a8a2f081a019c2ce845d073a3f9442d402f894e003402f8cb5048610ac02282ad08ca0c6c6368077076e32cc93485590f9a3cec3dd8f43167e4b6c0c9822f0b4a21aa006c243081a017c0338045005e09bc19a800d01aa01dc01e842b03620fbc19b83bf1b1e4fc497083ff0e3a1f342d98d5b00b60d5412782050b1a0cba19bc00d01aa154c01e842b03620ab425383bf19f6363c9f88f9725c20ffc38e852b0a6221946ad805b0c8a1d449bc824f103e32543a3931d01ed0cd601782e580be10341cf806681ab0cd425382e4801b154c0d883f107e600f419b842b076a016c102824f0b6616c431d83b51ab601dc01e842b094e11941f78cfb14a6295c7cb886925c2219424b852b001a1e3406a8605224203da1f9c3f1066b154c0d884a718f20cd47cb43f188ba217c195426f805e090c206805f00ce06c4137831b07e20fcc16f81b1077e101e2e184590876101c0098abd095e3f2c22a8f90877f10ac2538465149a293c68083bf19f10fce21584a708ca28e451b8cdd09e6120c2c68ce287e3129c87885cd19c10efe279858d09050c6e02f831a876b10ac419439f88ba116a19ac58d18fd00be121840d00be019c0d884a7005e0e7c19a83bf081a017c03381b1048600bc1cf8335094e1ff422e8a4b07690efe67b83f31f2d0cd603b803d085611941f78ea507fe0efc79d87bb05ae0cd47a18b3f25b6495c1aa819303221a44117855f0f9e1f443c687210c4e016c424824f22350efe2158ea507fe4b8433a8077007a0fbc38e87cd1ab6016c1aa9269049e0814197c865065e00321cfc02f00ee090c215840d00be019c0d884a708ca0edc1df8cf707e20e7c24183f38b1a33fa1f8c4a70c7633fa1dfc243081a017c03381b1094e0efc32f807708561e021dfd0f10856129c66e84f524d10ede206805f00ce129c22e82df212e28ec43d83b590b60e7616f833f8b3a11740ad914c866b3cec3dd8541167d00be121840d00be019c137802f007a10ac0d884a708ca31ec63c92690b02) (ReplayFast.packedGroup 6 0x30641cc80cb1f020a240754047a1e2035408581110362003430a8047051e03e4065816b073234d457d8f430e661c9c92a8d9d24b62bdc1db40f98852054c1448d531dae08d48db8196808f06c4878810b022210a4039800d1f0234d457c804708e210a403f8235273e03e43924111801a310c2088e611abe00f408884710196054c03e822f8e4a3cec8a141ed9f0239d20cbc429007a01fc94882350e4a1ca424b82510f761c8420a8417257e11b406d89fe82230cd400e822681ab43c403d800d1cae1c9479d81850146035408581ed1abe2d747a18b3f02220a3c0bf9293032e37120f6c0d5021601ec051800d21e2061472b87251e7642ec5ee8a1500863d0c59f828f02fe044462c82bf17e6065e0aa90c10c9e079422888190c6d044679d8b3f02fe3d0c147810b08fa166c8e993350c6a18dc0f381ed084a176c37386eb02d60f8c088866881ab395c3928f3b0e5a1e8c14390f1001a065c6af8e1b188611c402191d5167e053c0388dc502fe3dc4290931b01a9065e72b87251e761cb43d18287001a42ec5ee8c0708e2010c59f814f232a034c0bf8bf318b2148498d8f7107ee31720c2cb5b2176284206ac34d01964c6477a406b801a01ac59182df01aa0a32086d3791b590356006806b16460b7c01382130402035474492550196094c6d640d580d600346a2804308822c8c16f82130e4a1cac79d8f611e860a3c08680d5002e012430e843d1d521f0c15f80cb1b5a05ac39f8b4f210903560068d451e762cfc0bf80430882043c59182df004e209c06a8ea9057e36b416c835903090436035800d1a8a110459182df042601ec70080a5055e3f0c75480490c3901ae035802704260034087810d002e006401c8049032e08bc14480cb02d60cd47d9879115f64a7413e422f8b2a1104087800d1a6a01fc2e2826d044e3da43968d7901960b8c3d183c90d92054c1c1419780f6003405281f7261a34d46f8856508e20d240698b0b1ce90436220810f00d6009c03d8213001a1ffc8868827014a34d416f8afb0086043414480cb04a6367492a82bf0e4a035473a410d801a010c57d82df004e01fc8b68725051e035473a82bf1b3a4bbc0c240d59e762cfc0bf8f43051e010c23887bb08fa18d431b93350ba2178437584250832209c25d822e80e3386c8c68ef080d7395c3928f3b050e0e94006806b00e2005c00c804904fa0a3c06a8f431abd0356220810f004e0034154842b061e0c1c13a86ab0a2e18042d78b0f092a14cc0644071842601ac220810f004e43f4413824500e20bd400682131cae1c9479d806b04021cac7b08197004e043c220882721fa09140388261090e1cb43d187710e4e0a1c1f7827908e2010c59f817f021a0afc06a80cb030a054c5378ddc830b02d40aa915881ab140c06a92ef09763dac0c2410d82fe01d478f82830876032c0b580d5010a09fc08684d509b23e644d6443b82a64c62141c17f069a0a0c16c81f11bb204843874279a1fa09140138487021e35d413c80b3004607c410882e3018e04fc0b58a83019509e68358d79010a1f0c0654197a1fa09842208827004e121c23e843b033a133494783170166040a038ce570e563d843928f3b0e5a1dc4143800d051e10ac7a180b3004607c413c876f042216bc17192f50c1a031c06681970d8a04fc24a85a31a1d01ae220810f1cae1c9479d802700f60034052807100d64efc13a804904fa10ae147842b1e8629fa21dc44108fa4a3c21593410c3910ae147929d1e8629ea109c00d1d4e10ac677802d0cee00346b992e91ce6367c065828508c2437c717849325ce199c6eb85af03e2006482187330eda449c109442b801a3a9c6b9842b1ce617147c089d5051e032c144916c885700342158c57217643c4777442b808600345c48b87027639cc1438e5722da1c941478f3b0f762cfc0bf842b1e2e063c27c8dd71c5e193c9778b4d218212cc251844d0dba17c2215cb87171204ec739828722da0a3c02184710d79104e362841287ef0d341fb4413957e14f2208c5c50b8639821fbd3190195066e1a0859b03360efa1f9c3cd0b2207021f8c6dd21ea196c4f943bf88fa113436688230aea4d7c37384c720d63efc2fe86010bc24b421dbc3b50c1e148c2928fbe876b056492943a38b0633d21c5c359106d0d5692a921f15290d260068df1232a3672153c181028a0a9a19bc18113310c9679d9335167e114432b431b892a043216bc18f0af10a9e43985788537010c006918d208637620abc043001a3cec99a918d08fa33c204ec46122d602740ab911682df05bc8b5428d82763922129d31b1b1a0d7429084b304a509be92a8bf284a719741778527016a057c06741959f32415a05ec0b50045024e065883d209a3802036c033019a3444175400d832a0032031c14905e5011e15b82b11e9e1cc47a1400d854e011c146826f008e0a3403684bd0856018c02e806309ae04fc2158043001a0c6c0498033017a3ac484c83b50f623d4433882451da902f6031800d0c7e144414489d51db5024e031831b09ae04fc2158043001a00cc88e8a97266a091438e87af0bc501b6146842b008e018c00684652442024c09f814900da2dc438e8721076a3cec3dd87d110d901b60318047051a024c0a9806d081a10ac2329221006e010c1928b351666160493492c10f9a3a6c3e840938856)))) (q (q (ReplayFast.packedGroup 6 0x2f140548cf507ce10a42c8892f125213bc27284db09e224c4495892d1426236a083c089008e00345228a49005e041c2dd82db25b2007436886d70cd2128c17e4107805e02c62e281f901621832044c00d008e33040178cf10112328409d82130b8a055c646810701962a3c0af82ed1efe4b6499092f519ea44fc64d84e909da09ac1e683e9247e02a437e4107994216140838cc082af011c0068089194233c409d82130b0a140c0178cc10306051496c8cf50d8a41a41f9413b808e00340448ca119e200bc11b8c8d0306171432580a5034e024c1f388f88223052c6464089805e011c0068111178a00cc771810b19b610a409d83eb092a0ff404487ae8277003409d804719e200bc0858399019604445e28213007a11b4646814b23460b5c63b413b808e00340178a45149205b4256859d213a44ba088c047001a2914524813b005f0444869802f0cf20446023800d196233040178bc521e2336c7a9871d022233c423e91cb18ed04460068cdb19622f142148cc1049a04440068bc519b610a46588f530e3a31dc1928196822332845008c7681130c9463b402f811200bc00680471982367c065821308c2437c700815105be11040878d45003e3aa48e98156805f00bc088815d0d7104c623e82cf0a3a04c2088c02f022205c68e9813082af118423e82cf251e181c2208fbf02ae23ac2b5866b21ea1a9c27d413188fa4a3c23082df02c904460178089001a118486f8d9f06f6032c1098a810222343c6918d75030616143fd92fc822300bc044846121be069c00682131502367c1bd80cb026239d46ec8e31050a0604088413188c2437c0358b3f0e66408408784611b3e4b9c333861100321b1487e821920464aea017c0470112084c017800d148a32c4524840d01d2328409880cb050a0f1c05283e7122104c60878441016a009c1ae815f22ca03242518fbf0cd23f2c05293be820f05447cd8c7681d3043c22080b5004e066c1f581550966128c074835d0e7e2d3c33486f124fe176c835863108a24bfa074c0b5021e009c0aa80c707d6128c2209159266e0c3418484c509a62cb47df84fd0a4a0744860402f801a00bc6508c8d18ee0514006904303021cdc3b183f319e900be220800d148a292463b804308e2041c64683a519b6009c017816b19ea04c467891d30b3605941df819d033e1874074929d0f261e420b2c6070cd904c6284818f0262160c399873720421ec43fa85670dbe04e45a1860d139a08fc2d782a90636100209cc6c5229e4fe2017c441001a29145248c77020e323428480270196052c09c91d30b3633d41e48157077e05fc0ce819f005e187459680ab0606071c0e786ab12c61c244b241578c0e3efc1f8860a8273003464680cb029631dc67888450fce29bc67a4089808e02248a2800d18ed02260068089008e4514660408988ba04e40b8815702ca02240538f72811300342ce81651b324b9c7fc80891f6a41ec34a86971742073c4de415782e2425c09c8047001a29246588bc5148a336c19f8f53085232840ab871c82e3287409c40d5804a03547fb413988ba011c00685cd030a04e430887fd0d9e032c1428cb103c2477483c4139808e17340c2909708e200340b8813918b239d46ec8ef11c6210a412683368273011c2e68185212e04e40b8c00d044e33c40b881e0844f21740cbc00d032e336a0f0c45d1fee004c43a419788e200346588bc5191a09342148a6a830b00343e281850ffa032c1428df11cea367473c81430b163e6a0c2c0470f8a00340cb8e311bb233c40c0802502f606120cbc7c50273069c006806b027106160d3811082731ff4088c09307ce25f206ac0251d8e3f54049897c80d706240f04047808e044406a82e500d5044602380d50f8a01aa07ccd9d026239d206dc45d0c162c542a340d581aa011c035800d00f607dc6f88d35232a28746ce40d581b6035472b87251e76011c035800d01f2348c0218b3f02620b3207cce570e561d8c3928f3b143a154c006829b1a1e096c6bc40db81aa395c3928f3b008e01ac00680db1c6235d450e829a81b7011c2e6806a81ab0034023806b01aa380406d82e51c91036e006804700d6035470082010f89035622e80d52202392206ac45d08963aa46a2804309f20a2c3fe80ca80e31644363853a808f00340238c2921e23a4c1158d44808f0034023821308ba035414380db00e242ec6038bdd008613e42258c5880e3011c109800d01f200f406d80470426117400690971c36357c77a83cd089601c477887370312162c3b18f5904b612b406589d31b89036e06a8287008e084c03d800d01b60fe485d807f030a28543928f3b01462f742388043167e20740bf8c5902622fcc2ce887b0a36056c09c835f20a903e684b8c4281d73b7c38f40db81aa011c109800d0b3a080484b82df16ba21ec02f40d5801a011c10980d52282306206ac0d5008e084c214803d001a18543fe80cb051201fc11a915f25221c9439482490cea1eec3909125257e105c96d80db199d03560238213001a1174208860e808f003487880d5008e044407c8bdd1832301c238804301d503e60068615032e07e482b85c5044e4b641a680cb0d8a054c07c83c70f41065e214800d1a6a37c40a78ed7226246042b082fa822300346218e611abe386c01e847101d708bc90f404781aa0034085804717ba) (q (ReplayFast.packedGroup 6 0xdc00f8ff70c22058c0bd908f0a8608a41f3883d034e08bc4c441638336118401782df02ca184436280251fee04fc34f8037003e080c0ed816303ed076e01b86c5040608ac785811f0b1e076c0c084931ba108ae0c4858903b63b249c387e7108a124c6db42039d423a7c9c387e7108a124c6d5416588c211f494782cf0a3a05920fbc59f06f2069c1c9822f13020ae44c441db850a0f1c82387610ebe1e7c79d837f030a4a5a0cdc01f03360b7c0ae81f68337007c01782df033605740e3419b803e00dc16f84410336057405281db0ffa08ac23e928f071620dc1a682351cae190410187251baa3ce43ba42359d3e36ac90f8fcd0ee908ae3fe803705be007c11582870b3e266a117c18103123742115cb1d1d420e2c4788daa83b70b7c0ae8441006e04ec03f872b0ec6076c23e85cd251e0f9c41e844f040612040a788e7038a05f40778027261a2c2c9df883a83b70b7c0ae813b00fe1cac3b1883d045208ac320800103b63c4a115c02b1d42076e0c48f588337007c16f8a4103b6007c0cd42298b261624789422786160f820ccc5af0331082e5438217092a41620e7cf0b01063b9a0b1c02502c5070e74f89df1b5500be1e89249005d0616147887082af055c728402f8f8a00ba074c13b1c8e0a2472a402f803e06140e18e9d1cd635a46728f0316de2dcc143807f0e4a1cac7b08115039e3c240748f0508fa00bc2cd8dcf0a1205240b580a904161254109c53d0e0a14e2105c027088213fc06488530f2503a600f8b7316de03a406c8dce839f0454220801f19ca39ac74e828700fe1cac7b08b7316de032c0a98f090a261b24782802f0b36373c05485090c3a14f424a905f2539070e00f81850386071e72386411ce1070e00f83a5030a066c0e181c7040607dc22082df04160a1c58e843d042616346d592550a1205243929111108a1b143838ea10c22166c1df816b104a073c4b1420b88d6110416f807f0e4a3cec11386411706082c6ea8149108a3c4c2cd816b0152187414792971e9a05fc01c8fb7256e3e32105cb830415089e03f872d0ee20454220843d0b1a3f8c1098dab0a1205249388495004e05ac064913d048a1e4a109cb1d04170b7c07441c7838e080e74f86411e1d071e0cd81c703ef350c0f0c6411ae1071e09d807f0e4a3cec22082df08d6071c3208b830002054c0f08f13015218741478f4d0072209c94e41e197061c9416f884501d237520e3c72b1ec20b7c58e802b087a163428986c91d42385c0178daa83873a443208eec833732fc0cbc64119d9061604f82d282770a2c143802a8233119c2358d6c81fb00cc176816b01fa4a12082c6db1d8102a60ce87e48113052c40a405b804e2382022d279076d00be220819a803f007c6cf801f005e124c023401f805e4d6c006808918ee0224006801f19e211f402180a9194201143fe90f119b632c467781190a4204145e280a10852472c5a4871d0f5e0d749f78cf500b60ffc549859104162452082c089001a007c678802f008a292416f810482330224006804308e202a4650802f008a1ff467782a7191904161398441020a43f408780490c3a0a8c16182e90695007e044800d0152328401780450ffa33bc00f81451726323200fc585031211c42818043231a1cdc3fa85670dbe1ccc6c9801f089210945a440a9805e011400690f10112336c52482df13ae0f745e28c77007a10a40b5811901521c743d792bf00b60ff40778245092a0b1c2cd80d103d20ba40ce82a2823300bc0e18044811300bc0228b93011200bc878800d03090226044802f008a1ff416f8471008604ec1aa87251e761eec59f8f43051e065c0bf82f508fa4cd431a8637084a17442f085db0dce1bac20c84bb0232028416485eb0c1a1b5c9c8411984e6046416383db24fe49f41904197967e01ac006829b1c6104ee0068e2f232a375a044c02f008a1ff4878800d13ae04ec0cb81c701521c9492a8088838f00bc0e1c3dd054239449cb8f9927aa18cc2f5911c832f3bbc5898c56830b06146af8b1317b9061616f815d84e611049f681da8277357c02e842927250116022813b02ba00bc16f82a105ea39440ed835f01424f8417b82ca82bb4de40178e5106c244d422481579f324f52022c00d08ba04ec0228c770086112c67880cb02ae32848c681890e6e1d8c67a858b079604f40e1813f01de471c7628e8d164a458209ec58b1db901160229097001a29fc01782df1abe017421481db17b901160ae813b001a032c022814d1be23b14145817f1d1e01fa022c04302ba04ec22e851b059e118c225800d019601141458e75096e37c2022c13b001a032c01782df01021cb439287a31e763d0c147851b08ba471c09e86110b8216dc1a686c5008a0dfc2f58ff282bb04ec0abc02f05be146c0ad92ff08ba0a848e3827d261218442e085b703fa0d7c02286990bd60c841ef82c68277011c0174107866203dc1238f9481531eec79d847d251e0b7c2388043266a2cfc7a1842502fe0a3c31a86370ba217842ed86eb083212ec2cd81090c91011e15087d91ca2377c9ea89cd008e4472044cdc500ba10a48498bf2808f080c574402f805e4ba40178047001a29245228089020e14842e280a912a2057c17693ef26420d5c11440a9808e003408380890b9a4de46508cc101960f1c017834108b2336c109855303ee) (ReplayFast.packedGroup 6 0xb7c21692af1fc61f3c143813b0e4e346c92a80451a0d03ae281858108ce487c910872501af10943f8819321b5019e062808308f60b7c0cb80670b1e3ff43d6828f251e035c0e1842d01d6073e7f78d3f22b9035e3d681cf01ad019e0cb80c5010611ec16f81e11ffa1eb4147928f00ce070e0ed8fef0e661c9c72b85dd1d2d019e0d88615085a019c075d38f038603ac6a44067885a11ac6c4806683c3065c06280831ffa1eb414781cf01ae487c3928f3b1fde076e9c78d62839f3ff41478073039e4e3c6938add1a7e1d3a0e7c42d243e4f7c3948721271e070e6a48769036f00e48f240d7a71e387a033c46b00764b0495587cf0f9a1f443938f3b0e4249540488f4d251a035c1d3824700cd0316041802f018a2f1c63c803b1ffa1eb41478cdd253e10b439987350f621c841ff8b472519064e25d8562818b020c23d82df032e06dc06287ad0bbe064c3ed81c3271e31ea0e1c5df144e2b542d791e5086a45cc81485f8818b00ec06287ad1ffa0a3c0c9929f085a1cd4390938f0ed23312062c7ad032610b40c880c5146628c40b841b7805e020c23d8bb508d63ff42ef828f0c621b7c9c791e5086a2f2401c90db0b02140c0cdd29f097643620cbd00f0105041e8f2804f020d064e6398193271e337a0c9c03b08d611ec2c085031ffa177c14786311e9a05ce36f87371e761fd43e6856324d212ec21290da823b177c0ea82a52512041e8d08f2d0d563f8207fc46b1e761fc4134929681bf052c4224083805e007c04181971cae1ca439080df189e35ac90d8425085a3cc477340df9cae1ca4390802f003e037c07f842d2436078207fc01f005e037c16f80ff036e395c39487210c82486c2128f311dd903fe72b87270f9e49a421286410e563d8408e8eec81bf190462a40c581fe486a041c02f003e03140418c4f1d3e43c472c8ee6810700bc00f80c50106064c083807301be309c6a18b1b048236ac0e192cb24a9037e02e842d07ea2fc45ed81490a12495423587251e763ce434580370b3631542c691110d921c1c61a83dd01bd041e017801f018a020c0c98107003e0b7c0cd81cf24aa0524284872b1ec2076c0b984071ab905ce23e92550e563d843928f3b0a12052421282df003e11ac01d919103023ee401b828f05ea18d431b86eb0dce43c477685e10bb61634857817283b73ba42098f90839f370c2038dd083370b7c62884071881041e0cd82df020e06de6ae84071ad9041e16f861508d600ec083925502921c94393913123223ce43e7824f048e062c0c68b0525561634322881f0ece2d5c2038b78833743c46204193803e064c0cd8c4f1cb23a7a0cdc4670b0206dc21692af00ba3f8c3e891071a85064e00f819b003e064c21285030b02073c92a81490e4a1cac4228f61110235720e7cf311b8506de5f8924717b5064e93487cf0e4e4954083d0f11b85020e00f8083020e064c6a18e9f1d4209049ef88628327007c0db801f00ba10b40c983f5068210b400f807f0e561c9c7b087cf26f2028401b858f029e073c61a815f11c5073e0cc891727961824364891c820f01cc08d801f020e309c6a18e9f163605c2083c01f020e06de72c8c4e820f007c02e842d020e064e1458192820f01fc3958f61003e10b40838193972630d2083c7c32795020e00f8193020e3a440418ea0820f007c0e790f11aba31040838ee908d600ec03f85210e5a1c9439587270f463cec7b087cf1f720244147817f1dda1634955842527de11f431b86e70dd618d42ed85e116b20b7c7768ebb02a61b2429f849502e600dc1e591a51ca105ce2cd81728327007c0c990f11d21064e233801f0336064c87880371aba31040d9c03b01a5066e8788ee68327007c16f90f11aba2d64620810700fe1c9479d890d02fe0b6486086c1089a148c336410785162e4c75d40c598ea28f451f8ce7178611ac8788cd9085a031464589df19da16349578cd325821f440c5818d0e42041c9464191831e160466940c5885a28fc51e811b02e233a42909379018a482c2c7936902fe4b043e787d11ee24fbc0d981b70f3e441c1a68ced260633320b8c42d07da00ec03b858124d2334c3e787d10322064c3d8872125c20ffc9468497049e091c102871082cb05140c084750b0a058c86e402fa49200ba0b1c7610ebe1d44098cf3b24e5016e02d832081ab01346ab40bd804e02f2049d21f24421c942129226805f00bc00f81631cd635a471280930d3e009474e813102f617340658f05050a062406a908f034d0576746933282631184098801f0d3e3a740ae8d9f019505767818e251e0a16140c4815125fa1d843af90210fe20592049c01f1c4a35a467280930b9a3c140c488f11b9e2a7c065814d1d121cac3b1813d1e11024e00f8ce51ad238945b98b6f1e06053c90f872b0ec6024c220815d1d3a0294784838b07e606046e74093803e35a46728e251e06053c90f87250fe21cac7b081650ec61cb43d18b6f01960a2c0ae8e9d014a024c1f38f092632239c193834d1cf605f20b2cf031c4a3c140c4847502260cec24a84bb08821f1a0b1c02f003e00dc0cd84610d3e00940b18d331a8605c46b685891fee184409f81651ad605ec84785431aa234340d382850d11059623086110d8a4e1c3f787651b3e124c6a890dd1a19058e0cd869f003e071c01782df03360594012869f08c2))) (q (ReplayFast.packedGroup 6 0x55e00f8b7316de053c0a48e25008a373a075c01f050e01fc12687290e424a343958f610e4a238c075816b1c4903ae0af8dcf02ae0b841fd876e81af019c017801f0106313407f8e9d049a3394781828700fe1ca43908d69251a10943958f6116e62dbc065815301ae3b9422c8f910b8616b420180eb0d02123c2818f0481af007c0418067005e31346728f031ad203fc74e824d0196054c143807f0e521c8401d805701de4a3421280a30e563d843928f3b0e5a1e8c3b8878501ae064c6e785091e124c641e486c902e60d3415e8383092a0a3c1719264832705549bc913d1e0a140c48690890a71035e017801f189a3a7403f80cb00761cb43c28b7316de2db471284f9078e03c40798f05057a11f48e9828f05260a4431a8637060a176c37586e707ce24b433489091f7e035c35384b3068905ce143807f0e563d841094157a152429207fc01f00ce020c6728f03005e31346b4803b01fe394415092ef069a373c92a8149057e1c947828f390eea42dc712817f07ba05ac085859b03d103fe00f8c4d1ad200ec6728f0301960a2c0a98e890e5a1ca43b887211ca20a848789073008e0d8477281ff00ba03fc122805527c20b1c05081d703ba252207fc1f116e62dbc108805705c603bc66892ba8107019c0178083148a11ec2ef87db251e403c66091e5086a00648d090db01fe1aac26480cb0bf202e47df40ff88f6177c3ed8631251e3ff48f284352342436c35584c91fc217e47df827706721adc35f89968107020c3fe808300ce00bc80780a302ae0a1c7538c291a8a03fc6d68359050200648f240ff80760afc07f415788f6177c3ed928f1ffa0a3c00f807f0e4a3cec0ab82df086a177c48c861503aa46840b98245057617fc1a1891082e7241c0b98339068e201c48783291235020e0418067019611ec2ef87db251e3ff414787ad005e007c80780a31d121c9479d8157032609141268a1118ae310c0a991730b5e460421281d5276217fa0c9ce890e5a1e14145828f0c2a0af41e48643103e202c48c81738bb217540f985a10edd055e6148d4500763d3423a80ffa71e3aa2075c4590c1624ec20140e98d920c9c1e5817f159e0dfa033c02f003e019c07f80eb195e305c07490971cbd03a6699803b085a39643fe8e4701d201fc7ee87250566072a07fc067005e007c07f80eb1786007c01787fd186a3a243958763003e00bc3fe8c3517b631542e68c51023a00dc02fc59d00bd04760c4814d027903fe03382df003e03fc0758a4118ea055c08e8cbf049a486c38e8f3b0b9a33a49548a0119160cfc01b4157885a425c66c411d803e31d42e68ce90ffa00ec9098037008e29041ce40ff80ce00bc07580ff21e21ff400f8157023a2d646ae89391d121c9479d92a9271a370c1ce803682af047423387fd02e6055c7f141738b0e425c776411d88ce10b472c87fd027601fc7f187290b0e1c846b8921b087903fe00f806701d603fc08e4157851643c475d411d8b9a425c77440ff885a39643fe813b00fe1ca439085cd1ada486c75040eb80ce020e23d85df0c621f6c2754067805e007c0338083182e03fc017806701062eec00f8c1708f6306c9c78c1d08ce16042818bd301262ff407584251ffa177c8f290db051e18c401c84bb0dbe436494f40ff8f5a3052075c5810a064aac3e787cd0e4e1ec407f925507fe05fc5f485af25ea4302041c067003e020c7368cb31a6e03ac08e8e4b1ffa1eb41478e631fde10b439987350e4e1c8403f82b72519047600f8e6d08f6055a075c0670106007c9c78e6c8107019c00f8083195e31b4075847b023a1eb4656411d8b02154c01d846b085a064466992af2426320c0bf87cd192e3cec94f828f05b23e6431b40eb803e32bc9c78cb4818b11ac01d842d10f9020e062808300ce007c0e340c580ce007c0418e5921e2397a041c06701060314281858108ce11ec7fe87ad0bbe0a3c698863102e63fba062c7ad271e3992041c067085a3964062846724d248843e787cd0e4e1ec479d807d24aa4b841ff813f02a612542d78ffd051e183497a8fef010503169c7842d00e60b7c7268b03160234e43a793df05124b2c6fa811f24aa01146d040839a323414697810b24b2083a033c02f0106031403380eb143611ec16f8ffd0bbe0a3c3ed938f18be119c08e84250bca107c944832117be00e43558f4d1fc21ccc13887271cae30aa08ec7ad188a01741a840eb823a0314033808305be064c0cb819b01d63ff43d6828f1d2a406c7f740eb88f6109475e80ea8337065c0cd85870f5a3bea0cbcffd051e073a0c9c0670106064c0628067010610b472c8d47036e44e208ec0c500ce020c08e803b271e065a0cdd2ab0f9a3cec8a88fee832f1eb477b842d1cb244e475741938f5a358208ec08300ce4e3c6bd406780ce0314041802f032e0474235847b032616042818ffd0bbe0a3c31886df23ca10d401c819b21b5064e2358ffd051e064c72b87251e7606dc7a64193a71e30b208ec47b17aa177c72b86310e4a1b7c3f88435271e436c5f084bb08ce48e2049c46b012503ae08e8ffc81af15b42cf4067818a020c23d82df00ce154c23385810a063ff43d685df051e4a3c31886df01d6403c06b81931f721ccc39b8f3b0e4e1fd43e68e890ace4abc015918b008a37f20c9c1931a81035e2338e57050e1c9406b8fe28327) (q (ReplayFast.packedGroup 6 0x15400f8139036f18ec3208eb4827301540e181390c76007c0d781b70c82352a0dbc01f036e07243208cc6839319040068eb11d4606d49238db0836f048c3208b291d6203e461741af8c82393a09cc055003e18ec3208e9880ab30ec0e18055026f208402f4107927a01fa02ad09300a9037636481e081371bd49a4827e80ab070c00f81f3036e0fb402a83dd07be032c109809b178a041c6778c7719e633c4281803b13b604240658cef0d92140c3f38a6f0a6e04fc3d4409b87ba032c00f925d07820fb4744828b0e5a1c9403387a31e76026c62c8d751e2e11dc7dc86c902a60a3c438837e81370f740658e890e563d843928f3b051611cc37087c318ae35cc954890d1f72375c0bf828f04fa247c00e821b03ae140409b4055836e0fb40f981c3003e0154065821301ba2f140838cef18ee33cc67882110a0600ec6468109019633bc3648cf10a06041c3f38a6f0a6e04fc24a80b502162cf406890e91f461bb404d410988ee3cec17c86e281bb3a24145872d0e4a1ca439587a30e423d8406e8c570a26316206ec01f0516019c79d805d00e601d41f681b1085204245c78d751e2e11dc01d8fb90d92054c048828f052e09fc13e82c7069a07c4122837f0e1e015c06e81de82130b7c23987c303ee35cc5c4890d1f724aa40bf828f1bae09fc13e82c706be007400c82311e5a0424885406780ce3c6202ac1f305be007c02a8bc5020e31dc6798cf1149208440228c8c80ab007c16f81f300aa315c62c8c5b17ba28542c1804504de2fcc39287f124c501560db81f3003e0b7c0e483ed00aa2e446ba8f1708ee01146ec8a8124aa086c3924055803e0b7c0e4805d07da1b8409c8d73171200ec4ac86f3008a375c54c82110c3606bc386810b13660b044a78055131d0846954932924c504e600f81c90dc2160c281813914fe05ac50b88e9042104e62c18503003e0724370847300ba10a421283ed00760afc10d87250fce01f44ac86f302720ed455084511d7a2dca09cc13f1b9e0874085813901362d0c30689cf09ba17a420d421d8d8a064c29a809b09ce26e210dc0751e761e2c30d8fb884234444383896683933c645cc8d771e3a00ec15f93c4836f07cc7778cdb188606dc7788d5f0422140c01d80cb057e07246e292790dc907ce0e1801f03e6087410d863b043d03ae22680ea843f048c10f8e59187a319463082218516144a10dc63b043508760f9863b0386007c091821b043a087e63e8bcb149e33e407c8cfc843b007c72c8a2118ca2f8c6308aa1248e2fe210dccb71cb2307a0f9c01f043618ec77e8ec31df2338436481f28437007c31d8efd1df235946248ce116c600ec15f8aa11b95084e73a8cb11ce6054c36489b084233bbc66d81b71de21b2428181e083933bbc66d8b5d02922a846e241c38f1e007c1214171886a05c405f40ff81fe1c2437f897480cf144c78e402f8742353200fc02f00ce007c2e281c30392415c7c0838522c60882038c50700e1083e144843a82cb14240b24205885a2c9a101c45d10e9074e03d81d2839f0cac5d741938e0e064a0e5c04f2215071e22e86d4832b1a4c7a44157886a189208cc68f0d65007e0178ee3005e19ec00f40c582323c1423a8d68803f03142e68157005e4ba403380a3003e071c2e281cf032a20b40e541cf9e1233b46b88eed18aa2e045be89eb0e9d031601785c5238e007c0e3802f25d2019c0e780a30189073e0ab8194835f1c3437f893481cf039c0d74195805e171496c860f223a11741eb86310bda08840fc8af482af00bc2dd85c505be44740e791d3005e171400f81c70c964ba403380a304060316062819502ad03167848f0f19da35c47768c55087a03147894203805e4b642e2911d08a617b4896802e83ef3c0c3468ee683e7140c2c081e182a644420eec65b0cc61b720edc0371c49071e0e1938f08f6177c22941c3a5b200ba023c0470386071c4d38e3083ab01ac4908d22839f4a3c30686d70e35072e0e587070e1625120e5c9310e0624ca0e4c38920ad011e0238b071c69071e2c585831c5d070e2c9821b0b0e38da0dbceef0b063bc20cdc4e5083902fe8d087950641004605f8010832f065c10e892506ee243a0cbc8e511c60dcc47940118022087a0abc1570e161c044a341938df21c144e04173896603420b8c69b16ed055e49886fb1269044606593c9022233ba083ccef074633c207fc96f0df625c204dc9c30dee072438189c480cf4d6c017404786f2026a017c0671b3e011c033802f0fad011e023849300cd03e60c8817081d7183c7d68bb08107163c8d54067805e007c03380831cd632c460c847b01fe213c6ce8d35007603ac07c810700f903e63928f3b0ae603e2075c02f00ce020c60c8d35007603ac6588e49003e39ac07f884f1b3a032c81387251e76173407c4107828220846f840ff80ce020c658802f183203fc7398afb003e39ac16f8d351ffa0a3c083814f029237c40228d9c820f01f43928f3b271e44aa07fc08300ce39cc65880cb02a600bc60c807d0e4a3cec00f8e6b1a6a3ff49c7939a81d7020c0338afb003e39ac16f80d79ffa0a94083408381ae1ff4033802f003e020c6268ce501960a2c5b780d71ad22dcc03f87251e761734782938d2552389419f8dce81af019c017801f010631346728f0301fe3a746b480a301ae055c87880eb1dc9) (ReplayFast.packedGroup 6 0x75400f87fd0196038437083cb08ba2cbc0ef8c7703122874050893502ba24120efc01f01960384370814d143a058405088f483ab007c3fe80cb01c21b8428c81d5034e117459789550a8618420ebc01f0ffa032c07086e1079611742c58b2f1382075c0f081df18ed07862c5814d02c225c20ebc1d5034e262a070c3cb0b1633cc0a6807d0e561d8c7ac817f03063b146ed406780c2162c0d78055003e167c03380cb079603841f3819302a21b2453789bf0fde3ec43b289c10dc235dc0c4813c83273c6431e8ea681c3038403081af00ce032c1e580550b3e162c00f819308c22cbc0eb8f190dc227046b981df831205744c541d7803e118459783ed01960f2c2c5850302a229bc3f381d70dc211cc46589c10f16186c4da82c31281075e0a8869f003e316c0d48d76832701840d780670196064c677814d1ae601f47d4811c8327064c23986e10b16140c0a88a6f0fce1fbc3f8872f0ace06240a8807d18ed064e2c5801f1e3233cc281815103ad038603081af00ce032c00f8eef01c205440c9869f1886357c0d4c189271a46b409e41939dde054466d8a6f0fde1d9408e8d5e80cf367c0d7806100aa019c2cf819308e61b842c5863d1d4e3304281814f003e43dc3f985630ace12ec0bf81831b5a057c50b82248327162c00f8f191d56140c6cf8cf3029e4b5c90f86c50e561d8c12d83f31bb605fc5d893ee81c33a4c31e8ef280cf367c033805500c206bc00f819301c206a2037c06f12e1038616f859f0b16007c4ac86f301c2292463b818913162ce40d340e18de611cc2cf858b00ba10940708d73029e25c4281921f0e4a057c3f881d50acd0386379858b031208ec4c580a1034e06b49778359009203841608877050106a600f858b1e3233cc281814f243e444439586c50e0e1d8c5d881c102fe060c9f78dda8327162c37086f91e3233cc28192d680cf01840d78d9f003e3bcc23986e11dde162c033406f870e0e340c989ce80cf336c2818d5f0312110c90f406180aa06bc70d8061228a018400f8e330ffa1b84650806f00ce1c3403087fd003e38cc370845d003e2cbc0658ad305be471c12a91010c2216dc2e0847f1be21b3c334828b0aaa13244d281a912fd01be22e801f165e3284065845d15a60b7c00f91c704aa440430885b70b8211fc6f886cf0a8619a4145895f0aaa1462033c0cb1942117400f8b2f135e0a2c8a08df080c3007c71980610c7a3802030c04700c21a7c6038d23003e38cc1088493152901867178503008e3284033801f1c6638bc28186e1194238bc2cf804700ba109403081df0e0e2b4c16f9111027e05247dd8a9480c3007c92e89af07b60f5456982df128202841628027276a42144c8806f1be2018410489b683bf167c0238139803e04e44e041af8c8206ba0e4c45d00fa04fc3068bb1267d06be0e481af00aa007c31d81df03c2451466341e1a28a007c2c3863b03c231f4006818919d6334c9f48bca83c3451465341dfa28a33820e7d395003a26aa0e4c055035e007c31d81c9039e3ac46638d4b1c0e06246cf81df0055073e31d8587039e18ec2c381e103ee07d434f8cf918fa33540c481df82a2077c19341f788ce161c95787cf0f9a408479d938d1afa3dbc6ac41f58b0e30f45e58c6117c60f2c0a884610a0606243fd81c083c300340fa81e10d3e4fa467541f588ce4abc3e68f3b271a367c63e41e19b3e2f2a0e7c12308ce329c71c8ae11a52118434f85030ae203e49578df70f9e17dc8b741c988ce35946708ef91c423a640c4869f18923f5c39b8763064e367c76141af839201ec2c38055003e18ec0f081cf1a96381c052800d03123a8c6698c2f087201347a081af0ffa07dc01541cf83c218ec0e48055003e396402e8427039e1ff40fa914104e6084c3a98d6e8427007c4788a1d1b7e368c0fbc11d1f523a220facbe3187a07ce08e814d1db1078631d81c900aa007c7108d650ffa3b0c08e814d0ec21c9c4d191411ccd072631d81c883af1b2488841cf9cb200dc9f48c0c839301542cf84670b0e007c0e481d703c2073c02e8eb12442381a0e7c1cf084a01f4392872b0fe21d8c7b081f303ea35f408e8eda83eb119c2c381f483e738e43e18e1483c3073c7108d651d863be408e81df8fd229ba0ebc07b003e075c0ef8eb11c0e02940a7815f11dd077e2338e5900ba109c0ef93e91c5635bc78682731216034a0efc57117c631840498c5283af38846b28ef9001a3bac049c14f127e024c3628b428393161c0e481d71b62352c4788e0683af161c2cf81a703ae01742138f8b009a38ac6b788f11ba5075e03d80a111fe01ac6948d150d6a2f8a0e4ce211aca3a646e58ef9001a1ad44ef814106c63bac624842501de01347b140998c763bf2033c0dd0195015600f80550132019c083cf1d0c7a3aa2033d0d300ce18f408341398de64d24042410780ce026402a81c302721ff40158cc11c9204ec5918d4505be11cc00f807f0e4a3cec9628dad02b6146c178847f020e0134762817f012a0a3c9848361169a46242528f5f0179041e6a28cc100fe1c949628dad18524a8c083413980aa02640e18e4919823514753822101962c8c16f8045248e36b2033c09900aa007c7558d7719e6070c73b8137003e395c392828717322e5478c80670196011406c8dda8133015409c8b7501321f5a09cc1c3026e))))) (q (q (q (ReplayFast.packedGroup 6 0x2460068e5e808b01145d480908367456c8f14091808a3384006900f19b1011604880450f1e0b7c0d981cb01421edc267821d1d1218ec3928f3b001a3bb41018d66843b3a2431d87251e760a2c6b386151fde0a3c13f86f50423188c48f41cb801a1edc26781531d121c9431d8eed039607d623c84351d7a17720e5c7f11e7618ec23484351ace3bfc7f785810a0624fc14786c50c4609f45a18563003247b20d9c00d008a1e3c0e5801f1aca3bac761846b0076054c74491910e4a05fc79d8fef051e08440fa81b303ee3bf2108c00d003e3bac780858d01ba0154280859b213d083e0238f0083eb007c71041cb803e399a022c0450123007c3bd404585be07d42348045243e18ec3928f3b1e72359c3458fef051e4bbc6e6404589c21d5404892550c762dac0228dcc812300ec1ee8469001a1c943948f3b0e423fbc048863b051e05fc163824500ae03bc4ac827d003a3bb4138825f03962dac19041f5841e007c0fa420f801a083c00f8eea841f0b7c00f8b631aca388401d80451b96495415f87251dfa3cec101cfef051e07de13e801923c507d690f87251e76053c6b2846b03664d148ea8efd02fe0c746e541e194461c920dac04719c5066623981830b0a01e41f684950932125c6e084bb12d20cec30186050fe61fe43d290210ea21d943cc938714da0d4c0e0419383324fba0adc46125ce18442d786c5247a100205dc1510b0a056a017c1f920ae00a41b08015017609648024011a2de00a47c081f9005e0e84008887882b706247c98eb2822b11a46a5410d88ce0782081c45d0b3a056c111855513ee3ed42558f86815300347734085874a02140da91e900a902161d280a9003e06d4042800d0c763a8a042c1b500aa02a47498e9d07a23304042839f1d4d02162cd8d450086007c7558441022a11c459182df036a084403e91910e4a05fc79d8f43051e064c35586a7021a021413e827f210a00740fe81ff06b648dc081410d8422010c2389191163e154c01586c9021a01f43928f3b1e861cac7b087bb08e2010c84385090316180c30286270a7a065420c419380fa1c943dd84fd09fe12ec24a841906ea444a054c3a5036a01541cf81f70cf60f440da801f015218f467940a9836a01542cd81150882210400f863d032639dc7838d77172a0a1c72b80a922da1cb4395820303ea0a3c15982b50f463d84284820f019605ac042906b12ad083e364820f070614f41a682e3092a49920fbc641036b07dc0da91e9001a007c1c88f1484173e041d0932a841311ac8c841f787a210f467a81b5043a07dc55d8209019507de10e81b504163c6c0a481f684073c640a48202843b007c0da8d791e4201f43928f3b109a47a478442138786092c15e421182920432105d379022108260a393791bb9080e9bc8dda83eb4de40fa41f7a07637720facddb1b9e021c687417385de05ca0dac3d1036907be0068cea83db070c73441e188d61f520dac11503c2013479587c503c210f400f81b5075233d20dac04d022a3cac00f81ed036a18fc6c28f271e523a046f3922b1cad07b678f8d791e36013408a8f2b1cf2395c39280d9036a37720f0c43d03c2007c006863f1e2907867848cf5003e3c8421e811503c2007c79083991af239e4143808683c310f44f580871af1077e747808083af4b148514133a21a04ca0eac10b02d607ba0decbd103062f3a0dbc06b012106be0068c74833344fc5048f7e82bb11d4287814302c642b209cc1f922f1041e23a81b2813302d46e9406f82d618e2036c47501a5019e77f842d18cd01868788047808e018400f8107008e018400f81b6808f011c8a2804708ba018402a806d1c6233c4037811f07960264033857f21c10266030806d19e23bc402a8e3100de047c0a6807d0e561d8c39687710796011c22e8dd9013206f407791c710ce080c2d78e75003a07c4009828b0415038623b91d4813338c40c08d7480db0184036801f008e02643fe811f0b260f2c31d80e081eb03d48e340e1823e33f4033c14d00fa019c395406d80c2015400f806c8133018402a801f00da164c037811f079618ec67e8de525661cac3b18f5903023602037c7fd008d01b631d8e3c808f018402a801f008e01b4070806f1e2e124c34f8c59003e3c745408dd9028a367c08f86c90a7635d43f38477138d01be249869f013218ec6f28c651c263602036c055008e018403780e102722e4478b8cf1029e487c396872b0f461d8c7b0815d023e0f2c364832710220714888817f092a03bc2808f7b016a3b3c074834d05160df473a81ed05c60d7c14e806c82bb2e4416f8b38827303840378055008e0b7c030801f0c763bf467e8f230db2487c788872b0e4e3d843e78139023e20a4957815c82732eac59c40e180aa018400f80e081ff4fa401b406f80aa167c0238061003e0384037811f0d0e05f41e5896324ba03fc4b8834307ca0eb44b0862303323c72037c01f00aa0184070859f008e06bc7788f1d1e2e33c41f68a81029e01d409c925d03aa25c403789af072a0e3c73a89b704122a9c4c84139829e007c78e81d702721c1c88841d780ea053c0eac6f90c32188422341af8c76066677e8cfd1e461b640a7921f1e221ca439587270f663d843e7819907fe10b40aed3e918c9038671e863b1c61019e3b192a31eb101860339145035e0184033805503ae) (ReplayFast.packedGroup 6 0xfe40d780c1035e002c015808b012202a41fc80eb0373011c63140eb803e00ac0cc807d01d61cac61e8c651ec229bc634419982a6087a075c02b0c76000431d80eb03863082075c28b016a0554874819903a203ac86041afa6f20242054c0a9035701741fc80c1808e2f32054c00d00ba4b3c5e14091803e00ac0d5802b015203040488bc7177e2ed45e488450fce08ea048c02b0182002c045801f015206bc03e8725012206d65f1884518c9024603e863b0e4a06d40488be4836b0fe45f281d700cd06be0ab80c100ba2f1c5da8239179106ae8aa8bf8833718ec610419989022572054c02b001a007c0548177846e314a084c00d0211055e02e8bb6821301745e140c18e9205240a58bbe811700ac00f862a8057022c084801f001a00ac04580c1141e3a8a060c08b0181045622e81ad0cfa12b40bb40a985be07d2015c08b0fae022c084808b0056002c0548cc31932022c005842d001a32fc00f8c6f13be482c10e8c848153045400f800d1d3e380c2168eb108d2351c01d93cf01524aac0d9821504110456216801f087a0454910863b1c0d04260058109087900ae005808b087a00ac084c3f9008d00ae045802b146a0b7c00685dd197d00ae045843d001a00ac74f863b271e3ac2015c08b087a1634005842d0b36022c00f80a3022a4abc3e787270f6201f41fe83ff027e054c24a85af005606ec08585cf25e60752061c17f0335022e0459145001610b402e80c3001604241fc8156826f1f7440b41098186002c08483f9008e00ec2168cff242632a2084c08b038604da061c00b085a017404580c3021105de3f18b548213283c0d740c3801a022c00582df0212007c06141098116283c084412f88ba10d484581aa8187294467581ad0b2e19f48f184cb086a0ef40bf91a1256a1aac756408b803e030c045800b05be04bc0bb810d085a30ec4179269240e349a0c8c1450306454c0cc4177801a05dc6b78479151a074a0bbcc3b08d210b40bb882f240d05de53181b5006d04be061808b187604bc005842d02ee20bc9b4417787f2011c2498a95032238fa097c00b0116030c61d82df02ee0034216802d1b3e124c7fb813f025e277c6e98aaf036b11e40e9412f9c2a2a54284812e82ef002c04580c3187610b41f69365007611ac03b87af0f663cec3e88fd7253e4da40bf861b244a0c443c540c3836a022c00580c31af630ec69284e30409030e005842d036a00ec0458c3b03ca05dc216803b08c201dc1f6860f0b5e0ffc06187af0f663cec3e88fd7253e4abc30d81b90f16155c71b41e59c72484c79141b58016022c61d81b50d41074e230837125ce103c1cd41b58aa605dc0da8e391e4e164c1068cd2836b003431d8f0f007601dc21683ed08f24b9c2d783ff0f5e3cec94f861b0f1614041cd417788d611a46be408b803e022a091c4cb0af903e60238d008117002c216805d0116048c00582df18fa03e40e18cb681f333e40068ceb149e294407c8cfd1a021634669817f036617746498e13194d022e005842d01160174084c00d0c7633b2045c00b085a017442a800b16820424050842d0116002c5a08109085a154c31d8ca913be482c0bf822882eb099c8f185c5209d04261fc82df03ea04240abc04718fd042601d842d07da18ec67f850324d204243e6408b886a2a14309400b803e002c045873c8017425c045800b001a492c74f40a99b5e074c70181812689022e04590f10152003462040a9a1e2022c0058c45141e011c6254091908a047a045c00b0122055c0ba8c370152117c0454175a01e055a045c1770115055e048800b02ae30dc8a280a882af0244005846123ea118452d8d611df2124c9068e1d08d6371c8ea87370fea055c77b8deb1df5055e8f1800f00323fdc0ba86668123007c878800b036a02440ab800d1df235947758e2103ca4d140a681411d862a7c6e541e582fe062433e8efc82af055c3fe8c12835b165c98a41578eaa06d405084cf09c2053403e87251e763fbc14782c904fe0b2c13881ac81230b7c00590f103ca07b40ab845d220202420f6c7fd0402017a0abc04703d902460488af102ad07960068ee716be17740238efa836b33740068cd9141e06d2071d00923a20a7c07141ad87560f92071c0e30359002e00581e5003e00340608ea283cb007c005924b1d32002c060419b82aa042c86082d903ce07942288385040e034400784d5033508fe0a8814b152908260bf8208822b11ac08a423b94de2f3211bc63b18a908c679d8230846b00346294231831208c410141bd80d606f2117caa1045e4c6a118c61b252d08be2288ebc845710bc2504229992a06cc67f422588f215a20e5c43108f24b54265859b1d7a01440e5819f1d6e02fa111c5c726f9088623385810ca1002e878800a843f018400041cb88f2166c96a909f001e1a120dfc3dd03d1045e08b9326808b007c6b7400b83962aac0228c3b0396138402281cb0926367c29483330b1e11a43aa803b043e0384284818115161ccc0b181c10af206fc31d800b204203cc18a90a50a760f3c302867306d21eaa10fc63b1b9908760bf81b388f206ca0e5c1cb189200348078c408407140c5a241cb808a30ec0e540d788f6035c21a8ebc83970114006801f1c423594775858f08d6083c2308d651c42478c0078ff7027e072c230908a8397372c284836b23a9)) (q (ReplayFast.packedGroup 6 0x8c477f40ed8192001c609403f823e001c005863b006e0034235803f00ba10948f480d7243e1c9479d8f390d16002c13993ed23d2003416f801f1baa009c08790fd161601ce93f804b0d561212020c4cd034203b201fc0c9001618ec00691e91dd9001e31d863f087a04dc003805d090201cc1f681030c7600dc006846b0ffa00040a6807d0e4a1fc402080ff031246ec01f40ff801a039e00593e91e25010622e86110d9e183c09b81030c7600dc00682df1cfe03fc58688f11f7e15546d24007826e040c31d8037001a11ac06487fd1cd2039c77f8b6916ca00040c4814d007e001c8c8403f831201dc0a68e8923221c94395803f00823cec3f88763012a3d6414c861b0c460f1428541378c7e18ec21e811f8c760034005869f27d233b2081c1c7001647a422e863b001a0b7c30786111706040a086c01f1035040e2db86cf272103fe31d8e7081cf032400585890b263bb48f48efe806f039c08180ff006e002c026843900f602947e14103803e03240738103008e3904005810d0d3e044e0648103008e0e42086c0c90206011c0738ca8821318ec6b840ff821203fc0054109a126002a081c0e7001647a401b40eba3d207ba073c00b010a027c00590750109035e31d8f0e81930e9400540c1a126021205fc14f21450086005804d04e643f4005d0f1003e00840058789004218fc00540678b3a05b47c184ad0216452c01980c903ce46a400e83af01cd015600b803923664052015c4ad0a36058405a8033227e42e481f91a90f4e0c82010c01f0056008411a8021001a00ac11b402180aa367c01082ad0fae015600f80670056215c02a405180320144140849104f9019e31f80548057019c01582ad0fad01d682b8f8105e20ecc89d406780ea019c015801f0c5d02c600f8d00813b07e4048d1792259022e3208f1480eb00ac156801f0c7e01d41448287011610b423582b1056e23f47dc408b9a7604e49cc4075885a01fc3928f3b0e521c8403a801f0c82361203ac86f1fdd019e31f802a80ab00843fe806700aa00ac0058075003e03aa03ac3f903720fe403a801f243e1c9c084804700ea319c210809c80eb011c6074067941e0154010808b0056002c16f801f02aa019c03a842500f31df4028800f002e11e475e895102be0d5c3c880be80eb007c075801f06aa1c9479d8f3900ea01e45f18bf908d61a2a03cc4690c76040c3458bfa80eb007c2b8406787a6007c0aa815700ba030202ac0550056007c006817680ab0084045816f0042022c015800b00aa019c212822e80cf01744f48aa080ab0084410800b011600ac1fc82df00ce01d423c805480cf0084005808b12b200ac1fc82df00ea109475e807900ab01545f28c63179a2fec923806680f31094010816b05be29940f58017001e1e4203ac1f5035500860109145003e0034015817700ea087c015808b012201d42b880a101d601e408680b118ca07cc63440b1829a01f439587630e4a3cec31d8c670b120624058407982062f8a03ac0750042058405a8b0b21d21bbc0d640758042451400f800d005605dc0488021011600ac507807900ea300203cc10d034e028403c8bb717722f245da81430a1e060c2c4819702c623fc47b81c10a860dbc4814079821a037403e87250e563cec3b1807901ae2fdc5e7806b0b1202c206bc07d0e4a06d4544863b18cd01e65e88a95108a302a03acbed177e30f4544811e80430084249808b00560b7c03a800d189e035c0aa407580420244045802b00160b7c0068075186a403c2678c3c80eb007c00683ed0ae201e403a823517b6006c62840758ae201d45e5810997c6024c63240758ae20fb403a8bc900362ed203ac10d07f20fb4039805d0c7601d400d8066816302540e08083851e0f041654075a43e1cac7b087250fe2054403a858f001a0fb45f089ed0a0624fc08991c107b21b2c24b86030c3220042b381370ac501e62b8815100f208d4084863b279501e62c780a1010601e45e540839a2e163c0508079a43e0174395876308f2109475e81b302fe068c0d081c107821d02010c02b0122002c010819901620fb400f8155003e11840418bad035e01e45fb8bf9179e364c2104079975a020c230801f00f206d40cd407988c2020c0d78bad00f2007c08686111b261b1439987f30a761f9c79c878b0d16186490c8be0835f2eb45e88a95181621140cdc6110fce2ac20ccc0b102fa065e05081a711be06f46058bf703022f82058c0b1187230240a18bf4816308fc3418c0080430084048802b0016007c230800d0cce006405891e3279618ec62940b1803e0554058863b17c62fe44ef8c0c82ab2a6c63040b1981e2f944ef8bfa80430244015801f01d6007c643817d05ce01f43928f3b1e7202c40aa828b180230e45f68bd700421a2a0aac19b183d040e31d8be481832ed44ef8bb8813b011c5f24091801600ac04880c105be02741fc801f0a360bc423f8103008e289206ec14705e503060489141013a2164048409da6f200ac16f8091141e027422e851502da299c8c48fe7094a02a6367832c813b0034506409181160274015800b07f206bc06081af043e002c01581af07f206e4005802b011602a404881af003e06640aa8c650b02140c06e8c6882ab06ec1fc863b00ce24fc5c581c30d8a276c0aa81968377007c02e80eb9a2e2f2a054c02b0016) (q (ReplayFast.packedGroup 6 0x1fc479d847704050c9624f8afe863f4a0454a402f9f0207e4147829f1e9a3d0c992803902ee050c0cd8029005e008a129c31d218a094a101c5850a060624101862923b50bf60238230845711640e7838121f619a4402822b05fa11fa0e5c19704120a340e5431d803e08320e7c6590cc60d840e74303a31e213200ac027016a415c0fc8f8106be0054829830286370a1c07542d788ea052c16b4313a32a0662188c80d167d0c2e50c830a820346a40808d86861f053493d430b821e009c2cb84ad27ca4bda184c07b026a0ad48c840c588e20312183c13f092a444a182c2df02d60f7407e926103d2067c12b42fb845206840c784d0858b3f642d44173819e40fc17d8b2512e502f6087815f02e602f215ed08519ad00160028216826b0af416240bd816a057c39f831306b204d49b0866103fe40e41dc80bc85e720e41794301830225f2179c2f315b22fda17dc0cf207e4d3217cc17f03024fbc13642f783762c2c10442f586b24bbc2ae8756817b421405e4135816a057c1ac831312da0c7c18c8134828b05140a7826c857b060415e416783ca0a5405b854a80cb0d640af83130502004c03240e381c6059a032c0b526364bbc1ae815f06b2148c14f813526c20a0418f806485df46540e84255a23a0952172d1af1fad0b863f6840082633ce4098405b84ca016a16dc73324110b660a980cb25ba018a169c30f05a5064e0af819285930b7c16441b788ea06da12ac2df04a9084e142821283674e3c0d941fd83fa45a2074c15101d10b4e1838300859f01d48cf884683c305240f09254859b172c25c90b2830b0fbc23b80770a12052492a82fb0e4a3cec3c586271f71025e79d8f39012e061409342cba0364312164c27d22d242fa163c17f1d8a01aa162c06b045d089e4f883ad044d0b061b281b1030225dc7698992857b06240d742bb8b5e45c2088c0bd0e8a421202dc1f920a63e0414f829d00b5000600081108573000454042b780020dea15ac0010a310ace0009292856300045cb42af80022842154c00114290a9e0008aa8854b00045c440cb8002032a151c00114890a860008a428537000467942998002291a149c00117190a460008e32851b00045ca4283800229f213cc001159909de0008ad084e300045e2426f80023282136c001191909ae0008cf484d300045d0426780022e62130c0011721097e0008ad284b3000453f425380023a4a128c0011d55093e0008ea684970004590424980022c7a123c001164508fe0008cee847700045c3423980023c6a11bc0011e2d08d60008cf08463000478f422f800238c2114c00118b108860008ee4843f0004777421d80023bd210ac0011c35083e0008d5e841b0004779420980023c72103c00118b508160008f1883df000479041eb80023aa20f2c0011c0107560008e3483a7000471741d1800237120dec0011a1d06ee0008dda837300046ce41b580022a920d7c0011bb106ae0008dd6834700046ee41a180022fca0cdc0011b9d06660008dac832f0004783417b80023c120bbc001189905be0008e6a82bb0004672415780023c0a0aac0011d39050e0008b728273000478441378002315a099c00118b9047e0008c0682270004614410d80023982084c0011ce9040e0008e4881ff000473c40f980023062076c0011be103ae0008e7281cf000465840db800239da06bc00115f503260008cda81630004660409980022922049c0011aed022e0008d2280ab00046ba404d800234d2022c0011ae500fe0008a78806f00046b4402580022f72010c00118ed006e0008d78801b00046a2400b84ca0cba003c001010a3802000c00d000e000400f80c9001601148f480471b09001e005801b009a04dc03d802503620084003800d0aa6002c13980610ea600046b84025804a008631f800d0002002c0108d4323d23522010c0210035009608985530002002c03090931a55006e00680010211001e05287fe8003002c33d801b006e06c4000807b014a001c006801f0016015432080d51e29000600d80370362002c01f80010a52163c0458025009a10dc04981890b3e367c09983e7107a20d2049c01f000e00fc06480471e51009600f800d019200fc02380071e290006064803f008e007c0038f27006e001c01f80550192011c00f800b011600940bd810d00023ca40c4815d0926379a045c007007e032402380b080ab032401f8047003610f201fc01b000e003400f800b23d2022c751401b800e00dc00f80c9055a006c01f809300aa011c322881f0fbe3ca4235921f0e4a3cec98787f1001a06248bd8221092e130a02ac037007e006c90f87251e7211ac79d868b0e561d8c39687a3029e001c006801f001647a47378dd304e6148478a809921fa01540af8ecd051603a2049c01b006e00fc00f8007001a03240058eeb23d2024c77e403f819200fc023801f000e003400582730ea63c5201fc01b007e001c01b800d003e002c8f48e6f1e1a165c28a87fd1d9a05341458e890e5a1cac3d1876300ba120478a80db07961b147ac837f03020d3479b8dd2807f001c00f80c91df2083c00f8007019200345078eea8037002c34f8007003e032407c800b0d3e001c00f80ea800f18fc31d843d0c7600dc006803f01da0fb4003801b01cd001e0058273001a001c3a980d681db00fc08f80c90c7600dc076921f0e4a) (ReplayFast.packedGroup 6 0x8a005c02327d201bc014800b0046014c0758203212603b2029c00b00de008c039804300a6424c0e9919509f206ac145806c80a701cc011844100a6021a039c00b00de008c0ab82032126076a037c02900de035c01182df021247a40b7805301da46540dc8041161609740878027003e01ca037c00b004601bc11b9093001647a40ab82a5021e009c00f802305be074c8ca81ab161609cc039c44100e63e2a037c05300464fa4220801f004601bc043c27300ff3e3400c827d051e3d0c39987271d1201b41aa406f83fa050c1398f8b090a006402486ab059101b605e80ca80a7424c01140298046424c014800b00a606ac152801585be0052029c02900460b7c0fc805304be2a54829811080a7008c036847705be014c0a7918f005d01b653880228053008c01481f902360b7c829806d00b63e0404f81fd058a0a7c072832080db008c132875302864654849825e8017002c9b68a1d08ba219a005c02327d2008c005843f08ee01b410a81db00d20172036ca1d08ee008c036805d084a01a40cd8273030205040ec4069884a008c0058a1d021e010c1398a5d0f2605e4034406d887e2874177822080d30c2c184400b813e002c8a540238046021400f807b014a03543ff803900d205bc0cb81551d72395a034c08500f6029401180690ffe00e4986827508e201b416f824703ca093c842919501a6066458581ea80db11c401c801f00da0a341338291040a42148ca80d305ed01b618180870652053c18d4069810a01ec0528023143a035408784410ffe26ec01c8a19061603141844057818e0c1c0664023821e021403d80a50052007c01181f9002e45e4034403380761c7c399917c80473e040fc83a1004608f4155402b80de00ac04892a90e6e1d8c03f803300ae01b405980c301962164076811d01fd030e95487370fea03fc6f5882101d902ce037802b01224aa439987b10e4e063c03f806d05be11dc93d8aa3027e050406580b30952115c36d81050a9e097c57540b38166208410a40b38db60722048c07f006601bc02b802b0372036448687330e4e3a243fe80ca80ff015c03f90f1008e068a03fd0f100de491c03f403380de015c015806d08ee01ec0198ee301224aa40c792470e6649ec10f87b1000205044ea81d30b5e4cf4978409180f600cc036802b00ae01bc0fc84770c2a06ac0da82a7020e3e0482b8a95051e0ecc0858fb90e661c9c03e813f0002498407e825722f100ce0378057005601b423b84ad1f02415c14783b305ba0d347dc87330e4e1d4401982a700fa04fc167899f225a08cc85040338066063c287812b024e02ac09f8147019e0bb4065406f81661ccc39380c3046e01bc0848057035e01b430a81f901ba07ac813809101950376256826105263e0414e829f21420bac09f807c816701bc084802b00da11dc05940c380de042402b81af005601b423b92550e4a3cec059d0ff1f7101be02b81af00da11dc015806f0196051c14580810e4a3cec7eb80b3056612c41008fb9051e036411b80c3080a492c212818502f502ce02b820100da11dc01581af00de032c0a3828b01021c9479d8fd701b208dc15c80b280df01b4015820100ae06bc23b806f046e03647eb87330e4e2084959822e81b305fc5bd813480df01b401582610526015c0d7847724aa0524392927b1e7604d486281eb00ce0bf202bc057052609840378b39019501be02b806f046e00ac036847702a649ec03e817f0e4a3cec7dc828f04c20a4c30a80c305fa034605a827d059a07fc11540c3802609f2037c057005601b423b851b00de12b4762810102fe00cc7eb81090e664c6c3938e890195015e015806d08ee015c03780b5095a0b1c080890d00661ccc39391d1019649ec744814d01d901be2ce851b095a20aa02bc06f00ae3b2c03fc0470471015e03782a5047600ac01d806d08ee074c9c681890e661cd43938721061e032c1ae807f018603ac0c98a8f1efe148c25980ef0cd2015c0fd82fe81870a1c032824e80df00ac083806f0196054c03e872b1ec21f0c0ea802b00da11dc0a9807d0e4a1cac7b087c30a063b2c10e80b387da086a037c02b020e01b423b806f02ce01b430a815905e901be015806d0c2a01ec059817f00de1b842c18dbb0142167c1ae86ed128102ce015806d08ee243439b87f500be01be08381d504d22a8202fc503108500ae114805f023e00ac06581f3026500ae114805f023e01ec050802b022601940d081a705e6050442281790e4a487c09b40678962042c037816b003a02cc068827b05d20caa02fc2af055208a402f8b3910420684923813680bf08a4065805f034203740eb405f8196019c09b8a7300bd019e114815300fa1cac7b087c3026500ae015807b055a028c114806d00ce04dc0b687251e760364426919d0342030c0bb416d9cae03e416c807c8057047c03682291d661ccc3938189005605dc021816d11e206820b6c2ad08ee185403e8647027e0bd4065402b855e0aa4478921f1cae068409b802b01f101d62ce816d2776427436d807500bd01b6036801f008e07ba047d2550e521c843928f3b08e24afc8ca808f1ea101b6196801f007601b419782bf04110cbe00f9097040901b60dd806d096200d47658101040901b601d8ecb041201b4148432d803e081a101d21f04061c92195c1fd06410ca605b80868407)))) (q (q (ReplayFast.packedGroup 6 0xa8c15082990362067c0ce832106460004098871d0f5e0ff424c87c90e3203dc8c1400180160264151832107be007c14d847700c6000201cc00b021607f4015803b0236007c14d847701320a8c1f6859b0072014c000803507ba25640ce832100c72664174824505a5014e8658125051e434201cc00b021600ec08d801f05360a8414c859b036201dc0bf818d031600d40178751219900d609f81bf000100ce00590d3002a008c01d85090056007c14d847707da01dc18a87cb0e6600cc87587148067005400f800b21a60a6c23b83ed062a1ccc01d8035268600ca01ac34d0242479a019c0ad002a01dc28483ed003e002c869829b08ee1f2c3ac831505420a640d88127031a00be399871f007611dc7a6928d00b20a5c963402b801602642cd84250852057426591e30032013c08b82c88047007c00590d3054600540428271004610a40fa815c8047002c058829b218a1ccc3d88c8107fe039c2d78128802b43c400590d30191002e00a84770c2a002c0158023005e04dc28a811508ba165c256882b02ee152408f804323260682017c02f002a1854005802b0066045422e8597095a116c4f18549027e01f43928f3b218a055418981e4806700bc011801508ee185412782950596152c0758289013a032a017c03b0046005423b8615001600ac16f802f022a07d421a81d3232606ac03c8035036500be01190f1005e055c589821e805f0b7c005802b23a611742cb84ad08b615245aa81a50d9e3efc12a40238016008c01781a10a12018c00a8477006604c483f4033805e00cc011800b0342032c01c8ddf069a00ac0bf8181023e166c2bb86cd0976132c0bb805310ce03e2029c043002a11dc55181e10e4a3cec3dd8f4d0c4e106201cc00b0056415c13f828101f20a3c00c8aa323c61c9494181768067002c011802f03421424031801508ee00cc08f8181026202fa019c00b004600bc0d0850900c6005423b802b00f6166c085816b00661c94098817f03ce07a41ee80a28067002c011802f00c601f2017c023001600ac9bc811f029e005423b83d3019600cc0bf802f20ae03e4145919103be00e48f18176805f00cc0bf800b00560f4c065802326f2047c0a7801508ee185401784790996487c8c8872500723cec3be8423012a16ac83b4033801600ac1e980cb26f2148400a86151ee200bc8ef805a805f002c011811f029e005430a81770606044c8ef800b02ee010c08f807b01420abc00a8477243e1c9479d802f1e9a03e414582108047005423b80230066487c3928f3b1f720a3c7c0805280b711e40914053801600ac00a803b00a6016c0118033243e1c9479d84771f720a3c032814f232205fc16f861500ce035c13e80190026478c068816f16260432033c01508ee00ec0118033029e46440bf800b0056014c02d921f0e4a3cec7dc828f00ca14849f780cb016a1cac3b1872d0f460a2c074806721e20872033cb1304fa00648f181388047016c029801508ee002c015937900463ee4147806584fa00648f190f103362c4c0e8402380a6016c005802b26f20a9c085859b05be14a403d87330e4e01f4011800103a20c140dc81f52026066a019c05b152a09e413b8053002a11dc005802b00ca032c0a9807d0e4a1c9c79d80331f7210941478f3104fa085400c842923c6076a02dc01508ee49543928f3b1f720a3c13f834d0c360782029c05305be00ec00a8477001600ac124824b00b6066492a81490e4a1c9c8c88f3b0302079401984251e62094c0fa824080b7002c029803b002a11dc0158521016a4de40f2921f029e1cb4392872b23221e8c79d876302fe3ee49f7828f01963e04081813b01d210f2029c01508ee1854005802b055a0a5486282cb0a961ccc14487270196495490f80b726f202740dc4035819605fc18740298d561232011c2df00f601f40338000802b002c015801f002a081425685150b2e00a4011882b052100a6005802b003e00541028597095a099c14684cb035a19f41de84351f7a428427b4023801600ac00f8015040a165c2568197232a06ec22e8548802b005418e801f0016081c21982b10056154c011921f029e1c943948f3b0f761c84014819708e210a459f89dd257e3d440c3930f16223b5c07d80f3045a4172014c01f0016081c011921f0e561d8c3928f3b00f606c4050814f051a00ac21a8035005201e40f781bb0b2206040e08083253100a600f8023029e002c015802901b601ec0d8852901960a2c8f1801901420a0416882e7025a06ca01ac01f001600ac02891e28053007c21a90cf02ea082a011c015063a007c005820708660a34158802b05224de40dd808f03ea065a00ac00b0056007c8e982070866099c14682b10aa600d425880150522072c25a93790b36042c2388205037649540a4927b0e4a1c9c0bf8f3b00663d0c212828f2232102427f84f70d9a1aac35384cd0b72171c7c786e9072d005600f8015037646549258196802b007c258800b04ce0a340158015044a065a00ac01f0962005420580da802b002c015801f07a6032c0a6847123a6081c133828d051602043928f3b1f723f5c147817f039e088a005c01f001600541d2820c802b007c0058029032e099c01182df00a6036c00a805b0376027c8ca829080a7007c0058029032e11c4011820104e61104849805d00d201fc1024029a7d2) (q (ReplayFast.packedGroup 6 0x7041b79386800b004c23b811f000200ec1178135036e1cdc3fa805f03a9000e24980011b3e032c0018013000a0a5400f81af22ee1f5c0b48011026a069c1178015078e0a144be82270581000e009800500060a54862919d22ce0684042806a8007000c16a834d000a004c6cf80cb0176140c2a98295005a11dc00f87330e721cdc81087510f0a1fd4003818f029602241a7805f015e02b486981a71d8e415c053827f12d6005408783a513e20aac1428213042a003c4be83bb129603dc1b489870e8614f424c8118800f00b40034003800a004c6cf80cb0176140c14a802d0a52000c16b8007a18e2a52001c553000600ec17d8085056e0c7a002cd9f002611dc00f80cb0002124c8bb81eb057206643eb813f02d201ac06f80070022058c3b587e70b0a040c0e093870d8a0da41b6836f11d60b5c2d78004802b004c07680bb00020422009c01f002606ec00584930535004e00f80010412002c14d8d9f0196052c009829102ca094434f8207035207ba009c01f0016434c14d40018012005400e8493001200ac230801323a6199c0ff800104fe184416f8b310d760c64334867f25cd0006004802b08c2199c00c91e30076032c23b828f1e9a1ccc39b87b10ec630dc00492e70b5e000401780350046066c0198138806b074410e803383020c9a017c1db042a008e21483fe803b00040048015004600ac23b801f005e00c434f801d04fa45e48bf82ab047a43f200ec001001211dc01580310d3e00740ea863d03c9007634f83e7003200742948013021e0e9401682b70196118400f883d25ce16bc2208827164a033430884950a8a1aec13f828f0b9200cc21e80ff03460a1418040338b224c0401981d0806314a415b80cb023e0684284818102c60c9c099401388c23fdc0098666805f124c004402b9b3e0022011c0091b3e0024230849310cd00560048d9f003e0004148800908c2032c24981bb0302199c00c91e3032e0c440f7400f842a2a541f683148013002c00f829b000209bc1358009001e0f4c13680e12086008a007c001001643c4064801f053609bc39b87630e661d44810859107da11dc00582a105320f4c13681450a1206048528775062a01c40e0853b0932125c301879b06a50026005800104de09ac2c8801f0536032c0a886c9002a1ccc39a873720421e7c3b1853b0a021424136802b016a002c13580cb0d92000413783cb02a2003c00485910a5243c4064801f006209c40e280e9064e03bc0bf8f71069a477c1be805b05c605747d38429220e039a00ac00b04d6032c364800104de0f2c0a8800f0b22007c14d8477005e00543af879d0fce14ec284826d006a09c401d8fd7038a3d340bf80ef051e3dc41a6827d011a0df201ac0b50002002c13586c904de0f2c0a8800f23d2043c013815d019a0b8c1be834d1ee205fc188402f803e002c14d80b1218a213401140158f763ce40058009000243c406483ed003e0a6c23b826f0aa614a403b801504da148405a803104e200ec7eb930f1e9a05fc1478f7123be09f402d81f102ba1c3c4ee848b0d4647da007c0090002002c137826b0a5243c4064801f053611dc24a800f019620443f387eb1e763ce43d9801504da02d4017803104e23f5c1fe817f085206cc0ae4031803e47a4013844104e617f430681dd03c500be005826b005718f4058400f892a0004005826f04d6164400f829b001e09c41e9826d0fa60382007c0010016007c14d826f23d20574007804308ee002c13681450a12060485280970fcd003e01380990546148405a815f00821cfc89f802b210a00c487e4009801609ac00090f10192007c14d847704de16bc004815d23d209c40078495080200cc3d780cb1e7603847eb826d0a420be2007c001001609ac004815d23d209c4265826f0b22474c00f829b08ee0264151800f1f7e10d428f835d219e0be40a285e9203e0b92007c00b000209ac004815d23d20284294826f01960544364826b04de032c1e584cb08f216bc8e98099054617147df91e3086a147c00b800f219e05cc2f785e902fa24cc27d81cd036500262d78001001643c406491d30132007c14d82a305420a641378553081a17147df80e7001202d41ae80cb0066125424b803504e210a46dc802e806b16dc0878027088203340f18219266e17fa019c2e1102100260218001001643c4064801f053611dc137826d028a06048b8827105b6009c08785090016000487880c90a3e09bc2c883ed01320a8c03b90210ea2429429d8a050eea125436286c9015600241a680cb019a480c36182e9048a1ba44b582bc805f10a401d84770e3e1ccc3de8059261e3d0c0c389dd01e60a5c8f9402b816a057c3c883b0804709c48f4815c802b007c005829b08ee0004345826e8003002c869800126f209b2000c00b21a6008c000909304e1000601190d30016005401d85090056007c14d847705420a640d885530a5200cc3028603007202bc0568001031a00bc3d883fd093206543e48719006a1c7479d87bb1e9a277414781f702b900d601d928d24ea0162000c529002a434c28480230016166c0158039015a02bc00f829b0066180c302810b023611dc15082990362000401a81310f5e0ff424c87c90e3211dc4cc927504c50006294801521a61424011800b005600e405680af003e0a6c01986030c0a07f408d84770132) (ReplayFast.packedGroup 5 0x3efc014404185be00bc027801900a209ec7968906807f0914126800d155a0b2200bc01301960a2c0018025243e1cac3b1872d0f4614a416880cb23c6005c00180250a4203a400840318002009a001d0f10005006e006863d0021000e00f82df005a000c01881f50029000e00d80130b36030400382df005e07f4589805d002a109423c84cb23c6000c08b8019059100e601c80148077002c0504039962600b2018c00b000e10a40138001002600f400691390486007200dc001003e009a000c00100161f5a000c461241a00dc0058493005614242308d9f004a000400390ef005a199c00c801b002a10a42bd85910021006e01b8509004a14a4230801b006210d48f180210b0a056c6c98761032100de8a28004806b082c028841e806705847ce4001800214ba018c001050500be0008258805b0004107402b800206f2013c00101250096000808a8043000402a401d8002013200dc001007d005600080368027000401040118002006a006c0010019002e000800b001a007c049863d0035003e0d38141030605e446f400b874a0004139800b0b5e1a7c010820f00ba109430086ab04b23e2c00c80490591002e000869f0042083c02e842504e6007c12c8027021e3e2c3a987930032012c024848500ae0cf4164400983fa2564190400780020092002c04500030014003800b000208fc00481ed04dd0026005826b00c2002c0078001047e117404c82a3038e002425691d301522d52007c001001608fc28d800f0132007c15182f108fe0c9422e80f4801f06c4000800b047e007c14d80090196003c28d8011046a026c13583cb0dc22874762816101423a345d2893480231174845400f8012032c0d8800b000208fc15a8a0f001609ac0058235000208fc0d48271087e011a004c00100161ff411f40079b3e4514000800902ae434c00380cb00021a7c09b81d308c2124c15b86670032478c11b81a904710026000914521a6074c003869f026e118461b821f092606ac0c082bb0c1d001e8a28001049e007c102863d047100160e1800101d6002c8a280e680070c3418b804f02e10006000800b04d600240304001800630ec001802d1fee04fc2498d9f01961a7c230801308ee199c0fc8005000206e4284818102c60c9c07f4001800600b4230869f1d8e367c06584931fee04fc33381f1000a004c23b80070062004c23b800f00020ae409a81af1fae16141b5400f8076004c23b8509030204c42bc876b069a09fc161860f0b5e085c1b3897d0002069a003c003005a1a7c6cf80cb09263fdc09f80050002004c23b82b9026a001c79d81311fae0682003c75f064e08c43f3875f0b0a))) (q (ReplayFast.packedGroup 3 0xab400780cb078e0534019801f004a009c0008013001e032c010828925c61cac3b1802b04b60042007c007000a2a7c004c01f004e000401d8025002600840038005001e00aa003c00b003e0022001c009000e001401b8013002a000c84b812f0071005600d8026801343c40048553008e0042004c0210012001c0188013004e000c012801521e200b200ad21f0e521ecc39087250f76053c237803d162610a47a892bf1dae2c44011800d257a03c433a86a50ba609342da4009804200540018007006211e40508435001200740ba80348013004c8f1804f003210d416f802f002e474c01f8041050e003405c827b0012) (q (ReplayFast.packedGroup 2 0x12b400240018002001c03a80048003001c002800f001a0004065800901c600aa004c0010196046c0044001803e009c010800100260054015802503060534959872b0ec604f40084015800e0014012801f004e0004009814d0076008479b81610dea23d43708010801f007c0138001007600940098007000a) (ReplayFast.packedGroup 0 0x58001003e000a000c001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38725 : (runProg 6 (evenMask 217) (s38725,get4 s38725 0) p38725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h38 h56 h71 h74 h85 h86 h104 h108 h116 h118 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38725 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3776,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z883,Z5985,Z883,Z883⟩,⟨(R (R Z1737 u2 2) u38 38),Z6782,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R (R u116 Z2699 116) u120 120),(R Z7426 u104 104),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),Z4272,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),(R Z6145 u71 71),(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117)⟩,⟨(R u56 Z2028 56),Z6917,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u121 Z2978 121),(R Z7566 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4778 u8 8),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1374 27),Z6383,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2276,(R Z7036 u128 128),Z2276,Z2276⟩,⟨(R u56 Z3273 56),(R Z7768 u128 128),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z726,(R Z5215 u86 86),Z726,Z726⟩,⟨Z1525,(R Z6599 u128 128),Z1525,Z1525⟩,⟨Z2437,(R Z7165 u71 71),Z2437,Z2437⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z931 u86 86),Z6024,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1815,(R Z6805 u128 128),Z1815,Z1815⟩,⟨(R u56 Z2814 56),Z7451,(R u56 Z2814 56),(R u56 Z2814 56)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z4532,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u85 Z1178 85),Z6257,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2145 108),(R Z6938 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R Z3074 u52 52),Z7655,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z630,(R Z4828 u8 8),Z630,Z630⟩,⟨(R u91 Z1393 91),(R Z6463 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),(R Z7073 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3353,(R (R Z7817 u104 104) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z763,(R Z5454 u86 86),Z763,Z763⟩,⟨(R u27 Z1554 27),(R (R Z6628 u104 104) u128 128),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),Z7315,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z982 91),Z6068,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6839,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u56 Z2879 56),(R Z7488 u128 128),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u74 Z497 74),Z4644,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1233,Z6309,Z1233,Z1233⟩,⟨(R Z2193 u44 44),(R Z6974 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3150 121),Z7692,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z673,(R Z4888 u8 8),Z673,Z673⟩,⟨(R u91 Z1426 91),(R Z6504 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2367,(R Z7108 u71 71),Z2367,Z2367⟩,Z3410⟩,⟨⟨(R Z801 u8 8),Z5737,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1606,Z6721,Z1606,Z1606⟩,⟨(R u118 (R u116 Z2578 116) 118),(R Z7352 u128 128),(R u118 (R u116 Z2578 116) 118),(R u118 (R u116 Z2578 116) 118)⟩,Z3651⟩⟩,⟨⟨⟨Z177,(R Z4016 u8 8),Z177,Z177⟩,⟨(R u116 Z1025 116),(R Z6110 u71 71),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u118 (R u101 Z1941 101) 118),Z6872,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,⟨(R u121 Z2936 121),(R Z7523 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4752 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6343,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2257 108),Z6999,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3219,(R Z7726 u128 128),Z3219,Z3219⟩⟩,⟨⟨(R u74 Z704 74),Z5108,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u85 Z1493 85),Z6561,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2401,(R Z7131 u71 71),Z2401,Z2401⟩,Z3470⟩,⟨⟨Z822,Z5930,Z822,Z822⟩,⟨Z1653,(R Z6743 u71 71),Z1653,Z1653⟩,⟨(R u116 Z2627 116),Z7386,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,Z5993,Z894,Z894⟩,⟨Z1762,Z6787,Z1762,Z1762⟩,⟨(R u118 Z2796 118),(R Z7433 u128 128),(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),(R Z4336 u86 86),(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨Z1109,(R Z6151 u71 71),Z1109,Z1109⟩,⟨(R u57 Z2076 57),Z6922,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2982 121),Z7637,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4785 u8 8),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1379 91),(R Z6398 u128 128),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2285 37),(R Z7057 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u56 Z3281 56),(R (R Z7775 u104 104) u128 128),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z733,Z5261,Z733,Z733⟩,⟨Z1530,(R Z6608 u104 104),Z1530,Z1530⟩,⟨Z2444,Z7295,Z2444,Z2444⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z935 u86 86),Z6044,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1822,(R Z6821 u104 104),Z1822,Z1822⟩,⟨Z2821,Z7456,Z2821,Z2821⟩⟩,⟨⟨(R Z405 u104 104),Z4552,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u85 Z1189 85),(R Z6264 u104 104),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2154 108),(R Z6945 u128 128),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u108 Z3094 108),(R Z7662 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z643,(R Z4849 u8 8),Z643,Z643⟩,⟨(R u27 Z1398 27),Z6487,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2329,(R Z7080 u71 71),Z2329,Z2329⟩,⟨Z3375,(R Z7848 u128 128),Z3375,Z3375⟩⟩,⟨⟨Z773,(R Z5468 u86 86),Z773,Z773⟩,⟨(R u27 Z1571 27),Z6681,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2516 121),Z7333,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z995,(R Z6072 u104 104),Z995,Z995⟩,⟨(R u101 Z1889 101),Z6846,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2915 57),(R Z7504 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z507 74),Z4668,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R (R Z1250 u86 86) u120 120),Z6315,(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨(R u108 Z2198 108),(R Z6981 u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3174,Z7699,Z3174,Z3174⟩⟩,⟨⟨Z680,(R Z4906 u86 86),Z680,Z680⟩,⟨(R u91 Z1430 91),Z6515,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2377,(R Z7113 u71 71),Z2377,Z2377⟩,Z3436⟩,⟨⟨Z806,Z5772,Z806,Z806⟩,⟨Z1621,Z6726,Z1621,Z1621⟩,⟨(R u116 Z2582 116),Z7357,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3666⟩⟩,⟨⟨⟨Z188,(R Z4032 u8 8),Z188,Z188⟩,⟨Z1029,(R Z6116 u71 71),Z1029,Z1029⟩,⟨(R u37 Z1961 37),(R Z6883 u128 128),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2945 121),(R Z7530 u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4758 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u74 Z1345 74),Z6357,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2262 108),Z7004,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3253,Z7736,Z3253,Z3253⟩⟩,⟨⟨(R u74 Z708 74),Z5156,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1504,(R Z6567 u128 128),Z1504,Z1504⟩,⟨Z2407,(R (R Z7137 u71 71) u104 104),Z2407,Z2407⟩,Z3483⟩,⟨⟨Z826,Z5956,Z826,Z826⟩,⟨(R Z1657 u128 128),Z6765,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2675 116),Z7399,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z904 u2 2),(R Z5998 u104 104),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1786,Z6794,Z1786,Z1786⟩,⟨(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120),Z7438,(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120),(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z322 u8 8),Z4464,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1154,(R (R Z6166 u71 71) u128 128),Z1154,Z1154⟩,⟨(R u121 Z2102 121),Z6927,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7643,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R (R Z4802 u8 8) u86 86),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1383 91),Z6450,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2294 37),(R Z7062 u71 71),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3319,Z7789,Z3319,Z3319⟩⟩,⟨⟨Z742,Z5402,Z742,Z742⟩,⟨Z1539,(R Z6612 u104 104),Z1539,Z1539⟩,⟨Z2451,(R Z7299 u104 104),Z2451,Z2451⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z964 91),Z6053,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u116 Z1847 116),(R Z6828 u128 128),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2853 u117 117) u120 120),(R Z7463 u104 104),(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨(R Z429 u10 10),Z4572,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u56 Z1205 56),(R Z6289 u128 128),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6951 u104 104),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u57 Z3112 57),Z7676,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z654,(R Z4856 u8 8),Z654,Z654⟩,⟨(R u27 Z1402 27),(R Z6492 u128 128),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2342,(R Z7085 u71 71),Z2342,Z2342⟩,Z3382⟩,⟨⟨Z777,(R Z5507 u86 86),Z777,Z777⟩,⟨(R u91 Z1586 91),(R Z6709 u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2551,Z7341,Z2551,Z2551⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3976 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1006,Z6096,Z1006,Z1006⟩,⟨(R u101 Z1895 101),Z6851,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2925 57),(R Z7511 u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u74 Z511 74),Z4692,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1254,(R Z6319 u104 104),Z1254,Z1254⟩,⟨Z2211,Z6986,Z2211,Z2211⟩,⟨(R u118 Z3193 118),(R Z7706 u104 104),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z687,Z5065,Z687,Z687⟩,⟨Z1463,(R Z6530 u128 128),Z1463,Z1463⟩,⟨Z2381,(R Z7119 u71 71),Z2381,Z2381⟩,Z3443⟩,⟨⟨Z812,Z5872,Z812,Z812⟩,⟨Z1629,(R Z6733 u71 71),Z1629,Z1629⟩,⟨Z2594,Z7365,Z2594,Z2594⟩,Z3691⟩⟩,⟨⟨⟨Z192,Z4080,Z192,Z192⟩,⟨(R u116 Z1033 116),(R Z6127 u71 71),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1971 37),(R Z6890 u71 71),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2951 57),(R Z7538 u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z570,(R Z4765 u8 8),Z570,Z570⟩,⟨(R u74 Z1353 74),Z6364,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u108 Z2267 108),(R Z7011 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3260 u128 128),(R Z7743 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z712,Z5177,Z712,Z712⟩,⟨Z1517,(R Z6571 u104 104),Z1517,Z1517⟩,⟨Z2427,(R (R Z7144 u71 71) u128 128),Z2427,Z2427⟩,Z3495⟩,⟨⟨Z830,Z5965,Z830,Z830⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6770,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2687 116),(R Z7403 u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z909 u2 2),Z6006,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1791,(R Z6798 u104 104),Z1791,Z1791⟩,⟨(R u56 Z2808 56),Z7444,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z390,Z4516,Z390,Z390⟩,⟨Z1168,Z6237,Z1168,Z1168⟩,⟨Z2134,Z6934,Z2134,Z2134⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7650,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4808 u8 8) u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1389 91),Z6457,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2310 101),(R Z7068 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3337,(R Z7806 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z753,(R Z5432 u86 86),Z753,Z753⟩,⟨(R Z1550 u86 86),(R Z6624 u104 104),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2465,Z7309,Z2465,Z2465⟩,Z3593⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨(R u91 Z973 91),Z6063,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u116 Z1854 116),Z6833,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2858 u117 117),Z7477,(R Z2858 u117 117),(R Z2858 u117 117)⟩⟩,⟨⟨(R u65 Z443 65),Z4596,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u56 Z1216 56),Z6303,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u74 Z2163 74),(R Z6958 u128 128),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z3137 121),(R Z7687 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4869 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1422 91),Z6497,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2351 u38 38),(R Z7090 u71 71),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3388⟩,⟨⟨Z784,Z5723,Z784,Z784⟩,⟨(R u91 Z1596 91),Z6716,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2570 116),(R Z7345 u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),(R (R Z3992 u8 8) u86 86),(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨Z1018,(R Z6100 u128 128),Z1018,Z1018⟩,⟨(R u118 (R u101 Z1937 101) 118),(R Z6858 u104 104),(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,⟨(R u121 Z2931 121),Z7516,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z520 27),Z4732,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6328,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2252 108),Z6992,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3203,Z7718,Z3203,Z3203⟩⟩,⟨⟨Z700,Z5078,Z700,Z700⟩,⟨(R u85 Z1481 85),Z6536,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2388,(R Z7126 u71 71),Z2388,Z2388⟩,Z3449⟩,⟨⟨Z818,Z5898,Z818,Z818⟩,⟨Z1640,(R Z6738 u71 71),Z1640,Z1640⟩,⟨(R Z2619 u52 52),(R Z7372 u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3713⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4224,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1079 85),(R (R Z6137 u71 71) u104 104),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1995 101),(R Z6895 u71 71),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2974 121),(R (R Z7545 u104 104) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4773 u8 8),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1367 27),(R Z6371 u104 104),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2272 108),Z7025,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u56 Z3266 56),Z7757,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u74 Z716 74),(R Z5209 u86 86),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1521,Z6583,Z1521,Z1521⟩,⟨Z2432,(R (R (R Z7151 u71 71) u104 104) u128 128),Z2432,Z2432⟩,Z3528⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5973,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1712,Z6777,Z1712,Z1712⟩,⟨(R (R u116 Z2694 116) u120 120),(R Z7410 u128 128),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3780,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z884,Z5986,Z884,Z884⟩,⟨Z1759,Z6783,Z1759,Z1759⟩,⟨(R u37 Z2712 37),Z7428,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z4304,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z6146 u71 71),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6918,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2979 121),Z7633,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z596,(R Z4782 u8 8),Z596,Z596⟩,⟨(R u27 Z1376 27),Z6384,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u37 Z2278 37),(R Z7053 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u56 Z3275 56),(R Z7770 u104 104),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z728,(R Z5217 u86 86),Z728,Z728⟩,⟨Z1526,(R Z6600 u128 128),Z1526,Z1526⟩,⟨Z2438,(R (R Z7166 u71 71) u128 128),Z2438,Z2438⟩,Z3543⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3830,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z932 u86 86),(R Z6025 u128 128),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1817,Z6818,Z1817,Z1817⟩,⟨(R u56 Z2815 56),(R Z7452 u128 128),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4536,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1181,(R Z6261 u104 104),Z1181,Z1181⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6940,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7658,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z639,(R Z4831 u8 8),Z639,Z639⟩,⟨Z1394,(R Z6464 u104 104),Z1394,Z1394⟩,⟨(R u101 Z2320 101),(R (R Z7074 u71 71) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3359,Z7835,Z3359,Z3359⟩⟩,⟨⟨Z766,(R Z5462 u86 86),Z766,Z766⟩,⟨(R u27 Z1559 27),Z6653,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2493 57),Z7318,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z985,(R Z6069 u104 104),Z985,Z985⟩,⟨(R u37 Z1878 37),(R Z6840 u104 104),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u56 (R (R Z2880 u52 52) u54 54) 56),Z7501,(R u56 (R (R Z2880 u52 52) u54 54) 56),(R u56 (R (R Z2880 u52 52) u54 54) 56)⟩⟩,⟨⟨(R u74 Z499 74),Z4648,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1235,Z6311,Z1235,Z1235⟩,⟨(R Z2194 u44 44),Z6976,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z3155 u117 117),Z7695,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z674,(R Z4893 u8 8),Z674,Z674⟩,⟨(R u91 Z1427 91),Z6509,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2371,(R Z7109 u71 71),Z2371,Z2371⟩,Z3432⟩,⟨⟨(R Z802 u8 8),Z5750,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1617,Z6722,Z1617,Z1617⟩,⟨(R u118 (R u116 Z2579 116) 118),Z7353,(R u118 (R u116 Z2579 116) 118),(R u118 (R u116 Z2579 116) 118)⟩,Z3661⟩⟩,⟨⟨⟨Z184,(R Z4020 u8 8),Z184,Z184⟩,⟨Z1026,(R Z6112 u71 71),Z1026,Z1026⟩,⟨Z1958,(R Z6873 u128 128),Z1958,Z1958⟩,⟨(R u121 Z2939 121),Z7525,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4753 u8 8) u86 86),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1307,(R Z6348 u128 128),Z1307,Z1307⟩,⟨(R u108 Z2259 108),(R Z7000 u128 128),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3233,(R Z7732 u128 128),Z3233,Z3233⟩⟩,⟨⟨Z705,Z5141,Z705,Z705⟩,⟨Z1496,Z6564,Z1496,Z1496⟩,⟨Z2403,(R Z7132 u71 71),Z2403,Z2403⟩,Z3472⟩,⟨⟨Z823,Z5946,Z823,Z823⟩,⟨(R Z1654 u128 128),(R Z6746 u71 71),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2630 116),(R Z7387 u128 128),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z896,Z5994,Z896,Z896⟩,⟨Z1763,Z6788,Z1763,Z1763⟩,⟨(R (R u118 (R Z2800 u117 117) 118) u120 120),Z7434,(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R Z4364 u86 86),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨Z1112,(R Z6161 u71 71),Z1112,Z1112⟩,⟨(R u57 Z2080 57),Z6923,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2999,Z7638,Z2999,Z2999⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z4786 u8 8),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1380 91),(R Z6399 u128 128),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2287 37),(R Z7058 u71 71),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u56 Z3282 56),Z7782,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z735,Z5297,Z735,Z735⟩,⟨Z1533,(R Z6609 u104 104),Z1533,Z1533⟩,⟨Z2445,Z7296,Z2445,Z2445⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3839,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z941 27),Z6045,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1825,Z6823,Z1825,Z1825⟩,⟨Z2824,Z7459,Z2824,Z2824⟩⟩,⟨⟨Z406,Z4560,Z406,Z406⟩,⟨(R Z1199 u71 71),Z6269,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u108 Z2155 108),Z6947,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7665 u104 104),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z644,(R Z4850 u8 8),Z644,Z644⟩,⟨(R u27 Z1399 27),(R Z6489 u128 128),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2330,(R (R Z7081 u71 71) u128 128),Z2330,Z2330⟩,Z3376⟩,⟨⟨(R Z774 u71 71),(R Z5487 u86 86),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u91 Z1580 91),Z6684,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),Z7334,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1000,Z6084,Z1000,Z1000⟩,⟨(R u101 Z1890 101),(R Z6847 u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2918 57),Z7506,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u74 Z508 74),Z4669,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R (R Z1251 u86 86) u120 120),Z6316,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u108 Z2201 108),Z6982,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3177,Z7700,Z3177,Z3177⟩⟩,⟨⟨Z681,(R Z4922 u86 86),Z681,Z681⟩,⟨Z1446,Z6516,Z1446,Z1446⟩,⟨Z2378,(R Z7116 u71 71),Z2378,Z2378⟩,Z3437⟩,⟨⟨Z807,Z5816,Z807,Z807⟩,⟨Z1622,Z6729,Z1622,Z1622⟩,⟨(R u118 Z2584 118),Z7360,(R u118 Z2584 118),(R u118 Z2584 118)⟩,Z3670⟩⟩,⟨⟨⟨Z189,(R Z4040 u8 8),Z189,Z189⟩,⟨(R u116 Z1030 116),(R Z6121 u71 71),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1962 37),(R Z6886 u71 71),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2948 57),(R Z7531 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4759 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u74 Z1347 74),Z6359,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2263 108),Z7007,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3257,Z7739,Z3257,Z3257⟩⟩,⟨⟨(R u74 Z709 74),Z5165,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1507,(R Z6568 u128 128),Z1507,Z1507⟩,⟨Z2409,(R Z7139 u71 71),Z2409,Z2409⟩,Z3488⟩,⟨⟨Z827,(R Z5957 u71 71),Z827,Z827⟩,⟨(R Z1658 u128 128),Z6767,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2677 116),Z7400,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z906 u2 2),(R Z5999 u104 104),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1787,Z6795,Z1787,Z1787⟩,⟨(R u118 (R (R Z2804 u86 86) u117 117) 118),Z7439,(R u118 (R (R Z2804 u86 86) u117 117) 118),(R u118 (R (R Z2804 u86 86) u117 117) 118)⟩⟩,⟨⟨(R Z323 u8 8),Z4468,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1156,(R (R Z6168 u71 71) u128 128),Z1156,Z1156⟩,⟨Z2112,Z6930,Z2112,Z2112⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7644 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z608,(R (R Z4803 u8 8) u86 86),Z608,Z608⟩,⟨(R u91 Z1385 91),Z6451,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2296 37),(R Z7063 u71 71),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3321,(R Z7790 u128 128),Z3321,Z3321⟩⟩,⟨⟨Z744,(R Z5420 u86 86),Z744,Z744⟩,⟨Z1542,(R Z6621 u104 104),Z1542,Z1542⟩,⟨Z2455,Z7301,Z2455,Z2455⟩,Z3579⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3858,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z967 91),Z6055,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1848,Z6829,Z1848,Z1848⟩,⟨(R (R Z2854 u117 117) u120 120),(R Z7466 u104 104),(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4580,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u56 Z1208 56),Z6294,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6953,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z3116 57),(R Z7677 u128 128),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z660,(R Z4857 u8 8),Z660,Z660⟩,⟨(R u27 Z1403 27),Z6493,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2345,(R Z7086 u71 71),Z2345,Z2345⟩,Z3384⟩,⟨⟨Z778,Z5541,Z778,Z778⟩,⟨(R u91 Z1590 91),(R Z6712 u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2561,(R Z7342 u128 128),Z2561,Z2561⟩,Z3635⟩⟩,⟨⟨⟨Z141,(R Z3980 u8 8),Z141,Z141⟩,⟨(R Z1011 u52 52),(R Z6097 u128 128),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1898 101),Z6854,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2926 57),Z7512,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z512,Z4704,Z512,Z512⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6320 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,Z6987,Z2222,Z2222⟩,⟨Z3194,(R Z7707 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z691,Z5066,Z691,Z691⟩,⟨(R Z1469 u21 21),(R Z6531 u128 128),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2382,(R (R Z7120 u71 71) u104 104),Z2382,Z2382⟩,Z3445⟩,⟨⟨Z814,Z5874,Z814,Z814⟩,⟨Z1632,(R Z6734 u71 71),Z1632,Z1632⟩,⟨Z2606,Z7368,Z2606,Z2606⟩,Z3696⟩⟩,⟨⟨⟨Z193,Z4084,Z193,Z193⟩,⟨(R u116 Z1034 116),(R Z6128 u71 71),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1972 37),(R Z6891 u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2952 57),(R Z7540 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z582,(R Z4766 u8 8),Z582,Z582⟩,⟨Z1355,Z6365,Z1355,Z1355⟩,⟨(R u108 Z2268 108),(R Z7014 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R Z3262 u128 128),(R Z7746 u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z713,Z5181,Z713,Z713⟩,⟨Z1518,(R Z6572 u104 104),Z1518,Z1518⟩,⟨Z2429,(R (R Z7146 u71 71) u104 104),Z2429,Z2429⟩,Z3508⟩,⟨⟨(R u1 Z833 1),Z5966,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6771 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2688 116),Z7405,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z6008,Z911,Z911⟩,⟨Z1812,Z6800,Z1812,Z1812⟩,⟨(R u56 Z2810 56),(R Z7445 u104 104),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z391,Z4520,Z391,Z391⟩,⟨(R Z1170 u21 21),Z6239,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6935,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7651 u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z618,(R (R Z4810 u8 8) u86 86),Z618,Z618⟩,⟨(R u91 Z1390 91),Z6459,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2311 101),(R Z7070 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3341,(R (R Z7807 u104 104) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z754,(R Z5441 u86 86),Z754,Z754⟩,⟨(R Z1551 u86 86),(R (R Z6625 u104 104) u128 128),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u108 Z2468 108),Z7310,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3863,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z977 91),Z6064,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6834,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u56 Z2867 56),(R Z7478 u128 128),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4616,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u56 Z1219 56),Z6305,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2170,Z6971,Z2170,Z2170⟩,⟨(R u121 Z3138 121),Z7688,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4874 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1423 91),(R Z6501 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2353 u38 38),(R Z7093 u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3390⟩,⟨⟨Z790,Z5724,Z790,Z790⟩,⟨(R u91 Z1597 91),Z6717,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2571 116),Z7347,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R Z4000 u8 8),(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R u116 Z1019 116),(R Z6105 u71 71),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1938 101),(R Z6861 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2932 121),Z7517,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4740 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6329,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2254 108),(R Z6993 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u118 Z3204 118),Z7721,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z701,(R Z5092 u86 86),Z701,Z701⟩,⟨(R u85 Z1482 85),(R Z6538 u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2389,(R (R Z7127 u71 71) u128 128),Z2389,Z2389⟩,Z3463⟩,⟨⟨Z819,Z5899,Z819,Z819⟩,⟨Z1643,(R Z6739 u71 71),Z1643,Z1643⟩,⟨(R u116 Z2621 116),(R Z7375 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3716⟩⟩,⟨⟨⟨Z247,Z4228,Z247,Z247⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R Z6138 u71 71) u104 104),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u101 Z1996 101),(R Z6896 u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2975 121),Z7552,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z4774 u8 8),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1368 27),(R Z6372 u104 104),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2273 108),(R Z7026 u128 128),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u56 Z3269 56),(R Z7758 u128 128),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z717,(R Z5210 u86 86),Z717,Z717⟩,⟨Z1522,Z6593,Z1522,Z1522⟩,⟨Z2433,(R Z7158 u71 71),Z2433,Z2433⟩,Z3536⟩,⟨⟨(R u65 Z866 65),Z5974,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1726,(R Z6778 u128 128),Z1726,Z1726⟩,⟨(R (R u116 Z2695 116) u120 120),Z7423,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3783,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z887,Z5988,Z887,Z887⟩,⟨Z1760,Z6784,Z1760,Z1760⟩,⟨(R u37 Z2714 37),Z7429,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z295 u69 69),Z4308,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1106,(R Z6148 u71 71),Z1106,Z1106⟩,⟨(R u57 Z2067 57),Z6920,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2980 121),Z7634,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4783 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1377 27),Z6393,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2281 37),(R Z7054 u71 71),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u56 Z3278 56),(R Z7771 u104 104),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z729,(R Z5220 u86 86),Z729,Z729⟩,⟨Z1527,(R Z6605 u104 104),Z1527,Z1527⟩,⟨Z2439,(R (R Z7172 u71 71) u128 128),Z2439,Z2439⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z933,(R Z6028 u128 128),Z933,Z933⟩,⟨Z1818,Z6819,Z1818,Z1818⟩,⟨Z2817,(R Z7453 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z4544,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1183,(R Z6262 u104 104),Z1183,Z1183⟩,⟨(R u74 Z2150 74),Z6941,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7659 u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z640,(R Z4836 u8 8),Z640,Z640⟩,⟨(R u27 Z1395 27),Z6469,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),(R Z7076 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3372,(R Z7836 u128 128),Z3372,Z3372⟩⟩,⟨⟨(R Z771 u71 71),(R Z5463 u86 86),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u27 Z1564 27),Z6665,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2499 57),(R Z7319 u128 128),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z989,(R Z6070 u104 104),Z989,Z989⟩,⟨(R u37 Z1879 37),Z6842,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 (R (R Z2881 u52 52) u54 54) 56),Z7502,(R u56 (R (R Z2881 u52 52) u54 54) 56),(R u56 (R (R Z2881 u52 52) u54 54) 56)⟩⟩,⟨⟨(R u74 Z501 74),Z4652,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1244,Z6312,Z1244,Z1244⟩,⟨(R Z2195 u44 44),Z6977,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3158,(R Z7696 u128 128),Z3158,Z3158⟩⟩,⟨⟨Z675,(R Z4901 u8 8),Z675,Z675⟩,⟨(R u91 Z1428 91),Z6513,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2374,(R (R Z7110 u71 71) u104 104),Z2374,Z2374⟩,Z3433⟩,⟨⟨(R Z803 u8 8),Z5751,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1618,(R Z6723 u104 104),Z1618,Z1618⟩,⟨(R u118 (R u116 Z2580 116) 118),(R Z7354 u104 104),(R u118 (R u116 Z2580 116) 118),(R u118 (R u116 Z2580 116) 118)⟩,Z3663⟩⟩,⟨⟨⟨Z185,(R Z4024 u8 8),Z185,Z185⟩,⟨Z1027,(R Z6113 u71 71),Z1027,Z1027⟩,⟨(R u37 Z1959 37),Z6876,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2941 121),Z7526,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4755 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1329,Z6353,Z1329,Z1329⟩,⟨(R u108 Z2260 108),(R Z7001 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3234,(R Z7733 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z706,Z5145,Z706,Z706⟩,⟨Z1500,(R Z6565 u128 128),Z1500,Z1500⟩,⟨Z2404,(R Z7135 u71 71),Z2404,Z2404⟩,Z3475⟩,⟨⟨Z824,Z5953,Z824,Z824⟩,⟨(R Z1655 u128 128),(R (R Z6747 u71 71) u128 128),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2639,Z7390,Z2639,Z2639⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3789,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z898,Z5996,Z898,Z898⟩,⟨Z1765,Z6791,Z1765,Z1765⟩,⟨(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120),Z7435,(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120),(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120)⟩⟩,⟨⟨Z320,Z4384,Z320,Z320⟩,⟨(R (R Z1117 u21 21) u54 54),(R Z6164 u71 71),(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u121 Z2093 121),(R Z6924 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7641,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4788 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1381 91),(R Z6400 u128 128),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2290 37),(R Z7059 u71 71),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u56 Z3284 56),Z7785,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z738,Z5342,Z738,Z738⟩,⟨Z1536,(R Z6610 u104 104),Z1536,Z1536⟩,⟨Z2449,Z7297,Z2449,Z2449⟩,Z3575⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3840,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u27 Z945 27),Z6047,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1831,Z6824,Z1831,Z1831⟩,⟨Z2850,(R Z7460 u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z417 1),Z4564,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1201,Z6285,Z1201,Z1201⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6949,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨Z3105,(R (R Z7666 u104 104) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z647,(R Z4851 u8 8),Z647,Z647⟩,⟨(R u27 Z1400 27),(R Z6490 u128 128),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2333,(R Z7083 u71 71),Z2333,Z2333⟩,Z3378⟩,⟨⟨(R Z775 u71 71),(R Z5491 u86 86),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u91 Z1584 91),(R Z6685 u128 128),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2537 u117 117),(R Z7335 u104 104),(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1001,Z6093,Z1001,Z1001⟩,⟨(R u101 Z1891 101),(R Z6848 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2921 57),Z7507,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u74 Z509 74),Z4672,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1252 u120 120),(R Z6317 u104 104),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2203 108),Z6983,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z3180 u54 54),Z7703,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z685,(R Z4956 u86 86),Z685,Z685⟩,⟨Z1447,Z6525,Z1447,Z1447⟩,⟨Z2379,(R (R Z7117 u71 71) u128 128),Z2379,Z2379⟩,Z3439⟩,⟨⟨Z809,Z5851,Z809,Z809⟩,⟨Z1626,(R Z6730 u128 128),Z1626,Z1626⟩,⟨(R u118 Z2585 118),(R Z7361 u128 128),(R u118 Z2585 118),(R u118 Z2585 118)⟩,Z3689⟩⟩,⟨⟨⟨Z190,(R Z4044 u8 8),Z190,Z190⟩,⟨(R u116 Z1031 116),(R Z6125 u71 71),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1969 37),(R Z6887 u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2949 57),Z7533,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z560,(R Z4760 u8 8),Z560,Z560⟩,⟨(R u74 Z1350 74),Z6361,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 Z2265 108),(R Z7008 u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3258 u128 128),(R Z7740 u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u74 Z710 74),Z5171,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1513,(R Z6569 u104 104),Z1513,Z1513⟩,⟨Z2414,(R Z7140 u71 71),Z2414,Z2414⟩,Z3489⟩,⟨⟨Z828,(R Z5959 u71 71),Z828,Z828⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6768,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2682 116),Z7401,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z907 u2 2),(R Z6000 u104 104),(R Z907 u2 2),(R Z907 u2 2)⟩,⟨Z1788,Z6796,Z1788,Z1788⟩,⟨Z2806,Z7442,Z2806,Z2806⟩⟩,⟨⟨(R Z324 u8 8),Z4508,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1158,Z6233,Z1158,Z1158⟩,⟨Z2117,(R Z6931 u128 128),Z2117,Z2117⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7646,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4806 u8 8) u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1387 91),Z6452,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2304 101),(R Z7066 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3327,(R Z7796 u128 128),Z3327,Z3327⟩⟩,⟨⟨Z747,(R Z5421 u86 86),Z747,Z747⟩,⟨Z1545,(R Z6622 u104 104),Z1545,Z1545⟩,⟨(R Z2460 u44 44),(R Z7306 u128 128),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3589⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3859,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z970 91),Z6056,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6830,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R (R Z2855 u117 117) u120 120),(R (R Z7467 u104 104) u128 128),(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4584,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u56 Z1210 56),Z6296,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u74 Z2161 74),Z6954,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z3123 57),Z7680,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4858 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1404 27),Z6495,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2348,(R (R Z7087 u71 71) u104 104),Z2348,Z2348⟩,Z3385⟩,⟨⟨Z781,Z5571,Z781,Z781⟩,⟨(R u91 Z1591 91),(R Z6713 u71 71),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2563 u52 52) u54 54),Z7343,(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩,Z3637⟩⟩,⟨⟨⟨Z161,(R Z3984 u8 8),Z161,Z161⟩,⟨(R Z1014 u52 52),(R Z6098 u128 128),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),(R Z6855 u128 128),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨(R u57 Z2927 57),Z7513,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u27 Z515 27),Z4724,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6325,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2250 108),Z6990,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u118 Z3201 118),(R Z7710 u104 104),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u74 Z698 74),Z5072,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u85 Z1475 85),(R Z6532 u128 128),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2383,(R Z7122 u71 71),Z2383,Z2383⟩,Z3446⟩,⟨⟨Z815,(R Z5882 u71 71),Z815,Z815⟩,⟨Z1634,(R Z6736 u71 71),Z1634,Z1634⟩,⟨(R Z2615 u52 52),(R Z7369 u128 128),(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3708⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4116,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u116 Z1035 116),(R Z6132 u71 71),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1973 37),(R Z6892 u71 71),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2954 57),(R Z7541 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z4767 u8 8),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u27 Z1362 27),(R Z6369 u104 104),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2269 108),(R (R Z7015 u104 104) u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3263,(R (R Z7747 u104 104) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u74 Z714 74),Z5191,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1519,Z6577,Z1519,Z1519⟩,⟨Z2430,(R (R Z7147 u71 71) u104 104),Z2430,Z2430⟩,Z3509⟩,⟨⟨(R Z852 u21 21),Z5968,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6773,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2689 116),Z7406,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z6009,Z924,Z924⟩,⟨Z1813,Z6801,Z1813,Z1813⟩,⟨(R u56 Z2811 56),Z7447,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z393,Z4524,Z393,Z393⟩,⟨(R u85 Z1175 85),Z6245,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2141 u10 10) u44 44),Z6936,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨Z3052,(R Z7652 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z619,(R (R Z4811 u8 8) u86 86),Z619,Z619⟩,⟨(R u91 Z1391 91),Z6460,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2313 101),(R Z7071 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3351,(R Z7810 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z757,(R Z5443 u86 86),Z757,Z757⟩,⟨(R Z1552 u86 86),(R (R Z6626 u104 104) u128 128),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u108 Z2474 108),(R Z7312 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z979 91),Z6065,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z1859 108),Z6837,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2868 56),Z7481,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u74 Z488 74),Z4620,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1222 u8 8),Z6306,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2181,Z6972,Z2181,Z2181⟩,⟨(R u121 Z3143 121),(R Z7689 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4886 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1424 91),(R Z6502 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2354 u38 38),(R (R Z7094 u71 71) u128 128),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3401⟩,⟨⟨(R Z798 u8 8),Z5735,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1598 91),Z6719,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u118 Z2573 118),Z7348,(R u118 Z2573 118),(R u118 Z2573 118)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),(R Z4008 u8 8),(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨Z1021,(R Z6108 u71 71),Z1021,Z1021⟩,⟨(R u118 (R u101 Z1939 101) 118),(R (R Z6862 u104 104) u128 128),(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,⟨(R u121 Z2933 121),(R Z7521 u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4741 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6331,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2255 108),Z6995,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3207 u128 128),(R Z7722 u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u74 Z702 74),(R Z5095 u86 86),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1483,(R Z6540 u104 104),Z1483,Z1483⟩,⟨Z2392,(R Z7128 u71 71),Z2392,Z2392⟩,Z3465⟩,⟨⟨Z820,Z5910,Z820,Z820⟩,⟨Z1646,(R (R Z6740 u71 71) u104 104),Z1646,Z1646⟩,⟨(R u116 Z2623 116),(R (R Z7376 u104 104) u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3718⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z4248,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),(R (R Z6139 u71 71) u104 104),(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117)⟩,⟨(R u101 Z1998 101),(R Z6899 u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2976 121),(R Z7556 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4775 u8 8),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1369 27),Z6377,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2274 108),Z7029,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3270,Z7761,Z3270,Z3270⟩⟩,⟨⟨Z721,(R Z5211 u86 86),Z721,Z721⟩,⟨Z1523,(R Z6597 u128 128),Z1523,Z1523⟩,⟨Z2434,(R Z7161 u71 71),Z2434,Z2434⟩,Z3538⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5976,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1734 u2 2) u38 38),Z6779,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨(R (R u116 Z2696 116) u120 120),Z7424,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3784,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z890,Z5992,Z890,Z890⟩,⟨Z1761,(R Z6785 u104 104),Z1761,Z1761⟩,⟨(R (R Z2722 u21 21) u54 54),Z7432,(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R Z4328 u86 86),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨Z1107,(R Z6149 u71 71),Z1107,Z1107⟩,⟨(R u57 Z2074 57),Z6921,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2981 121),(R Z7635 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4784 u8 8) u86 86),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1378 91),(R Z6397 u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2284 37),(R Z7056 u71 71),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u56 Z3279 56),(R Z7774 u104 104),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z732,(R Z5221 u86 86),Z732,Z732⟩,⟨Z1529,(R Z6606 u104 104),Z1529,Z1529⟩,⟨Z2443,Z7293,Z2443,Z2443⟩,Z3564⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3835,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z934 u86 86),(R Z6032 u71 71),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1819,Z6820,Z1819,Z1819⟩,⟨Z2819,Z7455,Z2819,Z2819⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z4548,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u85 Z1187 85),(R Z6263 u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u74 Z2152 74),Z6944,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7661 u104 104),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z642,(R Z4842 u8 8),Z642,Z642⟩,⟨(R u27 Z1397 27),Z6485,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2325,(R Z7077 u71 71),Z2325,Z2325⟩,⟨Z3373,(R Z7842 u128 128),Z3373,Z3373⟩⟩,⟨⟨(R Z772 u71 71),(R Z5466 u86 86),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u27 Z1570 27),(R Z6672 u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2506 57),Z7332,(R u57 Z2506 57),(R u57 Z2506 57)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z992,(R Z6071 u104 104),Z992,Z992⟩,⟨(R (R u37 Z1888 37) u38 38),Z6843,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 (R (R Z2882 u52 52) u54 54) 56),Z7503,(R u56 (R (R Z2882 u52 52) u54 54) 56),(R u56 (R (R Z2882 u52 52) u54 54) 56)⟩⟩,⟨⟨(R u74 Z506 74),Z4664,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R (R Z1249 u86 86) u120 120),Z6313,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u108 Z2197 108),Z6980,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3161,(R Z7697 u104 104),Z3161,Z3161⟩⟩,⟨⟨Z679,(R Z4902 u8 8),Z679,Z679⟩,⟨(R u91 Z1429 91),Z6514,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2376,(R Z7112 u71 71),Z2376,Z2376⟩,Z3434⟩,⟨⟨Z805,Z5752,Z805,Z805⟩,⟨Z1620,Z6725,Z1620,Z1620⟩,⟨(R u116 Z2581 116),Z7356,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3665⟩⟩,⟨⟨⟨Z187,(R Z4028 u8 8),Z187,Z187⟩,⟨(R u116 Z1028 116),(R Z6114 u71 71),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1960 37),(R Z6877 u128 128),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2942 121),Z7529,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4757 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1331 u10 10),Z6355,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2261 108),Z7003,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3251,Z7735,Z3251,Z3251⟩⟩,⟨⟨Z707,Z5147,Z707,Z707⟩,⟨Z1501,(R Z6566 u128 128),Z1501,Z1501⟩,⟨Z2406,(R (R Z7136 u71 71) u128 128),Z2406,Z2406⟩,Z3479⟩,⟨⟨Z825,Z5955,Z825,Z825⟩,⟨(R Z1656 u128 128),Z6764,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2646,(R Z7397 u128 128),Z2646,Z2646⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3791,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z901,(R Z5997 u104 104),Z901,Z901⟩,⟨Z1773,(R Z6792 u128 128),Z1773,Z1773⟩,⟨(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120),(R Z7436 u104 104),(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120),(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4432,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1148,(R (R Z6165 u71 71) u128 128),Z1148,Z1148⟩,⟨(R u121 Z2096 121),Z6926,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7642 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R (R Z4800 u8 8) u86 86),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1382 91),Z6449,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2291 37),(R (R Z7060 u71 71) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3317,(R Z7786 u128 128),Z3317,Z3317⟩⟩,⟨⟨Z739,Z5372,Z739,Z739⟩,⟨Z1538,(R Z6611 u104 104),Z1538,Z1538⟩,⟨Z2450,Z7298,Z2450,Z2450⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z954 27),Z6048,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z1846 108),Z6827,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2852,(R Z7462 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z424 1),Z4568,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1202,Z6288,Z1202,Z1202⟩,⟨(R u108 Z2157 108),Z6950,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z3110 57),Z7673,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z650,(R Z4852 u8 8),Z650,Z650⟩,⟨(R u27 Z1401 27),(R Z6491 u128 128),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2341,(R Z7084 u71 71),Z2341,Z2341⟩,Z3380⟩,⟨⟨(R Z776 u71 71),(R Z5493 u86 86),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1585 91),(R Z6688 u128 128),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2541,Z7337,Z2541,Z2541⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1003,Z6095,Z1003,Z1003⟩,⟨(R u101 Z1894 101),Z6850,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2924 57),Z7510,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u74 Z510 74),Z4688,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R (R Z1253 u86 86) u120 120),(R Z6318 u104 104),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u108 Z2205 108),(R Z6984 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u118 Z3192 118),(R Z7704 u128 128),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z686,Z5011,Z686,Z686⟩,⟨Z1450,(R Z6529 u128 128),Z1450,Z1450⟩,⟨Z2380,(R Z7118 u71 71),Z2380,Z2380⟩,Z3441⟩,⟨⟨Z811,Z5852,Z811,Z811⟩,⟨Z1628,(R Z6732 u71 71),Z1628,Z1628⟩,⟨(R u118 Z2586 118),(R Z7362 u104 104),(R u118 Z2586 118),(R u118 Z2586 118)⟩,Z3690⟩⟩,⟨⟨⟨Z191,(R Z4048 u8 8),Z191,Z191⟩,⟨Z1032,(R Z6126 u71 71),Z1032,Z1032⟩,⟨(R u37 Z1970 37),(R Z6889 u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2950 57),Z7537,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z565,(R Z4761 u8 8),Z565,Z565⟩,⟨(R u74 Z1352 74),Z6363,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2266 108),(R Z7010 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R Z3259 u128 128),(R Z7742 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z711,Z5175,Z711,Z711⟩,⟨Z1515,(R Z6570 u104 104),Z1515,Z1515⟩,⟨Z2418,(R Z7143 u71 71),Z2418,Z2418⟩,Z3491⟩,⟨⟨Z829,(R Z5960 u71 71),Z829,Z829⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6769,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2683 116),Z7402,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3805,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z908 u2 2),Z6005,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1789,Z6797,Z1789,Z1789⟩,⟨(R u56 Z2807 56),(R Z7443 u128 128),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z326,Z4512,Z326,Z326⟩,⟨Z1167,Z6235,Z1167,Z1167⟩,⟨Z2122,Z6932,Z2122,Z2122⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7647,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4807 u8 8) u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1388 91),Z6456,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2307 101),(R (R Z7067 u71 71) u128 128),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3331,(R Z7803 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z751,(R Z5431 u86 86),Z751,Z751⟩,⟨(R Z1547 u86 86),(R Z6623 u104 104),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u108 Z2462 108),Z7308,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z971 91),Z6061,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1853 108),(R Z6831 u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2856 u117 117) u120 120),Z7474,(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4588,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u56 Z1214 56),Z6301,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u74 Z2162 74),Z6957,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z3132 121),(R Z7681 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4861 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1421 91),Z6496,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2350 u38 38),(R Z7089 u71 71),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3386⟩,⟨⟨Z783,Z5637,Z783,Z783⟩,⟨(R u91 Z1592 91),Z6715,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u118 (R u116 Z2568 116) 118),Z7344,(R u118 (R u116 Z2568 116) 118),(R u118 (R u116 Z2568 116) 118)⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),(R Z3988 u8 8),(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1016,(R Z6099 u128 128),Z1016,Z1016⟩,⟨(R u101 Z1936 101),(R Z6857 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2929 57),(R Z7514 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4728,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6326,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2251 108),(R Z6991 u128 128),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u118 Z3202 118),(R (R Z7711 u104 104) u128 128),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z699,(R Z5073 u86 86),Z699,Z699⟩,⟨Z1476,Z6535,Z1476,Z1476⟩,⟨Z2386,(R Z7123 u71 71),Z2386,Z2386⟩,Z3447⟩,⟨⟨Z817,Z5894,Z817,Z817⟩,⟨Z1635,(R Z6737 u71 71),Z1635,Z1635⟩,⟨(R Z2616 u52 52),(R Z7371 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3712⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4164,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1036,(R Z6133 u71 71),Z1036,Z1036⟩,⟨(R u37 Z1974 37),(R (R Z6893 u71 71) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2973 121),(R Z7544 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z4769 u8 8) u86 86),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1365 27),(R Z6370 u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2271 108),Z7022,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3265,Z7754,Z3265,Z3265⟩⟩,⟨⟨(R u74 Z715 74),(R Z5208 u86 86),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1520,Z6581,Z1520,Z1520⟩,⟨Z2431,(R (R Z7150 u71 71) u104 104),Z2431,Z2431⟩,Z3512⟩,⟨⟨(R u65 Z859 65),Z5969,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6774,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2693 116),Z7409,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z930 u86 86),Z6021,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1814,Z6804,Z1814,Z1814⟩,⟨(R u56 Z2813 56),Z7448,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z396,Z4528,Z396,Z396⟩,⟨(R u85 Z1176 85),Z6249,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2144 108),Z6937,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7654,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z622,(R (R Z4812 u8 8) u86 86),Z622,Z622⟩,⟨(R u91 Z1392 91),(R Z6461 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),(R Z7072 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3352,(R (R Z7811 u104 104) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z760,(R Z5452 u86 86),Z760,Z760⟩,⟨Z1553,(R (R Z6627 u104 104) u128 128),Z1553,Z1553⟩,⟨(R (R Z2485 u104 104) u128 128),Z7314,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z980 91),Z6067,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 Z1860 116),(R Z6838 u128 128),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u56 Z2869 56),(R Z7482 u128 128),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u74 Z491 74),Z4624,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1232,Z6308,Z1232,Z1232⟩,⟨Z2188,Z6973,Z2188,Z2188⟩,⟨(R u121 Z3144 121),Z7691,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z671,(R Z4887 u8 8),Z671,Z671⟩,⟨(R u91 Z1425 91),(R Z6503 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2355 u38 38),(R Z7107 u71 71),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3403⟩,⟨⟨(R Z799 u8 8),Z5736,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1603,Z6720,Z1603,Z1603⟩,⟨(R u118 Z2574 118),Z7351,(R u118 Z2574 118),(R u118 Z2574 118)⟩,Z3645⟩⟩,⟨⟨⟨Z175,(R Z4012 u8 8),Z175,Z175⟩,⟨(R u116 Z1022 116),(R Z6109 u71 71),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1940 101),Z6869,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2935 121),Z7522,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4751 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6341,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2256 108),Z6996,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3211,Z7725,Z3211,Z3211⟩⟩,⟨⟨(R u74 Z703 74),(R Z5101 u86 86),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u85 Z1487 85),Z6548,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2395,(R (R Z7129 u71 71) u104 104),Z2395,Z2395⟩,Z3469⟩,⟨⟨Z821,(R Z5922 u104 104),Z821,Z821⟩,⟨Z1649,(R Z6742 u71 71),Z1649,Z1649⟩,⟨(R u116 Z2626 116),Z7383,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3719⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z4252,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),(R (R Z6140 u71 71) u104 104),(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117)⟩,⟨(R (R Z2009 u71 71) u104 104),(R (R Z6900 u71 71) u128 128),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u121 Z2977 121),(R Z7560 u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4777 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1372 27),Z6379,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2275 108),(R Z7030 u128 128),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u56 Z3272 56),(R Z7762 u128 128),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z724,(R Z5214 u86 86),Z724,Z724⟩,⟨Z1524,(R Z6598 u128 128),Z1524,Z1524⟩,⟨Z2435,(R (R Z7162 u71 71) u128 128),Z2435,Z2435⟩,Z3539⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5981,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1735 u2 2) u38 38),Z6781,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R (R u116 Z2698 116) u120 120),Z7425,(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩,Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38725 ok38725)
