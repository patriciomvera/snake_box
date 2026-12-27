import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s37594 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 57349) (lf 57349)) (node (lf 8412526040113757855906) (lf 1080987068958376032) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691421873) (lf 1466504) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315742763) (lf 891797398547021844) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3178821) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 123156980039726) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 11006828580) (lf 16040845519) (lf 16040845519)) (node (lf 70926084202545) (lf 1044956070164529178) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 88520954929301) (lf 10604339230) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916265447589) (lf 8412724190796216795166) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846135515) (lf 9396355084) (lf 16846135515) (lf 16846135515)) (node (lf 2023639) (lf 103365904662576) (lf 2023639) (lf 2023639))) (node (node (lf 122606352326799) (lf 1116985074618007563) (lf 122606352326799) (lf 122606352326799)) (node (lf 1126004372998078618) (lf 1144050656337707128) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140752589668572) (lf 8117288045344570212364) (lf 140752589668572) (lf 140752589668572)) (lf 141304358985951))) (node (node (node (lf 1204363) (lf 3359007) (lf 1204363) (lf 1204363)) (node (lf 11745419399) (lf 1144046259834699888) (lf 11745419399) (lf 11745419399)) (node (lf 7121298999747529801888) (lf 16577036300) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1639378441600868452) (lf 891816090244972564) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 113811198828687) (lf 3277151) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403519221903) (lf 139650460008506) (lf 131403519221903) (lf 131403519221903)) (node (lf 6241820693) (lf 16577331248) (lf 6241820693) (lf 6241820693)) (node (lf 1153054011731804336) (lf 891816091050278944) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 6107389979) (lf 14362435670) (lf 6107389979) (lf 6107389979)) (node (lf 1515699) (lf 7084387486198430908456) (lf 1515699) (lf 1515699)) (node (lf 139103322218715) (lf 129751499767850) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 990900782289879100) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214846489) (lf 1080959577409585198) (lf 2214846489) (lf 2214846489)) (node (lf 103916399665325) (lf 8855392017465150701620) (lf 103916399665325) (lf 103916399665325)) (node (lf 7852630117) (lf 891816089708101644) (lf 7852630117) (lf 7852630117)) (lf 70927023808625))) (node (node (node (lf 11074084997) (lf 3309867) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222821) (lf 116558836432926) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466157489704943750) (lf 16577101844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9298240007368016167084) (lf 9445723839029763080212) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3556974613) (lf 3162479) (lf 3556974613) (lf 3556974613)) (node (lf 1369155863667154990) (lf 139652339056726) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1108003719927611542) (lf 2023622) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056371) (lf 8707854082677108604960) (lf 2056371) (lf 2056371))) (node (node (lf 6241345549) (lf 94568201674776) (lf 6241345549) (lf 6241345549)) (node (lf 3825639465) (lf 1026916384095633454) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664186958) (lf 127558113886300) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 68726792364093) (lf 129757942956140) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1008911880453079192) (lf 1116999922454822970) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523358271) (lf 9298167925027583557696) (lf 8523358271) (lf 8523358271)) (node (lf 1099008067021611172) (lf 8191345237617185357836) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141304359002361))) (node (node (node (lf 7305658333200028598407) (lf 3473719) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736874783047434250) (lf 138549740404776) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1925315) (lf 1071941381091909658) (lf 1925315) (lf 1925315)) (node (lf 132507192090799) (lf 96767358402586) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5838675991) (lf 3473785) (lf 5838675991) (lf 5838675991)) (node (lf 1080969475564880040) (lf 1080958478770372632) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 696345) (lf 15973376110) (lf 696345) (lf 696345)) (node (lf 16712114389) (lf 11811553322) (lf 16712114389) (lf 16712114389))) (node (node (lf 52229017165847) (lf 783713205909569566) (lf 52229017165847) (lf 52229017165847)) (node (lf 16711622825) (lf 1035944474071318612) (lf 16711622825) (lf 16711622825)) (node (lf 9371950412022486253726) (lf 693631311247785996) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224522429) (lf 140753461313646) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10773348927599102173188) (lf 1144021520621748288) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 9371810785588751483038) (lf 9298276037806919712880) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108608659625) (lf 96766553096206) (lf 128108608659625) (lf 128108608659625)) (lf 141303956250849)))) (node (node (node (node (lf 286727) (lf 3326221) (lf 286727) (lf 286727)) (node (lf 8412526040113757855876) (lf 1144037459983581280) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197744817) (lf 135804451094620) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040960235) (lf 6936696429023057936404) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891447050372) (lf 3342661) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1433647) (lf 139649654702126) (lf 1433647) (lf 1433647)) (node (lf 12470404365078758055954) (lf 13287972906) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 141303419363565) (lf 1153049058291482650) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 101715631349909) (lf 1409163) (lf 101715631349909) (lf 101715631349909)) (node (lf 103915996881045) (lf 9372080983420424912926) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967070875) (lf 792711608869978126) (lf 14967070875) (lf 14967070875)) (node (lf 141303956185273) (lf 1071965574777389104) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 105014032031887) (lf 102266125246522) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311931) (lf 8855301942174068244526) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668512) (lf 8781370831999322030092) (lf 140752589668512) (lf 140752589668512)) (lf 140204578824415))) (node (node (node (lf 1597587) (lf 3178789) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 1144050657881211000) (lf 1384489) (lf 1384489)) (node (lf 9445602264933327044768) (lf 78068748468238) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 130307900350637) (lf 8707709960891962720276) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 927837191354310794) (lf 3539301) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1071961176731410598) (lf 136352327729216) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 120960574963860) (lf 1112519961656279088) (lf 120960574963860) (lf 120960574963860)) (node (lf 111830139851395718072385586) (lf 1044938478380875808) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981871590588432522) (lf 15301959780) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 2023609) (lf 9297996775047603634216) (lf 2023609) (lf 2023609)) (node (lf 9298167940976811344076) (lf 990888684172312624) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816731) (lf 15570796604) (lf 17114816731) (lf 17114816731))) (node (node (lf 53328528793625) (lf 837768496066019380) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472885) (lf 9372026952319524274228) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307766132963) (lf 13288701964) (lf 130307766132963) (lf 130307766132963)) (lf 70927023743041))) (node (node (node (lf 1105927) (lf 3211569) (lf 1105927) (lf 1105927)) (node (lf 128105521160357) (lf 131951999451166) (lf 128105521160357) (lf 128105521160357)) (node (lf 876635) (lf 792718200235491354) (lf 876635) (lf 876635)) (node (lf 9298240007367613317292) (lf 891800697484607514) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 99516071190675) (lf 3309935) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849709) (lf 138553498501216) (lf 132503030849709) (lf 132503030849709)) (node (lf 712789) (lf 14764703795) (lf 712789) (lf 712789)) (node (lf 9224480056518695862450) (lf 891809494248849444) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6241394709) (lf 878307490654584856) (lf 6241394709) (lf 6241394709)) (node (lf 4362543129) (lf 864790096044884020) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862871) (lf 78074720927756) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792886373586534460) (lf 129757136912476) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2885984291) (lf 954870336271843392) (lf 2885984291) (lf 2885984291)) (node (lf 8523341871) (lf 9372026958916594040896) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777123) (lf 5903651735997144842254) (lf 131407277777123) (lf 131407277777123)) (lf 141304358969585))) (node (node (node (lf 83572078723204) (lf 3391803) (lf 83572078723204) (lf 83572078723204)) (node (lf 103915728511141) (lf 12886310976) (lf 103915728511141) (lf 103915728511141)) (node (lf 8634058124478226382986) (lf 1112485875721568288) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 140203907735727) (lf 103364428267546) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671562903) (lf 3375485) (lf 10671562903) (lf 10671562903)) (node (lf 483379) (lf 9150548914451132366872) (lf 483379) (lf 483379)) (node (lf 8120967193) (lf 17181335680) (lf 8120967193) (lf 8120967193)) (node (lf 16980549813) (lf 12616957994) (lf 16980549813) (lf 16980549813))) (node (node (lf 34636696870927) (lf 864777999202385950) (lf 34636696870927) (lf 34636696870927)) (node (lf 33539064422427) (lf 1144030865128407124) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690051105) (lf 84671790792716) (lf 53332690051105) (lf 53332690051105)) (lf 139104127525053)) (node (node (lf 99517413499043) (lf 1026937276360065108) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738221944865) (lf 135800692301860) (lf 35738221944865) (lf 35738221944865)) (node (lf 136905372803301) (lf 103363622961166) (lf 136905372803301) (lf 136905372803301)) (lf 9482770506747171700960)))) (node (node (node (node (lf 1138821) (lf 3326223) (lf 1138821) (lf 1138821)) (node (lf 6912548903) (lf 1135032463510175844) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728441) (lf 1112473779751305228) (lf 141300197728441) (lf 141300197728441)) (node (lf 16846282987) (lf 1044923084412551188) (lf 16846282987) (lf 16846282987))) (node (node (lf 43433863536647) (lf 3260747) (lf 43433863536647) (lf 43433863536647)) (node (lf 61026184060943) (lf 131953475846196) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698602707) (lf 2023466) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363505) (lf 999887084515049504) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 720660063086346376) (lf 12080734260) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 6936804533563976614036) (lf 9297942731852075089960) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810525) (lf 10335879194) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 129754184122416) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122608365592719) (lf 125357413204068) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362575925) (lf 8855446057362144362542) (lf 4362575925) (lf 4362575925)) (node (lf 15504023779) (lf 108861046734860) (lf 15504023779) (lf 15504023779)) (lf 9445881521099733975230))) (node (node (node (lf 1409392645) (lf 3375401) (lf 1409392645) (lf 1409392645)) (node (lf 1333096278779019300) (lf 95667712540696) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1859779) (lf 16577052686) (lf 1859779) (lf 1859779)) (node (lf 132507057823917) (lf 122055723565076) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176664227982) (lf 123159530176596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134155184283796) (lf 12617441340) (lf 134155184283796) (lf 134155184283796)) (node (lf 2007251) (lf 1062958374448889888) (lf 2007251) (lf 2007251))) (node (node (lf 2214813717) (lf 16107724912) (lf 2214813717) (lf 2214813717)) (node (lf 1564839) (lf 9150449844055423057960) (lf 1564839) (lf 1564839)) (node (lf 1135028616763703500) (lf 1622152) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 9372081034554964132026) (lf 1044956072446230588) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53330676293657) (lf 1008905281906409524) (lf 53330676293657) (lf 53330676293657)) (node (lf 1135012671898730676) (lf 7896161328929044070458) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 130307766132901) (lf 1062958373106712588) (lf 130307766132901) (lf 130307766132901)) (lf 70926889590849))) (node (node (node (lf 10134560903) (lf 3391797) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289417) (lf 11544100904) (lf 128104984289417) (lf 128104984289417)) (node (lf 1794253) (lf 12013748250) (lf 1794253) (lf 1794253)) (node (lf 69826572574767) (lf 1044923084815204378) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 810731505810817156) (lf 3359091) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106114751766697) (lf 136355548954736) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510272537) (lf 14898937907) (lf 6510272537) (lf 6510272537)) (node (lf 8121131093) (lf 1071965573972082724) (lf 8121131093) (lf 8121131093))) (node (node (lf 4093812749) (lf 1008889888743620632) (lf 4093812749) (lf 4093812749)) (node (lf 12953526453) (lf 1135009372222488634) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612375) (lf 6936642381429482881036) (lf 140202699612375) (lf 140202699612375)) (node (lf 139105067180253) (lf 129757271130206) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15235080355) (lf 1035935129564659776) (lf 15235080355) (lf 15235080355)) (node (lf 12953575583) (lf 9150593984532266614870) (lf 12953575583) (lf 12953575583)) (node (lf 128108608413863) (lf 6493974567954688507918) (lf 128108608413863) (lf 128108608413863)) (lf 141304358904001))) (node (node (node (lf 92369178402948) (lf 3277117) (lf 92369178402948) (lf 92369178402948)) (node (lf 130304812916909) (lf 15302230116) (lf 130304812916909) (lf 130304812916909)) (node (lf 129757137707148) (lf 16577200160) (lf 129757137707148) (lf 129757137707148)) (node (lf 9372026984762366017710) (lf 13288816666) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14429642899) (lf 3539325) (lf 14429642899) (lf 14429642899)) (node (lf 1532083) (lf 8264898036627138740254) (lf 1532083) (lf 1532083)) (node (lf 6241869851) (lf 135805257089116) (lf 6241869851) (lf 6241869851)) (node (lf 9298276040562678857908) (lf 14764703786) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 86441664369572614550765582) (lf 1116979578335592478) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 105016045559963) (lf 1144031964640034902) (lf 105016045559963) (lf 105016045559963)) (node (lf 8657838173) (lf 8707556834106585333772) (lf 8657838173) (lf 8657838173)) (lf 9445872513899808129212)) (node (node (lf 95119098552453) (lf 1135023667417153620) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862534705) (lf 84671522562074) (lf 70922862534705) (lf 70922862534705)) (node (lf 1117024664621465828) (lf 122055320911886) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 9482770504547611443392)))) (node (node (node (node (lf 1138823) (lf 3162395) (lf 1138823) (lf 1138823)) (node (lf 11342766215) (lf 1117024658312331376) (lf 11342766215) (lf 11342766215)) (node (lf 106115288670369) (lf 792710508217499660) (lf 106115288670369) (lf 106115288670369)) (node (lf 13429788193594314408036) (lf 1062930883167993876) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9961593105863866925062) (lf 3277149) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318524477583) (lf 123157785346106) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 1112492473865175088) (lf 1744981) (lf 1744981)) (node (lf 141303419314353) (lf 96767761055776) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 828750302635262088) (lf 12886040640) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9002857884217955877012) (lf 8264952085320225423400) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389402717) (lf 11006967844) (lf 8389402717) (lf 8389402717)) (node (lf 8389615675) (lf 1044956071640924208) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140627843104910) (lf 878307492130979886) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11658900736126696767540) (lf 8264979113515059462196) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 8634112179769926238370) (lf 96766418878476) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023841401))) (node (node (node (lf 172037) (lf 3522857) (lf 172037) (lf 172037)) (node (lf 128104447402149) (lf 11544018974) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575865442498) (lf 792714901700608020) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104127590605) (lf 140747421515796) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161207443) (lf 3244397) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446959) (lf 136353669906516) (lf 62126769446959) (lf 62126769446959)) (node (lf 118211661586583) (lf 135805256826940) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023635) (lf 129753110380576) (lf 2023635) (lf 2023635))) (node (node (lf 1812111373) (lf 16913031292) (lf 1812111373) (lf 1812111373)) (node (lf 2023591) (lf 9298275998224501112872) (lf 2023591) (lf 2023591)) (node (lf 53332690001951) (lf 1900680) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889558109) (lf 1900742) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 123708011454623) (lf 864793392365174842) (lf 123708011454623) (lf 123708011454623)) (node (lf 1564735) (lf 9298276008120105762874) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 15570403340) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 70926621089889))) (node (node (node (lf 11208351879) (lf 3522869) (lf 11208351879) (lf 11208351879)) (node (lf 8560081976655523119240) (lf 105564391079976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1794255) (lf 1112510064575086618) (lf 1794255) (lf 1794255)) (node (lf 110621361578709332567638062) (lf 108861986258970) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 954862087049461892) (lf 3375481) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 864788446912544936) (lf 139654620758136) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 794709) (lf 2023656) (lf 794709) (lf 794709)) (node (lf 8389566517) (lf 129753378816036) (lf 8389566517) (lf 8389566517))) (node (node (lf 10478164998020239933460) (lf 1116999920173121560) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 12953526441) (lf 1135012670757371968) (lf 12953526441) (lf 12953526441)) (node (lf 8265145767599913156766) (lf 1044916486805815308) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224719069) (lf 15973810286) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10773132748219717271556) (lf 1116999922857476160) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17114325179) (lf 9298276029010826690656) (lf 17114325179) (lf 17114325179)) (node (lf 9076843046387410583718) (lf 90169483231246) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 141304224751809))) (node (node (node (lf 352267) (lf 3408193) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 17047060606) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731087) (lf 90163376373796) (lf 7449731087) (lf 7449731087)) (node (lf 9372022478413690945710) (lf 129752707727386) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7895918115861830975622) (lf 3441023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661720085) (lf 1080958479173025822) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107586587) (lf 130857453862963) (lf 6107586587) (lf 6107586587)) (node (lf 974935) (lf 15972810794) (lf 974935) (lf 974935))) (node (node (lf 122606352326811) (lf 94569275416616) (lf 122606352326811) (lf 122606352326811)) (node (lf 855787295844221082) (lf 1117018063457157220) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345490653) (lf 6493974566855176880140) (lf 141302345490653) (lf 141302345490653)) (lf 70927023726687)) (node (node (lf 99517413499013) (lf 1117010368419266646) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268288241696) (lf 96766150467632) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117024664621465768) (lf 140747018862606) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 1117015862219309152) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691421857) (lf 1114231) (lf 106115691421857) (lf 106115691421857)) (node (lf 8255299691) (lf 84672327663636) (lf 8255299691) (lf 8255299691))) (node (node (lf 147335430619140) (lf 3227973) (lf 147335430619140) (lf 147335430619140)) (node (lf 1062952877965025420) (lf 131953073193006) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966972559) (lf 16577232932) (lf 14966972559) (lf 14966972559)) (node (lf 70926084186161) (lf 8707854079378573721626) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 84122774184073) (lf 13087522846) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916265447573) (lf 9371954882630858309662) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832853147) (lf 990868892963012620) (lf 14832853147) (lf 14832853147)) (node (lf 2039929) (lf 8117414165925346115632) (lf 2039929) (lf 2039929))) (node (node (lf 122608365609119) (lf 1116999921246863400) (lf 122608365609119) (lf 122608365609119)) (node (lf 1548349) (lf 1144052855360962684) (lf 1548349) (lf 1548349)) (node (lf 123709958095008) (lf 8191075021639542636556) (lf 123709958095008) (lf 123709958095008)) (lf 141304358887647))) (node (node (node (lf 1335435) (lf 3490079) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 1135043454868357240) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545776) (lf 1112510063635562508) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104396091627) (lf 103364025614356) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 783713206178758790) (lf 3318163) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384938639) (lf 123158187999296) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785941) (lf 990888681219186736) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153054011597586608) (lf 103364830920736) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 85232590957989897410068490) (lf 14362894422) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564857) (lf 7822257249148155150376) (lf 1564857) (lf 1564857)) (node (lf 139103322218709) (lf 140746616209450) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599003) (lf 1062958376327938108) (lf 16980599003) (lf 16980599003))) (node (node (lf 4362346527) (lf 1116988374428614702) (lf 4362346527) (lf 4362346527)) (node (lf 139100906021045) (lf 9371900851529957670964) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315693605) (lf 103363488743436) (lf 7315693605) (lf 7315693605)) (lf 70927023808609))) (node (node (node (lf 10000375941) (lf 3326251) (lf 10000375941) (lf 10000375941)) (node (lf 97318121808009) (lf 117658348077086) (lf 97318121808009) (lf 97318121808009)) (node (lf 745551) (lf 1071938082557026324) (lf 745551) (lf 745551)) (node (lf 8855504637150434525356) (lf 720660605593452570) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5704458261) (lf 3211631) (lf 5704458261) (lf 5704458261)) (node (lf 1369155863667154984) (lf 125359358771296) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1108007568553853078) (lf 120959567364147) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1859795) (lf 9445732852826087604256) (lf 1859795) (lf 1859795))) (node (node (lf 6241624091) (lf 107213927677976) (lf 6241624091) (lf 6241624091)) (node (lf 3825639449) (lf 1080959579624177710) (lf 3825639449) (lf 3825639449)) (node (lf 105784551419033653416149022) (lf 5903597691702104670220) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658419772) (lf 1153052359779156078) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 123158188531870) (lf 1135009370007896122) (lf 123158188531870) (lf 123158188531870)) (node (lf 4228341807) (lf 9371954901322555981888) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 1044956069225005068) (lf 1892455) (lf 1892455)) (lf 141304359002353))) (node (node (node (lf 92919001325703) (lf 3506487) (lf 92919001325703) (lf 92919001325703)) (node (lf 10994736881380318601226) (lf 11678351406) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1925339) (lf 1153006175592538138) (lf 1925339) (lf 1925339)) (node (lf 140203907735783) (lf 8117360110635189665818) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5838725143) (lf 3539321) (lf 5838725143) (lf 5838725143)) (node (lf 1080969475564863656) (lf 7822284261949826400280) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8120868889) (lf 15972884590) (lf 8120868889) (lf 8120868889)) (node (lf 16712114357) (lf 990888681219162154) (lf 16712114357) (lf 16712114357))) (node (node (lf 34636831121423) (lf 810734803673841694) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711622809) (lf 1080980470345105492) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 6493947545257412608012) (lf 1843297) (lf 1843297)) (node (lf 139104664527069) (lf 1153049062854885470) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 95119098552483) (lf 963886881576763476) (lf 95119098552483) (lf 95119098552483)) (node (lf 1581121) (lf 9372063014101892137072) (lf 1581121) (lf 1581121)) (node (lf 136905372803303) (lf 8117360104038119899150) (lf 136905372803303) (lf 136905372803303)) (lf 141303956250817)))) (node (node (node (node (lf 286739) (lf 3162383) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 1144037463741677664) (lf 1368103) (lf 1368103)) (node (lf 141300197744801) (lf 15570722952) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906726115) (lf 891800697081954324) (lf 15906726115) (lf 15906726115))) (node (node (lf 112161729912970) (lf 3162443) (lf 112161729912970) (lf 112161729912970)) (node (lf 26941189349391) (lf 102266661453876) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430150867) (lf 417834) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107185) (lf 90170691190816) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101715094446217) (lf 1597612) (lf 101715094446217) (lf 101715094446217)) (node (lf 134702859460773) (lf 783720904437121064) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698569883) (lf 9530572814) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284712) (lf 120958090969136) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122606218076303) (lf 107214867365946) (lf 122606218076303) (lf 122606218076303)) (node (lf 4094124085) (lf 8265096203806836424750) (lf 4094124085) (lf 4094124085)) (node (lf 140752589652128) (lf 9445453618654073847820) (lf 140752589652128) (lf 140752589652128)) (lf 140203773386943))) (node (node (node (lf 1597603) (lf 3227941) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 1144052853146370172) (lf 26940786663461) (lf 26940786663461)) (node (lf 9445602263833815416992) (lf 846754799298174990) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139104127639725) (lf 13288767508) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7600842271574514024582) (lf 3359079) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071953480082833550) (lf 138551351017536) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1098999269653364884) (lf 108864268107827) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023669) (lf 8707709967489032486944) (lf 2023669) (lf 2023669))) (node (node (lf 981886983952621706) (lf 15302418532) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564851) (lf 9371783751342576058408) (lf 1564851) (lf 1564851)) (node (lf 1008927827197329612) (lf 1071953477465129008) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 17114816699) (lf 129754989428796) (lf 17114816699) (lf 17114816699))) (node (node (lf 53330676293663) (lf 878304193998700596) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472877) (lf 8265006138411358617658) (lf 139101174472877) (lf 139101174472877)) (node (lf 128108474425509) (lf 990900779068653580) (lf 128108474425509) (lf 128108474425509)) (lf 70927023611969))) (node (node (node (lf 1543626759) (lf 3309873) (lf 1543626759) (lf 1543626759)) (node (lf 128104447385737) (lf 136350046027806) (lf 128104447385737) (lf 128104447385737)) (node (lf 1486246157188972554) (lf 846761396367941658) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 1957999) (lf 87971265249306) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 3342703) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783081) (lf 139653010145376) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120885333) (lf 14765416540) (lf 8120885333) (lf 8120885333)) (node (lf 2007157) (lf 96768029491236) (lf 2007157) (lf 2007157))) (node (node (lf 4093911053) (lf 954870333587488792) (lf 4093911053) (lf 4093911053)) (node (lf 8120705081) (lf 1135006073687605300) (lf 8120705081) (lf 8120705081)) (node (lf 123710025162911) (lf 5682263784414951669772) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224768237) (lf 130856648556636) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 2886000675) (lf 1008911878976176192) (lf 2886000675) (lf 2886000675)) (node (lf 8523341855) (lf 9298276011418640646208) (lf 8523341855) (lf 8523341855)) (node (lf 128108608643271) (lf 6493947546356924235790) (lf 128108608643271) (lf 128108608643271)) (lf 141304358969569))) (node (node (node (lf 92368171745412) (lf 3440955) (lf 92368171745412) (lf 92368171745412)) (node (lf 97318390243469) (lf 14228488276) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906611405) (lf 10737836064) (lf 15906611405) (lf 15906611405)) (node (lf 140203773452463) (lf 8117414153830718210074) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893319) (lf 3391869) (lf 10268893319) (lf 10268893319)) (node (lf 417827) (lf 9150593950447406153752) (lf 417827) (lf 417827)) (node (lf 991257) (lf 17180917879) (lf 991257) (lf 991257)) (node (lf 16443547861) (lf 1622058) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882915343) (lf 954870333990141982) (lf 52228882915343) (lf 52228882915343)) (node (lf 94905178124558541550665770) (lf 1008923975818674262) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8657838175) (lf 8117261023746805940236) (lf 8657838175) (lf 8657838175)) (lf 9445872513900345131228)) (node (node (lf 125905692565667) (lf 1035944475614822484) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862567473) (lf 16576307242) (lf 70922862567473) (lf 70922862567473)) (node (lf 132506789388457) (lf 13288718350) (lf 132506789388457) (lf 132506789388457)) (lf 9482770506747171700928)))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 1204357) (lf 1204357)) (node (lf 6912598055) (lf 1144039662764933220) (lf 6912598055) (lf 6912598055)) (node (lf 106115557105825) (lf 1112477078286237708) (lf 106115557105825) (lf 106115557105825)) (node (lf 1126030764565946594) (lf 9445453623052120358932) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 43433863667727) (lf 3293515) (lf 43433863667727) (lf 43433863667727)) (node (lf 25841409253391) (lf 138550545711156) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 120952453488682) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 127554086584352) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 828750302635278484) (lf 13087703092) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9002857885867424759972) (lf 9371729708147047514152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389369947) (lf 108862389682208) (lf 8389369947) (lf 8389369947)) (node (lf 1153058410315186360) (lf 130853695766576) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7010483411371519295630) (lf 131952939196528) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311925) (lf 9298167915131978907694) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789603) (lf 9395585036) (lf 15369789603) (lf 15369789603)) (lf 9445881518900173848766))) (node (node (node (lf 2483134469) (lf 3408169) (lf 2483134469) (lf 2483134469)) (node (lf 1333096279248805926) (lf 116558433779736) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 827477) (lf 990869989521514510) (lf 827477) (lf 827477)) (node (lf 139104396091597) (lf 15570468884) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10403094675) (lf 3539303) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 125358553464916) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 16577429564) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 120957017227296) (lf 2007219) (lf 2007219))) (node (node (lf 2214813709) (lf 16644137080) (lf 2214813709) (lf 2214813709)) (node (lf 1564823) (lf 9298023796645367906344) (lf 1564823) (lf 1564823)) (node (lf 1135030266232471756) (lf 120959567724636) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2072701) (lf 8707854098070271393852) (lf 2072701) (lf 2072701))) (node (node (lf 10625756967207516225560) (lf 1080971125033140276) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1135012671898730668) (lf 9150539925943575281722) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 134705812644005) (lf 1153030365654286348) (lf 134705812644005) (lf 134705812644005)) (lf 70926889525345))) (node (node (node (lf 11208302727) (lf 3424565) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160329) (lf 95668786282536) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925325) (lf 10335739930) (lf 1925325) (lf 1925325)) (node (lf 69826438291503) (lf 8707583863400931000346) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954846693886673028) (lf 3424627) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 132503030833321) (lf 138554572243056) (lf 132503030833321) (lf 132503030833321)) (node (lf 991319) (lf 14899634270) (lf 991319) (lf 991319)) (node (lf 8121131061) (lf 120957285662756) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241296397) (lf 1008913529116033048) (lf 6241296397) (lf 6241296397)) (node (lf 12416622761) (lf 1008911881190768704) (lf 12416622761) (lf 12416622761)) (node (lf 122610245099679) (lf 891794099475218444) (lf 122610245099679) (lf 122610245099679)) (node (lf 139105067180221) (lf 130856782774366) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1017911383462019235) (lf 1080969473014235200) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114341567) (lf 9150666047623862812768) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 6936696425724523053070) (lf 131407143526599) (lf 131407143526599)) (lf 141304358772929))) (node (node (node (lf 106507) (lf 3309885) (lf 106507) (lf 106507)) (node (lf 130304007577741) (lf 16107536496) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 990879885126164512) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 120956614574106) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671546503) (lf 3359103) (lf 10671546503) (lf 10671546503)) (node (lf 1466531) (lf 954857689606422558) (lf 1466531) (lf 1466531)) (node (lf 6376087635) (lf 1071977664975962163) (lf 6376087635) (lf 6376087635)) (node (lf 991351) (lf 14898937898) (lf 991351) (lf 991351))) (node (node (lf 88521357615255) (lf 1116999920575774750) (lf 88521357615255) (lf 88521357615255)) (node (lf 138001528627387) (lf 1080987067414872160) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510321697) (lf 8781343810401557757964) (lf 6510321697) (lf 6510321697)) (lf 9335178535360133824700)) (node (node (lf 125905692598437) (lf 1144030866671910996) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862469153) (lf 135800021909530) (lf 70922862469153) (lf 70922862469153)) (node (lf 9150666052579048063144) (lf 15570419726) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 9482761497348356702400)))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 1117024662070427760) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695665) (lf 1112485874379390988) (lf 141300197695665) (lf 141300197695665)) (node (lf 1639371844329750628) (lf 6936768486617095995412) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9961593105864873598986) (lf 3293533) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 131403519221927) (lf 131953878499386) (lf 131403519221927) (lf 131403519221927)) (node (lf 761941) (lf 108863462727728) (lf 761941) (lf 761941)) (node (lf 1153054011731837160) (lf 8117360113933724549152) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (node (lf 466995) (lf 9150395800859894513704) (lf 466995) (lf 466995)) (node (lf 8389369941) (lf 1153011673688178724) (lf 8389369941) (lf 8389369941)) (node (lf 8523833403) (lf 8781641067768174051376) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843072142) (lf 954870335063883822) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187765) (lf 8265006135112823734324) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876069) (lf 8117360102938608271372) (lf 1876069) (lf 1876069)) (lf 70927023841393))) (node (node (node (lf 303109) (lf 3162411) (lf 303109) (lf 303109)) (node (lf 97318121824393) (lf 95668115193886) (lf 97318121824393) (lf 97318121824393)) (node (lf 963883583311200390) (lf 9932529684) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104127590573) (lf 8191345242015231868948) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161240211) (lf 3260781) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446953) (lf 138552693194836) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976533143) (lf 1622067) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023603) (lf 130852622024736) (lf 2023603) (lf 2023603))) (node (node (lf 4093861909) (lf 17046790270) (lf 4093861909) (lf 4093861909)) (node (lf 2023575) (lf 9372062974519473537064) (lf 2023575) (lf 2023575)) (node (lf 69825498701855) (lf 15838806124) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492573) (lf 15839314028) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123708011454617) (lf 878307492936286266) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592315) (lf 9372080998813587701818) (lf 4362592315) (lf 4362592315)) (node (lf 1062977070778040484) (lf 129751768203276) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 70926621089857))) (node (node (node (lf 13355835527) (lf 3359031) (lf 13355835527) (lf 13355835527)) (node (lf 8560118009301034123400) (lf 123156577386536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1925327) (lf 1112511164086730778) (lf 1925327) (lf 1925327)) (node (lf 110621361578709332299202606) (lf 10335109146) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 954862087250813060) (lf 3408249) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8855301943827497320616) (lf 139654889193596) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120967253) (lf 15839158380) (lf 8120967253) (lf 8120967253)) (node (lf 7852564533) (lf 130852890460196) (lf 7852564533) (lf 7852564533))) (node (node (lf 1302559) (lf 1135014318682636312) (lf 1302559) (lf 1302559)) (node (lf 12953526425) (lf 1144019870012129344) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194654) (lf 8707529812508821061644) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224719037) (lf 17181769856) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10773348927599102173218) (lf 1135012668542779456) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12819226783) (lf 9372063005305799114848) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 9529802766) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 141304224686305))) (node (node (node (lf 1155211) (lf 3440961) (lf 1155211) (lf 1155211)) (node (lf 130304812884109) (lf 102266258800686) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966972615) (lf 108862657421348) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 130852219371546) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 1144008873956327454) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8255135771) (lf 135805659840622) (lf 8255135771) (lf 8255135771)) (node (lf 2040055) (lf 17180917802) (lf 2040055) (lf 2040055))) (node (node (lf 88521357582479) (lf 810740295393411083) (lf 88521357582479) (lf 88521357582479)) (node (lf 1126004373065261234) (lf 1135039059036438640) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025212065) (lf 6936696424625011425292) (lf 123710025212065) (lf 123710025212065)) (lf 115457138711704186634747966)) (node (node (lf 125906229502117) (lf 1135024766928781398) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288176160) (lf 135802303610940) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1117024664621449384) (lf 5903651739295679725588) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3547567))))) (node (node (node (node (node (lf 286725) (lf 3260685) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 1117015865977405536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744829) (lf 2023560) (lf 141300197744829) (lf 141300197744829)) (node (lf 7449960491) (lf 8117261028144852451348) (lf 7449960491) (lf 7449960491))) (node (node (lf 94567463469188) (lf 3260741) (lf 94567463469188) (lf 94567463469188)) (node (lf 1062952877763625100) (lf 136351119769646) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040714383) (lf 96760446189610) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132323242032) (lf 9445723842328297963546) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 88520954929289) (lf 11275427880) (lf 88520954929289) (lf 88520954929289)) (node (lf 101716973625493) (lf 9298194927933650157598) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070931) (lf 127552745177100) (lf 14967070931) (lf 14967070931)) (node (lf 13872528070710259515448) (lf 8191201142220318539824) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 87421577519247) (lf 1135014319756378152) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222026805) (lf 7822230230848925761582) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564941984) (lf 1044923083875680268) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358887615))) (node (node (node (lf 1597579) (lf 3211553) (lf 1597579) (lf 1597579)) (node (lf 15503515783) (lf 1135043458626453624) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595545760) (lf 1112511163147206668) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507057873069) (lf 8117414150532183326740) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 927828394254614662) (lf 3514795) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 131404458745999) (lf 125357211287616) (lf 131404458745999) (lf 131404458745999)) (node (lf 134705007206549) (lf 990888683031461936) (lf 134705007206549) (lf 134705007206549)) (node (lf 1007733) (lf 8117414157129253093408) (lf 1007733) (lf 1007733))) (node (node (lf 120407194820755) (lf 15033524320) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515687) (lf 8264979106917989695528) (lf 1515687) (lf 1515687)) (node (lf 139103322218701) (lf 108863463424048) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980598971) (lf 120958896275516) (lf 16980598971) (lf 16980598971))) (node (node (lf 6509830175) (lf 1116999921649516590) (lf 6509830175) (lf 6509830175)) (node (lf 139100906021037) (lf 9298167918430513791028) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852564517) (lf 8117414146134136815628) (lf 7852564517) (lf 7852564517)) (lf 70927023808577))) (node (node (node (lf 11074117765) (lf 3359023) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289445) (lf 123155906297886) (lf 128104984289445) (lf 128104984289445)) (node (lf 876623) (lf 738675004706947098) (lf 876623) (lf 876623)) (node (lf 9298240007368015970476) (lf 6493974574551758274586) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5704687637) (lf 3260783) (lf 5704687637) (lf 5704687637)) (node (lf 97318524526761) (lf 131956428636256) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798001593970114710) (lf 15570878515) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859763) (lf 1062977066146562080) (lf 1859763) (lf 1859763))) (node (node (lf 2214764557) (lf 878300893584719896) (lf 2214764557) (lf 2214764557)) (node (lf 8120639541) (lf 1144009974407479342) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664121374) (lf 6493893502061884063756) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658288700) (lf 122060555403356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 123158188531864) (lf 1135014320964337722) (lf 123158188531864) (lf 123158188531864)) (node (lf 4228341791) (lf 9150666030031676768320) (lf 4228341791) (lf 4228341791)) (node (lf 13208400242012121219110) (lf 9445723834631716569100) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 141304359002337))) (node (node (node (lf 92919001325701) (lf 3522871) (lf 92919001325701) (lf 92919001325701)) (node (lf 10994736881380117200906) (lf 12081004596) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1794187) (lf 738678303241830432) (lf 1794187) (lf 1794187)) (node (lf 132507192058031) (lf 8191147086930162090010) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 8265096191712208519192) (lf 1466419) (lf 1466419)) (node (lf 991329) (lf 16577839214) (lf 991329) (lf 991329)) (node (lf 16980549861) (lf 127555160375338) (lf 16980549861) (lf 16980549861))) (node (node (lf 52229017165839) (lf 878300893987373086) (lf 52229017165839) (lf 52229017165839)) (node (lf 9150449853405299277976) (lf 1117009267364134996) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338141) (lf 6936669403027247153164) (lf 6510338141) (lf 6510338141)) (lf 139104664527037)) (node (node (lf 99517145063587) (lf 1008922874092453972) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738356162593) (lf 9372081028500401651824) (lf 35738356162593) (lf 35738356162593)) (node (lf 132506789404841) (lf 8191147080333092323342) (lf 132506789404841) (lf 132506789404841)) (lf 141303956119745)))) (node (node (node (node (lf 9518673074317735018500) (lf 3211535) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 2751782947) (lf 1080989267981631588) (lf 2751782947) (lf 2751782947)) (node (lf 106115557171377) (lf 16577790088) (lf 106115557171377) (lf 106115557171377)) (node (lf 16846266603) (lf 87970862596116) (lf 16846266603) (lf 16846266603))) (node (node (lf 918828891447050372) (lf 3195211) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026184060971) (lf 105565196386356) (lf 61026184060971) (lf 61026184060971)) (node (lf 14698586323) (lf 1466410) (lf 14698586323) (lf 14698586323)) (node (lf 141303419363561) (lf 792721498568998944) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101715631349897) (lf 11678081070) (lf 101715631349897) (lf 101715631349897)) (node (lf 134702859460757) (lf 954857690277511208) (lf 134702859460757) (lf 134702859460757)) (node (lf 16846119067) (lf 792714907404861460) (lf 16846119067) (lf 16846119067)) (node (lf 9445854497302812360888) (lf 122057602613296) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122608365592731) (lf 105564660129856) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570860085) (lf 8855392014166615818286) (lf 68723570860085) (lf 68723570860085)) (node (lf 6913040483) (lf 90169349013516) (lf 6913040483) (lf 6913040483)) (lf 9445881521099734106334))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061861) (lf 1144052856904466556) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630403) (lf 9529876494) (lf 1630403) (lf 1630403)) (node (lf 139104396091621) (lf 990900779605524500) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1204243) (lf 3408231) (lf 1204243) (lf 1204243)) (node (lf 1071961176731410574) (lf 139650862661696) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 134154714497172) (lf 12616958003) (lf 134154714497172) (lf 134154714497172)) (node (lf 2056437) (lf 13288865824) (lf 2056437) (lf 2056437))) (node (node (lf 981886983751221386) (lf 15436636262) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1466535) (lf 7822284270745919422504) (lf 1466535) (lf 1466535)) (node (lf 1135030266232520916) (lf 108864268730428) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846250171) (lf 130854501072956) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362346521) (lf 878307492533633076) (lf 4362346521) (lf 4362346521)) (node (lf 139100905971885) (lf 8855301948771138011194) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497681061) (lf 999907978323410956) (lf 130307497681061) (lf 130307497681061)) (lf 70926889590897))) (node (node (node (lf 2617368583) (lf 3326257) (lf 2617368583) (lf 2617368583)) (node (lf 101716705222793) (lf 138549069316126) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695949) (lf 1112492472388780058) (lf 1695949) (lf 1695949)) (node (lf 69826572574823) (lf 8117288053041151606810) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516071190661) (lf 3441009) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030849705) (lf 131956697071716) (lf 132503030849705) (lf 132503030849705)) (node (lf 794711) (lf 14764925020) (lf 794711) (lf 794711)) (node (lf 8389599349) (lf 103365099356196) (lf 8389599349) (lf 8389599349))) (node (node (lf 6241394701) (lf 963853892469833752) (lf 6241394701) (lf 6241394701)) (node (lf 8120639529) (lf 864793394579767354) (lf 8120639529) (lf 8120639529)) (node (lf 123710025097375) (lf 5903624713299868942348) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304224768221) (lf 140752253354076) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 11208532131) (lf 1008913531800387648) (lf 11208532131) (lf 11208532131)) (node (lf 12953575611) (lf 9372062987713613070400) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777095) (lf 84671925010446) (lf 131407277777095) (lf 131407277777095)) (lf 141304358969537))) (node (node (node (lf 756688309476966532) (lf 3506491) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304007577765) (lf 14362706006) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832738445) (lf 12013797408) (lf 14832738445) (lf 14832738445)) (node (lf 131407143362735) (lf 1044938477978222618) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 14429659287) (lf 3416479) (lf 14429659287) (lf 14429659287)) (node (lf 417811) (lf 9372026936926361485336) (lf 417811) (lf 417811)) (node (lf 1794139) (lf 1112511168515915868) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 122059079008298) (lf 16443547829) (lf 16443547829))) (node (node (lf 52228882882575) (lf 1008893187278503966) (lf 52228882882575) (lf 52228882882575)) (node (lf 94905178124558541550665754) (lf 1026938374328189014) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338081) (lf 8191048000041778364428) (lf 6510338081) (lf 6510338081)) (lf 9445872513900345131196)) (node (node (lf 125906229436579) (lf 1080980471888609364) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862567457) (lf 2023475) (lf 70922862567457) (lf 70922862567457)) (node (lf 136904835899561) (lf 1153030365788504078) (lf 136904835899561) (lf 136904835899561)) (lf 9482770506747171569856)))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 1335429) (lf 1335429)) (node (lf 11342766243) (lf 1117019164512288870) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728433) (lf 792710503654096908) (lf 141300197728433) (lf 141300197728433)) (node (lf 1941613) (lf 90169885884436) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879698046982) (lf 3342667) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61026049810447) (lf 105565599039546) (lf 61026049810447) (lf 61026049810447)) (node (lf 14698569875) (lf 15569674282) (lf 14698569875) (lf 14698569875)) (node (lf 132507057856689) (lf 6936768493214165762080) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 828746454143238280) (lf 12483387450) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9002857885867424759956) (lf 6862999535715749363752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725987057749) (lf 10738532384) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 140749300564016) (lf 2056315) (lf 2056315))) (node (node (lf 8191075032088930599054) (lf 138550008963196) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8389140541) (lf 9372026949020989390894) (lf 8389140541) (lf 8389140541)) (node (lf 15772475619) (lf 6936768482219049484300) (lf 15772475619) (lf 15772475619)) (lf 9408965512754617893054))) (node (node (node (lf 106501) (lf 3424553) (lf 106501) (lf 106501)) (node (lf 97318121824421) (lf 123155503644696) (lf 97318121824421) (lf 97318121824421)) (node (lf 178127595274244) (lf 1112477078823108628) (lf 178127595274244) (lf 178127595274244)) (node (lf 139104396091565) (lf 129752305074196) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161191059) (lf 3178861) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622121) (lf 126458065109076) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976631495) (lf 990895278289027123) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056439) (lf 122056528871456) (lf 2056439) (lf 2056439))) (node (node (lf 4093911067) (lf 16644595832) (lf 4093911067) (lf 4093911067)) (node (lf 2023615) (lf 9371810772940340330536) (lf 2023615) (lf 2023615)) (node (lf 1826911) (lf 14765064284) (lf 1826911) (lf 1826911)) (node (lf 70926889607277) (lf 14765572188) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 106113677910169) (lf 1116999922052169780) (lf 106113677910169) (lf 106113677910169)) (node (lf 1135011022429913260) (lf 9298167921729048674362) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 134706081079461) (lf 120955675049996) (lf 134706081079461) (lf 134706081079461)) (lf 70926889525313))) (node (node (node (lf 13355786375) (lf 3473717) (lf 13355786375) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 98967321215016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679499) (lf 16577151002) (lf 1679499) (lf 1679499)) (node (lf 110621361578709332567834670) (lf 8781370839695903424538) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 954862087250813074) (lf 3473779) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 132504104607917) (lf 139654083887216) (lf 132504104607917) (lf 132504104607917)) (node (lf 712729) (lf 1900595) (lf 712729) (lf 712729)) (node (lf 8389566565) (lf 122056797306916) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241624085) (lf 1026927927625547800) (lf 6241624085) (lf 6241624085)) (node (lf 12416622745) (lf 1080969475228827712) (lf 12416622745) (lf 12416622745)) (node (lf 140202699579551) (lf 81373255860236) (lf 140202699579551) (lf 140202699579551)) (node (lf 139105067049149) (lf 140752387571806) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1351717) (lf 1080971125838446656) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 9298240000213807661152) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 891800696679301134) (lf 131407143297191) (lf 131407143297191)) (lf 141304224751857))) (node (node (node (lf 122891) (lf 3350935) (lf 122891) (lf 122891)) (node (lf 103915460010125) (lf 16644407416) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 1112511164489383968) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762365821102) (lf 122056126218266) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429708439) (lf 3383707) (lf 14429708439) (lf 14429708439)) (node (lf 1466515) (lf 963864888861179934) (lf 1466515) (lf 1466515)) (node (lf 8255168603) (lf 1112519964743286878) (lf 8255168603) (lf 8255168603)) (node (lf 1040503) (lf 1900586) (lf 1040503) (lf 1040503))) (node (node (lf 88521357615247) (lf 1134993976845107230) (lf 88521357615247) (lf 88521357615247)) (node (lf 138001394393243) (lf 1144037462198173792) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010313249) (lf 9445426597056309575692) (lf 70925010313249) (lf 70925010313249)) (lf 9445872510601273245884)) (node (node (lf 125906229469349) (lf 1008923977362178134) (lf 125906229469349) (lf 125906229469349)) (node (lf 96716463925156082222497824) (lf 90169080700964) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1080992019110461608) (lf 129751902421006) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3162371)))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 1135039056821846128) (lf 11745419427) (lf 11745419427)) (node (lf 141300197695649) (lf 1112492471449255948) (lf 141300197695649) (lf 141300197695649)) (node (lf 1639378441600868458) (lf 96766955749396) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 81605370723245044522893318) (lf 3162463) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015240155279) (lf 136351925076026) (lf 105015240155279) (lf 105015240155279)) (node (lf 6241820693) (lf 11811577904) (lf 6241820693) (lf 6241820693)) (node (lf 1085498367919587504) (lf 8191147090228696973344) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3959676955) (lf 14228217940) (lf 3959676955) (lf 3959676955)) (node (lf 417831) (lf 9297969753449839362088) (lf 417831) (lf 417831)) (node (lf 12839492374438441861204) (lf 96766150443050) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8255266875) (lf 1071984266475061296) (lf 8255266875) (lf 8255266875))) (node (node (lf 8191210140077751713934) (lf 1008901983371526190) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187757) (lf 8855301945472603127860) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315693667) (lf 8191147079233580695564) (lf 7315693667) (lf 7315693667)) (lf 70927023841377))) (node (node (node (lf 9463472261) (lf 3195179) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289447) (lf 98966650126366) (lf 128104984289447) (lf 128104984289447)) (node (lf 1035941177349128326) (lf 12013699092) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130307497500845) (lf 1044956069761875988) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 3309933) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124835161333678120) (lf 139652204838996) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1108007568553951430) (lf 1622195) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056419) (lf 140748226822176) (lf 2056419) (lf 2056419))) (node (node (lf 6241345557) (lf 17047249022) (lf 6241345557) (lf 6241345557)) (node (lf 9076653869361316282518) (lf 9372080988917983051816) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364451359) (lf 15973023854) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889492541) (lf 15973531758) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 105563922088088) (lf 1008908580441292858) (lf 105563922088088) (lf 105563922088088)) (node (lf 4362592303) (lf 8855446067257749012544) (lf 4362592303) (lf 4362592303)) (node (lf 1099005867797004452) (lf 130851279847436) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 70926620958785))) (node (node (node (lf 13355901063) (lf 3408183) (lf 13355901063) (lf 13355901063)) (node (lf 8560118009301034107016) (lf 131952670539816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1695883) (lf 127553684004890) (lf 1695883) (lf 1695883)) (node (lf 132507192090855) (lf 1062934181702877210) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (node (lf 1080961229026328744) (lf 810742501127651352) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6510256153) (lf 16577822828) (lf 6510256153) (lf 6510256153)) (node (lf 16980582645) (lf 140748495257636) (lf 16980582645) (lf 16980582645))) (node (node (lf 18144022454287) (lf 1144021517937393688) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711688377) (lf 963886880033259604) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 9445399575458545303564) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224653533) (lf 130857722298476) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10773348921001831055364) (lf 1135014321366990912) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 17114325167) (lf 9372081019704308629600) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404901) (lf 6936768483318561112078) (lf 132506789404901) (lf 132506789404901)) (lf 141304224686273))) (node (node (node (lf 1171595) (lf 3522881) (lf 1171595) (lf 1171595)) (node (lf 846773498580074636) (lf 105564793733166) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714439) (lf 11006271524) (lf 16040714439) (lf 16040714439)) (node (lf 70926084202605) (lf 140747824168986) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 2214797333) (lf 10201686040) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025198314593337364) (lf 9297942726354516951070) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967087323) (lf 792710509358350348) (lf 14967087323) (lf 14967087323)) (node (lf 2089207) (lf 1062970465587003434) (lf 2089207) (lf 2089207))) (node (node (lf 122606352326807) (lf 878307491728326696) (lf 122606352326807) (lf 122606352326807)) (node (lf 9224227824150620029082) (lf 1144046258291196016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490593) (lf 891800696545083404) (lf 141302345490593) (lf 141302345490593)) (lf 115457138711704186634616894)) (node (node (lf 125906229436549) (lf 1144031966183538774) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228421268019740704) (lf 13288669235) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925227) (lf 6051225691885624573972) (lf 1925227) (lf 1925227)) (lf 3383707))))) (node (node (node (node (node (lf 155655) (lf 3293453) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 1135030264486920288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691323553) (lf 120955406614579) (lf 106115691323553) (lf 106115691323553)) (node (lf 8255266859) (lf 9445426601454356086804) (lf 8255266859) (lf 8255266859))) (node (node (lf 112159649513604) (lf 3293509) (lf 112159649513604) (lf 112159649513604)) (node (lf 8707709976289488437388) (lf 138550143057966) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071978770998018190) (lf 103358119960618) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507192107241) (lf 1062977065743908890) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88520954912905) (lf 13087604776) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702591025317) (lf 9298239963929923944478) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846151899) (lf 1062926487001071628) (lf 16846151899) (lf 16846151899)) (node (lf 141303956283625) (lf 13288996912) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122606218076311) (lf 95669055479854) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362575931) (lf 7822284274044454305838) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564941984) (lf 8707583855704349605900) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358756543))) (node (node (node (lf 1335443) (lf 3277089) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1144050654123114616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595480224) (lf 135805256433676) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139104127639781) (lf 1044938477575569428) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 927837190347636870) (lf 3457381) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 855780697969049742) (lf 131954281152576) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 134155184283858) (lf 127555160399920) (lf 134155184283858) (lf 134155184283858)) (node (lf 1007715) (lf 8191201133424225517600) (lf 1007715) (lf 1007715))) (node (node (lf 837756402512576650) (lf 15033983072) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1515671) (lf 9150422822457658785832) (lf 1515671) (lf 1515671)) (node (lf 139103053717709) (lf 11812274224) (lf 139103053717709) (lf 139103053717709)) (node (lf 17114816747) (lf 122058407919676) (lf 17114816747) (lf 17114816747))) (node (node (lf 35736342749209) (lf 1135014320159031342) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557138605) (lf 9371954894725486215220) (lf 106115557138605) (lf 106115557138605)) (node (lf 13134604257418382426148) (lf 1044938477038698508) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 70927023743073))) (node (node (node (lf 11074183301) (lf 3178801) (lf 11074183301) (lf 11074183301)) (node (lf 101716168319113) (lf 125354929586206) (lf 101716168319113) (lf 101716168319113)) (node (lf 647179) (lf 84665818234906) (lf 647179) (lf 647179)) (node (lf 9298226494919463764140) (lf 6936696432321592819738) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83418980840614172431630340) (lf 3285391) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751783085) (lf 136354475212896) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510272597) (lf 16577790150) (lf 6510272597) (lf 6510272597)) (node (lf 1728691) (lf 11006197796) (lf 1728691) (lf 1728691))) (node (node (lf 4093911061) (lf 864774700667502616) (lf 4093911061) (lf 4093911061)) (node (lf 4362543145) (lf 837768498280611892) (lf 4362543145) (lf 4362543145)) (node (lf 123710025195735) (lf 891790800940285964) (lf 123710025195735) (lf 123710025195735)) (node (lf 114852565098911132447113276) (lf 15571058780) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1335331) (lf 1144021520219095098) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 9298239982621621616704) (lf 8523341883) (lf 8523341883)) (node (lf 1612353544697692198) (lf 81373390077966) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 141304359002305))) (node (node (node (lf 756688309476966532) (lf 3359035) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 90068884532267569981440010) (lf 12483657786) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1925259) (lf 87964353118240) (lf 1925259) (lf 1925259)) (node (lf 140203907735759) (lf 891816090647625754) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268893331) (lf 3219847) (lf 10268893331) (lf 10268893331)) (node (lf 434227) (lf 8265105198911463276568) (lf 434227) (lf 434227)) (node (lf 794649) (lf 17180917811) (lf 794649) (lf 794649)) (node (lf 16980549845) (lf 108864268107818) (lf 16980549845) (lf 16980549845))) (node (node (lf 52228882915351) (lf 837756401438113822) (lf 52228882915351) (lf 52228882915351)) (node (lf 1531963) (lf 1135023665873649748) (lf 1531963) (lf 1531963)) (node (lf 70925010329693) (lf 891797398010150924) (lf 70925010329693) (lf 70925010329693)) (lf 139104664395965)) (node (node (lf 125905424130211) (lf 1008922877850550356) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862583857) (lf 9372081032898448162936) (lf 70922862583857) (lf 70922862583857)) (node (lf 136904835915945) (lf 1044931880103051278) (lf 136904835915945) (lf 136904835915945)) (lf 141303419248833)))) (node (node (node (node (lf 1106053) (lf 3293455) (lf 1106053) (lf 1106053)) (node (lf 3154452519) (lf 1117018065000661092) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171361) (lf 806229005090111500) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040943843) (lf 8117288049742616723476) (lf 16040943843) (lf 16040943843))) (node (node (lf 1171471) (lf 3244363) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 123157382692916) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916691) (lf 974890) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074417) (lf 10737762336) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6789122479188201341064) (lf 13087653934) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 134702322458773) (lf 7084333443002902364200) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956933029675162) (lf 9933226004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284664) (lf 15570698288) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606218043535) (lf 116561320181844) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389107771) (lf 9298113871936450363438) (lf 8389107771) (lf 8389107771)) (node (lf 7181492323) (lf 792710503452721164) (lf 7181492323) (lf 7181492323)) (lf 9445881521099734106302))) (node (node (node (lf 1089541) (lf 3326245) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218145828) (lf 86871619387416) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1728707) (lf 12013649934) (lf 1728707) (lf 1728707)) (node (lf 132507057823949) (lf 120956211920916) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1812111379) (lf 3424615) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715618958) (lf 117661971955796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098999269653364884) (lf 12617932860) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007267) (lf 990900780410830880) (lf 2007267) (lf 2007267))) (node (node (lf 8043618172539877081226) (lf 16107266160) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1466519) (lf 8265006128515753967656) (lf 1466519) (lf 1466519)) (node (lf 1135030266232520908) (lf 12617580604) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16846119099) (lf 140750105870396) (lf 16846119099) (lf 16846119099))) (node (node (lf 6510092321) (lf 954870335466537012) (lf 6510092321) (lf 6510092321)) (node (lf 9298023808194401697964) (lf 9371810782835944980538) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081112293) (lf 127556637523980) (lf 134706081112293) (lf 134706081112293)) (lf 70926889590881))) (node (node (node (lf 9597689991) (lf 3375413) (lf 9597689991) (lf 9597689991)) (node (lf 128105521225897) (lf 139648580960286) (lf 128105521225897) (lf 128105521225897)) (node (lf 1679555) (lf 10335182874) (lf 1679555) (lf 1679555)) (node (lf 62129856897071) (lf 8191075029336124031002) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136316053) (lf 3482023) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607919) (lf 138553901154406) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120967255) (lf 16577691740) (lf 8120967255) (lf 8120967255)) (node (lf 8121131109) (lf 13288898596) (lf 8121131109) (lf 8121131109))) (node (node (lf 6241624097) (lf 963877532842246168) (lf 6241624097) (lf 6241624097)) (node (lf 8120639513) (lf 954865387127341114) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862815) (lf 6493920523659648335884) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224768189) (lf 15571075166) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 15235063971) (lf 1026927930309902400) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 9371954912317672259668) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777063) (lf 720654008523685902) (lf 131407277777063) (lf 131407277777063)) (lf 141304358904033))) (node (node (node (lf 92369178402950) (lf 3522875) (lf 92369178402950) (lf 92369178402950)) (node (lf 103915728511117) (lf 15033794656) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480269) (lf 10738393120) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762366017742) (lf 8707709964190497603610) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671546515) (lf 3441021) (lf 10671546515) (lf 10671546515)) (node (lf 1482931) (lf 7822176178857304195102) (lf 1482931) (lf 1482931)) (node (lf 6376104027) (lf 127558113525811) (lf 6376104027) (lf 6376104027)) (node (lf 16443416757) (lf 140750776959018) (lf 16443416757) (lf 16443416757))) (node (node (lf 86441664369572614550798358) (lf 1080950781316562974) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 94905178124557991190806554) (lf 1080981569856733270) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 70925010329633) (lf 1044919785340747788) (lf 70925010329633) (lf 70925010329633)) (lf 9445872513900345000124)) (node (node (lf 99517413531813) (lf 1117009268907638868) (lf 99517413531813) (lf 99517413531813)) (node (lf 35737953509409) (lf 135805658841139) (lf 35737953509409) (lf 35737953509409)) (node (lf 136905372803241) (lf 120955809267726) (lf 136905372803241) (lf 136905372803241)) (lf 9482770506746634698944)))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 1597573) (lf 1597573)) (node (lf 11745435815) (lf 1135033563021803622) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728417) (lf 806241099718197260) (lf 141300197728417) (lf 141300197728417)) (node (lf 68727060930661) (lf 9932455956) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9961593097067773902854) (lf 3342675) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 91277957943850287122137102) (lf 116560715481146) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8043744303020015894674) (lf 846773490995847216) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419347121) (lf 891809493980413984) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 828750302635278472) (lf 13087752250) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9002839869819446395028) (lf 7084360464600666636328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321749) (lf 108862658117668) (lf 6510321749) (lf 6510321749)) (node (lf 8523849851) (lf 8191345257408394657840) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843104918) (lf 139651064365182) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8389107765) (lf 9298276001523035996206) (lf 8389107765) (lf 8389107765)) (node (lf 15504007331) (lf 891809492638236684) (lf 15504007331) (lf 15504007331)) (lf 2105473))) (node (node (node (lf 2483200005) (lf 3457321) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 92369580261406) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023044231) (lf 81367283351572) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057627309) (lf 130851816718356) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10403111059) (lf 3195245) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688745) (lf 131955623329876) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631447) (lf 1112510066856788028) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023651) (lf 15570567200) (lf 2023651) (lf 2023651))) (node (node (lf 6241394715) (lf 16912572540) (lf 6241394715) (lf 6241394715)) (node (lf 1368215) (lf 9150593959243499175976) (lf 1368215) (lf 1368215)) (node (lf 69825498701911) (lf 14899282014) (lf 69825498701911) (lf 69825498701911)) (node (lf 68727732019293) (lf 14899789918) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 123705863954585) (lf 1144021519816441908) (lf 123705863954585) (lf 123705863954585)) (node (lf 1135012671898681516) (lf 9371954898024021098554) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1099008067021611234) (lf 122055186694156) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 70926889394241))) (node (node (node (lf 10134610055) (lf 3506485) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034123428) (lf 102265856147496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695939) (lf 990876586591281178) (lf 1695939) (lf 1695939)) (node (lf 110620845065368920025317422) (lf 90170288537626) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230218758660702340) (lf 3252619) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607913) (lf 138555109113976) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120885273) (lf 1900723) (lf 8120885273) (lf 8120885273)) (node (lf 8389566549) (lf 15570599972) (lf 8389566549) (lf 8389566549))) (node (node (lf 6241624077) (lf 1116976279800709144) (lf 6241624077) (lf 6241624077)) (node (lf 16711622837) (lf 1116998272247857216) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194702) (lf 8117234002149041668108) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224719085) (lf 15839592556) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 55528894308389) (lf 1116998270033264704) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 9372026976508780085344) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394278) (lf 87970459942926) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141304224751841))) (node (node (node (lf 221195) (lf 3375425) (lf 221195) (lf 221195)) (node (lf 130304812884133) (lf 16912842876) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989263) (lf 127554086658080) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762097385646) (lf 15570518042) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14429642887) (lf 3408255) (lf 14429642887) (lf 14429642887)) (node (lf 1482805) (lf 1008900885134966814) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 1153057309192093790) (lf 6376087579) (lf 6376087579)) (node (lf 974951) (lf 15838576682) (lf 974951) (lf 974951))) (node (node (lf 105014166282395) (lf 1144001176099864606) (lf 105014166282395) (lf 105014166282395)) (node (lf 138001528610971) (lf 1080989266438127716) (lf 138001528610971) (lf 138001528610971)) (node (lf 8657838113) (lf 720652909012058124) (lf 8657838113) (lf 8657838113)) (lf 2089087)) (node (node (lf 125905424130181) (lf 1026938375871692886) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288241712) (lf 9127223338) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1117020816129425576) (lf 130851414065166) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 1135039060579942512) (lf 15503515811) (lf 15503515811)) (node (lf 141300197630113) (lf 12013633548) (lf 141300197630113) (lf 141300197630113)) (node (lf 1639378441399517284) (lf 8117360107336654782484) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 113811198697607) (lf 3211615) (lf 113811198697607) (lf 113811198697607)) (node (lf 131404458762415) (lf 138550948364346) (lf 131404458762415) (lf 131404458762415)) (node (lf 696341) (lf 12013928496) (lf 696341) (lf 696341)) (node (lf 1153054011731837104) (lf 8781442900588476366880) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 6107160603) (lf 14228676692) (lf 6107160603) (lf 6107160603)) (node (lf 93696104730989123072213014) (lf 9371756729744811786280) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890978005) (lf 1114154) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114833147) (lf 13289095228) (lf 17114833147) (lf 17114833147))) (node (node (lf 1318945) (lf 1035935128356700206) (lf 1318945) (lf 1318945)) (node (lf 139101174472891) (lf 8265096207105371308084) (lf 139101174472891) (lf 139101174472891)) (node (lf 6778806309) (lf 8781442889593360089100) (lf 6778806309) (lf 6778806309)) (lf 70927023841345))) (node (node (node (lf 10000343173) (lf 3244331) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 105563719991326) (lf 128104447402121) (lf 128104447402121)) (node (lf 1035945575395639430) (lf 9933086740) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9298240007368016167116) (lf 8707854076080038838292) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220629) (lf 3342701) (lf 1220629) (lf 1220629)) (node (lf 1369155862660497448) (lf 123159664394326) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1108007568553951382) (lf 1622135) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056403) (lf 1044956070567182368) (lf 2056403) (lf 2056403))) (node (node (lf 4093861901) (lf 711652313336627224) (lf 4093861901) (lf 4093861901)) (node (lf 4362543157) (lf 954858790057574446) (lf 4362543157) (lf 4362543157)) (node (lf 69825364418591) (lf 17180983424) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889361469) (lf 17181491328) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 123156108132504) (lf 1116994971498381370) (lf 123156108132504) (lf 123156108132504)) (node (lf 4362592287) (lf 9150593972437638709312) (lf 4362592287) (lf 4362592287)) (node (lf 1099008066820260004) (lf 140746884644876) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 70926084087873))) (node (node (node (lf 13356032135) (lf 3424567) (lf 13356032135) (lf 13356032135)) (node (lf 10994520702000933650442) (lf 136350717116456) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1794243) (lf 135805256548378) (lf 1794243) (lf 1794243)) (node (lf 140203907735787) (lf 6936768489915630878746) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080579607) (lf 3449251) (lf 2080579607) (lf 2080579607)) (node (lf 1080969475564880044) (lf 954857689203769368) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 991317) (lf 15972810803) (lf 991317) (lf 991317)) (node (lf 16712114405) (lf 108863462703146) (lf 16712114405) (lf 16712114405))) (node (node (lf 52229017165851) (lf 94568604327966) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416524441) (lf 1026937274816561236) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918370892693662) (lf 5903651734897633214476) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224653501) (lf 140753327095916) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10773348927598900822020) (lf 1144019867797536832) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325151) (lf 9298276032309361573990) (lf 17114325151) (lf 17114325151)) (node (lf 136904835916005) (lf 891809492772454414) (lf 136904835916005) (lf 136904835916005)) (lf 141304224555201))) (node (node (node (lf 1269899) (lf 3547567) (lf 1269899) (lf 1269899)) (node (lf 1062952877965025444) (lf 116559910174766) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13893165199) (lf 12013830180) (lf 13893165199) (lf 13893165199)) (node (lf 62129856946225) (lf 8191345245313766752282) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330428900450345598996) (lf 13087473688) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93091568007182266614972436) (lf 9150539910550412492830) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832853203) (lf 108861047504908) (lf 14832853203) (lf 14832853203)) (node (lf 2023655) (lf 140753058660394) (lf 2023655) (lf 2023655))) (node (node (lf 105014166282383) (lf 954870334661230632) (lf 105014166282383) (lf 105014166282383)) (node (lf 1126003273486450842) (lf 1135043457082949752) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 141302345474209) (lf 87970325725196) (lf 141302345474209) (lf 141302345474209)) (lf 141304358985967)) (node (node (lf 6641602578041397330052) (lf 1080987065200279648) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228420168508112928) (lf 1114163) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 7449976939) (lf 6936669407425293664276) (lf 7449976939) (lf 7449976939)) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p37594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c82a8531094a1c3c830c9330f3224ea82fcdcb1e2a0d741ad90591bca24cc47e879912761524490c4d71241416682c8900a0bb0c942144dcb834e372c48c505580fe01ec82a8d63029a398a6e5c7e50fa61e5c82c8901127624cc6e586f507961c5c366877d11e623dc47a88ed11d221a482e900d122a0e3c1b6c2e9023a0db282ec3830e8a24241ce8915026e416e174836ca0b3069c0cf807f00fa06542a59059124224641e887e5032624cc07484d711f941660cf81a7087a246282bc07f00fa412e1938323032510f603f807d2095069e0cf81a71e2a1e7c21e902712752376494879710b21f2c4b3897107121bcc1a586cd07ee21ec46f88dd0e0924a61dd83c112ce21644bb41a78f2e24a40d3819f1202409c82b81ad11f9415e49d87170dea01fc0cf807d032a14d403d80e903260ee41eb89150efa0ba41c488f711da21a41b69055826604dc6cd505190ee3b2647a88f29253056c21ec3e31b05069e01280230022006422e905120aa15e478a81a70f6a1e7c3d8892f127624cc37e83631f921c3c2f785e90bc61b8c4828205125210f448881d71d91415682890539202379603f807d1b9639940ae8de49b9701fc03e815f02ca372a828c19f00fe01f481381950af23c543cf893aa09f1bec1b0870ca09b0ccc21448899112020a825c3d108520c9c0c94f6790ee3d9a824c0f5208f122c2604889901221d4444501787b60a9c19b81929f9701f480b41ab833e01fc01280230022006422e807d035606542aa83df03263f2c49281b111f906ae48081ab1249069e48081a711f9219e47a8866a08b06ac49f496d834e06c44b6503187b60a9a6c1d0311201350e03f807d00f6360c6af816b1a85410e2f2903ea083246449987a5127540fe10d85d8a07b16a4364503b83320bf2803c6fb06c2401a81cc6fb0bda1c3281bc6830d023d7280cc6fb200d3ffe1e8842893ff0f7433949d39ffe27fc50c87bd13a53ffe7ff90190f72272a80cc7bb0f7a27fa809c6e52025197e80c865ea043033c2955019a032408281ac1571c4d40960aa8d6a90b30f6481247fb8ff6216217ec2e705f940ce37e871f0f1940c60d18918a05f03044b1502d85de0ea41a886e9062940ae47a88d8943b28743d887ad13a5287650e87bb13b540a649b87b1123120de4678836a04f01fc03e854f0329409603f902385e21cac1c0502193be1ef4504501f90f6407646f88dca0371b943b741a9835225a218cc2ef063140663d187a51395405e33482aaa01b01fc178900ca02b0bbc1a88314a02718b43b6419990a2236a0cac19506660662748c13d1abd37fe6ff81411c49393e72783691d214046374876ea01f3a046e181331d7d40361e683789163233c458500b8df61b7c80583250e19234637d86e306ae1c323fec7fd11a21aa2805c5910bb121464768850a0131cac3c8485b8ffa216c18f483590f6237c41a48ab91ea22aa803c6dd0e1937ee0a68dfaa00b1b0419e50038dda0c5a800c29b06793ffe4eb87bf1405205e0a081331c1d1fe63fc88169eef0bc47bb4d2b85e21bf439586c89a3b0bbc189431785de0c5a684c07d1a12347414a8d2a944f288c513879f13ad0dae174836a9eef1cac7bb42ad8c021872155c2ab06620ab27fec1cd044d3fee24584ac9ff3140c094477582ee05cc09682f106f61ad419e431185de0c423b8c7750d5a1dc27fbcb1707162c827fac2f10e4a0dfa7f9c70101da122c25f4ff18df61b7c7e64fc785e20de27c8c6fb1fe117061de83fd063e3e4443b45bb8df63f1a215c6ff043e165c2eb41198b761abc2e0411182320c9c088442788560c8c2134ff186c21b843884fef97862f5c3dd8bda97c32f145f0879f17c53fb605981289fd71bac2db4fe98fa60f4c3c84fe786be096a7ecc07b1fb13f9608b81830679106e20d840906793f8e03d827908de01140444fe191723f7e46b88829fbb0cc42114fdb88da3f6602180869faf0d743894fd5885a10f27e9c6fb06c21c4a32fca2714061eac4eb44b18e02197c23484910aa21ca425f83330f2112a625486b109613f4635686bf094d3f3e135808884bb0d7c17a80e71ef1096612c832504b93f361b087109f9703a4073855908ca00b27e4c3630e253f1e1b187109f8b01f40534fc3844616442eb4fc18dbe1c2a7dfc0f50aaa0f7c25f86bf0f213ef60198fbb81060afc7dcc80111ce21227dbc07d014a029c035806901ea0f6c1af8f789f6b01e41304fb391ca20ea7d8c8c711311fde3fb88409f5f18242344fad820e0342416c8a310593eae28286c89f531d8c364483d91ce20f27d3c29101313e067c0883c9f4b14242344f7d80663df4041c07301053e8e302828d04c13e8636e870e813301d404c4f9f803a00547cec25100d53e6e03580691f330d7c12b4f978cfe186a7cac6010c353e4e18f884f1f2323d442d4f8f879e0ac27c6c24300d53e2e015801d0b9a10f27c4c83b11ca1ffa7c3c24b00d53e163ff880b91ca202a7c1c1050679206647288189f03239c4064f7f917a228c4034f7d83ba200c415c8d710553dee28a86d70e893de637f821b06793dde1ec838086fb0f64395837c9eeb12140554f7383ce07dc0164f718dfa19ac7b7c2230bb53db610d85d69ed716342d34f6981da12fa11ec24f047a0cf27b3c33f070a0fda7b2c58d0b8907c60f181f10059) (ReplayFast.packedGroup 6 0x306c6a289bd12ce05ac2be8d9c852706bc50481a71e2a0a4c6e5811d0b8221644dc89c30f6226fa2e0ca27129a276c3cc89de852724fc47e801100421bec387830d0dc203620d7c93f141223f40d381a500f6305c60d899d13460c341498335035e17044908f148b8306bc0d3807b034a282460b8c1b05260f7c1ed87ef036e25020d7c8fd127e069c03d81a51412305c60d899d13460c2414983d707660a041ed85c10d261a240d7890c8b83069c47e893f00f606945048c17183626744d1830d0b8125363d287b114550a4e47e893f034e01ec0d28a09182e306c4ce89a3061a0a4c2e049218e1e1f2650e89d714461ed450c429391fa24fc0d3807b034a282460b8c1b133a268c184829307660a0403e807f033a040419b82a701ea0c34233845508ba280c3e4863f129a19cc2c885bd0bbe24824a6c93f00f606945048c171836267403e807f033a040450180210022034c19d8fd10f291f263e787c90d122532501c8fd127e069c03d81a51412305c60d899d13460c2414983b3050201f403f819d02020cdc15380f506760c344a086930e2224824a0c4670022006422e867500d2280a149c1a711fa24fc03d81a51412305c60d899d13460c3414985c19e2a06ac6ee4293834e23f449f807b034a282460b8c1b133a268c03f83a100fa06740808337054e03743cb85c1183230546a282931b1d17060d2807d0282378c6528ee319460a4e4c68941130e0d2414985c0934701fc008802100fa0ec406883d7020206724cec07b034a282460b8c1b127e23f40d3807f030631a435986ad061a0e041d8494d80f625344ce81411b31267603e8de31dc63c6c14a89a309d22672634c07b034a282460b8c1b127e069c63486fb0e1e15f40e28107126e249428c8d2898d301ec0d28a09182e306c0d38c691932377478a4c9980f6363c03e8d45034e15f43f987ed1f961e0c64c8d9e98d301ec0d28a091836069c03e81411bc63b8c6348f150afa1fcc3f68fcb0f063c6c64cc295121931a60d38ddc983735e40a08e9a982f24fc0d381a508ca11542978531094a305c2bd85790a9e31a464c4c1788aa1194298893f094a14bc0d3807f00fa06542bf8f151836067419a83df182d306e78a81a706761c3c6ee493f9412069c0d2846508aa01ec03e8d951af2306c6a28d4f027a366c29785310af615fc6ce8f1502d624fc6ee4de5864e0c8c0ce493f80fe01f4370870f064e0c8c1ab819d06c624fa6eed0291265372e4b489750f6225c26caca0902723872684c57b0a5d326678a8c178e1e410244ac8950895282603f8e6091fb01fc73081a500f623f46bc813f1d2923f622a846500f623f4298852f1a12069c008802100fa15ec2bf8f151412377464c8f051c3605ac2529029120224cc0db870f06ae0342504c1a700fe01ec03e813f182e35146c78d9d06d205ac6ca839512ea28244e14d9580fe25a44dc8a0987ae0de247ec8fd028605046ca48fd9b3604fc781443d87a6108a0d5c6fb0e1d069e0d3807f087a3c5449b88fd037206ac480840f0806282448a82f110b20e0449d86b50d5a1e643878932941301fc08e8e6091fb24dc21e8f15034e119422a807f00f60044010892514121e741ae893b10b20f4c211852f0a32366c731813911fa387c48481b5074e0342684c1390276365249fd02f127d282649987af1249280e684890c93130aac4b047138df61c4a4abc38f131110f60d38417201a24dc48a81ab124a24dc23284550a5e14641c78f028357403448a807f037224041c7811d1cbd069e233845d00fa06ac4ab843d0fce069c15583cf13cb0a9c111866e834f069403e8dd11d1a119c22e8675034d10f60d2807f1c8a3c5421e89e508520f3447ec8fd120127960d5895706ba418449b495790b2409c4ab89008357069403e8dd100fe39140d5816b1d3a25b442c8957834a01fc72288fd823a24520d5c1a500fa3744746807f1202065421e895712da1e0c0d3c90d052a3a7a0d2c1a50356067c4f288fd034e06ac0cf87c712da414a4f2cdcb034f069c49b81a50356067c3ef88fd887a24020d2c1ab034e067c00880211bca06940d09055126e249447e85790a460d6c213842907520ccc06c811292db119422e855d12da155a0d5c1a7035624da4e5d02b11e526c6406895191ce22da0d7c07d1bcd06ae0d5819f1b06415c78e901700fe01f4232819508ba155c07a819307ae0ee429a904512a206bc27289d692a3272c4de8a0314121c6c37984eb09be1df44a889e511e6044c06788f51ece26c2822c1ab033e360c82b8f1d202e3c5422e895708ce1f5433a892f127624343288f12a02f1e5c7d0865e9e3b069c49b8f1d1b0601fc0cf807d032a152c82b81ab202e3c543eb89219266248447e50178f2e41047d0c6fb1f413c760d58d83033e01fc03e80e90326069c49b8335032a3c7478a857920a93c763cb8ee52081255e03f807d202d25364a88957129906ae0cf81ab204e360a772c3631f41379e7728de7052a3c724abc4cf12ad25b603f807d07a2251e07a8192835306a44e5896d12a106a60d49045128d06a60d881a8a09f17bc82741ab8356246282cc3d30fa210a2829c19f00fe01f40ca9052834f069c3998dcb88ca11542979054834f372c0d389189b9741646e581a111f9372e2328dcb033e417c21483d3066a0ccc78a873308aa)) (q (ReplayFast.packedGroup 6 0x3c861f48dd49abf357c0a58135029e35aa6afcf2102ae050c6af4f219b0204fc7264f1d955a2a8c3d18aa89e0b0c9c210494787b6251a781c6c9124210c42344ee787d20b02457c8df115d213643a884c9dc7122c3644eb186b6019a429c24710a53abe02180b301b13a8673e83691df53a7e00e82029d3b00740ff4823914a208a74dc4a312413a5609a8d689d1b051c7014e6781d21e4272fc4990a6109861308f1e9027239c409484b86661082420c701209120ee10b82a886f70bc41bd426184c21ccc15988411e76212c39e8e5f1e6e11dc6f5846d00f620ea72fcf3f1c9315e423684fd0a5d38861b1833c907720ec4df4e0b809e00f40354d098e02411a490c6110c1e1b22420c2611082212e79d87411e6902a603e80a890830984705884b1242351479d8da91e6e11dc6f5807d0e7a3cfc2bf8d0908c62102684c7330a5d2486399887189fa3422425ce0b04c2115422988711a8a3cec6d48f370e7a11dc79f8deb0afe210639e8f3f006a32f4660873308e6020c40388a31096210479c868d1c4219d433987850b9e39241938057124139264a6833d0e121fca710c447088a0a241608eeb0712098a438c4511c1609842398f3b1b521cf479f88711bd611e479e896902f2386e09f8e709c1736a40a58eac9bcf00fc0364dd5850629a26e5c3050679351679e84751e6d09861308f1e916f15c428e42619a8a22dc13084451e7637ac30e847711723cdc46b88831b963cd46ea8fd91ba1375679a84511baa378e0a18e709bab3cd403d8179025202cc6e8c1551c55372e03d846d0af613f42958087093200bc02284351b63168c7674dab805211a24b4c57d12d1024e0498a4c9b3f1e2c2ae4d958082043412380709b1f0a2c5314d538f0619d26a7c6dd0ee5351679d8d4f1b5134b6392837a9a2710c43644cff807a021a45bcead04c233fc1f484450582212447388b71a2533fe6f5828b1dd530561ad842094470bdc0f04a199f6622d24dec10b0679098678f8261137a11cc03e8a1902ea39c40a1813b1e6a3f6c7154a1980fa30540528f350036003c0a180871ce2114409449bd84c228647918da1137a34b40178031009e288c7104a199432098260cc04f1447041c0344a1988e636a4698813f13be05d4738487188e606044ef8d3084c33c7c1308a1900fa3ab41f4814f028e04d42228f371e7635147158f351446187402180b30a06056c45b88bb025a239c4638367104a21c41cc82f71b2920ee045804504fd09862398447088a30647918da1137a18746968005116a013c4728fc510760a241308ee69833286403e84451b1e0fa460c814b028e053c6d68db11aa636ac30e80b31ff2140c45b88bb02b604b447388c706ce2094438839905ee365401f8cfe9b2b034407d856d0365363e7588d7d1a9f00d44de4a199e3e28640c58d459d5a04d47384a239ce238ac5018f349433288c1f48473088a344c03e8a19116d288e6a28081011e11cc5114d4580fa35147508da1026605140a68e671c423c840c58a029a8b01f46a2818b1832392409f8d7c9a8b35146be8c19028e14247f68d529a8b052c0ab813f02a23abc7248a031c15344e30e8f3a901321d44044ca5820e034a64cc04f1f89209e463882698d321241604c1b907623944234c19829604d46b34c17915e237c47c44c18e02130260ac07d137e003c0524a2b89fa157250cc8e710922862513c4fd0f0615e42ae4a239baa35f44ed8d12943b1b9c3b649db80f6276a50cc2c1051202a2504c07f140702cc7fc49df80fa276e02780a493af02cc2848128937f11b403e8086937b111449449a38e021bf42b0499d88a211344c4c7010dfa155a4bbc32d0d8a175a4bac453089a1734347867292e3091c036496f85ee08124b4c7830ab91d3e3a7875b0d91259e02a8fd492c70a9c33c495f88a6113434685cd0cdd24a649480829137157c44d494d8816107419e4941889e115449fc2f505e600b2494cf7f0c3924863a48f7491fb17347ea48f39146212a46ec7830fd122f60c0855890fb21f47a685651ea921f62b585711e890236010801308de023242cc25310a7042c036479180d601a41af81128e9305ec0bf833c8abf228c45e455b8abe11642ad470f88b6118c2ac470381e212fa1ffc6fd07b240221fdc6fd0f210de61d287250ed90c4e17883a1062a0c4c1bc804703d202cc01642938e2e1bd43cd86510ef506be0d381a508ca115403d8011004223f4504893f035e0c0c1d880d110b204241b18c1b20ae17042978f150e9224020d7c8fd0706069c0d2807d035e0a4c3cb83ff0e1e25a44ba892912e20fec43b88f511e61c0c3f088dd12de25dc37a87170ef6192c32889888e07069c0d781a51412119422a807b0e051c3e14981af1412069c0d2846508aa01ec3a487038a5e070c60d43ff852606bc50481a70e06214c1ff8969023a1d2438789b890a70a4c0d78a09034e25d408e874913861c3e42c87ec87ff0a4c3cb88fd070606941a583ff10fa21fc478887b11be214c38181af127e02fc50481a70d9a0bf438788590fda1d244b183a112bd1d260d2807b00fa1d246e88c1b02d615e474e474980fa15f42bf87490282378c0b58f168e9301ec03e8d4502d63672387c2930f2e06bc49f8a0911fa0e0c0d381a500f601f41d983b106120a0430a87490e8614440a085190e32) (q (ReplayFast.packedGroup 6 0x89e1f88f2b044e19fc796909311aa37a2849c3f11e56089c33f8f2d0d063cbc43a8f270ffe201c3fb909f2125429e2d585c90b31427e405909ea13b37a4441c2a1090a02a2113cf2b07e2220c7808caf196642747348fd70036009c05b8d2f037e070c0868407067a25a414d82270b9e3ca284ecd2f037e041c09c8e2291073c04796867d1e5e107c0e143f1810232bc659888307e237a485381751cd204e47118d2f020e3f6c84e874904a63ca284ec2b3014e085c11b823f1e5a0a1c34e909d1685429e1f890a59bd223ae4758d2ea14704ac73448d5890a235284ec28d1dd1239623f805b01550fc67e583f102b6220c3ff880b21290fc684c8fcb07e23c9c4418f2b20863cb4472909ca14302cc069509d9e4e32cc84e509f82d6425284ec0990136012478f816b08fa39a47eb87030875426e2e7822687e30fc484cc80d13c23f2e01a808287e33cac4418fcb1e5a21d4797857b1a5e14d40cf8cad1962426404c809b000201340258083100e23cc16083e3077e0fc40e0831f020e208c711813902dd42664728882a12f23f47944fcb89fa15ec1488fcb0aba1ddc7d188c31196278440880830002026284ac8e50135424e734850302560d9c848cee9211f1804842c28b04c5410e3ff880b100e232403985ff05223e8c04d853d10bd3f962ae8fcf8e560f641bd4fcb88f63c7a7dbc02701a13e8e2ff82910cb13d9646a8de89cff13dc7748d9f8c02217a696c05b10fd289e7da8009013925a611d824d067923d624f843491db11fc02d80a491d7277c23f8f1e91cf02640048fb4915b22b4449874491cb0a2c77448df88e62356052805b1e3d1dd603f877491a703a47f24667809e3eda258c6670961233e2428fca918f12044b448c18902367a40bc139102d229e03d8fce84bf01e412f426580f20992452c6f71ec9171e37b85c68b8b1bdc2e2426780f2099a131c07904c51df603c8fa286df0ba41b747058de61c1237ac6f50ef91dee37a877a824701dc091409b80ea026a17dc2e705f50bfe17382fe812b01d404a409d80ea027204bc075012d228e1788d2c913b120c73f487f88fa23f243ac481144d21be43f886e907321fc41c481f90fe207a354c8df0d51205646f8814908721d4421482f90ea20ba408c8751021218e4738862903b229440e4897919e229a449c8ed11d521a64768868908b23d4422482191ea2082439c8a310e5039646380e490bf239442f400d91ca0032448c8e51181223e472889c8d53234c354488d91aa1aa2244c8970911112e448844a9117223c2254863911a112a430c8930895217e445844a863f218c18f485d90c20c7a40ac85f063d1fd642e831e81cb2054072400d8fea003281fc07f00fa065281cc08708a204a2772c6fb1dc90a4e1e48292a0171bfc81f4ff98dfe410a381c4930e050d861b090388bbf177c8054fe98dfa3fa27ebc07f1ff13efe37e8fbe9f931bec7e44fc18df63f027e6c6fb1fad3f0e37d8fcc9f171bfc7e1412b80fe04aa093c07f024d04b603f812c825f01fc0974441885a110221cc42d0871028e03e80a29eeb01f47ba40ab80fa02aa3c6c6fd0f190e06178838086ff0bc41bf47958dfa1e523c7c6fd0f1d04a603f8128892f10bc24b408b80f6022a042c07b01091c4637d87108e1b1bec386470b8df61c2a3c9c6fd0f2502f617a80bc862b0bbc18a45d98dfe17627b7c6ff1edd176e37f85da9edb1bfc7b645d78dfe175a21fc42d087d10ee216843a8b3310c42cc41d385e6074a7b4c47d1f15029603e80a4811301ec044408780f6021a4bbc7011ed112f638084bc898b1c0426244bf8e0212fa261c7010985029e24280a68d771aec4bb4ff18bda3fc2441c88311af368c462ccff1a5d228632c8545118a231c45048839e563c7c7808d2f20fe388c018908b1d9a127c2d184351106235c45c9084a11b1754113508b80aa42260208f8ca10f0cf4084830501a14216838861aa10711f423450558a024152400c801101942060bb8173067941fe02a907d820e41ee01f8068940701f45015079889a1164295507780fa05d47fc81c3003602dc2038419014641d614c833c9193228c46450738ef2196245ec48309fa15ec45e50718c023ba2400c8e7100141a60839068a0df106483548019002020a835c05120d541b6203829f05c141ae029833ca0d34194069506780f611b404350658036019a831cfe10c3533fe03d846d19fd01c6128806f80de003c0384859807e2162104c2490679080610480150401029e03e80590546029a830c35301a1417e756814f1e69415e0c2833ca0ab13fc3644d4f8a0e353a829c9210cdd4126129833c9d2b41240a58e94a09335fc09f8e4a90cb0c7c43f88649a9f1fbc6a787f09037239c40d5047a08e050c0a78e4aa08f3acc09a8e72a08b17ec2fc85910bb541062cd85faa05f1c1c3f9502b8082092c1044e7f80fa14240c58e7ea05340a46bd8d65026e3692814d0290266053473550299d4a050472349e191ce200212cc1f304b1275e2178468939b01fc4eb437d85e20df244cc9cd13c21e8c4ec48859132231c4424e7f8252006c0524d6d9cfe37040a18d6c9cff04fc0ab8e7e940705d450150278e520fea80bc7410c3940267dc82c29fdb3ee41604fdb809e379a7e5c785054a19d27b3c07b1fb53c161e88f0503353c8e1ad884b021d) (ReplayFast.packedGroup 6 0x41c2462c7830aad1cde77489bf1e4a3cac39b8de9118a060479381751cd213dc03b860111163f7c87d8ecd21af00ec2d190d6a1f7089c6d187371bd223140ba8e6903023c9c27b89bf1e4a01dc7958601027a388c02180851fb21134430855f195e32cc1358f0121d63cbc79490fb00b23f141118fd51e3d43ee0bd817f0e92253408483050e1209241b249bf9e56089c6d187371bd223140c08f2702ea39a427b89bf1ece00bc0228e231d9a3ba42d180770c02072444a888b105e3f7c0ef80c50869289e07780f300591cde77482271b4623140ad873721f63cac03a8601112a222c7ef8843105e218c4068d2f007a021487e8ecd04d63c041458a26a1fb00ec2d181c9217210d40ef8e2309320bdc08380daa1f713c42778e6902f23c9a87ac177025a0dec45186bf21e31ab4852c4ad0a61231685288c51dd142d611482be918b01d487884511e561cdc46286011a5e43d4780828b216a423c7da8367001204ac73484f1027a218c42f8e23101a22d4083809d21d606fc0b58f2f0afa3c9a85acfb30fee22d443090eb216943d61138da3007a02147958737118a09ac766803b0b4643d485c84351c46126408380d321f3006c03450f783923ed287ac8871102157c42f861f09de42fc79350f38b9a10e2878cd2f044e368c877c03d010d3e962408fa4a1db015401650eb8e761a0c30e4d4f8d22231c20f857d0f06353a874c28b21ce203404c50e780ea180443148d7844e235a462c8c5214942462268086918b3cac79685ff044e368c03a8737212219f433f8f2f1e02107c46281c304d615f47748ecd1e4e0a540e490e189de42de8658fb4a1233cac796873700ea17fc1138da321c23c04697803d010e11448738e6902560d9c8488fb30fee22d485b8860a1cf32bc65984f1027a217c71188b5020e187430d81bd0e76168c7948f2f1d9a092c20e840b21cb41ac03350e38c363f8485c50e19e5617fc1138da31a5e00f4042826b1dd23b3414a90df8392168c7da8a190c35432e42188949ecb00f404248c5811602142288013008604a4711813d1cd11cde1138da3118a3c92113c2271e4a1cdc7b290971e5a432c6f48f1f00b621fc79450cb88ee432c793509788ea11e479381811bd13d9639b8473044e3c9484b8f6487e30fc479450a78cf61a0c7978f290f06231c2e6907188c619ba658c5cd0be91cde1138f251962054c7118737195e32cc6978141007e041c734817702e602cc794808300663b34125908700a601b2658ccb10e6f1cdc1138f25195e32cc83881531a5e388c01f8107028239a484a80b308c6142c28680d301a21bbc3648f29010600cc766909f839e429a838cf2b20e21ffc1138f2500e6217c27684f11cd2425484f50dd84a2436e083806e8e6f1cdc69790d980aa3c7a83bc6bf09811cde39b8f2b1e5a19fc780867d1e5e107c794867b010234bc128907705c5435e24d8434a1ab094417050d1852a3ed239bc7371bd2089c79290d102ea4322869c04f20f9434639b90a4a16b42d479750cf853a0dea866c28901551cde1138f250e6e11dc7939097219705e4864c1411cd1425e23b90971e4d42fe39d90bf0afa3cba39bc73719623f2a863c1cd005932c61138f2b0ffe3c9403990711961431620f869105c11cde39b8fcaa18721bc47d50c18a12231a85cc4a108691cde39b82271e4a3cac0399071217142fe399873b1e5e107c34890bd8f061fba85dc10512d142e6403855f1012187439d8f2f112a42d627684ef118e3c9a39bc2271e4a3cac0398f2d0bfe1cdc0ad90b51e020a4404d880d12a2218c85bc5130c3942d66578cb30282054c7348e2302ee05cc6978107216725a40375087808e421a84ec1072169410e4648656996332c485b8e68996305e48594cad80aa01aa39bcf2b1e5a17fc1138f2500e632b4658909d1e020a4439b80830002026484b880d1e4e13bc4314737852217fc40387ff2086157c47988c91016187415f82c11f46195c04c809b0e761cdc10883bf068e1bd4025881511f142761138f25195e32cc0a081531cd2388c0598d2f020e00fc0de80d301a2101c20c86ef213a090c68e50b789e2217a85ac24300dd42ce79384ef10bd42c6020824300cd427e0a98e22a12f05040a98e69139a388a84ac0b3025141be203906e91fb041c6f343f180b623f2113c22707e237a40ba8e6902723c7c711805b20fa34ba73fc2a11f89089e1f88de911be089a1f8c22708e611e47968f1f1a5e015484b42279e560fc473f857f1e5e1a0c7808f29044e06dc0388d2e9cff39fc7e55077850a01040354e7f844e0fc479580730ffe202c83b8f2d212a37a40c081751e4e39fc734509582b634bc84f90951e0142be2e68672a13f19ec84f81b500e23ca284fccaf196607140748107021a388c8568969213d42b60bb90a9827239a283bc7ff0cf601cc6578cb30cfa17fc33f8f2f1e023ca420f90a91bd241dc0c08e691e4e42ae27b885ea1531ffc40588070fee056c697825105c20a2404e80091f6a3ba2113c2271f9542760de88d5a0de019a084c10102120cf2113c3f10cf63cac3ff880b111e089c2bf8f2f0cfa1a0c7948f2d1e0242742bd8f270ac632bc65988d51cd23f5c009801b016e34bc128806720da04340dd909f867a0a6c170509388fa10ea46ac16b09ee150c2598f1f08fa17342208049012d)))) (q (q (ReplayFast.packedGroup 6 0x66c8b9c3d70259451e44987429d9b09cc0444e6782b6026a6f4ce6700d1368e0488ea3195e32cc6d18ecd1bd201f4697804f1e3e10b423f9147007e04cc0a68e691e4a02cc0168fd7031606140c4843b1faa12fc10f84a3067a042c0695171843e165c0e9516f8b463e5a8a3cda3228e388a8b6c04f20ea25a40858fda9f2f17fc7cb5049847e41228b5c47510bd45a61f98f2ea0eb029483a8fc4a2cf0d5418a51658a1a0f541bd49cf8866273a8b1c1c70ef9458615182a50679457e251912ea2bb064419e507587b641d28adc49309814566059812ca2af11a4096872d06f5455605a9153896a125a056c0ad0016036417b81dea29f07b401651278c0a3ed286cc4850149415e0c490569d9b368c0488ea31d9a053479250ad9f9e1582796c10b20d53ca600e82049dd3216c41882329d9b02447518da3195e32cc78f842d1e5211ac09981451cd2388c03f8503016604b47eb90d91e4e42b41eb8f2d224e0124697803f005a453c7668ee9052a45468688f810135449e78f8d2f00aa368c0488ea3028a388c794846b026639a428180b31fae04b41eb8f1f085a01fc8568d2f007e436404b880d107a3c9c7968caf196600b48a791269e5712e424b4f27885a3c9a794cf1f085a02447518da3195e32cc79580351e5200240248d2f026605147348e2300fe140c059803f212a04b401683d7229e3b342d18083100e200c4168fdf03be10d417b849901b1453e8a681cd0216452a8a6c04100d13ca601a91471c4643646978f2900aa21fc79684791003200404b514b82060cf28a4c05f0679451e04881451d45450623b9140a28719f43a2514182ca025a89fc46b0ec6129429851118c123e9603f8fa4a1b30244751815b02ba282473450ad88e611e423486091e5942a6298812d21030f5c45141d986aa045a048c1d9012211bc8778d2e9e4f18248414f0188de23ae139808a83b334bc7808de903b2041c7118da3227e23aa780cd2f03b2041c7118da3215a34bc0ec81071c4604347948f2704a2092c11f8f0121023b32793cf1f1a5e07640838e2301223ca46d18caf196642a402a846b0a063c9c7eb81b702ee05e429583f11fe643262e8843e9e4f004c03541d99a5e3ca46578cb303b237a40378253047e1d2447541d99a5e43646d18d2f1e5245041258253228600fc0ec8f25225602cc86441d99a5e450c01f8da301223ca40388f01006a450412580830ffe202c403882d04a608a46578cb308d63c7c21681d9094a128c68e912f01a2008405980b11cd23c9c21d846909fa12fa793c47d08f63cb4793829122790766048846b1d9a035417b8d1d03b21d8c00491110a61450e6d18d2f1e5201c4780914104963b3411f82531c464204856c1531e4942066578cb3215a450c73490811fad42b66d180350106201c3fb8caf1966450c7348503016e0cf48a390ad0255451e1b38ee9228b0a2c0e4825ea28704e46d1514180de34ba88ec6e32239428e02090a2a27f05d4854513d88ee05ac04d513b80fe02cc068913983ca00b289bc0d10dde034a89ac1810906277a899c485014e1d244ef51318afe14ba73fc4851cfd44be306912d8c161b22895c0d101a61bbc68e512983fe080c2da8314a24f3b3477490d18c0a07248684a23893210cc51180d4a24b202444a4fa988d611a4297860d1f51448e82a86c90c1a11a244fc863113d44862eb86c3097d42be304847d0d0e42ba888c4fd0a063c9c73484772221447e0e785cb0b3144761ab81aa81b7009c10140d581b6004c06a511b82ea02aa88cc50b0d91445e235863f13af1d8c3a8905513ae1b2288ac1752129444e1ea88a29f0718241368f82a22305ac04b510f92d2019a886c7570d91442e23591098eba18fa473c8070ffe1fdc40588e6a20f002404c510587e201ba223c26d088d440e3f987f10e3e1e52880c3d921ff1cac3ca503d8b5e40f287ec5910bad43ee2228fb49163113422d864290bb22c442e50e39f123ed285fc0a500ae0cf284bc48b097d3e363048f838d16190a46fc03d0111235e30486870c852356020804f1f191cde241855c888f0104345824305ba41b4171829b11aa0fc60868f82844f12ec07c40938d2a16c432140918e6e11cc0488de911be425c79683f11e3d024639b84771e4e3c7c23c8f2d044e368c46b8f25088a3cac77480911e020a2c0498ecd04fe07240458fb51432111a049c0911e020a2c79582271b461cdc23b8f270126056c78f84791e5a235c7928445008a021c22388b510163ecc7da895f80120252223d0eb1e5e3ca4057c78312bd024679582271b461cdc23b8f27012605e473484791e5a235c7928447088a42fc6a78ecd0076168c0e490710c3e024445a88b9001a20ac7ef80ad015e077c21a8e2305ee126402180d89a9f0114135808481273ba439b84771e4e11e479682271b46235c79284451e56353c7118fd90086114404288c7212a3cbc3b88e690e76024c8388ecd04d63c0487588b51f66423c853c11d1499428e1258066a0e3168c0e4861f14323ed26a7cf2b044e368c39b84771e4e3c7c23c8f2d11ae3c9423984451a9e3c0414590a720e2168c7668045010e11444638f2f21d622d47d9826306ce04f48514d4f91ae3c9425080bf0e6e11dc79384791e5a3cac85f8d4f0ee212a455d48df91be1cda838c03921c526fe34688c70f06) (q (ReplayFast.packedGroup 6 0x4b46302829520e14b3e35f878ea59b1da432252cb85164a1404d8009023a097a445cfdf11154b26216842f24ad4b1e493892500594b163e08fa0887b0d743e6843ca58705d481c80870036113405252c187b601a4035921b1bd2042c10b833ca57f1b842dd52bd8f0e060c2ae52bb86be0cf2657c09b195e0b0295cc2bf068e0b0295bc1c90ef91d9e3b386c8a56b14142ab52b380b600b2958ccaf057d4a9e02292a6a55f1b24490843123a14ab614582bea557118433c52a9831202cc8ab52a784ea02228f5c60523d54a961aa8310a47f016c23f923e90a7010442952a3808232b2950c46100594a7e1eb833ca53b02cc84a850b1fae4a6e89b84a701a53a7e0078e9ea53300742158fd4a52f195c94ac84311954a4e1378084a52302dc0b98128a51f0d4c188528d861207fa945c417076d4a2611b81cd03fd4a1e058810301ad4a161458098a507090c17152818b6a16b436448a1814a3f140ad8289114149fe20b84130d41470e22891c2a4fb0d540678114a4f708442c685c69b5701fc28683751b5549e6304846b23a2409c234527791f21bd293ac5b108de09e446b5273840608040e7830b0d914636237827b01154506277888f101615a48a0816500924632311c46b08c6188c298527181ea12fa937c5b10c8149b60ba88eca4d722248c95269830223b2933c75f0c814996206824105c53a8e27e85791d45432602f90c8a29301748a4526399fe34ea930c0e90ab1497e013801501ad0bfe8e282fea4bb0dec0965083885a420a92dc05b08fe10ea879c47d21e549661ad8424a4af03b4260525586660c8c08b525388f616226d5cdab02593ca60078f28a4a3009c102524f9e52019a926c0fd14652b0e55884331585492e2a783df0f2549262368088a34f13048d384bea48f1bcc1a780df102949160e6845f08ca0104029802c968f2d1c1c3838b169148ee13691d4969b173433982a700b612fc2204b47968e0e445a6502f85e20bbc91d4b518eb240ba5a5d24516b22d2c1c28b50a48b49145a6838d169149161c48393168d465e03c9196a48703a40ce4aeb819e2baa920c0eb01ce00b291fc6651fa948f63b0852ca477105c3b083b0a47307bc37852378d12475291ac5a920a948ce078802c97a3174c2204aeb8dde0c5a574ca6f14da133c53a4ae78e2e47843a2889311ed0ff61de82b5041e0ff226ac4d515d62b9c2728ae895d713ac2738bd089ab133426984d515d548c623184510d1218fa8bec6d322f9233680e88cca45f219c474522d88c61164915c6ff0dfa19ba914c05d1fa9489e02380d0a44b04ec04852238cfe1872910c03d00d1487e02a843a8a670a4432b452d8a5a1144299521d87b60aa24afc28b05822124423883d1016257c8c1521b81e603a40344f9980d201ac10b8f989d9b00f4766521984de022a90bc41305bd485628481790ab1484e835806aa4230fc4887520f890a277a906c369112a210c131520b820e00fc2038413083244ac83580b1221d48260c49207830a45b2902c46f1fb143d687a8128a407042c18180d0a403201c40780830002025a8ffc60104c9424601e909119310ff61a383fca3fb12147e2488d906e2232766c46f1d9947ee0ff82030bd223428fcc7930f1a0c8c324c6ad0355190632084530c9147de33291f58446175a7f4c71f0a923fa28f9c509025520d62a48fe90d7e25da10ec02d127e087419e43fd846620d41fe47218e421c8c23451f186c6045a1e4c3c90ef547be007801d040d47b6152817f015147ae1468262a3d3015443f51e788da14aa7e1c7f10fde1b747e151e58e36416a8f1c05b08fe3f128f0c7170ef5477e1e083f8a3bb1ab43588549097e0ccc1fd51db8cc61e4a8ecc3bf07f1475e35586b9095947563048644a3a71c7c1fd51d189fa120423451cf8066020a8e6c3df0f29472e24b912ea39314ac29984ed0e66471e42f88b50c39229e02288a68e1f116c387855707be1e3a8e2c83710a945ce8b990949cd313f473451c388c6190a8e0c5030a5546fe231852aa37b1c1480f83f6a37715e446251b9808602228dbc5030259231624088c48897112c8dacfb10a3946ce0bc9094a3631bec2f9512d8c92190c390912ca35f091413682e29eff120c0c080a49e4b06040e1496f8eba15fc29784630c7d031e4b780c69e3f107c171482f905e22fa751c75d0a5107760e481dc9cd3120c2ac4e239efe020a6d1c4f110c5220e0c088828e6f060439b4d2f8062020a659c1a3058132be4058846812334bc78f8055085a368c01e807b01223a8c6578cb3235e1134228846d08763f547928149026e388c7349095016603d4016812d0b2e087c1eb81d310a60cf28d7cd2f21de368a8d6c5790a5d46ae145880b1f663e9c0049182a353174419e51a788f63f528d2c3550225468e284819aa343182433a519f831627328c7c6ed231d410e8218860a33b0a24131519b86f61cb42345199913e150a8cac5ff232a45ba0c7c18f0149465e300861b232b157c43051938076168c21a5191866e066a8c7c1fb1a3946362a184b30875462602a9188a31711ec8c4c43b09761e428c3c2910135461614591838c023ed2840c12d210204a28c0c24b040945fe23f80551faa199c21d4fa788f23e9a8bec3450e0945ee19b82a8a2f314bc29586e70e421b228bbc72b07b30f643c751758a06) (ReplayFast.packedGroup 6 0x46ba113c05d044d024e1368092a13f00e485c4f8d88de4cf27c4c3d125f93e1e01f92869ccf01049444e5f878e4b925e8c47d17a133be2bf923c994f11b490c4c9d81da47c264dc3c723c9325624291ec991305e48604c7b88da46e2632c46d254d301e1d492fa97f31f5c7724aeb86aa2baa5fbc0ed1a112fc6307909e8e071c0438143618dbe0d825f6c45b0c892fa65f68be917e209c45fb4bf197e22fa45fbcbf9268e2fda5f8cbe926b6301c6328f8d17d32fc45f48c7b268e329a63dcbe919292fc65f48c6517e131ce01a883f1fbe326a632cc650c12337c2fe803505d20bac64a829518cf4d141334c6597da1da42358271006a01d417482eb0c8e19142cd868b19be11e464a82950c0a099c41f87f71fbe203c43084350136047c24c9343189d2fc65f88be9806a2fa404188070fee319c8f48cdf18ba322a622c60504c92fa65f6807505ca09c434a825117fa322422d845308c61824639876919a219042cd8cc300924d746328be918f604cc6228fd5269a3272661c03505da0bac00688811937397c21a4c739912182466f847908c617f45f682710d2a09445fe935b05d20bac6498c73052a04cc1338c570fee399c6614c898d2a2fb41388c8726ad2b6e56c8aad0f622b6a643c46b25992ff620982e297db2fb49a38bf717da4d1c5fe8c9497db2fb46778c6708d64dbc01a8c49190a01fc2818f2726e92ff65f68c6700aa2ff463cc0411f0d319e64d934719112ff6677846b17da321c9b78035010201d417682eb04fa31e40a5808326ba201c3ff859b0fee003446b804919be31746238c8917fa319a677cc8726de4d6c01a807505da0bac62b80830ffe00340a5804918e6330c6038bfd811e4d5464e4bed97da00d45f8930726de1fdc5fe8cdf192a31763028caa97fb11ac3048c5d198a01fc281908297eb020c7c4826497e34d6c6774beda6de4d6c01a8bed265a09b40418bfd17ea201c3fb8c0717e22fdc235807f0a0643447938cdea65b2fb47c6d37908d61a547c68bf50b62091410086410eba4cb27c6c03526ba020c2cd88070fee3e345fb5379a6b6301a887c29502ca45425f6cc8726de0b949ab8bed189e32ec2818055193a443c9bbc14b18d533461288695008216c410186410eba0074668806c98f300d463c8c7b23d24dd60418cdf100e18143fb8caaa6bb00d49ae5357a6b63322655c2e905d60992643cc8726b632d49b78c4b0a0601fc23582e905d632ac7938cdf08f2181414a82670fee399e4078c9d1cce42527c6c2e905d6190c7c685fd26ae337a9b9c3d726e303a40cd536f827e02429b6c26719154da6281852ea1ff06dc7eb4cd19dca17ea64ecc3b26d232749ad8cc926da33442358139028a05446278c6b012201fc281876904e2104c793852f0a620ecc1db8cdf0afe1bbc1b890ff19ce44747fd87791582134c56c536d88d605140a88c6b01224dae3b48870a6d3322c9a3c035268a4d1a9b3c3f305814d961e782aea6c71ac40d553618ed24d0a9afc67f0cad4d760418807105a4d229add35b02a630ea9adcbff011e05046278cbb00aa4d549acc14d18d54d5e14a8266a6ab00fc8d98107253a05dc0b9907d03354d4e24c9350a53703b425c929aa6a300fc08390a093ff27fc33752f580824bd29a7c177080e070a9a6c43b007e10b403f80b30a063f5c096802d01ea0f5c94c821f10b20cf29a5c57b0a55443e059812d212a0f5c01f81072522443a946c04725194d2617582e70066077a9a3c2e905d60a2c12f53458fee4c1a9a1c5030a6142ee1b88177024d42ce8598069217601aa859c05300a20fc4859534182f24cfe2848128a67b09ec044533b9fbe4b0624f91929f7b0a447de509186c606aa834c03f20d1276e027803d010e424422692c113b54ce623d8468a66f04a422c80a4a66b20ac41f533388ea410a998c0c9005914862908468a65f03c42204dcba18e372a996d11d0bf54cae27987fd8ffa23a43a24d13885e344a994c46d215302cc28190a921294c9e13c8646a64b1b8438550cf8a1a02a48679316a647153c1fd51b38a1246ca8a0c47722814c8623691c0a1f70a2c87d9284a63f122c25e531d89de45aa98dc04f1cfd4bf60da9258a2270e948894677878e1c6c1b590c30ef519c633b845b0ce1066697e819922f94c662378088a62f02cc09350c7885a017c863531581da044a753c79307fe0f4c1d94e4f80fe393a723ce4702d63a9a989c7190e8940a603f807b1abf357c81453118dde033c8b3530f8426193c452496d88ca11744b681b50ab94c36367930b869a1c12984c3db05612796233845d00fa27941555307900e020a982c3470da61eec8de530387aa0a9a980c6cd0e090bf636c82fca5ff17bc7e952fd8da60bea97dc35125f31ba468e52f78fb20d747d04dcf90ce416a6e4c07f00fa373c6e983691b914bd61218202a5e73b248f052f18e32416a977c3dd0f254bb638b86f4a5d70f5433a49c38046004488e8fd3040926e60be8183221d26a64d489b892c305ac4b049a993520e4c4e1515188f24542935c03524d54ba62bd81c0a5cf1d8429752e58e361bd291dc68b24754b8e1a986ed03ea0c5a96dc6e325b54b86025804d10294b7e1e884248353067c81f81a8a5bb0d5c18a52db86ae1c4296cc3570dc6347296bc3ad0a614b56233845504da1912969c28905c1))) (q (ReplayFast.packedGroup 6 0x15a48cc532d88fe016c7ea85d11a5a4872855c07721554c1e6248a1922dd33e62848cf8a60b0c2408944f3851a01e42ff867f08ea410c32b84f309ea230c4658951107a21348b7861b0efa4ae415f85a10b3a072c446c88d04614c062d1861aa43b23b490e91e28ccf199c23f8f388ccf199c79c52fd87a21082333c05b08763f546dc86671a714bee02d8fd5087645fc33380411b194b9602d8fd5087645fc333804105014b3632b889111694af624f8d0ea407140c90152a98a06456294dc49f1c2d4a2624f8e369c9b052c0a88e0c9bf701f40278041127d205e40b8dfb028a054c7264dfb902e37ec702514f83fa453a06dc01301b5481e17782f3040d47f61208305040145b677c83691cf545ae0a581571d65063e02b818ea24f3b4c7a58c491de1448e184911988260eda878c45108c6191283ac05920e9433602d88ed02f641d27edc6ff0e02016c2204ea582ea04aa64bc26d0d2a16c41228c2904020bbc64b462388d6190431186469c133a940ab81531c113a9675281511c1d3e7624584a699e705d450185031fae04ac00d80bb19aa0dec45190f099ab0a740bf80a2996b09340374caba3c60a7414c926908fe016c1268fd5087601bc37f89770d8e0fc264bc8b1192e0a6414e8c731947106412782e2992f3f1405482dd00ae05fc11e4c93820e3f6a642c27118cf1da43204c639d7e054c7084839849a478c14e829911da11fc216804f00fa00fc41c8fdb127e042c8b68c2b18c31bfc220424da3c60a74476847f2636013c128824d1faa10ec35d80f51ef1317649f917e98af09c46434c498392449a61cc46b22452fb62268bec986f13bc302916a97eb1a549374beb848241ca5f4c4f109de39d240cc04f007e3e721ccc2ef05e20ed2176c2f505e204b2175c0ef01d2489a172cc6705d60b9494d809118c604fc62742eb85ca0bb417482eb006a01cc04188070ffe1fdc40c800d0092322c5fa825f18ba11242fe828907320bb41748cdf189e3dd40ad8122873300d404188031fbe1da42359343093210d42cd863f19be1a1c66a42e585ca2fac01a807305d60bb404187ff001a012440387f705d230dc0a08be907321df412f8c61051247f261bc03500e60bac17680830ffe00340248819100e1fdc1748c9317ea1df412f844919e60a247ba815b02ea048c62b4c2d82960242172cbeb05ca31245f4c03500e60bac17680830ffe003402488070fee0ba40ba80a501461164144911504be30da172c03500e60bac17682e501061ffc0068049100e1fdc1748271255230e46428175222a097c22c90cc85cb2fa41728c2c989705d47eb801b01493126624814102ae312a624ccb5027e315a623c0b3008e0c2406c48738a1a44621cccc470282324a172c2e50b364d7463e85b119a90b96172803519464a2423592bd1892024404188070fee21cc63183990c8e17f46558c8a98c7280c0a88c3a87330ba417387330eba0e6409f83eb18c5312664b9207027e3122903c11b0a06054490352bd99464a6e9bb8090a513328c04881571991328e944929b05da0ba4175803500e633240a08c4f02ea322c0418bf5100e1ffc30287f7001a328c66f4c379926054c61b4ca384be01241448f74987330e40a98ca2a55331240a08ca2a5372fac944c46b0ed2191c2fe8c8b17eb0ba4175803517e94a1e228920988c6191a903cc49222a30e2901c07d255228228d8c483030202a285fc017005607fa839c301040133e6059812e99a3113422d8646998b1bb468e4cc398561102639c749217d310e02d847f1fa90b961728bfe986716242974c2b8e0203d419e4c298dfe46c2603c46b26d52fbe23a907297d74d6466448e3881a0b8a41cc1031fb50b965f482e518590c6e3bc8a7885cb0b9418d8035240e322a18dc695263633e2172cbeb05ca0c6c66a431d8ef22b5218dc46b05660c6c18e82e905ce33441288c3305ba0b8c306829d06f6295c5458a9b04664b646038839153a2a7c47191ae97d72fa46168beb0d2a331402782e905d600d47e2828917de310c6454bef97d61a2c66f4beb85ca1da42358be900e619148ea864108c6166c6398cc300922fac66f8c5d18512fae3b4846b0c8a17f422d82e905d63f14144936c85cb0b9434a8cd485cb2fac1728be917de055c6154bef97d6054c0a082e524122fbc22b845b0c8619143728c33189e30ec027807d007e02cc016859311aa16f2619c64505d20b9c128809305ba0b8c14e8c0711462a2a5f5cbe918650b965f48c2d24123324172869517d6331623f8cc49efb16040e142e585ca319e5f48c2c85cb0bac1728beb08b6190c322859b240608a41218f7d18f90b960a9814105d20bac01a825124060b74322828908b617f463382e4a43303a4089520997d211346198c2d17df054c0a082e905d600d40278bef05ca3f14302828918cd30ce01a8c33263633cc6499207a68a317263bc30904012fae0a0804f014a053463b8175189d0b9602780a51f8a0f6c1728c4717d6481c61b520385d20b9c171839f07522a2a621c60518cd2fbe02780a526360b945f78c43241231828f8c0f12535199e01e8666a277011c89d4ea7a0663a9a8f6c2bb2609454614a915092df11ac4b749bf890226fa7d1c67f1f4533461368cd083330d140cc49c39f82270a8f2c57d257946be3d69300a18300fc90150b98d2a) (q (ReplayFast.packedGroup 6 0x4df403682f3039a073c08191631df2324477585ff0cfe0cf423f843b24461ccc0a68ef126da4d6ca05809103224de29adc3092736128c7f984a50d9206441b988e5079e0ec28b1c08126fa073417981c70efa460c6728f3d05120cf423f843b11ca06447f9814d22c545b69ff8f591dea0a3485ad0b526fd458e9be81c70efa47fc7a5836727364aa48b68090a2bb199c2e789211d36092c01a8083100e1fdc2af8041009e01f4036915d187a310471b8e171c5619fc3be842d08fe10ec2aa935aa2bb05143334e9b828a38ca490c667006a3ae4490808319ba336c020803510063f7c21a8499093e126c79d8e351e92372c0998e789243199c2e78eb91eae092c2cd8f5d008200d40408083100e1fdc0a28e351dee458c9be45cf8cce173c46780350106200c7ef84350932127c24d892123d24ecc0a581330122311c73849218082336466b8f391c663d1c6e594168b9f173c467ceb723d23ab22e7d3970b36199c020804f0102506c33d8683283247a412585fb198232f479f806d0bea1c1c38485cf283a4574081833d0986053446789211d363cd2a0ec1451c55506e3338035272e020c40387f70abe166c020804f010250648f4824b198232f40368eeb055a052c3998091028a38ac429937d02060c240e381cd067a47fc15283671eea0f441d85419890a013c66c8cd71e723f542ea81451c66214c0a68f4726da505e0998e76a72f3cec6968f56924317ec2fa87070b9e0cf49cb88cf004e118c24b8920a82b0d9c954539b86124e6c9be5413809e31e2a08c04f278244ca755c13f02663aaaa07c28926dd50369b68e60a8173bcc9f58e5a9147105c0e0439f879a0e7c4514ea58a063a92a04c0ab02ea04e4688538f85124e3aa03ce35280b04e473c5403850229c2a00cebb1c463e5a9f6cedb27da395a9f9c55f27e54ffe33f8f58a7fb10c40e7802ca7f70bbc06b53f98b463b5a9fbc6011de94fce2d1916f13b63be29c4ce1726de38529b3c68326cd4bee0a281331c62062c70152e5a56e3bda3fec9cb0ef513e627d84f90ff948b61c482c0a2ff0d4419e4e598bca1a7262ed22d1345199e33392fb25864b9462e8d3b1a6234f402d847f24d23f548f185ff0b860a2469b8d11266619fc6934c5da5f601f4027803d18ba3c1c33392fb258639c4972803d22fe44d49618e59007a33fc9c493f2a2ff336c8bf8f3aa5cb4b949facd3100b621fc69c52e58cce4bec0538c95090a013c01e8069021a43bc042894125ca3304639533380ee13dc99953f180b64fc29f9c09102863cd29f8c47f1faa4fbe8f18223243939666a28f3d1cb23b3a99bc49923254bee3338dbb266e36f497d8d6902ea34046d4847f13bd4bee2ff8c1f1a0236a4027913520fa11fc97d8db71aaa4b049f58880a66f34046d48db9009e21fa961d33725854fb62ff93eb88ea42aa9f4c0b5094d4f9e2bd84fd11814f963008eeaa7c70da48f553e1a7aa3bda9efc483030202aa335c6690cd617ca821c5ff208531762168c5ca66f003c0098175266d4f762608560a10f421c1829250a7b7046456653d98e021bf42ad53d783de03529eac28d27a718140e490b6a7a311fc7ea88ed0ba205fc0bd9105a09244129e7c8631185367e03c8d9e912f40b410245a7912e169a9e6c1751fad4f2e14083b6a7934c4418a86e90a594f1e03e842d08fe478c476817f0e92087411193c58e0611029e1c04f22994f06020810d12e14efe1e784229833010460c53bd879e0aa29ddcfe10c3d4ee62ff931ca76f0fac75e53b5891625dc06853998efa306c9cc53b3893e38aa9d8c027244d4ebe3f38426a38f1d048e353ad87a61e4a9d5c0471b954abe3a68759255d4ea6396837ea74f17542204c3780f230da9d2c3e927314e8e0229388a35b13f48d653a18bfe18729cfc7890e614e762368530a737009c06c5399851a0b029cbc04726f94e564ed8886a6f323941448ee68a8701dc2a1516182164de22a1c4f7113e150a8aec0410496013c0368853020645847ba8ffd22b945ee199917aa72722d400293919f66460a838c60120e106661c98198a71f071c8c1538d816e00b29c5c2ef05e608129c4c27501094e1e01f81030162034a9c2c331032d4e0e123823706794e0625286c8a6ff3e543be859b038e4df6101820506120a0a9bdc0e906794de61829226a6ef0f5c1d85375820602c407c536f8c0243da9b6d057141146a642c91a91fa94dae1ea82a88aab11fc21d80ed1faa1744216807d0c023e5430e859b0e661554089833d032223941449183038e00b406482048aab0c8c1b1835b055217ec472869f0a9615543f6535d804e07fa6e5c07d141202cc06c81850312372a333c66726ba30127edc47f1fb54d7633386ff0e02013c21f8cc093b7157c30089db1f294d6e0e393598e0600b29abcd1922de34f29aac1dd1de9276e3fb882d03ba0adc87b46678cce307c600807d009e00f449fc93f085a32f2333c66713b634c2417c60103ba20bc30f5329851a19628e3c5ff0cfe471a96bceaf08da140c63d92d726514cb607480b71fad276e33389daa1bf180486f49db93b636a2104c23904113bb623693429cb317fc8b79307116a3bb48558e589ffb173c7fe4667a65a199a983c28d260d150e0af84f70a851fd643487f4a69b2ffc60184f31a3d4d1e0599226a67b140c095519989de) (ReplayFast.packedGroup 6 0x19a9e3cdcd0272371a9e1c027002a03629dcc15102ae3902333d36f0cce07729d9c83d1f6945b633e93a0a24f09a463b466d882645b2169d1270cda4ecc348867b05a6041c79c805521124fe476b8f591c6617fc83192c085a71854037824305a604649fc8a70a7674ee408393b3083e4e3c9dc8107020a4db466b8e33278625a409c934f1ced4f0e76b81071c664b0444387f7083e0b84144936f1de94ee679c805520fa4e5c9d9c57f273738cc0a98f46a72f107c0e2538f8082090c035937f80aa3ce29bec041048601ac02a8deaa6db1bec37e87f0a24f19b469c4e23806a388a891d1230389436e86d852ca00341b4800512381d2070a86dd2bf0fe5435e13491229b2b431c19e4a658726299260cc8091f9519b620f808100e61a6433690d704a2435417182891832436c2d18d9500de041c893857f16a24db444388810abe1fdc405936f1df217fc23c81c310be187c0ad84ed0e660274297852d009211347fd843b1dd54db630a9193093233bc14251278b464d342ff847926fa221c9b687f7224d4df68c9849b258238ba9a6cf4b22bb054c71b4d95a1b6168c128803523d236548c9806f020e4eca6cac887105a1fdc6ca8eeaa1b7107c34c825105c6435430a8081190631fc0378ecf020a041c08680551c2a436c2bf915d067a088c8648285234e122c677515d87ba0a143b087eea1b7054c7694c19a1ae107c34c825121aa19b46ec8c192582436c6e34c198512221c3fb8c18a1af19b4685915d00e634649be857f269a34d444090d6a6fb346401a8889232634648ae8d3d0bfe11e49be8d350b4600d424c8083100e157c30f87330a594df62d190d726db01cc44388810abe217c289861ea69b15f42bf8d3d1a6e4ee469a515d980a300469890b58d3211f42e6915d245242d411e52d3a52208f26cac60121ee07741448229218919b634c841f048a19b42bf8b51269a010486a928300d636547cf9289195a09a400d8315012208142d592d3066a0cac1ea83db26d94b4e02992d2a69b342c6028c01269a34f42ff80351a3e34f49bcc479052a239e4738082a69b0914698915d8d324572336c2450d32107c9a6804121aa4a0c037806b1f3e32b413481070036014c33682b1066a0cac1ea83db208a1c1c8b382050b5602449b6ce1b26b721cc097466d8102185434c934d08e20104122806b00a6107c941826921aa0a7c04881570cd94d5e2cd8434a69b107c122869905c609a469a934782ae0242883c083100e1ffc3fb880b220e460a972c44d0ab14b4e0a881c5187a31041f8466d8082332c66783f100ce439400c801f0e120d9418381fb0cd617cc3f5866d0e421dca944c107038945b613482e2a2c7164437285faa2bb11f42e6887f0bf248a402f8709067a42d614f87850ce116462fd85f90b2216fa60cd36f1bb5199e11492d28cab016c21d455586124d1a279c4f31e2213cc33380350aaa3b2c32a8e1d11124b0232ac66709e615547658d27009e00d483e8f0f1d32216404188031fbe19548c9455589e6199c60c8e1d1a4e15540a28e98983313cc6938ca1193e3064020804f10a63c1c787847f049601b408191a909e63c3c7838d2d1e2617fc23f8fd50ba23a646508c9f0cce00d40408083100e1ffc40187f71fbe195421a859b216a3c340a693eb281a3c2a85ac1911dc24df49c788e48cab3c3c783847f1faa17446508c9f09363c2c9b685cf82663982279c5cf1a76173c33384f30ca9372e1568ec68cab4fd401a8e2326ad13ce2e793f50cce173c27980351b9634f42ff867f1a6234e4687805b08fe3f542e180832812201c144855f11e6232416092230cae19541f1873308ea1ddc3cf8d371a7e15f43f785e30fd9372e2e78d311a7a016c23f8fd50b86372c9a68d369b9719fc2e78d3100b6011c33384f3006a02049ef82890106347c403855f11e61fdc85a45cf8b9e3d5c33384f30b9e337466d8dcb1eba121489989df04a605d464994069b97199c2e784f30aaa01cc6e58f3b11da05d4a034dcba26a3d4423a8ed919ba336c01f8c93020e094c11f8749253a39e427b93e098df38ac09c8e708b9f13cc333804f006a020c40388030abe3f7c2e784351f2e127c83e93b31c6647a494445cf806a020c3ff91350b46155476a8ecf124223b40ba93ec8aab44d4027804127824f0ca09810519b2335c9e38f3889e713cc9fa84f327e234c2279c66709e615546378ed9239e201c3fb93970b9d31be01a8083100e31bc49089db1dea47a4775492192423b5a637c0350106201c2af8f9727e63b6a2aac555272e199c27985551db2473c40387f70b9f4b947ae45558cce13cc2aa85a30b9e051470a45cf8cce13cc2aa85a327f2013c040807d1d8e0a042e78edb124347a476745cf8c0200fc01a8083100e1fdc479855f0cfe0a343be91eb24463b9c16082bf038e0d9c39980911d9e0f8c114842d075e4cc403645559d72168c74544f38cce00d402085cf124213cc2aa8083100e200c2af8fdf1f2e10d46708ce51e7a126424d92891e96372c635c1331cf5155601a940089e74574747892122ba3adc12585cf1d7619fc6378c6b18e231b43338041009e00d40368ead08fe3f5404185c3100e13cc2af87f70aaa3ad2063c00b038e031a8aed15d0cce00d44908083100e1fdc479855f0ffe166c2e78041009e0204429916d0496))))) (q (q (q (ReplayFast.packedGroup 6 0x13ca1e869b00e21a54711804f287e0034a1e869b04a201ac009869522da01c40868cab19aa44d498d8299208a0fc417886b30d821b140d587951ede107c2fa82e30c761fbc0db8127210d51068228ee517d950fe006943d28461a6aa1eccab1e7550ee25180b501a53aae235852a9cdf3aac737814b1ca550e611a80daa86f468c0964235848208d419e54358eba46b25fec41304e21da41db8c8525c62ff2a19c337064a044aa18c0bb095950be10e8221067950a61929428a85b47a479d4f3382a23cca714ce2902ae38faa15c2710c4550a619182b08eeb1dd40945427807e4e1c06c82f50679509619c82b0a847094434a827117f94d2e27e934aa843104c0e2541b82be3732a0cc27124cd50262318530a0df041c837920aa20718148815401888a43da9fdc0b301a14e262828560a6f3040c872536f8ed211ac32353558d72129a633c69518cd188e3b486229e5b00fc0358f2d00dd4d361b18112a68b44740d586df04094cee1e98674a6670f5c0cd52cf8e9a1fba7c5c3d702513936726809085370a6c7c5517f85ea4fea8b6c6ff0df617e2892c4ed2129440e01a9378a0c710541714ffd85de0bcc0ff4feb882a2b327c5c29f0679348e02b83d11a453c760968dfd81761b22691cc291a4534ce7d081ab0dc214c2691c2051a370bbc8bf4c93808e0c24893928d004e073c7f580d8859b1a64166466780b23ff2166c41505b502763bb8f1d0f4a1eac563400d801a02748f18f39001a0274166804f014605d483e88d500e601c46999063036a144486a8c930cf617fc98e88b50c36054c2d181411bf90b36006809d23c634c204ec00d013a1a6c69c809d801a0a841448073013a44d440c88d519563cdc6a28d330a2213bc64985ff112a210c0a99388813b003414e82a10532185404082cd048a027420f8699159a19b433380911a6211fc7ed88ed219a05d47c5466780fa0c9c1948709208a11fc93488ed00b605d4881409d859a027433342cd801a0a2430a80351a3608a468f874918fe0b323a4c5a326de4cd40ee42cd859a093c14c874911da34c268dc00d053a0a6430a8d1b0d3234c423f92691fb623b432a817b097e1ac436385910e1231ca68dc289013a00d46918d1b268a4dba881c42d0e12440c2bf81b708e20d940f481f903f60c1401685f3017a172c35f84950c2611a23a4c17f02f61d247bc86ab0d6e1bec2df85f0a177055c09f8e72a167312c2268cf2a10f02447c5c13f18a13da61b19044959b091434c82e28d373ce40278cd5263611fc7ed91e3196a3f5414c86bb07e1027604e8797001a185479c847f23c6016c7ea82a11f161a6ca048acd27f2335c66c847f219a09043368f6897d71cf48b6482b84d22faa04ec82b0a220034831809d192700348438d3126360944649934ca10f32ac6968d3ca0c7418c69891351e6d418e9348cab1a6d20ae006882b263640066968d30905700346998d3d0cfa20aa699c00d009e32ac1288c9300d6004c7158f3502724f34738482b8f2e20ac69b8d311a7a17fc23f88ed23c6016c7ea81750512170c9998d10905749a44158d329c4743540da80a2905715ec7bf88bd030213f424191b100ae13042ae829d259d18662ff912485a7388c310409d88ea1862006c2d3001a0274333c66710553da61918325064e335c66c93ed008e421a04ec00d013a0b4c415868f048a3da402091e920da32f466090b29ed3091434780351a62347c2e68f6910fe18042fa85f90036003c2cd911d03fe09a4048873d0c3e22e47ef84350932036495e4bcf84d20b6a006c00d27f23b5c5e782291a723ce402a907d006a38cc9608887105a4d525e7c09d1e7211f469c80551faa175437f907d00de01ac082810d0026335c71993ed067a04e485d8e76801b0274347800d16ef47a40388f9f04a241b4082810d197a330419e906b2002426a006c09d0242168c01a80731a6221fc68f800f0092072404188070ffe200c416800d1fbe464c24c80ad257904864908d18813b02740908d3d1056503479e4121813a0484415d38f1a71199e69f940d1e7d048604e85ff006a04849bc941882434df4685409d806a027476d85a31df2180469e8f59280243742098e372582221c2af882d0fee186c33d8666813b00d41698bcf013a17fc30a808102421a6ca108d391e722ddc30d8055050a22d445c907d08263ecc4158fdf0cce4a6c21a41218bfe0b4c09090630c3619f477d8d3f21a2437441f933b1c71418e01a88b511723ecc7ef90d1086a347c86e929a824317fc6fc941b0cfa418a04ec5ff00e6376476e8ec708f219f414a861b116a202c7d9889110be460c1318bef00120d9c0908ed5013a395c0ad91f2979f0b4c2d1843327f2508c68c809100e243741288e151d9e32b40098c7f19063b740a981391da6395c28190bb268204a41f887931daa06dc86487790ad63fcc5e75401a1ba5002a11c5a327f2346486e81511c29508633e8f5a96ef185408c82d30d364fe45bb94091eb5507e2df85f6a837342c96090dd1b8d506668f8eeb281b0914951540b80aa10fa30cc73b0bfe01cc2b384ef263a112c45a84330c31502633e8f5898173034605833ca163452425d8440a0df41bc85846198bfe19f430c54078e7a1882a00c09102a238da9f9c1511e6140d681a8e3ca7db02440a88e32a7c31bf433853df80aa) (ReplayFast.packedGroup 6 0x471617d91c5046151ee2f48fc0a4bb12a4059916100fe4d54a3c8fd1008241ac92e80cf02060cf49c181cd040a00b43758d12a4bb12a40598fd1226e1554253848d24b94d563559354a8f31b1c35984a6989b05046264bcda8f22f345df87a917b52f363d387bf179951e63dd87b90f422f0aa3bc0470612081a075c0e901d602926b2cda51aa204f46b2547590fa2afc56384cb156151ce3cc8aaaa8e30274565546f8c161662420c4fd118a210443a546d9f8a0f6c0524c63a8da318c6c2546da8da370c0a28e3ca8db05240a68d58a49f0104927436b8e360daaa35c04104060d4c9c1906b271951a6235875d246d433623f90cc94bb124c07880bc94b31b840d54a5394ba296415c8a52a8cf0f4c1e68730a8cb010c7b394638d661b1c17782f5094e0362a30c0050ef93eb601f8faca8bf12046a9545d84da09142d88200a56706ac2f942f380fa0bcc17a842d2565516e304846b23a145fe083917ea3030bcc17785b12301516605084f2a8af2454488838512310b6615882d8a8ab0194031802ca05709dc2d8902aa8a70a2c86f4a9587222c52546ca8d152a0e345554ffd871a47fa164c07b28a509ae13580451ff900de0e480370591514e01e90eca3470cac19782f105ea049c8d182eca8a309b447a4ffd848a3ff247ac24311e90e663b48398a89b11ac793544585421214304868b0ce543b617982f5085a43b2a21c42d05e60bd401f90eca8831b6498953d395322a3c1c28aa2a757045c06853598a060bb2967c0d306aa0362896c46b225a1d8c320529984d21da45fa45af8b5e30e232ac05b08fe10b403e865525324d6220dc699097612d42e585d1083506160c29121814234c20c2d3d3014234040c280a1233e150e0998d10830b02840a68d351a7211fc0508655096600d469b84750bfe15b42a181851a213276059837502592d463f987ef0e121e1c19e4591881a06aa20dc41b0af22d443648781259d0616504818508fe185432a8591097e19ec34c84a30b1214b439989288b2328240c292a905e206247ed823d00b611fc05086551faa12fc2e886b1094644849d58591193a0d5c06a45d7a12e14c22cac5950bad503e37686c88ad33d342b48f54a7a702849e4cd0f028a340298dc1311a214a5e0a28d0ea46b051c6aa5121a0ae0cf414e80aaa0e316bc91a504588b214c27dbcfb725193fae02192929ed30d549e44e0b831602aa6bec2691fd532d6235907099571d743204c9986ce456241cc369107108be1a6822e989344bc9b74c4586ce3a92608c2f9174d303e03c93d291c7181494b8c4891ab03b426148398392311240cc58917ad0b2617c81de849b09c447140a1814220e440c8f388143028412688d51c16094476b424d91aa0b246c640a1814200f4027806b04a2093479c418f8906063a3a4c03b0e91028605082c91aaa36ec96088871b521fdc8f1940f1b25028676682c9014209446dc40a39822303c19e40a19d9a0b246dc80a10d2a326414c80a300e1326634a804f0142335476682c900e245b460f83f091eb01047fe40a19d9a028416488191b71028676682c90142326414c8f691b7102861648ecd11ea2354027931b08e6116423f84831afa3cdc79c8d551b1a36f46c982511956181403c81c900d60a2405090b70262004c27781291ad523d6235804f263601f447a8483031e13f464c87910532005c7b484691e72182c2eb8fd491eb013c98d88f51932029414c8f691e7232d432a8fd501d2448247ac46b11aa3b34164804f2636116422d847f1e72094434a916d195601bc0358289053200bc82294430eba18fc2cd8d931aaa36346de8c49107e3f7c47a4cab84a21a54655806ea87f126c6ab50e180f2072430290e0a87b4a94037541f9b4e04d46c24f33827239aa714ce2902a63cca051c04f014606d41704dff9bfe04fc0ab8e04a5f7331497c8640a0c709c434b9062a2c70f5c1c050718ed24da27b4c2510d2a45b4027806b002e01bc40c931b00fa0294074943f022619547b4469b8a9612fa164c69b05923ce441c8e33028a3ada164c69b009e4c6c40c825100de511416482710d2a45b465582e30532103420a811301d20294476944085935114128806f10321a6c46a943d053a507c23f88ed0caa03a4089840d06c60d54164859122c61ac435684bf03161d9e1c083b08593094403788190d36507c47680e902265114206847f0caa50f414e828911aa1a6416488ed01d241c40cb853525f6512a3aac7550ecd512e70681391c9541c6074811306aa062c1db84bf0e661ac435f876b20e251340a28e34a0e33a3c75c90711d15507ea1e829911aa0944a0f9445009e01ac009806f10321a6c98d944b208a0d8c08980e9014a11640948c6ea8870d8c2c49442a8970a2416482cf1d5a512c79d8ead289a513e0998e70a89b4cb40898355076e1ccc0a28e1520e2385aa1ed445009e0944035801300de206434d8fc5014632ac2268459090603a434c858902260c8c2068197287a0b62a0fc6fb0dfe1aac35b941e8aeb15d47a2543d825a0e949b4943d28970514a24c14d1c5d511e5a38090a00b1ad4802544590321a6c72654439dca06ac3708528a87f03a434a811306b60d8c17185fb0c5218f423484910aa612fa655c04f195550f670681531d65388e0a98c3c9957028c17080e90d8b0d6c089469b801a)) (q (ReplayFast.packedGroup 6 0x1b8c3768c27254a10249548f670a5a06ec75485fb04a2045a678ca77071e299a65cce950121102660686ed184e4a9437186ab05de1024203920b1a7208f42fd4409984e4a940668c0d0dda1b8c35594d106aa0bbc65c840918be045a65ccf8924b24c5c65c82d1198f17ec75f4cb9810a539a62fc9691e59309e60686ab0dc60c3c1778355283e309c62f8407046a32e4a4e811499730bbc60686ab0dd21b8c376830f184e507c62f84071a3608d46a78cb92112331c16386411a0a00347144cc785ba07e4a7b4cb9a9a2303418786e3184e507c62f81b5024e101c0078cb898bf353c6314c27a9a20d54a0f8f691a9e06ec08780a1048652744ca8fd71d5130361aa8d1d198e0c5420f911d283e06ec08381b5080e032406694d126220bbca7d826d184e14b4755875109fe470c6069280984f3474a0f8315262e353ca7b8d1b19e2317c0a08c26a9f753ec663841f06aa347418a911d29a206d498b84070192033465cd41f29ee346c6788c5f028632e2a7dc3551a3a331c18a841f223a507c0dd840701920334988852d0eda4014a7bd0c71e71331e1aa8cc7022d507e12285fb0bf207eca7b4abf95962afc29f8a44998f0d5418a8cc729a24aa468e93111a9e507c75454f9a81610ec23e842aa83f0d54a7a8243283e17e4a7bd4e905b953d60d592f70fca14b2a0fc24322da0bbc0fd8f2d0bf610240d54ea99d52507c6b74ea99d5239b40a58e509d5304fc0998ea8a9e31bec37e87e8998f331ca7854f38b6217eaa78d4d124b20d5418a8d1d1a9e539a75fcebf1d5239b409b8f309d7f53c472881431d7d331e1aa8d1d198e090c08b4cc786aa53cc38086ff22da045ca058cc6a9e70d541778409062a3cb40ec54f1829e04d4740543788b241d28e5c64521e2472a4cac3d1286d255e4ab8994a9df14c42c554ed892e1cc436454eb8dfa0f4c68d54e9879e1bfc1118d1aa86f50dc0c954e787a2101ca72d3171abd361e6b881351b0d4096a7290251a96050c6ab502582764092a72c1511bfd538e18a86b10179537e3cc8f2ea86f50dc09354d7843e537aa68c355079a5344a6b8d1ca9c3146c28c89e6a9bf089499854d98a36146455854d1879a0deca6886ad0d6a0d5418a82ef084208d47968116a9a306d4a6c83cd29a242547e354d188b2117ca6854dd879a0deaa6dc0c9019a4c4499892c7123e4b242638922a9b30d541e6831529af1ab41bd54d59576145c56454d3a29e3312998c0cd2661533610c94cca96f1c6c4338ec906d60a341e4506180de43e483094b6a9a31144a6454cf8e163f0436e863ea57705948c340eb890a013c053806900d651b407592baa07707bc81d54cd842a00b28dfc59300591b3e36787048e4f1c9c3c64faf80fa12147d751478f0e0f6c2ae46d388a646fa0f0c6d322fa451c46d41db83c200140ed4ba58b26074a584cba5070a2f0250cc6010392187c50c826495fb2c1c57e86511611532e36186af094d3dbe0748e478a9e065a6e9ce471ba5179e2f3900a9dff192c7b744378e0600b421b80f70985272e4e5917c9d133cbc74483691dfd53267e3837b016614348ab54c786620c8c12a519b8a1242548ac818d254e466aa62c17d03064e0aa61c17513bd530650492a92667017499954bf87a2108a7bac2a51ee952f6247848d025946e6237827b237152ee38c8743245f48bc82d503b86a64be280fc2ef06a60cf25b8c3d10372066a5b5c6d3207645f257dc3f715ef407c8be4993932625e415b898695eb2bd45b58af70a7e2dd257acb7115ea14dc57d4b718a7214ec5b854b3864a0cdc08b4e25829a05147124bcb8eee2f2a898c46b226151061c694408ccf08e43334c6784e2319a932c26924c943367ed90cc9f4711e47d151e78af6479aa54c5ad296552061ae9480a2e702cc8b9436b878e0daa8c0c041230145fe01f917ea90b11bca4251558a0a4552a0cc69728314f9e0c193e698bb120462e537580a24dd2939c6e11f392fd61368bf4a35f0d348d7515b81ea52a2078c0f122b52d3623e8b4c914311d4450515780fe455a511c03b144542de03c90b6815b4e2c9394003800602b28bcc46322f152e6059917324b9479e27e91e6a15b43bc0bc8509089a42b48f954b780de43e489581ef01a146a602a91a8a96b015463c45af9fc651622d4c5a90b5d52ce0e785d328dd52c64ff82a6a95f19bc4ff9026a44717fc91154ad88b618fa8c3c479230d52ae07a812e80bb017405b843b01ea3f5a84bc4392452425aa54c54b212d43e600990f8a94f10cc53554a5820e06f2a51d11d01a15286334949f87ba1e3aa4ec013003601aaa3cc01d002a01aaa1fc4ef08ee01d48ca4be7a6aa51e49c14be5893e50fa5f0cbe517ce2f82a4dcbcb15b52f9e5f28be697972f2c5f08be529352f2e3d087a90f362f2a5f3c7b517cd2f963dd87a517c9526e3d08799178d2f963d88be4a9330cbc36384bea92f2d545bd879f16f94ac69588098a92b11bc8774c9d8a1a3272898c75d2261524e878852ea923120433c86730f061a8a883c28b220d4ce6284807f085a4ce2133cf8104cd523e13d9248a91b23cc16050178bfe19fc80b548b822228ba85ec57d217952262c59487884e2a8aa42c27b246f1d7c91b5483807a3e32751c46b1d4552063f185e90e1951fe1ae86df0fca06aa0ccc7b1033151f60dd835b2629) (q (ReplayFast.packedGroup 6 0x429c43746d78192033404f8339127224dc569802d056e361c54343c987921b5ca688a9d06aa102404f8331084206eca6884db15311b5e1e483550812027c19884210376108c3cb81b5152e146c36b838f0e32290447788e911e24074433881f14860c54376836d1586136c578930d16012b0e2048355013e0cc421081b514950db61e2836c9487067c05f8159023a290c5224a9786aa102404f8331084206ec5648bfb079121be7319317024e04ac561801308a2021a1e4d31115760d54204809f066210840dd93110a5a2ac41aa8409013e0cc42118797084206d4a6893110a320f2457f8bb3078a04741c7871920b639ac437931711e20c543658a40879314641aa8409013e0cc42118797084206d4a6893110d9a0f243cb85190d9a4c2c46d8893152e29061c7931287932bbc59183c5023a0e3c38c922f26250dbe22b92aa82cf19441e441618e320ba4379820f069a4c2c46c88671d92216c97691e102c2059c722828d06dd028e0dd93ae813f028c1e894d106aa29040dd809f262e044a04fca41081206ec21387df0fce027ca75931106aa32dc613807b1ac211842298cc70112003c00a8dfe998f4c4452084090376109c3ef8d61181a114c1aa94eb013e1f9c6138cc71fb24a926b0c35526221024a75809f148206ec21387e70fbe309c0518d631ae6463c6bb8d611ca535de237863e9ac70d54988840929d6027c52081bb084e1f9c3ef8c271ac635ce6b98045010935ce75592a49ac70d54988840929d6027c52081bb084e1f9c3ef8c27014635846b18cc786aa463c2048a410376109c3f387e503de331a6b1c61504fd358623690ef24a9309e6af8c0d181219d4613910b231e11ac3224c09889a4112520c0a307a2027ca75840929a24c44520842718124c5c6cd8d5f0a5a1b4c83c875d0fba19d4613c283184e02446b18d61026a04fc6bb4d619ac2052c7214d639af235cc7548d63029639126b9cd73029639526bcc135027e35e46c48ea98cfe0a345a14e8388aa11942954c27984e0242729ce830122053c0a18e529d07024476081351d05366e6cd94d101460f446048a411d513aae06680849d534c4429693171c77411c0484dc1861e032406682ef26624ff422f8461259253b26cdcc091ece102452084270fba1f64a6880a307a2302498b8355019a02148c7903b198d30268d28a4181460f44a7594d126220d545208315205a3da43588d651812049c09591f30026114404389770a7202446e081511c7535b623b910698133da46044d65a9b25352604ce2f244a39ca5f9c09102aa050c7014ac38122387c0a88d9a958304fc6cd4abf8122055c0a18d629483534420494eb013e028c19a83d108162b0488e8107262e4c4455f91b112da156c9648af5158629045f98c0920221afc390847b0981302655d8bfb89b62b5a5f9cbf3071e2a5c26d8a9c97e714647978e6b0f5e047454e4ac38ab6447454c8ac715962b0c2ae850720222b241c794de95874b24064931106aa11ec03094d315852bd622684510ab92afe98b8abf01222ba4902877110fa2a641c78ac8957f14e44bb86b10d7e1dbc55f8a9915622914564811d0a360e3c7354abf948214ec56c84db157929065208a4389b6292a29ccabf0a72293c29b8a4295d335b40484ac1a23a4c441aa82ef0a5a41e437492f914562ba40f481cf20aa3aac5604ae9a62241e4515852d01521ba47b3911d020e2bd4755828315831db435f897715d114e629c853b15812bd61aa93110a5a4be43748d650da60bbc232872309fe4154998876d2502166403085cb1a71028e1aa84090842346c3558315020e53440da93170376108ca7593110146041c5fd40a38d560c545f993d9027e050c0518c090e023d9c296875d05062bd2051cc251ece33b204fd4eb081253449888355079e53a49df84211a3606ec0da86ab062a4c5c75482a70552027c75f80a3240a13ca75fc52d0da61f743374ea986aa10241e78421036a39be15390d9055137fe1aa9331005a4a94020810e9b4f06d41e881969b0f0f3c1108d1a996f0d5406494e298b3495c2ac4995836a2652626c05f08fa4e9a611cd6f1b4e050c6e14c1d839a080a051c0a3183a313465b4c1d82ae04fc62c40a386720cd461180a3028630726b2c44f08be14aa613ce6f1b0d2abe8128aaf1bfe054c7994aafa04a3592492c0c902251026204931108aa119403f807b123a2abc29589250a2e39cc048813f1b692abe204931108aa2abc232807f00f60d540dd90291d5214c497c8bf9283d2abe16a890888135344988835508120b546138d1d01222abc0ec81bb083e447453a84e514dd2abe16b82d521123a7c02a948119e229d43ee90130d7e495c26f84d3155d38a63f188d098bf04fc0ab8e80984f102416a94d105de1aac3768c271c5203340428ebf29ce317a75fc09108121aac37186ed184e38a406682d5010a032435686b105ae53441aa82ef29ce346c75f8d5f1a7206ec0da841f0d1e17dc2e8878f24ae156c57a8d6c9d7f4c5c09681b5286e2652714c2d705aa0d549528e9f21120452682ce271b4e054c7984c278dda102416b82d506aa309c9528f691d3e06ec844810e984f1bb498886e30dd21abc20482d729a20d5406692a91ece14b40dd87e724b20cc4754868f0bee176c6568116981b114ca044409a9a24c441aa8c0d0dd2) (ReplayFast.packedGroup 6 0xf3c5318a7714ce29d451c8a7914a21b343cc8160832f0f440cb8192903f00941d4886f037623c403286bd148630246068355022616243e987e7080a1f9440f86ff0be1207e012830d019203341cd83a906aa0bbc52b91a911aa53b22cbc59714c60f0c53346d788662cfa032c86f03760d5449280648a8f0f445b88197814210a2032c355004a0ea443781bb11e21af40cb8701259251f418480cd103e4b6c1d38a4300ca151c36b88d500aa51e401646d7906a06ec28883830af210a435183b9079e165e5318a7314ee29d453c86510d9a1e6c573454786aa00941d4886f037623c435e81970e0251f4066839b061a20d45218c0d05de1054200858914ae151c39886c922aa3ce20cbccd910de06ec0cb83d314860d543e9842905de25a41aa86d6832f009443781bb06aa065c1868112832f00941d4886f037623c435e8a431812303403283a707360d54177893b032e0c5c06692a918f653d42cb80551dae3d042d18a708b2f10c40168597088236bc76b8a7b1d0e04cc7624a7b8b462d7c5bc84cb16d929862b0858894af10c41778d1b20d60744016481fa99a346c20082568d7b115452b41978d7a10c43618041015a207c0cb8a5788ca14c2521c86f03b306ec0ec493ba0aa53b2437c025075214b493e8025075214b457583a7008221bc48ec237183921be01283a907360bbca75886f036a100c1f88417267a10269ec840890df00941d488f10a59207e2278455032f0104031913880cb00941d3839b07520bbc03294eb103e21bc0cb88f10c45065e01283a7103e290c48e893b032d290e01e931892770bbc1aa802507520e6c1d3806529d6207c437928719a21904096812b00360f446158557033602842148fc50d120aa20cbc02507520e9c03294eb123a0bbc1aa8cd1250e0e6c40f886f032e24ea4b6c30903a64cc20cbc3d11856155c0cb493b85de00941d4839b074e0194a75881f10de0e0c48e896d0c8238a430a82151276290c68d840510f9290e3808539184a33b40a08c5a927724ec52283c5153125b6320861506aa1a54349842907720f4410a911d10fa24ee5228ac9158e2a64565811d0d9a1e64a5d491d85de00941d4839b074e0194a75881f10de19043f3858a835f403c0d78d6f029a3942478c355019e044a0d7c1af201d23be0208e9f00d521be94381bb036a100c1f8841702560854204481f80ca53ac01283a9074e4a1c1cd81d9037606d420184170256085468d84098df61c0429c8c5b19ee21bc40f4065804a0e9c1aa80650826102418481cd25ea043a3b9c33920e910265758025074e188c1d4864100ca463434a8413082a4a1c1cd8c6322b2162c6b2900e8433512470641af826e05046c24065804a0ea41d38355035e01942048623043108e602c82388433190419882191aca3502204d27d00cb019401283a708122bac0e680410405102601283a9074e19040d78e29231a0d5419882190736188c20486890c1210a432381b5020e11440958773103e21bc6b28dc502723902437c86f023a2a7c3d78a9890df29143d78a4c903f2a7408e8a4a8ee735947404409804a0ea41d38355066201940d7840906721b5e1778f2d022508e619883390471102693f8640847301f410e8fc4835f0d54198806506720bbc0d79213004a0e9c1d48cd10472017c2e88fd4847300941d483a70c8233441aa83310d2610a40da8065035e307457586230d0e086411c80c9223a17dc10f8225258e21f410a878f0e521afc62c423986aa0452052c059014908566688af5241215720d7c355019a06bc0208114835f00941d483a706aa0cc43208693085206d406686870432019457583170c461ac435686e30f1e17dc2e892570ab651d2032c355035e01940668114835f0d540d78aeb019e08520d7c02507520e9c32082d7263208a433d83e30c4606bc204823f1e3208e46e14409804a0ea41d38641035e188c98c82d707c608a433d8d291a0608e601a9009010508660dd87e7085106be01283a9074e190416b833106aa06bc21487e71ac906be01283a90376359204fc455089e5332012c40906aa027c1988421037606bc01292a5042b08dc08a4025a622085410c80cd019208e4012802d258e24cc26d891c804b0094a6d4239a5b208e496d41af86aa102404f8331084206d40dd842329a24c4417781af0dd24be481687c7039a033406493170dae02443b9881f0a7223c4964805f11dd207e7328143027e3c5c7b38d9c8ee7024498b8af51fb24d2c55f8ac110dd1b5e1988421036a4c5c0e684230fba1f643e381bb06721b5c40f88ef22920894478893b0ab62bd4260934b0d7e1dcca798f38927717e47a748f18a6a235429c48efa58e00b403d896d12763a0c480853b15d1207e498890f056e241a36bc331067208844f292c7043a247c1e4c4db126906be1aa8409013e0cc421081b50376108ca6893110a5a0f2437192d9087a1f8c18a93170dae06bc4778d65103d23be0e68331067208844f28dc0903f207c1c78e6b023a28ec51b82b71491207e52b8a9b056e29ea0d7c3550812027c1988421039a06ec988852d0672534404881af071e37046c382250ce235945508a9b14f6194478d46d786aa102404f8331084253440da81bb262214b454f86d729aa207a36bc3550812027c19883c90dc60c5496c81cd08461f8c36b8a60903f)))) (q (q (ReplayFast.packedGroup 6 0x211a202c79705de105c3e887e718da29541788a5f0db20d148be8b6b11b6224c2028b2b164a1c5c28c8744880b0524a2043c781221e5c17882ef080a102420b87d10fba31b459e8b29163a2ce438d83c7068a45f45b588d90262373a204c40501221e5c17882ef162e2c845998b310ec21f0c1a2917d19962cd45b588d9027a1c6c1e38dce880b1f8c3ea8b32872f0b3c1cb82f105de3fdc17882ef0fba2ca41c58b1c872f0bc41778397071e2c52200c2cf0d26335a1a6c2f105de0e241c98b14859f0764360832d06560c843c7869f19c2327c67482a9191a0a341a68b0b18fe09dc21182cf01210d360ec867b065a0cac14692b705522c2c5898fb30c6a211c588879f05790b3e1f58b0e84773e544d8928484731e9449a41d983b2335a112c32d06560c841978c0a83b30764600421f985e0a2c64641d9a3d232f20d7ca93070a2a7a044c551204d01965638ac90f322b2a012c02500ca022436b83a724fa087a0d3cd2919fa054c6864065804a019404481a7082e041c1aa900303fa4b8c20181b507360ea4177806b293a014c835812729d610220d3c02506aa4c140d3411b886211842de85bf0d26046a0d3caeb11a9033601a88890869027e3988d12811301943768025074e0ea41aa82ef037623c4044809f03ea4b8c06680c9034e06bc11281d900c608e4a7784550476113c01684290b263e7c2dc423b866a23bc5d2802c84730cc411d8428844b06bc032809f25c6032406681f50dda0094232845f299a16fc35b85931a36515420094c6835f00941d483a7037623c41aa80650112027c0fa81a7022e162a0d3c2d70bd610a41988256832f14248ac41618d4216c434f411b889e19142df4117981a321a087c3cf059e10a204fc1bb11e21b5c01283a70752027c5bf84df16cd027e36b8025074e29d426f8089037623c436b8025074e0e6c1c18355161a2d945a7834d0e32027c5b48799021e144408b836d19362bcc09b8141027a0f446c58e131fd610a208bc86911ee397c29a8584813f06ec478802507360e9c5a782e90dae2d94379808907060d54a758835013e082c5ae8af3078a0db407187f4821f06ec478802507360e9c5a787190dae2d94366808907060d5452088e910ce0db4089811715e603242a38197233e265204fc3d30376153c2a383fb1b4e32740874089837623c436b8025074e0e6c3cb87d30b2e0894044851b013e046c37f8b0d16d22d945a78b61235e0f1c32692f311b1046e04f85970112146c11287d3004a10143cb81bb11e21b5c1d3839b0706346c1058b0d16d22d945a791af069a1c5c36683c711b2238446d8ec9106e224c3bd82330cfe1d0a04fc1bb06aa045c1aa8025080a0bbc7bc85970112146c0dd88f1156a00941d38f6500ca4b8c06480cd06aa101417785970112089428887d30f2e06ec47886d707360e0c04f9049047206ba04fcf650a361c0404f8abd02362ec42698bb282370f1c3268c9b2186478204fc1370282304a044c025075206ec4788089074e2d9a044c02507520e6c04486d709be2ee2044c7d3011200941d483a71705022611285970fa61f9c01284050f2e06ec03283a707060f1c38d811b11b219443bd88f710d2326c09b8141027a05844928d1b034e4b8c10b80cd019219c404f80891b11249637686b7186a304c184896c834f00941d483a70fce1f4c2028415034e06ec1aa83390226045c0128309019203343e987e7080a06ec47880650dda0e9c1d4835505de295c477896d124a19c46c441618fa61f9c0128405082a06ec1aa82ef0dfe3de40b046518dae00941d486510c9a290c4f28b9729d22f7a521c02507520d5456782ef29d23de4588411b90ce3b2408d42258b2e1f9c01281bb11e20e9c1d48b630a362dea0b0cd1b044a0584089411b804a0ea41c183c70e360db464d8e5f0ef6046c29a8da715fa2c1ca74864d16092796368930a8b2f06ec1aa8113004a032406687d30fce06ec47886d7074e0e6c1d4838306aa24242cb890b14ea29ac49284cb0e0229b2477d2c911dd264e37685be92db46e42df493b87a60fea492c3cf1b0e0872477c431089e472c2df481f87a61f342144817902e23bc6b58d570262360235cc7291f55019640f927d004a0e9c40f8aeb019e1bbc032835505de2474089840307e21ae4255491d8082247211cd31722b2265482b845908be08e2477c8ef1d223532477c149026e352a40fc025074e207a46ac025074e1b5c53a84df14d521be12188ee903f529c53846d78dc61bec012835505de4b6c0d58417080a044c08b8d1b047e3cb235ec6bd1726145c5c746bd8a3614645c5421f94de29d426d8a6a834f069c4f2899282c3009418680c9019a0e9c1cd83a905de1bfca748d1b043e05841dc87311a26535c4c981a68773119c950416188ca117c0164065804a0d54177886f037623c403283b9061a53d40b087e7080a17ec7bc85f082c321bc0dd816109fa16222fbc6d716810ee643781bb2349058643781bb004a0e6c1aa816122b2044a0b0c025075221bc0dd88f10a62113c35e8a4318120d5440f8579022603340648309032e058403194cd28aa53ac530896d22e21b0c8d34161804a0ea443781bb11e2302440f8355148615e40cb89a302264474298844f00ca1af40b084011a36535c2fb4161a23a0ea41d381bb07360d5421483b907a6) (q (ReplayFast.packedGroup 6 0x2a7454b4b0f916a22447d14b0d952a3eba567c531181a117c5674b0b8b36126c0664b078ebe0c2413b928a960b085c3a14b0184ee190208bc769022d2bce13b8c48958723d46064117990e23d408b4a5f8a0214c2299c1390a663442447cbd317aa1ec45de45418afe4b9a299c139160239840a8809118aa314457981451c9600c42a08e7d0afe223c4b78e791586020c2798e75100e373452f88c9089a39c48f489671cf6170c33f85ff08f214ca4b7d1310d2625ba447ccef082e1d842bf888f226214045828b070fda1b8496d871107620c8c1c04b07a26214046038cef082e1d842bf91cd220207041d883b304ee2baa582c6891609223e20b87610afe3154628888f160e1fb43c18785038a070c086913324852c1e67784170afe1b842dd81c4960b15fc86d81c4911f105c3b0857f0d3a1fcc3f790db25b607041d883df2045150609c8b0102a2024457981451c96150473b8031180e39e404188031fbe15ec3cb80bf160e21c4296844d09320334960859b1ce2395c02a91e90876092c34f86510bf5150609c8b011cee39842a086811609150609c8e771602398473a80bf0a824f1c73891e927e115062b584771a5e201c3ff8e711192223c8f48e7b05221502561ce61006239e42798ac31b992c1e73080310e661da473c8683125217fc582ce7123d239ea580c1510122051409c8e4b001a39e4a118e7695ff2b2456387b115452bf633187ec95ef105c85e496fa0e225ba2a3c4990a8d2bce0a981391ce52bc64618bee95df17fc42f4acf952a18fa561cd6d1cb510e638086ff08712b0623b8098957f328c8664abd8d16475255ac6bf0d5a1cbc8524aa18ebe1a4c3204a9f864e0c8c0cd46278c4e18e42344a9d953a2d643cc8b56953b1e943cf8b7e952f2e0c5ad87b117012a5627f846508b216a2549c35106b2081253dca7b0c892a2613b9476868b0d145b54a858e961d5c6894a7b8ea61d946894a718dd20c5250ec721143929b6198832304b5154e2a99270845f083c15b822e9047084c32988a482df0f1482d816f104621b2535c3d10335299e1f582c08a831de45f7865b0892170c2a084b32815298627784750895297e27e92e694af1a3c128906d047d29567cb88b5117e202c4048fa70002020a521c503141245cc0cd4a4182ea44548b293168aa344540ba8459219d143e24885510a1d28ae3e6878e93cb1c641b6499586b2085c12a4981892611024bdd0c70b29249605a892492db12d42204925808e0c2425180d891ef486c0cd48f588c644fc8af48f180f600f421b48ef88ee0a443bc865a91b7017c2ea8fd491ab0a3447148bb89de0e5428e4889a36a22ea434d24102251fd6304868b18ad1f96a3080828fa31d4c36447c38c12160c2c5852589021a246a9401d8542199c242868f048a39fc05482e1001e007469145218a4a14823e0c7c123a51c361ae870c8efb0d743f28a588e8b0f4c813474387b64dea17dc6d907260bea379c6e121211b5e3e383a9084504261778025074e0cdc19d92a502123052360c6e325b91aee3718357062d03de07b92328d6f0ea43ec84228ce3490401246518dc23fea17fc6db03ae0bfc118461b8916469a2dcc727206619122cbc03d0b270944656458584f61da4a49423f847e014c0289104847f01a4035823f07e1151e2cd80cc8957148c25343878bfe11e444a42bd9802098e64f8263057a02841c34409852a00cc47342bd99c232f48f48cd683b30af40ec80a118010896241857b030228aa0ecc22503b2101660f8263859232f20eccc2f044a076415e867b191a0a541318c7f21a20e5e3fb836b900e473a131c60528a2090c47a8cdb072e09a42cd80910c3622d47d9826306d2055c6289359199508960ec8c2f044a09ae1b58c1e844b076415e867b044a1a541358c2f19b631fc2ff85a30c3622d47d990d1191907660ec8ce088032a0454287a315110fe61408a6287df08448e243c7852211e495842bd83b20af41fc83c707dd0fe62f286ba87df327c0ec8ce1057a08a433d8c2f052211e495882bf000221246008cbd13c20b240418c1e878f310c65e439780824e2a15ecc0103b20af464f8cd7078e30bc1958ce1072e0cb41548c8d051a0fbca2c43c783b20af464f8cd719c20e5c196832b011e0a4423c82af07de336c2ff8039078e32f21f7c1d919c2460463f8c8d03921df441f8fdf093e02fc35986c705de0fbc0eb84ad17090fbe01c8434878f0b2460f88e719190e5e0ec8c3d1802338401f8cbd05920bcc1c3cc1f185e0dae8818c8c869b0bbc17a8fac859f0bc4177841707610af664f82cf0f2e076433d82f105de33842008cdb0bfe0af41f1834d06d6067c1c38091205e0ec466587c30faa187445a8397067e0f1c5958b2715ee477a1e3c33f07760fe443d8877203a3b248be898116764c7472f439785e20bbc4bd8b1516362c7c98e834b23be414472f438785e20bbc1c38a9486d70af463683e901220fbc1f182cf0f2e0bc417783b10ec21f6c3ea8ccb0ae62c6459b814916d50d3615e83e305e20bbc399834d0762024215ec2cf05e20bbc1cb8091078e1ccc15e87e307610af61e3809103b233843cb867b0d661b1c17882ef080a2c5c5908b310e320d148be8b6b11b2236c05f88932882144415e8b350f9e2cbc7bd84ab16590af67648867296e0dac72f82bd186e) (ReplayFast.packedGroup 6 0xa41ca80c5017e03fc4ec8c0b184a33b406780d112b244dc069830d035a27041dd80e312e60f7c2a791db01b9038e217811d02b2144425340cf96fe03fc6058c2519da0f8c4ec80bf072a1ec421683d912e6068c18f83bf019e2fdc4da83ef13f20b9c19f82fd13821be4071884f10a21cac1ff885b104221e4a50853502e20fd41478998863f068c05f8395002e00a406c89ef061a146c4e083bb023a056207fc017005203fc379911d01b103fe00b8029294503764c180dd0dee2dfc6058c2519da0f8c4ec80bf072a1ec4218842f0a22129469589c105d20eec1f780cf12b20d240d68159023a25cc60e915b0cd227e44cc80e104260c7c3fc80fe87df02fc1ca8017005226d4068833f05fa213c43389e512e60f661ef81b71edd037637b8b7f184a302c1f189d90f6210bc2538fd10dde4774a5089b513f22664173833f05fa0ef4109884f10b6038c4b983df264503165bf87b108be113c21680c5095e16345bf87b1095203741ec89b481bb2dfc6058c2519da0f8c4ec83950f6210c4217842d05ce0cfc17e884f0b4e25245fb89f9095a1be435686eb2942283c4cc83bd07de25f47fc835f13060374109885a8b4f0e5419f82fd10ae1fe45bf87b11816309421781ad095a47744fc80e101fd163629888e913dd12be06284af0e8e447467b84a9072a2dfc3da89b30bc617bc2f48a0d0e761ce428d89af13d625fc4f4833f05fa16340eb85a710a928362278017010e355a4d9c42d13da23a628d8e2c914b283421989ec8e8f12bc0628cf7072a2dfc00b8e3d1c4e356439d8f8d1ead12be0628cf7095210b425794e10a3605044f98ced1c0112be67b842d1c590316062911d16fe1ec41ec84af093e27ba257c42f0dde12ba1ecc45f089e10bc5c040c5872a2dfc3d883e308be113c218842f085a0314288852f0a6233dc4ec8c25136a33b4173833f0db203044a48bf713f212b437c86ad0dd652845078999077a0fbc4be8ff906be260c10980dd10b6219442788e911660bec2d18747114a1c6432583d91381037606e80e3022606dc4b943ef877a1be419f82e703ae083c15a82fb109e214442d887901ba038c1fa8973033e0f7c72340c5872a2dfc3da80c5095226cc59190911f921b2c36f92ff0bc6127c4f489af12fe27ac19f81d707dd03163d889b5018a12a44f74b23964626bc060894a936727b406289b299fb036437980d099ef117c227842f0a6231fe37084ac8f6f1edc50f87bf140d1ede3da87b71401226663f8898861b10c4217837d061a34aa676c45f005204b461b8128984b30943d887a514592e065c0853099d31bf438f81d91a25331e3738cab885e129a64dd34107fd1db64f980c5136d0e8e374872507461db2646c4310dbe17a42db4a1b8f7e1ef450d4c7f98fe282c3d28a0498ff1ef43d58a2893ef13244fb4bfb885e10b45fd4c6388621b7c2df4c5b886216dc2df85ed217d30d6379911d0dc230d262cc02b002e0d749a24c49879e4cea0d0c11d0342392a61bc54f07fd30d606884ac9817302c51287bd140d309e4f684ab8dce12aa612ca290f3e289260ecb7f18161ec43cf924b1451304e230844f0bde17b431f4c0b8f621edc502494992b21ec44a44c09864a3f725fdc54909792f7e37e871f1a250bee19f82fa934b1e6449a4999934a26624bec97d13092856218802b002e47ec4e8c6df0b79260e4e88a1692fb25f43d8898293a328543d889d09773118422f835d28ce10924ecc9d9143e286c3d889d4974b2e944984bb397661ea43da8a2c976728843cf8a1e97631ea449e49d9976227743d689d897631eec3da8a24974b24d43d68938972f10bc216893509d2133c47f925712452e4e0158017003e00a49634b8f8436176a5c5c92d0c9a24f24ddd1031ddd0c663778318935b26b41c689ba92c71bfc19a83390dfa258a5c2c44f002e021a5c1c913070a245a53dc461089e09c453d4b818dde12b25bfc42d1e7d2dee2168f3896f3279c4f78b71885e10b427484cf1296495c4f143c987924b1a400c0351001089e081822683f307a40fc802c96db0c9c8264b6b80fe140ca264b698af64a225b3c17923e52d9606a93e901a12d86023830904ee3eda17ac2f501764a0258dc325062a399a4cacb1b132a052c0a781471aad2d7e9cd8db896bb054c7194b598a0e4a025abc49f1c5d2d3e0208b418b6234e259eca7314a20adc5314b3b885643f41024b39886246fa59bc47709de43a21e3c67f078e0a440008fba960b0d7c5824b3586b20b5c82c4b3387c619ec15d8a52963738244ca8d4d02aa36024d3c323064a0c841948327242126964d387b1134926564ca8e25163636924cace091af5227e03f805127191d0e1ad83cf0e860cf4076856085970b2c4ca47e38fc6413a34dc0f50d35151644f8544822b0d7c920945502292cc61d6903a965f00fc830486d86b20b4421143a786a20e9c210481d86c219020acd2f102b220744364b2da2921102595c02100220342594ce050a6635aa0b7c11d02dd2c9e1a182fc964b146c7024b23818a030c4a246db8db6075c8e24b2186a20e9c21141018202009258fd04b25f92c7633782230ce92c6e0a4814f1aa12c661de820f068e3ba258bc6090d0e19ba58ac4a3094a3c0a589c3eb27312c463498caa953b0a2c8838601000a00047da8f812509077601d81dc952f))) (q (ReplayFast.packedGroup 6 0x30c49882b9013e12bc22f844f0056005c00f80290fe64b1c07086e1125a14a448f864f0a2a3c6a25ec90f1236030c49882b9013e115c2578461097a1fcc269c0e10ce624b43278f12897b027c217842d0f9612f449a84d31245137614a8ee0899f0c9c19b825a871f2de41c784e309ba28121c7c953071e25620d8c4cf036227d427489f8899f254c4ac84cf129d134622f842f08ae10b425e84c101ea1572223c42f085a03d426241b189ae134450240c381862dea062c02b002e007c014891b258e06c447f40c38bde031406187e7033300ac00b801f00521462062c0c50d1a12bc00f845703323f14a36883a8333246c0cc80c50d1a1a4c3cb85eb0bde10c42168ff9095e00ac00b801f005224e449689351256111c1a5870511b222ac155890f104624f43e78519972e4b1a275c5a31e2106662f7890b03de246c49c891303aa066449a43ef88c2113c21883ef0dbe07cc32285b6895f03fc2578251019d136e498809f0f2e10c4216892b0be2185c2ed864b0d0912be07f842d0862402c49c809f095e136c162890a89b724b4498846108ae243c339864f1eb112be34c8b7a888f10c436586d50d9a16fc507443381d229aa17fc34105fd0fd61c9838913550fbe21889d087b3118c387434d869a41ba0d5c32f03550a3e1e9828e871f136c5b842278162089a1b7c27b0c450d5e1e986d686930d5c35b43478dfa1ae21a1c46f264d0cfe02a94f882e30f8c0b8431f8b56447a17ec38f13c90ba60738cb685cf010c85042a38546199a16bc4910aa50b5623e88da813f1ccc04f42d185de51aa163d36d16a10a1627f8c32835b01e49ea41ab864e42c20c2c45322f105c65e58be082df15e44204159833e0612087d451088d0386218842d0bcd030e49c809f813e030c5d28b7e8187027c06280c301c2117c2178457085a03fc1ac82d7166a2db42148a2907a24f7426284d313f903fe00b801f085a01ac698409f835a027c06ec0dd01c5027e0d680c506ba1bec06180e1013e2ee4212832b07a6344c36f8158813f027c0d680c501c203fca3f815881ff030c062835d103e1bec15982bd14f603fc0d6810f058e038c36f911d18b5043e37d82b3057a29ec16e826918c6038a07fc1ad01fd027e5bf802b002e007c01482d1018a0d74087816f01ba076437d80c501860384230845f02b226dc37082e7013d05be06280c320b20b54485410f818a0d7406180dd01c2043c24c843302e20562087c0c506ba030c06e80e1021e1bcc0ac905905aa263a087c0c506ba030c070816f021e257482c82d5128505be06e835d0dc20bf44f4410f818a0d74061810f01ba076437d80e10e1a1f8c68985e317720e0c483816f142605c682c82d5132105be1a186db041e08444cf40df82d6392a061c0c502de117c227835d02e206b4298828501be06ac06140df81c224f2061c403070600a40d681bb08be06e4094835d0df6007c5fd80f9067a082c8118917223a00a400b80d308be04a406f8965128a26bc08e80c31649037e1748029002e034c227808708be04a4591833f0a36252c4b589e30686037c59383c5063d0cfe594811d12050c7e37c8f92850b00a400b81bb01a6113c043845f037204a4557417182de03840b8832b07a60f341478403138e1b8c4db838d012106ae35981aa82e30a140b7835d0846005c0148171164233f45c28029073a117c096831f172610b428c8e2d0a6636d218fc45f089e14ba0b8c0e102de05c488e83b482e300a44cb8c9b02e10b4649887b3258d0a165c28b7f01c20cfc1a3840702de0d74142864914550a1619f816f08c2113c22b842d063e0b1c33985df0c7e05bc18f82d108263164142434794421ecc505431f8826038418f433f8826038416a831f863e3f3c4cb431f81220e3c4c540c5818a246a0b7c0c512362dfc49a87af01c200ac00b801f00524b1c0cf845f005206e40dd8129120624f447f816f02e2245a0b7c0df07a62dfc3d6893105d21c641c783c506da05bc4358535248e4eb48ed8669125a084e109890e861b0f341a8839b084505c61e9902281c305c407089a516fd0b9e1a883cd07361092147c46108be0cd41e6809e81c30a3c4f8817101c22892147c17109be28920b8cb7f05ce05c418681ad063e0cfca3f828e867f2dfc0b8830d035a1e6c173947f11490c7e4f8879b13d90c36186879b0f3a2802186ca1f0f4e281a0b8c0dd02e22844173835d086629644f8417181ba0c340d689e902e24b244fb417181ba06b40b8430d96fe1e74173835d08660c3452c89e6861b0b9c1ae87770056005c21681ad223a26bc18681bb1f92043c97f93450bc60dbc4cd897f13d6194c0eb8ed0861b06b41ae89af05fb00ac00b801f085a4bfc9a2897f00da075c68b42e7818a2dfc4ee879b035a27544e480dd139d03165bf80c50eee1e7c6128bb3035a03744f8828f88662842070c42d09d60a3c4ad40c581c2031451284eb09a6256c96489fa851f2fdc26989fa81c303145168b7f086210bc216828f06c21b7c2ef80dd130a34ac50b87b7143e0d1c15d8211138a1bdc5fd909105d20eec4fd895b01c23ba2147c0c5142206b421989f0835b005c217802918690566509843313e5037606e815882e327a4270895482b30d842f48a1481ff0d84071c91f086624aa06ec6311919033e2168d30818b2dfc3d883e3002e) (q (ReplayFast.packedGroup 6 0x24f4061801f0b86086c00b809f0f8a1f6c3cb83c1018a242c070871b1262244c5c5828e818b030c3cb80c51226272c10d83c10186007c2e18017013e1f143ed879712622e2c48b877b22fa1a9c46c88ab121617148898212818b086c1e080c30f2e244c1a5838515f5030e00b809f0fae24d200fc017013e1f5c49a801f013e005c3ed8930803f24b437f801f0186086c00b809f0f8a1e5c218842f127a244c48383c122fa47b44708b83106e242c178872522261b2448786e501fe08ba061c01f01861bfc00b809f0f8a1f6c2308431085e115c1de8675057a1d3c485821b013e444c5c180908187086c00b809f0f8a1f6c3cb81090186242c1de80e1127a244c32583bb052500a60618b311215007e00b809f0f8a086c37f86e9086210bc17786c90e4a031438a8797085a007c46c8ec9127a059c3bd8eff121d007e04f86ff0dd210c421782ef0d921d3410d834b0f2e1c143688fd1123d005e084891b002e027c22f844f0a561b9c0148b7f0ec2007c48983910121007e04f80170e9a1d643b08431085e0bbc364870106521bec53881b108be113c8104017802e113c043801e819f033c49540e1813e245c49891130572243a062c3c10776271a014c11b124d007e04f801f00521b9c36e838e805300a4084801f018a0714636809f08be115c5ef8927127a0664070898918e90666218842f0e9e09643644029924e2dfc084801f038a031404f80170052086c3de82fb01a60fd43d58109033231b404f81d717be0d244f9876d03c10d26230844f086210bc22b82ef0d821b246d5881685f72dfc04f86e70235086e084891a83c3145c70741d78212027c50d8ce91131066637d86fd1131046e084891b013e1efc3d58931005733a449e401f813e00ac00b801f00524b1c9648cc71246131c48f41098212075c04f891f04360784988835106ae23fc08d8349084624d43ef84d709a2248a08dc109013e07841a88357127a40b410d81d7123e4c4408d844f002e021c22f842f08ae10b419983d122e64f740df8903098a148c0cc892283c3086c04f81d7123e1b9c00b802b003e00a44898cab0a464b1c0f082fb079a245c1c5809085f7086c04f81d7123e1b9c0848b7f08460c841ae8bdf126a1e8c49e421b85f6027a08dc09f03ae247c3738109089e005c04382fb0235078604f80170056007c01481e0823710c4217842704b2086c36483210235086e1948335084104262278017010e075c04f846108be10c4015842f003e115c01482b304361f743e387df083e105415e891f258e24f449886e701c2096436486ff24562624084425988be00a4392874d025a357a10dc2b3013e0af410d86e717be24f41e4809f16fe1e8c12c43c98792249a1f7c09f085e12aa1e4c09f085e12ac10d434f885e309a10dc91f03af027c218802b002e10bc00f802904362dfc0eb86fd0e3e0f4c1e492c707de24c41a787b90d920fd636e893487df027c38f86fd086210bc0ec86c90dba2e5a1e4c09f03ae3fa449183d304361c7c37e8431085e0d3c36486dd099624d21a7c09f06420af4159842305f70eac48541d784362dfc04f893d03ae24c43d08259a5ee24d20ebc499043603740eb421b813e00ac00b801f00521f7c3ec83c882132e2c67a40e1821203820f0c7df0fb214620ebc4df1269046e1958420821314d429b84471245033e0fd80ce81ff241c48981d71255038629d89028187241c49882bb1235027e07f80c31272027c070890b03e60d3a070c09f0c2a12bc07040cf8862264a04fc3ef095e24e40618461089e0bec31f821b0212078408d809f0fd60f7432284d3019e005c217801f10761dfc81e8f9904b1078617782f103c202421f7c11b018624e404f810908c2113c17d863f04361fac1ee84d30f2e12bc1c1883b0efe0fd41d882f107de24d448988ff01820d121fac431085e0bbca0742fb921612bc067844f002e021c14041e187ea26b2084c11b042e12bc067835904ae0b2c1e78939013e1e5c0618461089e005c00f80e10c8a304c49a80690212244c17d8383073a078438c891685f72e1413e40e1970a0a0448540cf819e07cc48540cf9272027c08d80c3086210b406782fb01c23dc43f544d38df61bf43f542fb83aa246c495892d0daa3dac45487fb05f6244c0f7890a819f1184061844f0c7e046c10b84af019e13cc9b240cf823624e410b80c3086210b426980cf0bb1134e04f84610056005c00f8457005219bc3e687d30a310fbe10b8461003e115c737883b24562c12067c24b019d0d3e495861712610a4e38d828f8ffa45f20ccc53f15d1046e061845708c2066433a83bd095e24e449e890f126224b404f879b052623e4457901d261e24ac10d87eb0fd224d4366870522fa0d3c48988ff05de07d437681bb02360a3c1d3421b8bda0fba0ccc939013e086c3e987cd033112f625e8291051a376a25ec4dd1bc10ef6218842d171d086e49c80c3095e118422b891b121e24c415c84bd09c6134c487893105720ef404f879708c210c422b842d126a1b341a584e90ce6086c2ec85e10e0a233426d44e986961b3404f87972202245c1c491bc89c712bc48d80c312620ae464f809f0dfa10c421787830f021b24271854f0346240a25ec4af121e246c06189310572327c49c809f0dfa10c4217842d097a1e0c3c086c909c615f474b44e39236) (ReplayFast.packedGroup 6 0x1fdc79a8deb02ae024443c8899113e22960a08e70913f2d9c77583672289226679a858102a605047158e71007e041c9a893fb263e135688e84d490f336a4783849b019a166c7e587ff1016201c3fb8deb10761d7c79b923108ee054c77581b11c5607241458c9904bd21de0698a23045214fa434cf3905660af434583c890b70c9c25f464d838e41ac3a742f585ea193242bc29f080e0b7a42ac28b1b2521468d98dcc909f13ec19e484b82a63bc2326c46b0c99210620b858090771a243af8af6906f135c12b47e384ee41ca29dc6870c12140c3f1853b2101208e35987e2904311ac28184d08fc711ac28187e30c7d207e020810726a24a740bb925c9037006401190a322ce0812409c03f26f10f261288f9f00e241b48b68105021a0fc414d83c88ffb4474a7947fb87e201c23fcc1431ad11f960ad83672679037e0b280de8fc71d8c3a88dfd21011f7e29987dd827e380a2a3c46b0c7e151c29447d98c1211ac484844e8fa711ac3b486e30a8e18fa3e6c5b104ee1c6c01394768f9705d498b47c5a36639823dbd0491e591ebe0c188c08f3f159c6df477b8aca22ea3b6c1411c05189e31392848eab056c98b474f80fe02cc016474d8f8a474a339d4b10ce51d1e04885c5276e3a620c4c4c707f606247ba801b024d156e13b88d6868f0d1c2ad47398eaa1b2419e837307691c861348c928e370c24913471593c220f43f2470f88060702382c14d028a38fa37ed03502a64fca37cca890612041c9d846e9a23a3b949274667820e199a002c59b00091b963b48b008dc711ac9b046df924a311c64e93808db71e5c2c446d78ed209dc18486d5876a0edc1e683808d6709dc9b746ab84ee1aca336c26d0d16182408782430d561ad49158f1f0cda1dbc5f645d988d61a242ec46d189463292367c01324a117a630685e88d97181499445ef8afe1a4c2f746b98d2649ba35bc175241d1ace34492668d4f1824a348c571e5d1a962c08ac48d3343048354685869a2da2338c271242d19a6081806c8ccf0ca443a943b02fa1302329c74b0fd5149630485248c9f419c009846d194e193628190f48c93140c2368cb50a5e18ac04690808a77009c29d4627901e0a2ca4645f19f9e04aa2efc57b0bbd17be3ae94f112dd17b608393d720d117ae228844d0f16060c2b042fb89020bea2f4c50707e9179e2418e0a8bc709dc63b45e18b16109c2e28aa28a9f011403d80b322b245848b9836720d647fc0e3802c85f7141c30883f4818f4a9c623845129710016409883d0a9e001406342b986760cd40c989a283f3121423586090d0e0ae4268922b05f641c40fc45df890213f44c4846d00f6113c3088b150da5176630491088b8b14dc78a83ed012116de27e848307e916a63cf8ad48b4f18ac561458d84de3d922a9c0b322e6111a2a7c28d230514fe00990648a771724a37453787d245a2295c0771b4514861b8931683f31da431f4017802e07e228dc017113d146600b8626822b005c08a4517802e287228ac0170a4113ee00b8a2689d3005ca1744e3802e19c207bc01701ed137e00b886889bb005c47844db802e466a26bc0172999134e00b933089a3005c7d74437802e10da265c0172991131e00b911085a3005c16844c5802e516a258c0170b5112be00b914e8957005c6fd4469802e480a230c0171871117e00b927888af005c390444f802e474210ec0170439111e00b91568863005c7d4442f802e3e92216c01722750c4e00b8312882b005c25843f7802e3dca1fac01708d107c600b81f0805b005c01643ef8f06160a1e4d06b21350f0627f850125024a1a1dec27724dd0eee05c9280875b090c050826d0d2a16c485c82dd123a3e3a1c8d3e323d65054725438fa51e50f217dc0170d0e11ac7d78a9505f50e16145812386d213dc0b5913d101a206c41e8385024505a6302829100ea4f8c3fb8fb3107a203c43088471186461c7d3913d09f60b0495c865902d24b841f592768717056c89243858016097a1bfc72f06fd0d3e349910a86971bfc9f0434984de492215cc6090d2a1214a22922b0b920ae2194c4fd23750bee13e91c28573005c304848500fa11ac58691168527187c7fe81de851f1d2c8864259840608040e786ef0d9108e6302828d045f4f3c5f7421b863e09f2109c3ad25f107863758ee283af31ec03d850301d3005c059804322b204a48b9819b153e03a40799137062603420d8ce711e0e3bac9658dea83333cd42b28f3682cf1e7c3d28ad6823711ac9b090a882134c5c84a850d29b903fe54d838b1521038e1a981f519890386604936481bb2bf43f940cf84464daa062c4170fe5030e193884a813f0ca419a8422805715c47694029a09217ea00fd1931fc24c0200bc01f0052005c06e802b002f0fbc00b402b81c6086c00f8b7f047200a404f86e5005500a600f8b7f0212027c48d893100521eec49a86dd17be0c849624029803e2dfc084891b176224c200fc0170212027c2308431085e115c3cb87db0fae1f1410d801f0b8619bc061834b018a0bbc3748029126224f45c583c101c20fdc1c180ff150a1b2438a877b11f2407448586cf019d03fe1948ca919f64be41228acd03f617ca070c8771d9221ec80e821b0782030c1a5801f013e005c3ed87970e0a1a94368877b0c9a0d3a014c0c5013e005c3ed81090051031600b809f0f8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c175491f88164efc1e991a085d7041c06a8b2b27f6015423e860913fe424c93988f9086e18fc3c584510cea47941e7949b05d63cba48dc609122e0054023820527863f4415294e4922f0f7c1ed86749043011c12d8205004e4eaa175c2eb10423712175c157027e3a12058c0b123e2040c17580f892270b5c849490f9b7e3d340a98e38921b24346da81551aa924360ab81511c5d1fe685d87f91b69022600a80890cda34e23cfcdb50f3e36da485c0ed067d1ade4398128894f01541ad914c8113265423e8123002a024423e86090d1648ac15982bd04da52a425380891d29129e00a804704da0acc15e847d0c121a2c915872f01b21adc2da80911fa2129c15294bd1d29241e7ce80f89207008c0ff47f18f0615f43f848ff897610ea47cc6e71f3921e65e68fef17a61e945de4821828635d235bc01508fa1ada397c0470036009c058823503fe0c1419e829b21191ade304868b24560acc15e826d1f0647f422a86b7016250e235bc047218e1ada091c01504da048a35bc33d229247c421d45f9a77235740aa8dc485bf01049ef429f80aa4532126d25f1f0e26f20fcc0b3008e52e406c41238d160a7c8d083d305bd0226059807f061e0c144399173210245242578640802b048c126846f00f6182423e8f27002a131427f808910f21a1c2e68b1713fe17e40fc45d38b320c8c1e69003076d16661da83b306a2400a287ce1d06bb04ec730408985660af42e94015849a01ec2378f2708fa182443c86870b9a2c5c4ff8015290a02248794015849a01ec2378f2708fa21e42e68b170e521a1c304922b002a0acc13982bd216a166200ac07b08de3c9c00a850f00b60d7200ac68708fa18242e689ff00f611bc79385090a1600542fcc32f065a2d322e9c07b08de3c9c23e84c50c121a2c1398abd245651a44eb85d3295d0626397837a802b00540c4835c802b01ec2378f2700b60054287450d8eca1b221aec07b08de3c9c23e8609215e1a1c2fc418980f611bc793850b0a1a11f430486870b9a48aca57903d031235da152cfcf25d60dea0c4c75706ba21ca00ac07b08de3c9c285850d1fb611f430490af0d0e173481e82a5238635dc58b837b031201ec2378f270d12182431d8757002917e62e6850f044219ca2fad23f23c5143e23e85cd162e1104394850e8b33190c80d90f08a3319cc22fc337097e31321aec47d0ba616640e88672802b11f491588730ba6166400a8086858b0d9c5b3424d849a048e0918d30849b09340918d00849f0b54339424d91f2093c43c824d0d0e11f430485cd13fe42bc16a82a6849b0acc15e868708fa18242e689ff245621fc9149149047a0932127c8790d0e11f430485cd13fe2c5c12782c5104209f4a34845e858b11f42e68b170d0e18244ff82b3057a1ada127c8790d0e11f430485cd215e048c47c824f058a08a469a8b0b19610b2e4398f26858b09f4339821714a1093e43c80910d0e11f430485cd13fe2c5c91590af02460acc15e8fcf049e21fc87990b50bea17e48a48089223a0d7400c8519210618f45a5424f849e0b1416592fb168d23e66968879824634e2410c27d12111ade0fc801910fd07e63048687245611ac1fa845f20e217620b9cac50f5a2b1a091d4950d6e05cc0918879104207e48f4941691c347a478748798d6e05cc0fc91e9029a3d1a35bc8ab03f105ce0fc91e90d6e3adc0fc812300fa20840b9840518a2510c09c8c3c8d6f07e48f481231b723adc8f486b710f23d1a376c1411cb507e60918cbd0dda07e479c46ed824636a479a86ed029a3ab2376c6b7114905ce03e88211fb647a402780a1090a32544ef91331f8a513428082d70702513427f846b0c122f44220846113ae47dc31f91d50dda09f420783b0824705cc470812316d647a473b807b098a00f4a4780911d9a37cc7a78f0f070a3bd20b9c173024623845b591e9282e22aa478d4171b71238609191e91e8e23840b9948311d3053c04848e1824647a47a38173024647a40a68db883a7532c0e94173824605cc8f48eb691b70b547cd48d9807e1d3a457c03f115d22ee8318ff10fd522be8b8874e824705cc79c8ecf115e01ec45d84c51dd637ac79b8ead1d9a3c1c01e948f01220a2c0918e7103ae235e0a38e2a919b2a7c96f48bba0be520c04848af9dd636a46f58ead0076330465e86870c1222bc79b88bb08d613142178019002239c40ae81350122315c783828b00d601a44808b05121922ee6d48ead029a3cd2457c0830ffe202c0b2847701360a2c783814d1e6a1fd461648a9864a10820b9d49502e506c60ab8f0a82e706c40b98b6b1152301c3fa88ab115e37647658e571daa05ac23b8fcb24021ffc3fb880b25963b1a457c7f5180e2dac8f48f0f1be639dc7a7847702d6473c90087ff0fee202c9658ef4915747a46dc48a9836205cc5b591e91b72024444fc13f1ced21e60a08e7682e706c443c91e91b7247a466b8f4702a638cc0a081731ced21e604881b123d221a66dc880182ae3d1a0b9c03f020e4a749fd9351016644dc0bb817306064d547ce87d9989a0cf20d8c60910d221e479c86871bd636a47e588070ffe1fdc40587d9180e1f4c79b847703611f666d487d910023cda3ecc27d0fb120060488e1b08ee140c44c803f020e42540ad8801009201a244cc09102a238aa43cc8691d9e36a47838fcb100e) (ReplayFast.packedGroup 6 0x97448b84fb2705105607389948163079c23e8055014e16d4a54860910e602c21f7c4051c46332a1afc47d00aa029c020806d2126079c07b938281cf34e40738055002a02241af868920fa109a1afc47d00aa1824624907f03d701042108c1512e1039e69c8055002a010400c80e703ea07b447e891a81cf11f469c8055014e005400c85b5295207ac0ec862f01ce357c00a804107dd07ae00a80191a7211f402a80410b6a0d7c5b2810703d6105431c901b08ae3f4401080d8882b005430490f103f20b420f5c1eb12350fbe0838b6486bf005469c8041003216d4a54847d0c122d942dd8107059618ec31c825b05a30f7ca2342cb8fe60fbc3f5425b88fa0154053807f21da039a0f4c4b901f107967e7892c824f2454488838d126d049655385a915a503b6009935c81cf01fc16540b1848e010428d9383036a245c09540199a7200540768019011217d412e812701ce049455781e500aa1b1453892870d82097423e80a705a202c42fc830d07a204aa058c0b10be1049602a86c514e24a1c48e804100ce036c5578775243204a2073c01500aa1b1402086090c6e07bc0f480171e4e019c27182e901ce04942178f7d0225049e00c85f51a720054076808904b608047e98126854b059c1af4127802a010410380270402091c12e85e10c6610541528423073e0f4409342a5854a198c2638aae8cc7160443e94708bc300540208207004e24741009287002a091c2f084270eea2aba2f0c47d0bf21256331896684b703b469c85f50032097431b84151e4e18d40ec847d00aa029c00a94a90bc207c424a8fd30bf221b419984a904b602f22fcc1670549105602a847d0cc6105422045e18bea18d400a8d39008211f402a80a701da006403384a91f92178455745f59a72015400a80190bea1b1453885f90c811b16020824706aa019a2fcc055008207bc03545f59a72005402080190bea081c01386412386420455745f5802a34e40768019011211f436282470bea109c48f886c8beb2abc00a81e3048e010423e8055014e182403f851b21da4e0c0da891723e63df44ca4377926a0ddc3dd87a915b1102e486809086ef2b443d28ad486bf3cbc178ca6914ca29da152c5f91e5d0a7e5698ad10f622a9a12ec07f155d06d6152872b06ee2c7480240ed803211f400a86090d1248ac14f8d3900aa1b141af823712ce424c07693150bea06d4205894d04ba0bc4093c127155d17d669c829f00320054362835f00aa424c98a888f0d12005402094a90bea2aba447c6890c1218fc32090bd08aa1c0c0f846c5802a4a8c69c40c381861b12410c01b0f671c0c849429f802a0a7c69c479b975a2e741c68bc68d6f1adc68246fd8fde1fcc3c28e208d6f1bf46ac81551b8506c60d88d988beb11f403f90ed0c1248ac3ab874b10e60a9478e45e180fe0764a54860904021bc431b88732105141e7e58dbe899f005416f8d388997010403643df9f9e4bac7e3430f911e0c3c5ec87bb17810c3e3da87b30f5a2efa182c79b0f662f0a0b3cadb02ce51cc55442eb837e52fc0e240b180aa11f43318fbf0881027623e84b50a0a11043318560803334e402a907d0031017e283939e8033017c00a82eb03b2006423e8055014e027418794a9128a0c3c23e8055014e24f202fc01905d60274044805e814f1c04630405f8c1200540ec8d5f060a011c03f80b3218e017c19e925d270d027604482eb0d12076400a80472952182402f80a7064602c4389809c84b71bc4439409d9abe162c21380b3262e17d499f80d101b23f3c373887d1fe602742f085391d8502c6053860901120054023805f05d61a240ec94a91abe0f5c1ef84270166133c0c680d90dc2161c43e93d31041029e3048089002a017c058801880bf11f47ed896280330bac0ec8015011252a423e860909960c3c18280a70032016c02f825b1d3e258c31b8f2710e60dfc35b40a785d6132c00a830f03b252a40538335128625162fa8d5e9287029c19a82eb0996005418781d9295224f61eb86b79abe133e05988730259029e17584cb002a02240ec94a908fa182435b8089002a0c14053868903b211f430489630122357c182804700fe02cc8638017067a061c267916b0f3d133e2c38a6e814f076423e91e3014e199466144cb8112005426584cf0036017c7f39226904351c479744cf8112132c536801505d60764a54847d0c12133c35bc8ed12c61ada04ec09d15b51adea72837b1f8e1ab42fac0b30d6d133e04484cb099e29b400a804705d617d40c9807f0166431c7f3842c89970054023808905d6080410286370c6a073426583230666208400a44cb8d120224213847d099624aa329c653221a1faa49cc10727bd0bce179941087130e245848bb487130e241c9838d17550e265cc8389173524d65538aa90f422ab2498c91724564d6c1bb82a4925b2c741538674925702440d7ca8d035e0e241c98a8a924f1fcc3bf910c85d70bac05989239846317c73681411e610bae00a82eb0c1234e402a8047195a07940f7802d08aa190a3fcc7f90121246e3a78d5e85d7005402389231a720bac491860908fa005469c80550122246c849892701663a52493c04701b223e431f864108aa07c2491c01508fa18249158d390163248c11b8247284e2f9c02a80470161248e023938b040a009c0e680d122c2452a175c107244e)) (q (ReplayFast.packedGroup 6 0x43c00c8b6b08fa182438581a903f618c41ef87c91e5e3a244d441a9802a16d438580231a72015400c8b6b013a07d40d48b4b1bba3cba0d4c37d054902769e0804111fa44a200bc0151a7211f402a80a7003211ac30494a913ae420c28084ff250217643239055021e2dac00b87b303e1005e235850100aa029c27f92810c8e0dfc1a1809d012206a400b82e90a7d06a6378851f094a0e240d4825d027e04ec6ae41a98fbe15ac6db409d8a02015405384ff2502027438941238ad63c32087c02708fa34e402a80a7002a006423594a90c1209dc3598769246e321c2da9055289a11f4a3d805507660edc29883ff061207d47fd85c108823c54332898d12f20ad44c3402788fa34e402a80a7002a010400c8b6b08d652a4304868b04da3b343fa80a1048651440878f832476009c091946905b606542da875113ae474c2c494cf0d920084011865f0d4e06a414d9129020607a20d4c041004607fc1aa81a91c9604fc6c5402788d611f4304868b04da1fd47c1922b189251a42da84250482009a123c901123224542e28dc91c96374c0b58e4e842b2dac235944d09a240fc48c89010b8a392c6a1813f1ba502b6624892c813b1ac41938307097e3ca421d4027a9520c841a89055289a00444814019802a52a423e8609003209dc69c804100aa029c01386ab240e0c04165858b048e10bc056824308520f4c1e88c4906e6085404e850c815b09dc30482010bc6036c816839b09524a1c02f91530159091e00a86ab0b16010413b920708fa015405394a9048e1e2c1b9824d0d9212d495a424d84ee0c2c3b283af07ae0852123c0150d56162c12682470829093600a804104ee481c23e805529521f8c10085e30616019c089921909760d1c1264301802a34e4020801904ee009c90386ab08fa015405394a90df20b2c254842106020fbc20a847d0f16060c1b986c9096a4e221b9c6090ea60dcc02f4415808209dc903891d08fa015405384148597005400c80270d56160416543ef86161d9437842cb802a006401386ab10fa0b2a16fc37102ee04aa165c015003209dc53740279a72006401382cb002a09dc23e8055014e182416f84c708ad0b461f782d10aea3ad21afc0df2836375a16fc041121243b2165c015003209dc01392370b02005413b923703db21f453740e788fa015405382d507e201b2013c0150b6a11f469c8055014e010400c860908aa114431786391282009c07382df0f86162c3c18b1d03da1c441658c490e860d7a16fc47d00aa029c02082770c120b7c624833f8a3601a2180c2470602103c086836481cf34e401386390c5e00542da801908fa182407381ed0e220cfc624843311ba10a2219cd392116005220ac8ff06790cfe00a863904ee0b7e2b492a2849b12ec93041ed802a006469c804100aa18e413b824706023ac41db40e7808201544a0845108aa11f4053883b0cda1ebc20a8fc10f124a0425a8c4d0ab20fc40f6817d27060cf42078364804f006426780271082160a013c0150b6a129c69c87110c1211f431784cf1892010402a89410c72115405385e1004e10a43f480e70efe0734940833d09720cfa013c5e1094e182423e862f099e312400a8d39008201544a085b5014e006413b80a10486009c184872f251a399c19e824d0206241c2aa8194804f005469c84a7099e02842f0804108de114422a82df0866137c0138129102d0b7e00a8d3904860b7a2f0c015003234e4304847d0c5e133c624804100aa250422a80a704ee146c1af45a996c22d7a28dc105004a399c1f844a7899e00542538d38899f005469c804100aa250431c862f08a211542da847d014e006428d8711099e16042c187eb160e039c3bf87850952009c0e692811e560cf2267c015003218e413b84cf0ad307d41db44cf8ad200542da851b003234e4388862f0c721fcc02080551282115423e80a704ee182426785a90612040c73383af067a0ffc97545a98082044c48584de8ad300542da851b1a721c4431786390fe621f4187846f08aa015423e84cb07ee1c0c21d44cb8996041c487451b9a72015400a851b2782160a28dc0151a7218e41238325064e010402a89410c5e11f4053851b002a34e400c86390602091c317846f10fa3f0418783650216243a28dc6fd00d91416304922b0c821d943e844e38d9212d421d429f853e138c3da87bb15ad138e55487ad1555131e2828b5888af2424841442f86b21f8a210c8d11fa608020f6c30103da07f442744158c5e114423e8609163a2bd433a873720610fbe2b48ebc85a315bc2b38eb284bb35d42998e0684b73c2c2b38f0c81cf1dfc3c29281229200b405c84930fb10226073808882e72b4456a879915a504565518ac50f522b2a073c0b115aa1e7456940b18f721e9c56c408982e62b2200cc0151fc60054a5480190b6a34e402080e7011218bc12d408988fa006400a8d3901ce015405380890c1202c462481eb022a041495183ef2705045600a8055008211f4053806703ce0fbc9c1851b155d02c600c8d3901ce02c420a40bd8b7601547f880668163108408280150082015416881e707de09748498115092602c405e42d1884200542da805527820c5423e80a7295218242178e6707de03b41f8893105a110be02085b5295218f412dc25b155d108600a8055008211f4053860900ce079c1f78041037a) (q (ReplayFast.packedGroup 6 0xe6408b42639f82108212ec7b50609093e2d8855a83c31c040f041fb865a07ea126c35106ad091e03a8aee843f0ad458c421580325242103c6811625080e34088ee83ff01d41c341fb866e1dca0f7c07f09b507ae30482770d561d4c458893b015907a6091805f002a00642d886870c120ef431f844d015a10f40f2824b0bf5048e00c801500be2fd4a2e83a9024506d619c81b4812f3cd40a98e2a80bf005400c81e500be16c4343824b0bf6005400c85b10c121a1c235863f0bb207aa02fc019002a16c434381e5049630a45f89275002e32f430481e903de1aac04b84810f06149458e892d2606017c3f887eb0ca61d5c0fd8d5e80bf14942408015003216c4355868718522fc400b8cbd0c121c1c101805f03fe07ec36442038fae1d2c7d5914683ff005400c85b10d5649d434390bd1abd025e00a801903ca16c4343824b012e17ea0d4cf3708ee37aa04bc1ef00321c1c3848687002a16c40f2824b0d5630a45f88017197a080c3c281a90e961b2404b88730176420204bc017002a006493a81e90b6207bc355809d002e0064343801524ea079412585b103de1aac65e8c290e12080c3c281a90fae357c304809708b2245c0e08107155d025e00b80190d0e005493a81e5049616c40f786ab197a30a438482030f0a0ccc26181a91abe3fd45f887070e961b2404b81070d8212a43678496812f3f2c3ff880b002e006400a824b00821a1c304806d03fe0124144867507c211cc0ad80971bd5080e8358c788353182400c868703d200542d881ef0d560794384863f089a06a49188707002e49d41258c2900822fc465e91a1125a1fbc39882890b061b240fd820303fe027604e8da08407010408394790d8208120ffcfcb0ffe202c03680491bd62b0479b41fb817624c20f7c015003216c434381e5049617ec00c80150b620794125911d1e5231e20f5c24b0dd102766d68d471b2202746cb41e9802a006400b8cbd0b621a1c0f2824b18522fd413681e90ebe3a7c02082db28ba17ec38486c10cd20a6a0f4c1e5002a00642d8824b04da1a1c5fa819d0bf5079600b8d30836b0cd4153834a822b160408a41ab856e29f20d4c1e507be0ccc0da419da23a3e841248200824f06f45fc81c28247005c00c801524ea1824049846b021f3cd49a38da8817b010446890191e520d8c03340a39e524f0204ec3851acd019609f81511c01009e367922680430fac3cd40199e72005e00a860908fa005c85786870b9a27fc00c802105de0cb4a2e8d2d054d008623e85cd162e1c7c343860913fe48ac2d894a9004206ac3c182090be6447436e8f2912da1b22010c68708fa18242e689ff162e48ac2d890af2952474c3a687c10f8e19ac4938249041212e45964019802e47a460080170d0e182400a85b108fa173458b83bd1f9e2fd44ff922b003206ac3c182090be6447421e892a8033005c3438609002a16c431f845524de11f42e68b1717ea27fc91594a900321dfc12785cd08fa016c15184410e0607c42f987090e0e0cf425c86c8803311f42e689ff07f61afc356851908fa17344ff805b054611045a68703064e07c4959401780322dac69c80210ed2005c8438404802f11f400b8d3900aa029c00c80210ea21d8c00a94a909c5008666b8019002e131403e8b6b0042009c43a8329128e1492013c019002e131423580152476008404e89190e8e09dc4844021803211ac4388017802a34e4020801916d6009c00b832f06560cb413184ab21da334c6288c2f043e06741538960802f009c23e8d3900aa029c00a8041003211aca548609002e01943b1875d0ea21da44eb86c9084e008401193c10846247c3168635040e405408081a880cb005c0138d3900aa006423e80150c12019404e868928d2312413b81ea813b11f469c8055014e005400c94a90c12109c13b86b30b6a4154484944c80cb11f469c8055014e005400c94a900ca17642da90552261019600a8d39008211f402a80a70032005c013846b00ca513404e900d2782108c48f852f0146019c05e81ef024e024205ec95701210276020827708060cfa032c017004e11f469c8055014e0054020801908d652a4304850109fe415494086b30c8e18fc7e680650146147c91c806680cb005400c8d39002e11f402a80a70a0213fc94080411f9a009c30486b32782108c19984bf07a24efc3a282f30a723d8c2008065024637c41458ef2802f009c00c8b6b021e005c03e80bd0eba3fd404e903f048d027623e8d3900aa029c00c80bd0ec60054a5487510d92005c0118021021e010404e862d0c6a081c10183530da229c20d4c4a301a5027669c8055003202f400a810f002e2dac7fa875d08d618249e089c3013a190c0d485230bda29c4a2b809083534a244e98a7128ae3cba04ec019002a34e45b58ff50046015431d809d03ea511a05ec017021e005469c804100322dac23e860903521a242ec946907be16d40f981fb03d240fc48080bd125e24640d78933120a244448a83c523d907a600c8d3903521a2400a85d928d207cc020857f0fde1e1407341a9802e11940878015003211ac30481e90352191c31f821503de07fc7978919126e0e4c48841ff802a270c0ff8d38842b005400c846b1a72043c00b846503d206a401180550082081403393110a6107fe23e84950b8107a60138215003106a600a85b5002e) (ReplayFast.packedGroup 6 0xa5485b409f9a02004469e8d0b0127440c68f40898b022f5a030c2b105c100668c68092802f022478740159fc6004405c80610082005c00880152066028c058810700321d443b487632876027c3649281039e44b42f6852325122a4c175409f813e0dda058c01500c2028c02080112066006423587690ec602f4049824b0be630a46568487016218ac0718515222e02740e7889681c7092c020881a8127004404940bd802216c40494019802a018405180110031028e07180bd04963e8488e80a2817b401c05e40e3808216c431d83612032234407b40b19636190c30585da813b2f3443c809d0f7a1eac5f1409d90f22f345e487a31789024e77a8f591be6440c6dc40898d023d62030c011017202240498047002a1d8c3b48751002e00441559033013a34e42d880b1073e018404f912f0d920c7c0e7848702122a4c048892f01fe145408082ea8163038c1bb409d8112024c02380150ec61da43a8801700223c3c04e8061013e44bc364831f0245027600a80171e1e16c4008903306ee02740ce4093802202e400a80890ed2005c0089033012640b41cf92f7016206e499e8115012203fc34087df1b79045628780908127024c69c8015002e0044155903306ee0274071c02304923e8204ec011002a40cc00b83770df618ac2d880890ed2048c10d88231f42379409340939a7216c400a80890ed200448198093205a0e7c0ce809114ea03fc3d08a78811300540448277013a004405c80112066038c36e876f0e4a1c8c8ac87f881d7050473d409d811209dc2054093833a0dda044c58103d90186a1d80b50946040406c4017802a09b400b85b1048a0674a79401784da02245a7826d0022005c69c840704860184a1282dc811321bc69c4061880e10640444019a066038a00ac01524de09e400880610126005403085b124de004413c805f0032027469e4061802200542d8806108d618fc393860d08c649bc5fa82ab04f2017c1de81150496006404881230212008ca6e80ea8247365c6ef8f0922063b7a08ac1230a62349c08a8ad315aa1e643ce8ad10efa2b12075cad315aa03ac3cc911d15a1048e092810f022b1a0469e410f9b3203e67708f1322063782030c01501f20182084c6811e7903e6937801117ea09e41de80b901f2042434080911b7a055c7a54109a75a2b4c56a879d0d4903e60d88090812736cc6f689bb1e85018600a926f002209e403080b88047294c0118b330355018614f91f910fa0452011caa7056a2a0a00cc055243e0104125806d29e604349b18976802b3f8c79c801900c200540088023012634e4604846b00aa01049e08423066603e403381bb004a14b42978b3b1fe6116422040f983e6078c02f863f077216549e2409388d6190432280f90211005679c826d00c219042d68bed080e106496a80110872452400a8092821333c4048406180c2004405c4061853e3ce400880170046006403088d108d63f0431f860d012206bc1bd83d7275229b43678fd681f318341bd83d727520cd450482f4802f09b400b40f79d3a4f02075ca9b15a60e34548408984860222071c5810161008e0118f3881733d8404ecdf91df6440c6df40239fc6004400c80231f9a4eb47ad80b10372248c08486b681273f548fa82dc8047008c69c809d012608dc0f1805f0022010402a89670876165431f8455086d024e008806104da0aac0cf8092813b00440118d3900c209b4155819f03e6024e43e8581061e2a0455183fd14b501960c48fc700fe0fd2030cfc100be3f4c468804100aa0814215870b0e261104358885a80bf1134a5640238c820064048802301c60bc2011c6410b6a008c385829e8047005c0088f1505562cf200ccf391fc609dc5f6843904ee19042da90f1002200642358c87181a16e4233912f0c1a14bc247932500460aac02f840f080606e40949149070212bc1da405f876e526c0fa8b3d1e29008e13b8c8708ce30343208bed002244640fe897b212d006613b86410b6a16b45f680110046119c89780190556019420784032292018402f80410113146c87240658022008c39382770c8216d489784670b5a2fb4385949b1a72015426580619eda26041fb402384ee19042d68bed0022191422a8023081e100c8a48d390a3616a47b683f7265e4e0a02fc011275a09dc32085b50e1a2cf478a808903762d840d3402384ee191422a86410b6a16b45f680110e1621f42c0830f1a7201542658f6d278a0fda00cc2770826005e9418d38802b079c1208f6d046a07dc07b8b2c802300640088017197a1a1c3048485245600540f2804101d5004602f80190d0e00542d88609017211ac372910b0126109c03093e7098a108c00880231525018600b8cbd0172182400c8687002a16c4235863f0ec61d445f880930c8606d436486e500be442c29d927518120a9404e80ad08ba03e4125886d066601840f880b500ca024207cc0190d0e00542d88609017211ac31f805f25ee53ca058c0f901622b443d18ad481f32b2c56387a1158902e600c86870c12043c240805f1892005400b8123197a02b43c180b9087a108c1ac94f281731e0c3438609090248ac6248bf10b62093c13b83bd085e1414228824d085208048f78209096e02e40be8559037603e2087c05f03d2006400a9275002e048c2d8868703d6043a152c3d323a50a8e9ac86de822f)))) (q (q (ReplayFast.packedGroup 6 0x5d45e4830d079a108c5d4835b03ce2bb40608d5483cf02440a88e1683cb4d643b486e323ae12b437586e1225a0e74a4d40b18032005c34087790f2e00440f280b101220fac0ba8d931cb6481409d8e16816346346b48d9300ee13dc05841e58032005c34087790f2e00440f2809107d605d40dbc1ed0121008681983230042463c31f417585660a340db92ef179230240ba41e5811211ac00b8019002a1e5c00881e303ca1e4c977817f11ca3baa0f2c019002e1a0418e41e380e61a0423a87790f2e004414680b101c604a427b82771cad06c614680e28113005c0d8809107d6022400c86810ef200543cb801103c64b0c3cf858100c1078e10280e11de2079c3fc41b18112005c00c918d1b6a13bc6c980e180f202c2044c019002e1a043bc80150f2e0044044809107d6055c07081b10f2644049d6878d20660c8c3e586ad062a00820d8c2b300222f246048ef102eb0acc14693bd1729022634087790f2e0044070817503623bc42b3808922021e34394812a836301cc34084750ef21e5c008828d0162038c27684ef1da604ac13b917716f903860708073040a02c477540e18d021de43cb801100b611fc070911b05124bbc0d88ef10ace02220d8c6810c0a078a070c073040a02c43768ef081631a0423a8238802f005c05881b10162005400c80171e0e07d423f805b08d600443b480e11cc2140c752911b25224dac2eb822308810386770847509ee0382058c01503e600540088017016207f200bc1e91e0e07a400b8019002a07941008203258636a2102cbe909ee39ca101cf010ff1080623a918d0ce2364c6da828900f21814277822e83cb00540f280910142055c69a41e5802a00640f481e51e7107a600b80190ef2005402d847f03d2096c78584ef1142181477041e980b61de43cb801119aa1e4c56a4017802a005c0f481b103e702847808d0083d3005400c801703e607a4783801503fb11ac67980a103ef07ac04841f383d20af43bc81f303ee06c60d88d9883ef11fc02d809100fa1e5c00890cd24da3c0466a84191ad236e46c987931f8e0da46518baf0f6a1efc5dd8bb70c5614520f9c1e9012207cc0fac07308fe11ac23a807d1dc218147e587ff10be42ac2768e6107ea3a94306837b07aa478a0f9c0a124da07aa0f6c13f1cb507ae09f8d1083d300448c680b11b323b84783847508fe038427b8e612986349a070c60500e6306444a4017802a038400b81eb1e6a07a46d441eb802e038404881571e69005e00a80e1057a006400b8f0703cb3cd43388289192e028468f84ef08ea303c68c401799b2005a070c0e100320af400a801103ca07ac9f88475219a325c8f18ca3051209cc6da8d9321c236320f5cdb91e8e07a696181e7a40a2fca0f2c015010249b43fc40e1802a00647ed82bd0022005c9f890cd04e2328a00bc4750022005c7a38ef50ce203842778289181e3b5a0f1c71515e1073e97791e2825316e45be40198032005400882b327e23cf200cc0150022006478940e18ce20a7414c827108260b8c03e9265046a31cc02b88b117da0fdc3a983ba8033028469e4015803203840948f0d0f2e334c00a8ed5012200447a98ef30392081a094c0e1025246346db412981c200447a981279be204568818ef281c3006408a812702521a043bc84bd0f2e00448c6809107d606dc97780e1179106de5ca93ad171104a60938115003204a40d8ccff1a4d04a63cb82bd002a3b2c6f08f0b09de028c7704127822a004423790ef1a79045600c81150ef211d40938681025206c40db41bba39e3ee453341b7897a038c6ed41b1822a049c094868108ea1de4148816d1b26038e30280e3256d06ae0d68dda834f06b46c9416d85221a0423a877905ca473c7de88070ffe08b411588f31192202c16082030cb2461c1f386f70b1e171c0b6885c82531e5c0948c2f002a3762094c129033b36340c4d1031d8d04a61358014824f00646cc8de1022a048e8818ee0822b00643cb801119c23c4c6fb8dbd002a11dc76d91cf0ffe202c08a812301223be4092d1cf0ffe202c40387f703920a2c09f825f01361f9473d412388ee00d40088ef90516239c89e85fd0fa639ea08ac011239e1ffc40588070fee3d2c0a98e37017b3be423b81c90516097c89e809b06ce1d5473d409f85562a0a04ecfed1f9501865eb93ad17790066780801100c2308404f8019013a36e200cc09f00c236dc0088dbd0ef21e5c15982bd002a363400c80b10122355417c8db9017a127c2b5879700e20e3c0868115174e2e8c52c81bb293504562b5849f174e148c5d1410186224b641a88bcc813b0944083834d11fa43540de8221261101860088019016211ac3cb80910202018412880bd00e24374a4e810d0fbe1e5c2818fd71a663e240db809c80c300440588115002202c4698809108d604fc6888503141202cc95491730a064a4415982bd21020dec9b485d70d6a06e4864823d00c10456687810982a20242080c019002202c469c93ed01ff041c9bf907a81631e5c3b48c5704e2104c88c8727223a526a00cc79705660af400a8011003236346da8d491b7a36dc27780b08033027c3cb82b3057a005400c809102ae3b4c434887d0b0243741c78e2f09520be424f8b9e81ef181414a90d101c74a5432c40bda75a4bbc86a4019813e508c00c40b19b26028e23c81c90c0a) (q (ReplayFast.packedGroup 6 0x2d414f809e85a33a3c7548eba859747a46f940c181824aea123d195048e3be214fc29f296a37cc23b8075274602443a084ef093615949fb844a853f43bc2268299a43e259c8b884dc83333cd427980b5013e06a40cc8dea84e7439c145880d0135066603a84ef04e64e8c04887410332126c9f2844a84e713bc76782471dd5093e24d9193110a0b6a123c5a300760b42122c29f110d02d605a8da9016a3cd404f8fcb016a13cc039880927ca0912096c491092604b2122c4ef0352225205ac2cb013e0c1c27980b523d2035c6c68d491b6a50fc6de40d789e63f2c40387ff1006157c7ef80eb09de035c1278477048e0a62075ced322de3d2a06bc4ef049e11dc12381411db639ec0a9919326a638da05acdb9013e0b2c18384f31f961ffc05a824527fe3d1c6f983011d6d02d67a393f91f96201c2af8f97019a126402a8273007e041c9a8806d01d60b548498257064e0d4c06b80b5097d09ce0a98272860f0b2c02a8c79013e13cc6dc8df3060b11dc54e8ef4860311f48a042cb813e13cc1658d0085eb3e8c29e918685e70a2c77b42f1a2020ec2177c703276a0362175ced305f238ba174cde31e69025e04b8da8818b15fc3b080c485c309cc6aa424d9bde093477842dd953a3a3a16dc4ef0aca1d0428e42d180f218044ed88608597342c15bc477153a347a158c0fd1a1d0a96407809a853f276c6ed42739b8e09cc70b429d80a601444a642999d760a160a68f4a84e711dc54e426b9096385a127c0731bb237dc12791ce84bb371c0a98dee84b736fc6fc8477153a3bea127c4750c3109361f486010516189c773800927662122122d3f927b5090623e85cd05aa43cc9148673097e122c369409f813e3d3a108c67f0bfe0a4423c8a55078e3e9c7d191872572195c108927b00960f2c42e409f89e63d4469b82411be23d4c78682910cfe027a120d1e91e6d08e63fb88f30c0202c4145922d210905d68c380c1902207fa058c601055a0a2c9c989288043041c38d40178f2e004400a80170042049c7a98eb51e1a1a0405880c101223d9c0a38e3081633ad416885871e8a02c48dc81491c61049e0108017002a00447a98eb51b6e3c3434083f31de60186146871518d1008600b8021002e36dc0088f531a6e028409340219d9a34da00cc58705a22b1200bc0150f2e004400c806108d605d400b80c10122109c2e2822f1ece08d43bc8021046f051c70e4235828e38da117c46b0115086e09a8e6083c704d473d415f9cf604c471b40c18f2e030200bc17500c211ac00c856f002a1e5c00880170ef2057c0f18091084e1714117802104363662010c7970d022f243c991010e4e008210dc7970b8a109c28186db0022086a117c46b0f2e00442dc8b5a83c71b6c65a415f802a00640308175002e078c65c84750ef211ac13b815f1b32364c6c686810361057e0af8605044304cc72d41e3802e32e42358c870bfa08840afc4750ef215bc039815f1cc2078c72d40178022005c6de421b97861c9c8198546802f00440998e7b0f2e005c616417580c211ac4758019002a01840ba809104360284111c14b1a01086e00c8061002a1b6c0088175012207d410d826d029635246c6910f1b25086e0088175012207d43bc83ed08d615bc3cb85b91786052c10d8d4883eb052c6de41758f2e00442b781f50ef216240ba4221984235a408b8203826235520afc4f702be15120bac46b0f2e09c42dc876921e232140ba852917ba1bac3d6825d0b222f6a0fac2710022339408b8e370b12004465a81311cf5018600c856f002a1e5c008858700c202440fa80b1029e3d2c3408f0a83eb006403080150f2e161c2b7801103ea11bc13988e91e961de4101421b82ca233458141f580320184048814f03e908160508d3483eb052c6da4129829e3d2a030c0150f2e161c00c856f002204a40fa877900c211bc8dc827b0b722f5c3408f0b02923872030c019002a1e5c2c38129002207d43bc856f043601841f98204843707d434082059e1608060a68d9883eb00447a580f7002246e40e7c1491c6d05d63cb806117ae0f8c81992ef061e207416d4129a31a00543cb858700320044094817503ea0284680856f0f2e00440a68f35039e09c45ba41f58ade07d4778814d1b2507d623a80790c0a07d46da8d4909de05942a241f5a20605346f7417580220402094c77902033d2c07bc14d1b79006600a879700223aec3bc84750402006474c868101ee1d1c0ba8e8e81ef11ac0088ebb1d1e0a34071812904ee3a2a00cc0150f2e004475d87790402006423a856b08d6004475d810104da3a2c74780f71bae01f4756847f03d22062080c46b002204a200cc0191d9a345200cc7970402004475d8eb700321de42c4856b1afe0244008846b0f2e07d403e8ead08fe07a45ba826d1d1604fc72584691c1a040460842038b722b2a00ccc7118da1da41388c5717da119c00c420180223aec75984ef04023a640708e8e84033c040fa81fd814234520facd7f1bae004475d81f3a2063a3a0f4c7270f1a1ca41fa41e785162e220f2c8f507e903062c4846b0b0902c621385c5177902261388116803311ac3b48c85050a12c200bc5891969005600a8017003200449f88f368033005c00a80a11a6d005e05880890032005c34082b30ef200543cb801125864f345018ea5017645dc0f2809107d6) (ReplayFast.packedGroup 6 0x127c8bf8c3c80e702f40398def1be204540ab825d0122041c3e6411588ea37bc27781ab1bb101ce039804122063bc40a98e171dd6041c1704073822a0a4488180730dda3b4c73991cf1f0a44f2039d1031de2440c24d8ec7220601cc8e780cd0ffe166c0ab880b263a02448c385fd0ebe056c31f8451212a09aa05ec0111bee3d2c7a98f3d02a638dc01f810705c23b6c8e788070ffe1fdc40580bc831300440c48f591be60454148857f08d61d749b48e77213244f20c4cdf300223d640c482dba2063bc20c4c18916ba207c58387f883133d1c5ae8189020e00fc8e787ff101605048c3815b253a39da04fc09f005e3c42122c811097a026a04fc09f005e09146938cff1e1613bc2798de108ee126c152809127463b2c77091931b3e2202152ccff1e16093c76582a39e0e52d47874273889a11642a042558dfe10fa122c02f1a4e09062798de11b323c1c78791e902d7048c78940ef91e62324405821081cf45846ca40b58afe1d8420b80c525121fbc35d82f0808b02cc9fe82a2805f02d404f802f01ce3ae407780451cf234ec196816a808b03bc2798eb903ae38d4022831f02d50116279804482d73b642798df51d72059477b9151061503be2798df51d7236ec0998e7901de3b6461685031d72051471a8287141103be6dd91cf0ffe34ec79d880b257603ba073c09f005e3d7c05a926309e637d46dd803501ce39e40b58477010648043ff87f710164b2c77b40e79a76140c9488dbb09e637d466e8cdb016e0104120817727063bdc8818f5d01ce3cea120ca091fae02ec120809119de31fc06242419412054471a40b79b7613cc6fa8ed9239e1ffc40580b702b6461c18540ef860e3d7205bcdbb0afe282471a810919de1d8420b88a315d64f2a017c0b7005e0b6a022d067008a0952017c0b71a7e090405b80b5013e00bc077804520cd03be04f8241016e13cc077835f08ee344468a84f7026609ca077c09f016a090405b84f3054a140c01780ef048a4f24143d17326e21552122c4f3054a02447828f2081df0a940b28a090562522a017c4f301de09540ca835f149234547b3846d050e1d840438a4d005e185c1228e150262395a122c477048a347a143c09107d228fc79182b1145d095623690670026022c8db8fd7153e0a1c19b825504fe0e74981802281df03bc68a830f9a220b760998d0081df13cc152816505ba2a7c143833701de09541408b3d260646da143c19b14d6531c14342dd850228e2152c47705ba35fa05bc09f016a090405b42458516276c15240b789e602dc6eb82451b9a0c3c190832d98ca0c9e09a8090864302dc2798dd91bb64c1c165430f89e6375c0998d48848b13cc05b8dd7061e075c6e382451bb20c7e632831d828e0242122c0390b460914960430f816e13cc1878deb062352d46f9430f89e6352401a8083100e157c6ec916f059737dc1658dea85c3092c9ef42d19c6647a471b40b799fe02da153c5a3272a464a12dc5ff003d02de12d84f3016d0a1e1ed8022816f010405b8287049632b41878da8816f0a9c79c80550a06010405b83111bd102de28190951fae02dc3c842a7a6b2140c12582a7153e0b4490c90a3003601448ba42d1953e45cc0cd82b78676204a153c24b0a0642547eb801b016e428c089832506460d6c153802284b713cc15b825b032a0d7c524867f05a247a46de8c6b1d750b466d48e7102663ab212dc2b709e6140c12d91e906220a0417082ab14e60b4433f81451b790c4601f909522e623da12dc50309e63b3c12d84990622127c1704311a12a45cc9c3819a856f04649fc9402850f23c475b425b8b4603346d4424184b634fc12d84f31a1602d4143825b09e6027c15b824118ca02441828d1f070a3442182c46d0afe140c99093690eb242040599430848311b423b80750afe346469882411a7a19fc2ff91c90932007a120c57f04810ade04f825b056e3402143c25b1a7108ee11d88b500124e4212dc4f3016a027c67f825b060a02d404f82870082092c1888cad062b33fc6d44311849601042798cad1bd60c3e23b82f5953a3baa143c305016a33fc279809f061e47a41438d491b1a36f403a8477232a45bc45a880b11220bd2143c305061e47a405a84f3006a020c4018fdf062a0244143867f1db604fc8c98e7b09324d449608e36850f02d467f84f3060a0c3c8f4803501060c54143857f06210c564018fdf100e23242bf8cef0ec2105c24c87ef23261ddc76d8fa31bb10c465b984e7099a13645708b6f1fe62d8a187c0b519fe36a401a808310063f7c188830f19dd0c4601a808310063f7c048813f1d9e39c48c992c109324d44715430f8932464c7674305860a13cc6f94305813e02d467f83051b7109ce1398d92816b02d47a4809f016a0c3c69d8f3b296a3d5a187cd3b1db213cc6fa847709de3bdc0d6830b9eba3cec183d1e91ead0a7e3b88ad2816b0a7c05a8d3485b713cc685429f89e602d4685809f016a347c23b84ef0c020a2c85b8009166d09361558b8c8333041c5978f6481d711dc8cb8eea816b13cc05a809f03320a7c6f7847705b63acc0b2830101d6093404882751de20a2c57c8b4320620f6c8c8424d8602093475940eb89e637bc16d8eb31e8e47a47a580eb13624aea180c67f1e8e47a47a542db9e8e01548f4907d1e9638bc254867f093e2ada14fc19909e6))) (q (ReplayFast.packedGroup 6 0x201c46488f3191e322c77a821106410d0e63e8c811242084476d40278612009a19dcfcb10063f7c403882d007e464c24c8876867333346648fcb1e8e201c3ff88f31192202c1088f4b060347a479a40b180021a0c01a89290bfe02c477a8301064347a477c430181623baa010c02106121b3c1258ef4854f46cc0598c9d10fa160489b876b17a907b6000868301221cf40f68db9054e36dc6d4805523d211ec7ea8dbd0b8611e414885ff259a4e82153c6831b7236a48f48dbd27421de458741ed81220004341873d01620a9c0f6800101220fac341809d052222640a882d083db000401f810703da1e5c8d992a927f60ffc88e83a3061a526a153c001053f1e5c14f41c389e635220bec0b11c2d01ce6cf88b5055900e6207840306790006039800100723c54a4a857d19fe3c2c0be8e1d0386105c1a1813d1cc1070e0be8091037f33fc78581551c3905f62be8107038a105c0be4039800252540008073037e33fc7a68f5f038638e4250803906024e8c76e82a71df50c060e180911c7233fc0aa8f4c838733fc7a691351bf23d7c08391b31cfa070c9d18edd1df60a2c3a4828f845201ba0e1c143012106fe039857d000233fc0df93a3082e4db41a192892246070c0c1828f1e923b4c7788e2f093e0bae01d82a6851f33fc254828f059e00f4164904919590b3e715813d1ce10a3e24d8119156607069fc8f56837f01cc0008cff007a02440be84a9037e38bc7a4849f1e8e070418094b5195a0bac9478ba0838333fc79a41bf82fa2fcc2be90ef02f247cc7e78af4831343bc284817906724cfa0bec57d007a3f640839465089a11444ce81c5037e02148f2841d21ca531413f400180e600040be8f150afa328464f8f0708f63c3c90f828f12cd05f60008073031236fc190830b0ebe15f420b87ef0f0e1fcc0088dbd226a35241488c21183e07040be8da8838336d425482ab0d79062600080730382301c27e8091226206220e0c001002201cc89a81c11bf23d340a98141067639f20e0c30b0ebe15f420b87ef0f0e1fcc16794f106a20d4c299834b02fb11ec01f8107038205f48d492db01aa1b845b24353882e15f41a143518afa105c1a1833486971db471743359ce2050479a432189fa44c2163cdef05b63d2a147c4bb096a172c2e8894d051e0b1a08fc0111e79000603980011e2a36642be832d1e1613f408f8091082e1d8467780c504e61fbc24c86e123ca1e041908e1d1ff64854299432186423b2c27580cc823f04fc0a8811e865b054c0a0811f8f8a387205ac8e11e0d00060399135000236ec6a48dbf0afa06ac6de867f0bfe0a446d4847b016a13f48f2811f082e1d8467780c50fde12643c0801f1b1a0c84328921e823f13f423d91351a9211e414885ff0cfe024408f8d55027635a40bc8fe52679047e89a8d49236635a419683e300ea0b046578849023e218a196c10725d2056c196809a816b36f42ff857d226a36d41858417066a2f9405a4335a26a35246de8479020e46cc0e08d6902b6026c295880c865b20346578951072a1872185c7f92366102a0d5c8ab1b510006039913500023d7c6758ce71bf2141c40387ff1eb623cc464880b04223d848f48f3e831304fc0a88e7d236638e2000c073035600047ae91350311069e09f81511cf246cc71a4001835601cc2be9135061611ec19a80011bde37dc27e867f0bfe47940d384170ec233bc06287ef09321b843c0801f1bb20c849e38ffb24290c8620b91b306121d9a0d3d135065a0242000c07303560c2c19a847b0afa00040d39103078e08a419085331c2e0d1e01f893886430c8419d88071a5d069e02a847b014e33847a584fd19de03148f286e108763d6425d91a91ff50006048813f02a20d1c33f85ff052211e40d380990002020c4948807072a52321a3ce7b236638da19fc04105c10cd689a833f06690d0e0bc81c2867f054c0a0833b1cf6440c72d433ba36638dc8818e1686431fdc4648b670a1205e41b3855d211e1ddc7d18ef8861744d4190830b01220cec6f584170afa14cc79a87610fde1ddc715810725d2056c79e84791f462324900433b8afa4d04284817901e23cd41398558865b04fc0a8832c867303c4972430b827e0544185433582a60504196c8511b8d0c860a98141061739c48d98e2a860f3f2c178c8070ffe23cc464880b1e7a32ec65f8210835706ac03982f123d20c1c20b90bd0ec23d1a183c09100e606ac17891e900e6322444f42f185e2105c85e87611e690bc60488c890fbe1fe401f8666835701cc3c1857d05e247a40d584170fe242f47e192db0eb616ec7ab849b019a166c92793f8835714440d5807285e3322445241ab99121fe20d3c2910cfe2034407895111e6488c1ca82c0831337d40bdd1031ded045627b81ac80e7027ca4a807281f3440c775407380e6366407c8073013e307c6df8c2112de00446db8db509de36f423a8da9296a069c6c640f980e636e205ac4a90499025e0278fdb27a101ce03980f9012e027c86980b51c72045409c8e7c822b312c23f8f3e816b02d425585ee816b15fc235875d26d2004405a87df0121025e07c807321a6013c04b8fdb08fe23b4621925b28da05ec2e89499220903e6039809f017b00449f88f3880e7027c00880b9002203e40c48073017a118c89840bd8afe1d74a78910b0b36151c06690710932) (q (ReplayFast.packedGroup 6 0x1ae77d8df91ebe514c76e4015800e000406b869d002a3ce40ec847d00aa029c01e82d5212601a403583f1007a01ec877808508a207c48f28702802b000434e8007007a3ce402a88da800f005400390d30f2e44d42c0887d095208c455840218ef206c2003c001002a1e5c06b80211b6a352403a8007021e004442a85b11b7a0aac6c98605093605ec37c84a914fd05ee6da8571002236f4048830b0e7e29846db410f8042000400a879701ae1a7c8f48da8800f00846a48015000e00446de829108f23634000867b1b26238c07185c30ef236a46db847b12cd001e6c680010cf6001c6dd40218042043c00080150f2e035c0bd8011055616c433d8fcb1f7205f20bdc011097a05ec6fb417d85820fac04882770df212a41188b3e82f7004425e828b1df1043e0108011058e00840088fcb100e1fdc087802100020cd40bd834700224574881826a82f7004433d8229005505b607c8f3c821f376419d8df681df05b47794021800200543cb80d70d3e47a479a8001002a1e5c06b869f23d23cec000867b002a1e5c06b869f01de47a46f580350e7624a40a982d30b3618040be881f004206da077c001002a1e5c06b869f23d23cd400080150f2e035c34f91e91e761cec00080350cf624a416986010b463b1a06bc6a300221a8206ac80701de1ffa00ac00103b2035400a84f3012e1a4c79f401581aa00546df80010d2636ec3468da9000219ec6da849b1b7a17fc00f94b51b19005606a8001021e035c00080d5021e00547e594b5009737ac1788f3a802b000406a810f0cf6067c00a869305ca3d346758df91ec23b7423c82911f7a126c7e580cd045a08ac40387ff100a167c47988c910163ec41608fa7230e012c1df8865102a23ec459887b0b8e476432b865b0ef6180c37a4015802a08c47e5811f82f6200c7ef919305a2376200ac11f000219ec01f810703824f7c72c89670936070c23d8014838337ac18381c2823f3d247a58def1da6168c52a410fa3d21a3479f40d581aa02f605e84f281ab36e406a8001273619ec083803f1e7201547e5880711e601b411482bf1be60a447ac40d580223d5c06a8df316ba0ce206ac10f1e72000400886a30cf6207c083847d00aa0104849896700da08a47e5880711e60b0c1f187f906122d9417780d50eb61b842be80dc821f004479c907f0462070406640d78d2602e2015cfcb100e23cc15f92ad097a3be200ac0d7019a168c76a4007a8a6364a000c007005600440008015226a047c67f810e824b048c6cc411f805652540038d990056000400a832d1e15001e08f80550056000400a847b014e44d40088797000e1a040928cff08d6301c2bd84fd055612f44d085e907ea182c1ec84b5048201048768430848309f45a14125805652540158001002a44d4003812505fa0904188811e85fb047c09294b51b71090601580010f2e440c1858ef52056092c3fe41258002001c0158015226a04946ec83431a91049608f80010056001c0928d8d0d02005423d89670b8611e446a8d92824b001c08f80010056005423d921f22063bc4003811f0056000400a8055226a0a4434080110ae2126c1558b8d172223e49398240800f001c0158011023e015463c8f58800f00ac008811f0002005476d9495002244d46fb847b1b7a473c90f880709661fdc0038c0701223be4092828b2801001e0088dbd239e20147d887ff1016201c3fb880919be338c7a58571093603342cf85a51df2072414590fb04be43dc003871d088a112424486a90136147443582fc849b1fdc8688ee0823f3c1c000802b002a0934603809107d633fc89a8011023e35246fb868100c2376a08fc001005600541268c0701220fac67f811f0d020a4404e8da8866b03e408f424d8056000400a8011226a0d2c6f58f3d0d020a4419a84a91e6a126c1264335a3660cd46d4434ba92a00aa1a1d1cf100e1fdc19dd2b71bb50a7e221844911cd09063cb858102e611ec2a4843a805700040158f11048233fc785873b053e4e8c7658ee109d600ec300882f0c3e08a445c806f1fbe041c84f8e1c853f00ac7888001053e19f4190c0b51e250a7e120802b1e22000467f8f0b0e760a7a120c02b048102c68f48f06805700040588cff005651646fa833b1dee0a2c2548f57064250b481b43219e9238d4250945906422e3219dc1071e7601549104321a85a0aaa153d3fb07424562015c0010d0602c467f802b09522adc118c49b16ad00aea2c80010d0602c467f803d04624e8c015873b1bde3b4ca298ef08057041c3418797054e0c847698ec71cae00ac24d84f111120ab2190c5a30c4222e487c8fdf266e034a118c199016302c46dd817ba8b237d479d8f5723d205ec7ae41c3a8b237d479d8f5705c247a49ef8ed91eba08a47de40b18162070c11880010d061e5ca2c8dc7093e376c300801f1be6376412580411bd647a49ef8df7055604341468b8d14b2410406642318162070c083803f28b208c46f582e11be508c6a2c810706763762058c0010d0602c46c9828b21be3634106cdb903db01041258cad1b5102c60f6800101621cd41c186831f96201c3ff88f30fee202c190828b0c02437c956908f1f6a4ae41068231001220c404a886706d90c861908eea85a31ffc4058807119223cc1a142118ffe202c40388c911e630ec61f821105a10c867e587ff1016) (ReplayFast.packedGroup 6 0x4cd401b425f81d6160211dc28b04763e520b8c73302e1095634d8184848f12341fa424180923f520e0c481038108fe8818d20813b0fa404e42398a0601fc059804722e6431c96790a1265a0cf2116c7690d2a2fb421d422b8c0a06fa0d8c46b00f611ec27e83f50c1617a42bd913107b226240d84229831623b2075c27101d61d7c34b88bb28310846008827105b107c6868933503db168c01b40d5893203520f2c00d1a75076624084b50b9a414a0e2c46b0a0607949a141c38b4e31ea074c04300f63f64042845101d107063c1868d0cdd06de236887123ce15ec27e807b0902262428b81b702dd06fe03c84f7241906ee0e490e31f9506de236807b089e183c23e91e70af621c40c28517096a0ca20d8c4b5030906a61b3919c834f05748a84189a0ce003c73f417d85f22b720bdc05d0bad05b634a857f12de107c9b6416b866e4e1208fc7630a5103be38194ab097d03b6380825481d74404753875f076503769f7844081b71814204406586f61cb403240d581a64b3ca5988d2817b14242a940bb89e2181403c90cb107102e62289158816f1a3c24081790a12268c99f91f3016e004c7e780870ac2114c33785cd01e102de347841304de022c171885708a24b4a058d33f23e602ec07680db06ea503a04fc30904ee311c03b925d299621cc1b887650769025e8b789b1230d01de18481f880d70a1c84a401981ae0062034d4b90951014e33f9017052222fc4268ee680571e5c346809e804f11ec4b38055115d001e1e683d119f10006013800103b2014c0038f06804f00ac0139495000e33fc785849b000219ec788806927463b2c77084eb23263f847ca4069800e3c44650803d0002076404882a51e1a01ac34f857d037e041c034829d038901ae00380b08057001c6cc802b1bc200440b5402b800e36640038001004e378401580b10d3d00ae00380010d1a05aa013cf0f000f001c67f802700d607b4015406b804e001c67f8db8804f009c0159413017a009a025c05512ce502c30d9078804f00ac00380270096000403594b51bd501ae06b869d0afe1d7423593691b9a04fc0488b07278d012e013802b000e012ca5a80550002076406b869d0eba11ac035809104ee09cc2a080a7078101ae000869d01ae1d74235857f26d23bd4881813f1cf5012e0b68027804e47a46f980070022000401391e901ae15fc0258cef082e1d84035404b800219ec0488f571f96201c11c8ef4804f37ac00880350056000433d8f3b0106201c2af8f390496012c03b80271f2a3baa013c59b18de041c0134077806a020c40387f71dd62a7484782c50351012e79d826105e900ae03b800719fe0004025802b0cf6364c6c68d4928a636ec0088dbd08f223542e18db90d26259c23d80d48097015400081d9226a13cc8f1809708fe23b4008846b22f6035c9f7857f0eba110425f82d7091614a2015c077000207640298077000e33fc000867b016e012c07586930172037407780010cf600ac087c397256d00ae0e482e5006a37dc671802b01060a2c11688070ffe06ec47987f71016024416090f704be43ec60383e70c0e4b847a9886b227a416a06ecec71df212f406e81bb180e0242075c0eb1de903be6ec91031db503ae7ac91031be5012e000804b0d3902de00891e91dea248405b8f5681ab364c6c68db71b7a00846df407780ee0c5400340779e7201dc89a84f30022351400086930cf63cdc79e8eeb1d9e0a3407187791e7d01de000800719fe3ce403b867b1d9e03540088693180e3cf405c8d45097a037488180e30ef237c206ec0ef1bb503567758f3b016f00d42d189db06d501de79c800719fe000433d809100ee3cf476784bd00961a4c0dd80b880ef19ec008868d1e7e00d404188070abe23cc53380b70e7a01dc6e540b785e637d203bc5a3280d01be037949d21fd012e000869f0cf63f2c403855f009602dc03b8df51bee37642ff9300816f3f2c6778499023d01de02a8fcb00021a7c2bf81d9012201dc23d84fd1312069c21d91e505a212ec8d480d480ef000403b80b701aa0b4205bccff1c6a02dca0240d590063f7c960821080ef015401f810710b20d1c89585e50e06502a025c04b1f9501ae23e80552126259c06e92bf1f22379c3284053812e02f200ac0d50105001e0038015007352542794015800e525400a806b007200043cb83010d3d00e600a800100d61e5c34f91e9000e01dc7b290ef089a114c4b180391e761cec254823123d21e5c02982cf16ce0e9455d405390fa01462c08ab0807343bc01e81d9020e01a400d805300a2430489b80d300720cf47ce81c50bd6160203bc06b002a001c0cc809100021e5c34f91e91ba101ae00a806b296a3cfc0358015296a3cd400a94b51e76000400a867b000e52d49d18261012201dc2be818905d101dea5a93a301221d0433d8f3709de01cc775406b800219ec0358015000e000433d868d00ee08c40878001000e005401e80eb00aa32b42f28fd5089a43ba075cf3b000e000400a90ef08a2113401e81d901d615f44ce91e5047d03ae000867b1e6e13bc07540778d1a00f40ec867b020e01a400d805500a60144069849926aa25340e2857d00ee043e7a48f4b04b63b4a03bcd45007a02147ec8451020e06641538be900ee3d7476c81ad1ded01de5f48d451ce201dc1238ece81d737ac79b8db101d5))))) (q (q (q (ReplayFast.packedGroup 6 0x1be12c806f0a22001415982bd04b61a540b690dd1a7e049c60391b303ed096e86e81e484b33adc037810d81fe34e2037c06f0a22024c00240db81b6347a037c511000a01bc08641bd893e49aa086c00103e501be0868511000a0acc15e81bd1c1a310411d9423012238ac03787dc8477003471a4109a84604220dec1bd05660af40868511000a08ec125c51103e6001211dc4790476036c775423b80aa03b40378532837b38540868511000a06f434a82b3057a320c7458bfd01223b3c03782118276395a0dece8b001a3b62086cd390a220014086800122063a4a086c2b3057a043411d81bd0dc6475c75b82710dc61da4281841325220b7c88c89690dde08441928316837b144400281a71d6d043611d824b1d6e09c43b4846b082644641d98ab522c606f40868aeb200650aa125c511000a069c2998e10847714449f68004834f00347ab4175806e00a40ba81a683874d941e788a8834f070c7b3819f0c960444158823b0556069a11dc2370692004c7eb91b702b60d9c68c8d1f08f2181414a81c904ce026a11bc091040f051c68741c39ece05f20d3c4bd146105f698d8d0e82eb0b6401e846d00f6192c0be8175046e069c92481c30122523c76c8ef722a2056c0b28f3b267a3d4423d837505ca259c2e58612838711b41c18f6704fe051c70a8e170392454410381651c7250d471841a7846e070c048948f1db23bdc0d38e78838712f432582ab08da01ec1c183e90476092c63d827f04b2314472d8c5522a2070c0b28e7105ca39d212cc383033e057451d8b1f14f9092e1c184bd0c960aac0cf8a7d163e28ec0ae8e8c847704d472b42379e22523c0488f67046d05d60be84bd08f211b40cf8615049619fc12c8c7b04fe0e0c0ba85031412075c8ac815b074a025c65791ad07e63b720bac67f02ea437c04b815d1cb505d633f8479190231f47638e57235608ec0ae88b5108e16742d0817527424d9c27c42598cfe11e42368259190231f476391ab047622d4423859d0b424e849b393a50e663b748d68ed5050e030212cc67f03e2437c94d424b8bfe11e47658ee10392434496890b7107e1ccc2768fdf232612649ce417d807a165c1a48f6711ae02420b4c1651ce9012e07e817c805336d401b804b1a0208346808d8d1b3235240148171230e203441e92b71b2500a66c68d491b320a440cf8db9183e30843258d5501fa364c1558a63146245441408da902ca05742358db71ad24ce4996934d0c4a18a408983230051012e68080371b72307c6108251049601040258da905c20154429810301be05a41348309224e399c2d985ab057d012e6dc804104a2067c3258d551b520b8402a8147012209a40988d69265a044c13594291faa012c1669252849700dc6dc8d491b1a092c0b891511b2505c60ad815d02e1092e60f8c211aaa092c2358695028e02443b4827118ae319c5f68467096236a490f848b268604c46b4424b9aaa36346dd81b1a582061644387f721a2364a0b8ca091ad105a60cf8cb881bf236450492a9039a4a7a01bc2e9000a00dc7598f3501be038e0008d3481bf165c69a40379b6a001617480e31afe3ab468a81b11bae3a641488479000a00dc75a81d71c96037c89e880d107a05c40b48e8a82e34544747403780aa216474c8c6d18e211b403d864b09fa11ec172921f12ce17f40e184b50b86172c75c81850cfe15e42a486571d7a1a7c69988c31196254442693a102e20b02002c03d1bae06c474c846d1c1a001401b8c6505c2024409d8e4b265a044c1918a9f267a0dec3928ab4806f127c01e8e8b03e23ae4a4780911d1e0a640e4803708b6081c2cd834f1d790016706849f00aa00f40d88dd71d320a446368c7108da01ec325847b05ca487c4b385fd096a170c12d824b05c23a3c15580fb000a3ae42f48279096209642fb4005852211e433f865704760014461425b9d1607c475c948f1d1e45c404881c90772081c52e8ebd0af219220f8c67f04b506c62cb8d1482d3319404883911d1d038e17482a719fe05a46858cff1a6211e47f18f0119fe192c6028c011a4e34644b781b1052234fc0718d3682d333fc69d8d0b08f233fc6018bff03e2349c33f82f51a3231940488d1f235605a445a8d1117d60c1469f42f599fe07c4693867f052211e403a85ff08da007c8b78499116a479c8e488911a6e15fc5f78d3e83e333fc2368ca7114e3f6468f80911a3207c468742a785d235246808479183e308400090dd1aaa36a40378d69054e508c91242a79842307c0008da900de35a4a5a8d8d00aa43746aa8dbb0bfe4b042d188871102157c8558db7054e36fc33e8f951b250bce0e482071a7d0bc634082c081c71a043bc80e31a3d0bbe1558a7e85d33d1c16c8db885cb11ec27e83f485b333fc69c42d580023a62169c3f300c10b4614681ba859f0d3494442c78d2e3c7a162d11925b6059a073c05508f6029c03d8041139a02cc2849173030e039a15fc309124a1ce2153c47b1faa106c21d42a5a55e2c54294404580fe011214ec78512d10a1e27a932a820b11b49b44071849e0242037c071020a0944037804b269e17443fd4273a18220da0d4c03d02f206a40789038835300f494990ac8317179c0c581a9267909ae12180a1081a20ac2ee9429179d098623688a683071a3c1e4401b8826529408381831372006c34c4037a1a2) (ReplayFast.packedGroup 6 0x5206dc0db0b06142403b804481d7340401a80ea824b00147888125000a349c15180051c3a3b2c0fc92c0824b04940408005011e06fc0c6851102ea3194048821b034b11b463284fd139a02cc0f790810a9a04120c6c125037e00140d28c9f1a4e3284785849b026e39844e68509031a061c0348ecb232607e6126888680d302cc034916103f20b9c19e906b039a134a0dfc5ff010200140288479011e0914288846d02ea075c95381bf012109162ff800508f201d40478f0d1e1605942778245112906fe7868e61097a06fc7704125800a0492143c0fd0a221274254826d94fe28cca1982af0666044e1918112806338bc018810c84d301548c5425f919623244268cb32401096e7b38d3482d304dc0a68d68812705740b4404585560fe2002c0450126001207cc14d1a69028e2bb85731e99011607c80050146053400282db000a028c020910319223bac02a814b012204cc0a28e5b008a385a07cc0f9000a028c0a682da84a3009c7a24219828a086207cc00504b6024c00280a300a2023c12880f92206051470b803f27be097c0998e5b14124dcc954425f804e088207cc0f90009096e8818ef484833d5c71993f9030b127c066416da6de23d431140a3800a01440f9406f9cae273476a400580de353c002406f800a34041218041011e00a40288d7f0a22308415982bd026e35a403f8db900de02cc6d4805527fa053c0488077224e16cc439406f811e00a402881ff1afd00160288005014601bc24d816d1fd623a20b6ce8b1a2a3b3475c8feb0bfe02443a0820c8147001403780a3011a049e0a48d0e811b053c04640a380a2028c68a406f800a01bc0478175024e165c79a400580de11e403a808f000a00a46c68d010ae6126c12081851b761a5412f809104e2364c30281371ad2096c6db816514c246646d48733096605b212fc08f0052053c002425b804e36a2120c08f005200140ffc1491aa906160c2919280df01bc69c4127811e05d469a406f80a236e40378feb1ece02447a3814f1d6d01be6dc806f0b1a0a1c04840a380a238340aa808d8b1a0242037c08f02ea3d1a028c1ff024e01440cf808f03fe020400280a3011a01d412f8d370936159468f860502ae298412d809080a3192c046806f014607fc0cf808f0102001428884a904821594125849b04da144412182c700a1090669b83ad1e9d08ee09e8d0e83ff07fc000806f1a023f8c051808d000234dc2778d2708f2090468c41ff80de067c047864b1e02001468083ad1b71028e047819f006e024c000819f011e00dc04080050c9609a49c7406f80de028c11d82951a76023c0cf8081006e023469b856509de126c03a85ff03fe298442187330e761d0469f80911a4e105c13a83b306ce423c68f429580de353c11dc0a300de34ec047819f010200dc24d808d1a6e13bc11d8d18814701bc0008d4f000201bc2c68091011e067c0408037011a01d414a8f511db213bc0518ef6852b126c2ff8741041a3b542b28a60841b168c9dd9192813319ec81b802e80df0264159800100de340204cc125013206a60f28d008133067c0478005011a01d43258001013236dc01b8dbb0aca126c2ff8a610e761d046df80911afa36e204cc00104d2069a046c099011e067c1068081006e06a423c82b7052a024413d8fe3011a34649a08d1109e209060d68d1e8133023c0cf820d010200dc24d81a908f201d415b82911a7617fc33f81f11a320b0404892a7089a0b848d98d1109e214ac821880d1a62170c120809885c306a4047819f041a020401b849b03e23464160809104ea0a4415985110c9612a4166c2ab167d0b06047819f041a020401b81a908f201d48e384ed09e234440bc9095057f055468742b7811e067c1068081006e06a4693829501224a4c7f580131a1e4d0409ec13d1a210a56047819f041a020401b81a9052a343c153d1b30533050c6884295811e067c106808102aa00da133c5ff26bd08360cf808f041a06a4049406f806a01ba0d4c08f033e099c01e8001252606640cf808f04ce00f400092930122020401b82870b2606a45f9428782aa38ca116c2710459039e16480e680570044015426b865e0ada017c2b3005d07ee19281fa84cf083400282670c9609a6000800d281a0eb479d4267800a4e3c000425fa13a0002106c20d1a01096e39990d6841b083400242599c6a387461d8c3f0029092e0a98d0e847711e403a85ff0475067625482ee81b70aac5404005800a02ee0f98d7e800b11e40ce80bb000a000406d410d9992333478580151e9103ae693806f98062ffc00a8d3a800b067403780050496043412c84791a3e0a5460784f109de03aa12cc03f0b25092e79c90dd1a61006e209803f0036097c94440eb9a2246cc69b400580de001479a8d35007e164c7a340bb836200a40ce806f000a340460f8c2108f201d4325803f020e02ec209801b284236dc2c084ef01d636ec2ff849b0477222c8c940bb88f202446c980a3017613bc6b491b31b6d01be002806f1c1a3acc0a98d7e82db2fb490f406f800a05b403780011a1e00040a98d3483ef000468f406f82da01bc00281f71a1e102ca11823a83ef05b40a9800500de05b469a8109001a3d220b6c06f000a05b40d8c0011a0105b66808d8d02da36eca11840a82db06c46aa406f96be00161258511000a01bc093c0010125)) (q (ReplayFast.packedGroup 6 0x1b341f483e515cd00de247848d297a3e2c22340318ada15cc7a2401fa0624c0c097400f803e003c687401f806e003e24f801f0222003c254924c801f00c4236801f1a7234c443f800f010d007e00f808d23d2052479a408d803e05247a3401f811a47a479d808d23d200c401e8003016a02ec236807b089e17f424f80bd1e7e1a0c00f831f124102f62bc816f264102d60188003056600ac2c480b5017704c473840b5a492041499086e706f252f4256408d80620234240803d23123ce2046c08f1e7211f402a843b02621c0c73b91b726663f5a018d3c9006200de01b8e32806305140d54003800600c40028f128063000c69380b50007000c046803119fe01b60028d3c80070234001806c811b00c40468f6719fe34e411b8349001e21fc698402980fe1204014408d800601760d58d0080a315b42bb8f54806300140188f1300a200c405a40519a4e00c6001800500ba3d2c018805080bb000c028808d00060174036c0051b79017600181ab00a334d468088e91fd6049a023c1371a21011624080bc80530bec281807f162a4702001c00500063d7479d8f5723d234ea001c0030052150c001c003252e507402291e91d3501160028027828a38da001c003057a001401383210166011c01a804500a23bac66086010106201c3fb814d00624aa4504916106ce0f5c326826480a3090c023805501da47a4429806d0e42040c04880df100101166728f591e7a0cfc02a81030216037c142402780060af4002808f1a7a349c07c8d391a62301450482390a061a3c23e90f3216a45cc02e819b1f7e12940ec4003804e000c2a180298052505c8f4944e805300146354027800a009c014892124d6090424f8037a3d238aa014ce37037a3b6a013cd19257a49aa001c14d000a023c0148027007e02cc0a680351242473c93585a3100e1ffc402849909b21384264882d1016209c9a4803114120364001815b05ee06cc0ed81df001207240728095191e087a018c3011e8d009e0148edb1e9649ac50485031e7a12648b99387004e066a014c2bd1a7a02cc69c8d311a32301469a847d10fe49ac50494c1001e035200ac1331cad00160288015011e00140f98036800b00140188045017600a400a805108f23a647568fe31d1e00f474581ad09de09a475a40bb8c96001404782ab006200a4288801500a2383425e849d017612a459f82750183055404840bb9d323a3c75c93071d15011600a80511a2900a60188029002a014423c8d151d1e02ec8dc80910286392c7f180451d1502ee7478c7118da11e403a8eb90cfe514c74580bb1c96050c04e40bb8a22031c80b91c7116a13b47d9854e8063005402880ba8053005400280511d3100560148081002a0a440758031000a0144325808f024612a40608e2e805303ac0478029028a440c0188e16802b03ac047810d005200c400a80050246387c69494830639048e075808f005200547f18174821b00c400281451c3903ae0478005093600c428884a90c960aac25e8a7e80630054902803080a746e44744031811e00c401491030266396c04780310052440c00a8051185a468c64e80b300fe3bc468f8c910a064aa45048cb50ed21b8c01f90c1227e45cc0e284a30d9241ac2a68b3926e205b418980d08063053447480310ae604dc2888291002a001402884790c96023c6808c21183e35a404f8d8d0556364c54081ad0a26162c3af8a868063023c0188029000a048a018c00504010056028808f002a00c404080530a2205d4632809101d6051c71a40eb98ca024404781351cf2036e0d281d680a700540928291000a0144325808f00a612a406d80c11c7d036e00a8053029238d2029c0151e9200c400a813700a6036c73c814f018f031c04840db824a04dc00a8e7908f23b6477b8045808a454204bcc15074e0342029c0151a7501161c581ac8063005404780310a2200a48818045028a3862022c125011e00c428880290266005473c8a0902b642648c34031802a023c01880450e0a00a2022c015006212a40928291000a0144325808f01b603046ad4031802a023c018802922063bf2018c015026e00c46b891031cb900c6022803100a2023c059814f01220c2403b8c47193a155486085090a1649148d1935529961b2408186e7067a0dc498b8a6b07610116047864b000a04941488044809b29a40e18a628063005411f8d06802b04940478015010200c4288817518ca024433f85ff052211e41f48ee7195e2124423816502c6254440588910c3a2fac7cb8fa704ce3e8c2ce804d25da305c2e34031802a0494018809700a5030607e849f04d9014e2548291000a192c047823103e23b4c029809104ea0b3204bc031002a049412d80c11da6025c0ae81651e6a094473940c180a602769d1809080a719fc1488ee7108e46ac7784031802a049414880050c96023c24d8137018207c40ce805301224e8c76a806f1cae065c0ad8367230e3b1c406883d211d0056092867f0bfe0a4423c808f002a144401480351f9629541e3809d1252097c40385a104ce3e8c479927b0e2e4d9c4564015800a023c00a80eb006200a2075c015011e192c0288005024a0a4406d82871aa9036e002803502a60962060c4ef01810056002808f002a00a401a810c802b00140758051024a0a44325808f0ae6014c09b809101b635a46278c53006a) (q (ReplayFast.packedGroup 6 0xa046c74029800a001c7ae80031c6e001424f81451b7a319476d82eb1df1007e1598dd4801f0a2c0b2847709de026c873880c800f00a4003800f008e34d200cc2eb1a3d003e00c80030566023c0038029001e02cc018809107d200b40748fd908a6007c05194888063003c059801900060acc0478029017e0e0c018804301d227347ec8085032e114c1d283a1073a007c75780d10146162c3798a8f01da0d145634031800e00a4016cd350047053468040199a72001e00380291c76003c0148007003200c40378f6500ce3ce401f808708a6114403d80032746008c051858b021a2912011c481007e0acc04787830d1a01a40e080230ac202b42e49171066603c468484c1005a034c06c86b100c6084c2df807702ba068c73c8aa7154a185c5554077949228dc15d8a3e80cf003c01f806f010e114c00c80070052000c159808f209601dc03380a30b163ffc55183f31e9a04dc73e406789021a3448b806680ef00c479c406f800e00a40b480259b6a04cc73940238d1a31743c1803f28c6120401193750ac20cf42318b1c804700fc078806f1a12034c06c80251b06008a037c03f02064e1c89b8f9c804703c426086c709d24124011406982161c24129830308220d92033c03f2436064a018c0190902001c007803f0052000c159808f23d200c4043845100d2019c2ae88c10f063ddc0518a99148a06840d18a351546042c2144067811e01a401f808708a6162c71d91e900aa00fc15993a3012601dc8f481190f06089c164807b090201540538535007e02fc159833d0416175458e82150cf60a2410b821d00ce0324057815d1cf201bc86f8e5a815f28dc52382ff1479024e8f48055064a3e6a034c03f010e11448f484810566412c71d93a300d2024c62688c50aae095c06b878b04d60352049d1e900aa12ec0c9807786623e6a034d1e900aa12042c5854b189a1104825803f010e114c03d93a322e2095c81884fb005a019ca2f819301921f6c3f39376806305a47a34019800e00a40478093032a160c0188a44800f003c0148003011e0064034800680eb2c748184069a34627340c3850922e6456424080b300fe00fc15980871eca114c034801f0146162c4c4904914b601d429b948680eb00fc860839d09d2031a00fc50909021e0c346945f163a007a034c03f010e114c7b29173016601fc4b180691e5a09cc13f40078032003c059802900060acc047807500ee028c2c58f3f07e62a8c0038427218210a203bc07508e20acc2848481016601fc01f91a3267e45cc2a98187218201dc1408f390d1a06d42749049167901d623882b323d23d1c2b9848100aa029c03f94430a1202cc99f91730aa6061c8608077067a0a04626854b14dd00660078019011e03a200cc0290b06003c05980030566023c03a80a3003247a479f83f31546109c5b690c114d6148421440198566006406b802f0d063d5a03ac02908e2000c1598797005600bc7a78f3900aa11f42c1807f0ada0594522807512260fd203ac47702ca11f403a85fd0cba19842208a8109660a2c8cc8ef0805302ec69880030176003c05a8029017a34fc057815d1a2102f604784fd09020ae42bc832910ea12ec25a819306560f6c075945f0d1a34e2014c0bb1a62003c504815b011e468c05a8003017600a469f80af9a760fcc341895f1a3d00a627e84810af2262401480af1a7102d600182b30a2202f405a856d0aee3d3c0158f54817b003c04780bb1412290c07980f5212634c205dc0bb1ece003a05dc0bd1e76023c001800f017602f406f80e501f23cfc1f9868301f605c44af8d9281f71a0c1f98fcb100e23cc14782c281f3023c05d80df017a000c07d80e5021a03e42bb8f3e821b057473840f99e7e0fcc0d9882513c23f2c6d440e5856615e40b78875247a024458f8f2081bf02f405d8003011e003c01f80b31412468c0c38f3b01ca158c2bb80df01a603440b78d0909a9037e50484fd22e602cc03f80df1e7d03969548a09016600fc15980e501a603440b7911d061a0e8c79f80ed82ce30dc57f40e59412061c27e9173016601fc159810b01be10a40728cc10f6d039615980d71eb60fcc3418aa681bf042c27e8481007e15e40b78329131248f429680d9185641ac3ac84d3039a347205ec0bb0006003c8f48f57056602f42408055014e47a406f85771eb60ca425d80ed20f502f62408055014e00fc05e80e500cd03b62b1808f065221d425a819306560f6c1e883d701d6517c26c84e501da4b6c95f87d5247a24aa076c7830fda24cc55c8527255d03ae27e848108ce114c30882a481bf015406f907a81cb13f403f80b3141245cc06884d7030e407a06fd1e900aa0acc0028103017a424c06f80d71f923d6c1f98683154e2b145398427075620d40b940df811e1e5c2bc88750f06064c56583db07a20f5c5408aa315320a2c1f4867681ab064c1ed83d10045031e54082b5154502f608581030902015405391e909fa00fc03f80b3141245cc46c9443067a08742ea8c4d03a2085425a82548177003c05d808f0a2202f405a856d1e6d02f601f8a092436290a05dc0030566023c288800f00aa47a405d80b50ada3d3a05dca092552290c54f83d7066e040c135842d04ad02d604781950126000c0028a450b121e5c017808d8f2e023c0498195148a1f843ed87e70f9e292c5268a3f149e) (ReplayFast.packedGroup 6 0x3402018c14d005b00a40168d7f04f611bc46f8d14805b008c0a98e0c804700a40168023237205340188309205636e2018c04f026e36a46b488af188500be7ed8cc0804700b401491b9004500b60148ebb1a2a46e46bf8c6d18e20504725919f1d6a11d42778e8f013e06b4745402989e623a400c8d7f292a345200cd16b0121002e07184f3001600648c681b08033000469e800b003200a40168001049500b658380011a7e0504688919f222a347c01384ed01c1006601480011a32043c68f400b89e6002c7f181b1000234d4000824b000234c400080910286344452091e28017000469e800b003100ae9618298803302440008d01258648140178d10801707dc00580011a31002e302809102ae0b4478540078e8200161b48a188007006400280070006002c71b800121ba03fa005c005000e002c00180011d9a36f40848f588017002c00c80010005002e00380051a7a002c001858d0332002c2c6802b000e00147a580c11c6d00ae0058cff0033001c036400b800e000c0028f5d1b7a0034004c0011a79001e00880071a76001c0048003007a000466d8cdd14ae3d5a003c00300560acc000800b1a3230040038009005a177c69a849b003100b615980011a1e127c00c400b800600ac15980011802001c004802d1a6a002c04882a705660004600802d1a6a0afc048400b800600ac15980010012001c600802d1a6a126c04792a708a2114c02491b31a2213c40188d1f0c02013469f90eb1136002a026c4810d1a1e0c463807528bd00c600180310055012600192a708a209d415980011a6a30046028d0f00922fc409e817925220b7c10480b08093000c018c2b3000234e2016cc65036d00ae001800900520af400384811a9e00ac0db8091005a010c8d98fd908a600c4347922b009a0124090404d80520af452b8d34806302447a3803100931d0424d820d0286180472d403181fe3462016c0290056024415e81b7005a02dc5f98e2f027639ca016cf4701221d0476b802d02aa385a016c60104620832015cca70b1a3fac69c802b047634d2015c2b3057a1a3c137841310ae0b8c045844d08a2114c948922b0479001e0048003005a00c402680071a6e34d423b84ef047600ac02192931a9e0122003c003000e0002026c02d1a72000c00080090b1a02447a3800302aa03fc7194031805a00240018031009a114402a8d3105da060c000405580623ce2026c00321de34dc69a8d3908ee0132018c003001200b40188d371a6a34e423b84ef009a00ac6a789751a3e34641448601039242da026cd3709de0134015c029005634fc341873b00e6347a026c08b114e09bc024c0711a3100c623e800121de0b2401e805508a2114c05389a725220a6c0188581269e0cf42ea8c4d08be19e41ff812c80631a44862829d0ce900b60048cff009a34c40018cff1a6e11dc410802d1a2213dc018802910fe01248748d1e805b11f467f846d005a46dc7eb8029005605dc68f8d3f00ca1a0c63294531a3100b6236802c809b0b64004403188da33fc6538fd9012200be09d8d0e805b3f6432740298002349a013c0011a6d002e39d88b68013000c02e8027000234ec693800b006a020c3ff880b100e1fdc68f828b153a423c8c28477001234dc04a91b3023a3442005c0030002349c69c8d3110fe43cc2e680490966347c687849f019a16742d080350106200c7ef92c11a721ffc40588070fee23cc2af880917fe300c001828b153a461414f809508ee002c0e5848902b634dc4df8d3f0d060ab495692b90e6a2232013c05d0006079400181a70006001e3478b76800700140018ebb000e000c68a400f80fe140c1fa4007919e000e0038027001e000c002802f237200141938e7a804f001c018800f801e001c0018005004e3d9c0298f4a804f001c0368007004e0014031402799fe003e003800f00d9007e281807f07ea23d408d400f801e001c0028100801f001c00281f5000e000c002808f003e003c8d18503227e45cc01f8a09255202cc22d807f19ca024465a86e3193a43042a684a320d64dc436480d116720e849b7401f8a06000c235800700fe001404783f5003e046c8d18ce511e9007e003800f800a009c6de40078022000e007801f000e000c159800500520244016804d008631ec0f18503016645cc04b404d800e00a40488005046900b60028007000600a400f83e30566023c77c828305160132014c01f07c600140038f5d000600b423680291cf605740188c7b07563be44af8099206e46b47b04031800a057a014c005000e3d74001802d18ca3b6c0148f611df2180414590f718364d9a016c005000e36f40a28e3718d6007c1f18005000e3d74001802914123d8477c815b206e257a00fc005000e00b40488129003e3d9c0028007005a08d4048401f800600b404883e9003d00b6003800305660014047800f005a1a7c7b083f3206e0aac0f38ef8801f001c0028f4b001e04dc73d400f800a001c7ae8f4b000600c477c800f1ea6019c69e8f3d01ce3b6c24d82ea80cf00140038063839e3d2a018c005000e03da016c761005a39240038005005200be73d81331b7900b601485110f2e001400380031ea600bc2b6808c80531d8400280071eba00a42bc8105247a36f424c926b1db634f47ac94b51e7900a62818005000e000c159808f005201ac0eb82ab1df2)))) (q (q (ReplayFast.packedGroup 6 0x17600294590046017400680050142000408d86e31c9901760068023000a028400080210eba3a8c02e8065002b00540148eda802b3f2c40387f7256e0052032cebb1d16392c75a847502290176006800501420084011800100ba3aec7258eb5051a11d411581390122006c706405d801a00840118c6b1f961ffc23580790c0a051402e8e7508ea217c276853080bb181409f93eb0122006c7184021a8b20012006c0551b72001402a80211b1a516401185b1001a1d74606834e801b00140508055004236346de828d28b200046bf8023001a017408d86e31aaa109c07e849f15c62e1ca19917b02260aa202ec0551ad2001405080011afe080c02a8d69000a02840008d7f28b2006c19340218046001402a94591b7a0a3405080011afe4adc7d98847004236dc751805c804301546dc800528b211ac6108c1f08ea00846df875d0d262b3a031c47500431a04010405d801a0bc46df4055800a5254a2c40538046013600280458022516201ec5af0009008e00180050142008a00cc019289635fa00cc0190067080c6b440198a6604cc701400d9b320fcc6df4005800a00040068033000637bc00c8d488067000c0028001001a35246eb8c2d00060014000800d1a92375c01981331b9900ce0018005000200346a48de1186230bc2818033255202cc8b98ddb06ce43047e5906b100e23643fb81c723d647fc02a40338006375c0a28dc6801b000c6f98003001a00f40298df6801b000c0028001001a37bc026805d1b9a018c6fa8dd908da375c6f0803303ae4b5c022849903e237da019c0030065018e0018dd7231a3d9c019405d80060174048803d0595014e0018052807b000c0068def009a00f4a478df5000a37846ed93071bb101760018005000204d46eb40559bee00446fa404d800600346f780050002375c6328091009a036c09a8dcc809b000c00280011bae00346f78c65006702440a38dc6801b000c6f980030a22014c0054005800600cc6fa8011000a35240068c311be61a5400581451b8e02246164033800600cc0264053a3d237aa019c0530fee00ca029c003000a0dac6a440338066000c0028d49029a0032019c003105a157c0028d490b4600cc0298003000a352401982b31bb6000c416855f0b4618040e481dd23063e548ff861f03be0d041e1820f0e321b641198831106621144499143052d014e6ed860103920a4a002c0031a9e37647668df50b1a02440298dc70b46376c0018f671bde1d040028a191b9a0d9c05c8fd880a7000c2c6809102aa33fc6f7400d80060034026d37d1bb100360018dd7009a37e40068df50022011c029841304e2508c3b48c071d4e0b12029c0031bf200346fa809100063b346a4804700a6005c34a8df280a7000c618868502a2371a006c00300a6018c0018def012200340aa8d490332371a029c00319fe0172026c0031bae015467f8d49009a00346fa404d8006375c0298dc70d2e013202ac00300a6371c6f780c10006011c0318df480a7000c61880531bde01542be800b1be200446fa824f0122018e2c6805d801a352202ac107272d014e2bf82ce809b000c6eb841f03aa02fc023857f17fa1d7404887ef0fe63f3c35d81ae807300e47a5403b806a00ec6c640438076020c4018fdf196a1da423580a1000200442c480430a063cf423f817b243d010e37184990076004421a859b2832010c30281bb051a12f49f88f068087000c0088ddb27e23baa014c003002204cc6e68e7b014239848e788070fee00a2003c0471a6a001c6878043009a052468a404d8006342c961813c8087000c68584f30352345400ed3f50049001e00180471a3e342c2798d39000e06a468a90010049001e00180471a76342c2798d35000e166c2d18d19003a002a003c0031a1613cc7f58091000e053c68a4007800634ec68584f30352010c6a792932586346404880071a21012669f86931a71011e0018011001500e601c8f0b000634d40508dee8073000c159864b004500c61249072805b0bcc68f402b8d861abc2d68af280534adc72d401b88d61b5c3b48a5e801700a400d80230016163468540298036008c0058df71bde126c0488d0b1d9a37d42ff8741041a353c6ec401b8016006c6a4800b04b9006e0058d491bde008c00d8df5001a006200dc00b1bde352400c800b1bde008c6178c311a16006c9a34023801637bc0118dc7005205246eb4023801637bc24d80231bc237dc0148dd700a637d40f88dd9029e0272014c0011a15008e0058def1a92342c0008019829a375a005c00b040a002c00c9121014200a40cf8573005a0ac4088802b0452008a016c47f03f623b47ed805b05660af4021802b0166415c3a792cf1a9e074a015c0290142011a014c02903fa0284961823a8053028468a8feb0122028401540198032002a012c0a11a76056469e40238b0612a41188ae4803300640508d0080330064050814d1a29006600c80a11a0202841254019814206a400c827105660af40508d391a621a5455f40198122154405081eb1a01002e0058023003200e469a401980323acc10c8db4803313cc69a80251e963c2c6da8ccf1996006404f8ed3021e3bc200cc0191b6900960128eb28047002c2798023005238740a48e988053008c0148e9923720802011c031005a008c0148049290607fa024c231095204441588adf04f6) (q (ReplayFast.packedGroup 6 0x1bac9434015800e004c68c82770ed2004469e800d000600747538779002e00546938c970826098c0b340158566004c68c8277000600440038ea7003a11ac3b48d3d001a035c0b0803119a24a1c6998d1f0a5e0a345a28a97277a06e405240139a7200440038c050016300469e8d150006009c0098d2712de0082009cd390d2a002c68a80031802001c00b85ef00390016002802d1a7500160028013001a00549f88d248027001c7b38261194e024400a800d1a7a347c6878d19002617fc0f68003258620a401393eb1a2100560068005000e06246934005801a001415984f2800b006c00340038006000400a4003a4d200d40018039117a00dc01a8483031e41dc0024039806a08940014037806e06042be93d91efe016c02c805709821b1c4a68f24806f15f40c08e69006d00d601a8037a26a001a01ac88300fa1314279401d9a7e002c0008ebc800b1e3c0c8801c800300140004027804e001469b402d8022000c00dcf67001f3f8c007401380363452007c00f0046004c01a802d0276392a016c035005a008c0078210805b00d4011800f0022011c67f8f0106ba34f469c8c010bde00b201ac0131c1a38547158e17002238dc7808e1d001a11fc934801911da38c416b8063000644c471c40138036008a007c04700460e0c281800f2102004c833400f801e00ce44e800c801f3d9c00692c31dda33fc0828023070608bc281935908de475c2c48d3108fe003c01b860d0c16189425686e1006603bc92d40339f9e53743294029890617a2011d18d012100761ee80a88033016c06e400581420012005c01d000a011401181450032000c00e8005004600d405080290016013c70e8e371c2e020c302828d100e06ec7198e2b0fee385492d818b00a900660cf8023010200a400c4023803a008c0018cff1b52007400294590142008c0018029009e002c00d809108fe259c92d848b0066140c65a869b0156033c0954029803a001400d809100520114002804f00fa00fc49f800b093202840018f67094a128c6108d991b7a5164235912f009636dc01c803b1b1a364c95b8063107e36fc7ef8db926ae0d3a01cc7690946129403e893f04ee0c24579811700720edc3f38160807311ac252807d127e05b43b48cb50a5e140482a8b3901961b52014c01d000a013c03e803f127e002c24c801b0122008c00184a509465164066846b0b3600bc47a8af3009600e476780430051008e026801d803602440038015004600f4653801c807b00542798023800e006c048876908d6008c9a1803d18ca46e413d836f0a6216642e98501070100f6003846b003602443b4802326860c3a011cd3900360244011803d000e11ac00a8c051802010469b804b11ea343c098889d1a2101060208007002234f42358769002a01f429a80491a3209dc35c8d3f03d20c6a024cd1f1a4e004469e92b700c61fdc69f8807154209ec7e58d008083001c68f8d27002234f43b4801508b6120c02f86b31a6e34640318048807b12642cd801b012246340668d008047001c2358c05002a300400d8091224211fc0118feb003e0c3a011c03d00460054890805b08fe001c235807d1802006c04880510dd6010412384ac80a3001c6338d388083183430586eb03c208b42de403d800e11ac00d80910ed24d0c688803d1fd60b7201ec00708d6006c0488769268605f2011c0070036024494c8d38803700f400a8051000e008c68c80411a4e098400d803d1a6200f48f1801480a300f40208d2700463464003846b114e088a020c03d002a0acc27980111a7a001c0118d191a3e2d0402086811a7234fc58882790445010601e8015056613cc1f480231a32001c0208279045d010600a82b309e6004469e80611a0100f6011800500a65164028803d0082052c91a404180160014255802f11ea0014008800b09461294020804f007231e479c40559fe60cfa028ccff02963632011c023004b014c0034023804633fc002807d009e002c0cf8025007e1294251893f28b211ac0a58c21225e3a54007847f1b51012e03e85b6807311ac027807d127e11fc7ed896705ca11842e58654804b0e0c0ea800b06320014050827d02960e0c0cf8d551b320be402583e901862d22011c2071ece088a010cd3f00c6347a00dc4f305420094279400d800a0052005c005008a0032001c003001500560018d0a801b003402a8d93002a001405080011c9a006c00a8039001a054c70b401b800a516400d800d0dc6396a00dc00d0266001405080011d1d005600a800d00aa001405080011d1e08846c9401580060014005811b28b1003602a80050142008c00682d51b32516400a86e30b9d005600280a1001a01546cc8c2d05a9003600680050142000400a8ebb004600846164015800a0054006805d014200040288ebd1f96201c3fb91eb0046516400d80911d42046c0a28e388037001405080011d7a5164371801b1cfa04c471c40518d02005402e800d0046015400280a10002516403087470dc6006c00c4015801a00140508001002a3aec0878e8a802b01740068023000a013c03e8015090613f40288edb28b23f2c235880707ea1fdc2fe90f70512179c63540518c0a0a3402881bb1db9014634082d280430014a2c81330dc639ea00ac05d00aa001405080010b1200543a3842704fa01445a940158042003401186e30029) (ReplayFast.packedGroup 4 0x3aec0008e8f0c0a00141468383004606ec6bf400180160064000800f0122006c6bf8eb5027e00cc7254019803214d400b801f0afe007200fc001001e007c6bf401980520244000800f08d60064014809108d64da4013401980324da409d8d6880531d7400e801700060004007801f005100ae00b801c8053000c0058d7e80430084387402780021f7a00fc0011c99006e0018026803300046aa400d80023832002c005001600ea000c00d000200560058eac801b0054000802b006a00942358011003e00bc00d8031001a05ac16b80290a9612d447a811f225d00060008004802b00e4002400d802a0064006402f805e0032009c015002500a6025800c800f001c014800c80130054004403b802a0b5201cc007288500de00a93f1001900d6006801509e500c600a921d001900ae476800c804305fc006401f88fe003200dc46b003d005600680a10009001e03e800c800b0034002800709e5001600380051a02002c0f28d14800f001c0058d1480272d545a183cf20ba4ef2003c0071802004c2f78d388027007468f80111a7a000c013877908ea004c0488007001a005469386810d96230c41e93e323d631146884015802600146808091000e003485981ea8027004c0018d368027004c0038c05180234643b48277005600548988cef20aa))) (q (ReplayFast.packedGroup 2 0x2c00280030d020a340078003001a0044000876908d609dc00b80131686001c1f1949f292d000e001802b001b0044000876908d600640068003018a33bc2a0902f0afe17bc95f85010fde00843ca400d801a0002007c00f1d1500660008417001b0e0c011800b1afe00340078e8b0dca166c0c2400f8022) (q (ReplayFast.packedGroup 1 0x19ec79c8693003a1de47e5880711921b2c7754007802200dc00a4003802200dc6d44001801a0074001800100163a3a000c011000600040058eba8003) (ReplayFast.packedGroup 0 0x4a00d40088037000e00040088009003611d4002802d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37594 : (runProg 6 (evenMask 217) (s37594,get4 s37594 0) p37594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h14 h22 h34 h36 h38 h44 h72 h78 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s37594 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z931,Z4660,Z931,Z931⟩,⟨Z1634,(R (R (R Z5998 u4 4) u40 40) u104 104),Z1634,Z1634⟩,⟨(R u37 Z2710 37),(R Z7179 u35 35),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z247,Z3632,Z247,Z247⟩,⟨(R Z1144 u85 85),(R (R Z4819 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1998 101),(R (R Z6371 u40 40) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2868,(R Z7384 u52 52),Z2868,Z2868⟩⟩,⟨⟨Z592,(R (R Z3982 u8 8) u72 72),Z592,Z592⟩,⟨Z1344,Z5292,Z1344,Z1344⟩,⟨(R u101 Z2310 101),(R (R (R Z6723 u4 4) u40 40) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7635 u40 40) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z759,Z4301,Z759,Z759⟩,⟨(R Z1499 u85 85),(R Z5507 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6940,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3240⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z979 91),Z4720,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1653,(R (R Z6072 u40 40) u104 104),Z1653,Z1653⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7239 u35 35),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z346,Z3754,Z346,Z346⟩,⟨Z1184,(R (R Z4848 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u34 Z2135 34),(R (R Z6464 u40 40) u104 104),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R Z2910 u104 104),(R Z7435 u35 35),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u14 Z628 14),(R (R Z4018 u8 8) u72 72),(R u14 Z628 14),(R u14 Z628 14)⟩,⟨(R u91 Z1378 91),Z5352,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2358,(R (R Z6815 u4 4) u85 85),Z2358,Z2358⟩,⟨(R u121 Z3136 121),(R Z7699 u35 35),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u14 Z778 14),Z4406,(R u14 Z778 14),(R u14 Z778 14)⟩,⟨Z1531,Z5621,Z1531,Z1531⟩,⟨(R u34 Z2558 34),(R Z6983 u35 35),(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3269⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3524,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1026,(R (R Z4775 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1817,(R (R Z6204 u40 40) u104 104),Z1817,Z1817⟩,⟨Z2801,Z7282,Z2801,Z2801⟩⟩,⟨⟨(R u14 Z471 14),Z3818,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z4882 u8 8) u72 72),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2220 u108 108),(R (R (R Z6572 u35 35) u40 40) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2941 121),Z7476,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u14 Z680 14),(R Z4062 u22 22),(R u14 Z680 14),(R u14 Z680 14)⟩,⟨(R u27 Z1396 27),(R Z5425 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2403,(R (R Z6870 u4 4) u52 52),Z2403,Z2403⟩,⟨Z3178,(R (R Z7791 u35 35) u52 52),Z3178,Z3178⟩⟩,⟨⟨(R Z826 u78 78),Z4504,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u27 Z1560 27),Z5736,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2593 u98 98),Z7022,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3291⟩⟩,⟨⟨⟨Z139,Z3577,Z139,Z139⟩,⟨(R Z1065 u22 22),(R (R Z4797 u8 8) u72 72),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u101 Z1899 101),Z6285,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2836,(R (R Z7335 u40 40) u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u27 Z522 27),Z3862,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1252 u72 72),(R Z4962 u22 22),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 (R u36 Z2238 36) 44),(R (R Z6622 u40 40) u104 104),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2975 121),(R (R (R Z7570 u40 40) u85 85) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z731,Z4198,Z731,Z731⟩,⟨(R u91 Z1429 91),(R Z5476 u22 22),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2434,(R Z6919 u85 85),Z2434,Z2434⟩,⟨Z3200,(R (R Z7817 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R Z909 u22 22),Z4552,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1603,Z5869,Z1603,Z1603⟩,⟨Z2677,(R (R Z7110 u40 40) u104 104),Z2677,Z2677⟩,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3380,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z935,Z4670,Z935,Z935⟩,⟨Z1641,(R Z6008 u4 4),Z1641,Z1641⟩,⟨(R u101 Z2729 101),Z7191,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z296 u72 72),Z3641,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1148,(R (R Z4825 u8 8) u72 72),Z1148,Z1148⟩,⟨(R Z2086 u33 33),(R (R Z6413 u35 35) u85 85),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨Z2887,(R Z7394 u52 52),Z2887,Z2887⟩⟩,⟨⟨Z603,(R (R (R Z3990 u8 8) u22 22) u72 72),Z603,Z603⟩,⟨Z1350,Z5312,Z1350,Z1350⟩,⟨(R u101 Z2317 101),(R Z6736 u4 4),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3096,(R Z7658 u35 35),Z3096,Z3096⟩⟩,⟨⟨Z764,(R Z4322 u22 22),Z764,Z764⟩,⟨Z1504,Z5538,Z1504,Z1504⟩,⟨(R (R Z2486 u104 104) u108 108),Z6944,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3251⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z4728,Z989,Z989⟩,⟨Z1657,(R Z6117 u85 85),Z1657,Z1657⟩,⟨Z2786,Z7245,Z2786,Z2786⟩⟩,⟨⟨(R Z350 u72 72),Z3783,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1196 u85 85),(R (R Z4856 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6488,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2929 57),(R Z7440 u52 52),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z666 u78 78),(R (R Z4026 u8 8) u72 72),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u91 Z1382 91),Z5361,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2376,(R Z6823 u4 4),Z2376,Z2376⟩,⟨(R u121 Z3143 121),(R (R (R Z7708 u40 40) u52 52) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z784,Z4422,Z784,Z784⟩,⟨Z1539,Z5649,Z1539,Z1539⟩,⟨Z2568,(R (R (R Z7001 u35 35) u40 40) u104 104),Z2568,Z2568⟩,Z3273⟩⟩,⟨⟨⟨Z88,Z3546,Z88,Z88⟩,⟨Z1030,(R (R Z4780 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u37 Z1885 37),Z6245,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2805,(R Z7298 u35 35),Z2805,Z2805⟩⟩,⟨⟨Z488,Z3824,Z488,Z488⟩,⟨Z1231,(R (R Z4887 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R Z6605 u40 40) u104 104),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z2945 121),(R Z7503 u35 35),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z684 14),Z4080,(R u14 Z684 14),(R u14 Z684 14)⟩,⟨(R u27 Z1400 27),(R Z5432 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2414,(R (R Z6893 u40 40) u104 104),Z2414,Z2414⟩,⟨Z3184,(R (R Z7805 u40 40) u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u1 Z836 1),Z4520,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1571 27),Z5749,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2621,Z7053,Z2621,Z2621⟩,Z3295⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3591,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1132,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1132,Z1132⟩,⟨(R u101 Z1904 101),Z6304,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2841,(R (R Z7345 u40 40) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z544 91),Z3873,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5033,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2242 44),(R (R Z6626 u40 40) u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2979 121),(R (R (R Z7580 u40 40) u85 85) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z738,Z4210,Z738,Z738⟩,⟨Z1455,(R Z5480 u22 22),Z1455,Z1455⟩,⟨Z2439,(R (R Z6924 u40 40) u104 104),Z2439,Z2439⟩,Z3204⟩,⟨⟨Z914,Z4600,Z914,Z914⟩,⟨Z1620,Z5898,Z1620,Z1620⟩,⟨Z2684,(R (R Z7120 u40 40) u104 104),Z2684,Z2684⟩,Z3311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3390,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z945 27),Z4688,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1645,Z6040,Z1645,Z1645⟩,⟨(R u101 Z2740 101),(R Z7198 u52 52),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z319,Z3666,Z319,Z319⟩,⟨Z1158,(R (R Z4834 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u121 Z2102 121),(R (R (R Z6420 u40 40) u85 85) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2894,(R Z7418 u85 85),Z2894,Z2894⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z3998 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1354,Z5338,Z1354,Z1354⟩,⟨Z2329,(R (R (R Z6771 u4 4) u40 40) u104 104),Z2329,Z2329⟩,⟨(R Z3102 u108 108),(R (R Z7664 u40 40) u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z770,(R Z4348 u22 22),Z770,Z770⟩,⟨(R u14 Z1512 14),Z5568,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u121 Z2516 121),(R (R Z6962 u35 35) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3508,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1013 u4 4) u52 52),(R (R Z4737 u8 8) u72 72),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6140 u40 40) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2792,(R (R Z7267 u40 40) u104 104),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z434 65),Z3789,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1200 u85 85),(R (R Z4869 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6503 u40 40) u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2933 121),(R Z7458 u35 35),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z4036 u8 8) u72 72),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u91 Z1387 91),Z5370,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2380 u78 78),(R (R (R (R Z6848 u4 4) u35 35) u40 40) u104 104),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3155,(R Z7719 u52 52),Z3155,Z3155⟩⟩,⟨⟨Z796,Z4442,Z796,Z796⟩,⟨(R Z1549 u78 78),Z5672,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2580,(R Z7006 u35 35),Z2580,Z2580⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1034,(R (R (R Z4784 u8 8) u22 22) u72 72),Z1034,Z1034⟩,⟨(R u101 Z1891 101),(R (R Z6262 u40 40) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2815,(R Z7303 u52 52),Z2815,Z2815⟩⟩,⟨⟨(R Z506 u78 78),Z3833,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1238,(R (R Z4898 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u44 Z2230 44),(R (R Z6609 u40 40) u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2949 57),(R Z7537 u35 35),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z688 14),Z4094,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u91 Z1421 91),(R Z5452 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2420,Z6906,Z2420,Z2420⟩,⟨Z3192,(R (R Z7809 u40 40) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z872 65),Z4536,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1585 91),Z5820,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2630,Z7070,Z2630,Z2630⟩,Z3299⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3602,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1136,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1136,Z1136⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z6320 u40 40) u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2854,(R (R (R Z7362 u35 35) u40 40) u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u91 Z554 91),Z3879,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5201,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2285 37),(R Z6660 u52 52),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2998,(R (R (R Z7606 u40 40) u85 85) u104 104),Z2998,Z2998⟩⟩,⟨⟨Z749,Z4242,Z749,Z749⟩,⟨Z1476,(R Z5487 u22 22),Z1476,Z1476⟩,⟨(R u44 Z2447 44),Z6929,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3208⟩,⟨⟨Z921,Z4616,Z921,Z921⟩,⟨Z1624,(R Z5965 u4 4),Z1624,Z1624⟩,⟨(R Z2694 u100 100),(R (R Z7147 u40 40) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3441,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z970 91),Z4710,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1649,Z6055,Z1649,Z1649⟩,⟨(R Z2774 u38 38),(R Z7224 u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z323 u8 8),Z3746,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1180,(R (R Z4842 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2117,Z6452,Z2117,Z2117⟩,⟨Z2903,(R (R Z7426 u40 40) u104 104),Z2903,Z2903⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4006 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1358,Z5345,Z1358,Z1358⟩,⟨(R u14 Z2345 14),(R (R (R Z6798 u4 4) u40 40) u104 104),(R u14 Z2345 14),(R u14 Z2345 14)⟩,⟨(R u57 Z3112 57),(R Z7674 u52 52),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z774,Z4380,Z774,Z774⟩,⟨(R Z1522 u22 22),Z5591,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2537,(R (R Z6974 u40 40) u104 104),Z2537,Z2537⟩,Z3265⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3515,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1019,(R (R (R Z4769 u8 8) u22 22) u72 72),Z1019,Z1019⟩,⟨(R Z1812 u100 100),Z6185,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2796,(R (R Z7271 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z447 65),Z3813,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1210,(R (R Z4873 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2211,(R Z6520 u52 52),Z2211,Z2211⟩,⟨(R u121 Z2937 121),(R (R Z7465 u40 40) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z4044 u8 8) u72 72),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u91 Z1391 91),Z5415,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2389,(R (R (R (R Z6859 u4 4) u40 40) u52 52) u104 104),Z2389,Z2389⟩,⟨Z3170,(R (R (R (R Z7772 u35 35) u40 40) u52 52) u104 104),Z3170,Z3170⟩⟩,⟨⟨Z813,Z4470,Z813,Z813⟩,⟨Z1553,Z5705,Z1553,Z1553⟩,⟨Z2589,(R (R (R Z7012 u40 40) u52 52) u104 104),Z2589,Z2589⟩,Z3281⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3570,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1038,(R (R Z4788 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u101 Z1895 101),Z6272,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2830,(R (R Z7323 u35 35) u85 85),Z2830,Z2830⟩⟩,⟨⟨(R Z510 u78 78),Z3858,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1248 u72 72),(R (R Z4902 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R (R Z6616 u40 40) u52 52) u104 104),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u57 Z2953 57),(R (R Z7543 u40 40) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z694 14),Z4112,(R u14 Z694 14),(R u14 Z694 14)⟩,⟨(R u91 Z1425 91),(R Z5462 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2430,(R Z6913 u52 52),Z2430,Z2430⟩,⟨Z3196,(R (R (R Z7813 u40 40) u52 52) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z904 u22 22),Z4544,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u91 Z1592 91),Z5850,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2644,(R (R Z7087 u40 40) u104 104),Z2644,Z2644⟩,Z3303⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3615,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1140,(R (R (R Z4812 u8 8) u22 22) u72 72),Z1140,Z1140⟩,⟨(R u37 Z1974 37),(R Z6349 u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2858,(R (R Z7374 u40 40) u104 104),Z2858,Z2858⟩⟩,⟨⟨Z560,Z3883,Z560,Z560⟩,⟨Z1324,(R Z5218 u22 22),Z1324,Z1324⟩,⟨(R u37 Z2294 37),(R Z6693 u52 52),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7610 u40 40) u85 85) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z754,(R Z4254 u22 22),Z754,Z754⟩,⟨(R Z1494 u85 85),(R Z5496 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2464,Z6934,Z2464,Z2464⟩,Z3219⟩,⟨⟨Z926,Z4640,Z926,Z926⟩,⟨Z1629,(R Z5981 u4 4),Z1629,Z1629⟩,⟨(R Z2698 u100 100),(R (R Z7151 u40 40) u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,Z4662,Z932,Z932⟩,⟨Z1635,(R (R (R Z5999 u4 4) u40 40) u104 104),Z1635,Z1635⟩,⟨(R u37 Z2714 37),(R (R Z7180 u40 40) u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3635,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R Z1145 u85 85),(R (R Z4822 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1999 101),(R (R Z6372 u40 40) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2874,Z7385,Z2874,Z2874⟩⟩,⟨⟨Z593,(R (R Z3984 u8 8) u72 72),Z593,Z593⟩,⟨Z1345,Z5297,Z1345,Z1345⟩,⟨(R u101 Z2311 101),(R Z6725 u4 4),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3052,Z7637,Z3052,Z3052⟩⟩,⟨⟨Z760,Z4304,Z760,Z760⟩,⟨Z1500,(R Z5508 u22 22),Z1500,Z1500⟩,⟨(R (R Z2483 u104 104) u108 108),Z6941,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3245⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z980 91),Z4722,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1654,Z6080,Z1654,Z1654⟩,⟨Z2781,(R (R Z7240 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R Z347 u72 72),Z3756,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1193,(R (R Z4852 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2150,Z6469,Z2150,Z2150⟩,⟨(R Z2911 u104 104),(R (R Z7436 u40 40) u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z644,(R (R Z4020 u8 8) u72 72),Z644,Z644⟩,⟨(R u91 Z1379 91),Z5354,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2367,(R (R Z6817 u4 4) u85 85),Z2367,Z2367⟩,⟨(R u121 Z3137 121),(R Z7702 u35 35),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u14 Z780 14),Z4410,(R u14 Z780 14),(R u14 Z780 14)⟩,⟨Z1533,Z5624,Z1533,Z1533⟩,⟨(R u34 Z2560 34),(R (R Z6984 u40 40) u104 104),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3525,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,(R (R Z4776 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u37 Z1879 37),Z6225,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2802,(R Z7294 u85 85),Z2802,Z2802⟩⟩,⟨⟨(R u14 Z472 14),Z3820,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z4883 u8 8) u72 72),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R Z2221 u108 108),(R Z6577 u35 35),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2942 121),Z7482,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z681 14),(R Z4064 u22 22),(R u14 Z681 14),(R u14 Z681 14)⟩,⟨(R u27 Z1397 27),(R Z5427 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2404,Z6886,Z2404,Z2404⟩,⟨Z3180,(R Z7796 u35 35),Z3180,Z3180⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4506,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u27 Z1564 27),Z5737,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2594,(R Z7023 u52 52),Z2594,Z2594⟩,Z3292⟩⟩,⟨⟨⟨Z175,Z3578,Z175,Z175⟩,⟨(R Z1066 u22 22),(R (R (R Z4799 u8 8) u22 22) u72 72),(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u101 Z1901 101),Z6289,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2837,Z7337,Z2837,Z2837⟩⟩,⟨⟨(R u27 Z531 27),Z3864,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1253 u72 72),Z5003,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2239 44),(R (R Z6623 u40 40) u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2976 121),(R Z7572 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z732,Z4202,Z732,Z732⟩,⟨(R u91 Z1430 91),(R Z5477 u22 22),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,Z6920,Z2435,Z2435⟩,⟨Z3201,(R Z7845 u52 52),Z3201,Z3201⟩⟩,⟨⟨Z910,Z4592,Z910,Z910⟩,⟨Z1606,Z5870,Z1606,Z1606⟩,⟨Z2678,Z7112,Z2678,Z2678⟩,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z936,Z4672,Z936,Z936⟩,⟨Z1642,(R (R Z6014 u4 4) u52 52),Z1642,Z1642⟩,⟨(R u101 Z2732 101),(R Z7193 u35 35),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3661,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1151,(R (R Z4826 u8 8) u72 72),Z1151,Z1151⟩,⟨(R u121 Z2093 121),(R (R (R Z6417 u40 40) u85 85) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2889,(R (R Z7403 u40 40) u104 104),Z2889,Z2889⟩⟩,⟨⟨Z605,(R (R (R Z3992 u8 8) u22 22) u72 72),Z605,Z605⟩,⟨Z1351,(R Z5313 u22 22),Z1351,Z1351⟩,⟨(R u101 Z2320 101),(R (R (R Z6740 u4 4) u40 40) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3099 u108 108),(R (R Z7661 u40 40) u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z765,(R Z4324 u22 22),Z765,Z765⟩,⟨(R u14 Z1506 14),Z5552,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6945,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z990,Z4730,Z990,Z990⟩,⟨Z1658,Z6125,Z1658,Z1658⟩,⟨Z2788,(R (R (R Z7257 u35 35) u40 40) u104 104),Z2788,Z2788⟩⟩,⟨⟨Z352,Z3784,Z352,Z352⟩,⟨(R Z1197 u85 85),(R (R Z4857 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2166 u108 108),(R Z6497 u35 35),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2930 121),Z7441,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z668 u78 78),(R (R Z4028 u8 8) u72 72),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u91 Z1383 91),Z5362,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2377 u78 78),(R Z6827 u4 4),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u121 Z3144 121),(R (R Z7709 u40 40) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z787,Z4424,Z787,Z787⟩,⟨Z1541,Z5656,Z1541,Z1541⟩,⟨Z2571,(R Z7003 u35 35),Z2571,Z2571⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3550,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1031,(R (R Z4781 u8 8) u72 72),Z1031,Z1031⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6249,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2806,(R (R Z7299 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z495,Z3825,Z495,Z495⟩,⟨Z1232,(R (R Z4888 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u44 Z2226 44),(R (R Z6606 u40 40) u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2946,(R (R Z7504 u40 40) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z685 14),Z4088,(R u14 Z685 14),(R u14 Z685 14)⟩,⟨(R u27 Z1401 27),(R Z5441 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2415,Z6901,Z2415,Z2415⟩,⟨Z3186,(R (R Z7806 u40 40) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u1 Z842 1),Z4526,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u27 Z1572 27),Z5750,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2623,Z7056,Z2623,Z2623⟩,Z3296⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3593,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1133,(R (R (R Z4804 u8 8) u22 22) u72 72),Z1133,Z1133⟩,⟨(R u101 Z1939 101),(R (R Z6317 u40 40) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2850,Z7347,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z546 91),Z3874,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5039,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z6627 u40 40) u104 104),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2980 121),(R (R (R (R Z7597 u35 35) u40 40) u85 85) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z739,Z4220,Z739,Z739⟩,⟨Z1469,(R Z5481 u22 22),Z1469,Z1469⟩,⟨(R u44 Z2441 44),Z6926,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3205⟩,⟨⟨Z916,Z4604,Z916,Z916⟩,⟨Z1621,(R Z5902 u85 85),Z1621,Z1621⟩,⟨Z2686,(R (R (R Z7137 u35 35) u40 40) u104 104),Z2686,Z2686⟩,Z3312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),Z4692,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1646,Z6044,Z1646,Z1646⟩,⟨(R Z2748 u85 85),Z7201,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z320,Z3668,Z320,Z320⟩,⟨Z1160,(R (R Z4836 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u121 Z2106 121),(R Z6425 u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2896,(R (R Z7419 u52 52) u85 85),Z2896,Z2896⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4000 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1355,Z5339,Z1355,Z1355⟩,⟨(R u14 Z2339 14),(R (R Z6784 u4 4) u35 35),(R u14 Z2339 14),(R u14 Z2339 14)⟩,⟨(R Z3103 u108 108),(R (R Z7665 u40 40) u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z771,(R Z4354 u22 22),Z771,Z771⟩,⟨Z1513,Z5570,Z1513,Z1513⟩,⟨(R u121 Z2523 121),(R (R (R Z6963 u40 40) u85 85) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3262⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3509,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1014 u4 4) u52 52),(R (R Z4742 u8 8) u72 72),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u36 (R u34 Z1726 34) 36),Z6145,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨Z2793,(R (R (R Z7268 u40 40) u52 52) u104 104),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z437 65),Z3792,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1201,(R (R Z4870 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2170,(R (R Z6504 u40 40) u104 104),Z2170,Z2170⟩,⟨(R u121 Z2934 121),(R (R Z7462 u40 40) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 Z673 14),(R (R Z4038 u8 8) u72 72),(R u14 Z673 14),(R u14 Z673 14)⟩,⟨(R u91 Z1388 91),Z5371,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2381 u78 78),(R (R Z6850 u4 4) u35 35),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3158,Z7720,Z3158,Z3158⟩⟩,⟨⟨(R Z802 u8 8),Z4456,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1550 u78 78),Z5677,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2582,(R Z7008 u35 35),Z2582,Z2582⟩,Z3278⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1035,(R (R Z4785 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u101 Z1892 101),(R (R Z6263 u40 40) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2824,Z7304,Z2824,Z2824⟩⟩,⟨⟨(R Z507 u78 78),Z3837,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1240,(R (R Z4899 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z6610 u40 40) u104 104),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u57 Z2950 57),(R (R Z7540 u40 40) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z689 14),Z4096,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u91 Z1422 91),(R Z5457 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2421,(R Z6908 u35 35),Z2421,Z2421⟩,⟨Z3193,(R (R Z7810 u40 40) u104 104),Z3193,Z3193⟩⟩,⟨⟨(R Z878 u85 85),Z4538,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1586 91),Z5847,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,Z7071,Z2632,Z2632⟩,Z3300⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3603,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1137,(R (R (R Z4809 u8 8) u22 22) u72 72),Z1137,Z1137⟩,⟨Z1958,Z6325,Z1958,Z1958⟩,⟨Z2855,(R (R Z7371 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u91 Z555 91),Z3880,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5213 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2287 37),Z6665,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7607 u40 40) u85 85) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z751,Z4244,Z751,Z751⟩,⟨Z1477,(R Z5490 u22 22),Z1477,Z1477⟩,⟨(R u44 Z2448 44),Z6930,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3209⟩,⟨⟨Z922,Z4620,Z922,Z922⟩,⟨Z1626,(R Z5968 u4 4),Z1626,Z1626⟩,⟨Z2695,(R (R (R Z7148 u40 40) u52 52) u104 104),Z2695,Z2695⟩,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z4712,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1650,Z6056,Z1650,Z1650⟩,⟨(R (R Z2776 u22 22) u38 38),Z7227,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z324 u8 8),Z3747,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1181,(R (R Z4845 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u44 (R u34 Z2128 34) 44),(R Z6457 u35 35),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R Z2906 u104 104),Z7428,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z618,(R (R Z4008 u8 8) u72 72),Z618,Z618⟩,⟨(R u27 Z1362 27),Z5349,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u14 Z2348 14),(R Z6805 u4 4),(R u14 Z2348 14),(R u14 Z2348 14)⟩,⟨(R u57 Z3118 57),Z7676,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z775,Z4388,Z775,Z775⟩,⟨Z1527,Z5601,Z1527,Z1527⟩,⟨Z2541,Z6976,Z2541,Z2541⟩,Z3266⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3517,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1021,(R (R Z4770 u8 8) u72 72),Z1021,Z1021⟩,⟨(R Z1813 u100 100),(R (R Z6201 u40 40) u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2797,Z7278,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z450 65),Z3814,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1219,(R (R Z4874 u8 8) u72 72),Z1219,Z1219⟩,⟨Z2214,(R (R (R Z6569 u35 35) u40 40) u104 104),Z2214,Z2214⟩,⟨(R u121 Z2938 121),(R (R Z7466 u40 40) u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u14 Z677 14),(R (R Z4046 u8 8) u72 72),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u91 Z1392 91),Z5416,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2392,(R (R (R Z6860 u4 4) u40 40) u104 104),Z2392,Z2392⟩,⟨Z3172,(R (R (R Z7773 u35 35) u40 40) u104 104),Z3172,Z3172⟩⟩,⟨⟨Z822,Z4472,Z822,Z822⟩,⟨(R u27 Z1554 27),Z5707,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2590 u98 98),(R (R Z7013 u40 40) u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3282⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1040,(R (R Z4792 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u101 Z1896 101),Z6276,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2831,(R (R (R Z7324 u40 40) u85 85) u104 104),Z2831,Z2831⟩⟩,⟨⟨(R Z511 u78 78),Z3859,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1249,(R (R Z4903 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u44 Z2235 44),(R (R Z6618 u40 40) u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2955 57),(R (R Z7544 u40 40) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z724,Z4116,Z724,Z724⟩,⟨(R u91 Z1426 91),(R Z5463 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2431,Z6914,Z2431,Z2431⟩,⟨Z3197,(R (R (R Z7814 u40 40) u52 52) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R Z905 u22 22),Z4546,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u91 Z1596 91),Z5851,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,(R (R (R Z7099 u40 40) u85 85) u104 104),Z2646,Z2646⟩,Z3304⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3616,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1141,(R (R Z4814 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u101 Z1995 101),(R Z6365 u35 35),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2859,(R (R Z7375 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z565,Z3886,Z565,Z565⟩,⟨Z1329,(R Z5221 u22 22),Z1329,Z1329⟩,⟨(R u37 Z2296 37),(R Z6696 u52 52),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7611 u40 40) u85 85) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z755,Z4261,Z755,Z755⟩,⟨(R Z1495 u85 85),(R Z5504 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2465,Z6935,Z2465,Z2465⟩,Z3233⟩,⟨⟨Z927,Z4644,Z927,Z927⟩,⟨Z1630,(R Z5988 u4 4),Z1630,Z1630⟩,⟨(R Z2699 u100 100),Z7173,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3376,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z933,Z4664,Z933,Z933⟩,⟨Z1636,(R (R (R Z6000 u4 4) u40 40) u104 104),Z1636,Z1636⟩,⟨(R u37 Z2716 37),Z7182,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3637,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1146 u85 85),(R (R Z4823 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z2000 101),(R Z6401 u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2881 u52 52),Z7387,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z596,(R (R Z3986 u8 8) u72 72),Z596,Z596⟩,⟨Z1347,Z5305,Z1347,Z1347⟩,⟨(R u101 Z2313 101),(R (R Z6727 u4 4) u52 52),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3074 u52 52),Z7638,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z761,Z4308,Z761,Z761⟩,⟨Z1501,Z5512,Z1501,Z1501⟩,⟨(R Z2484 u108 108),(R Z6942 u52 52),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3470,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z982 91),Z4724,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1655,Z6084,Z1655,Z1655⟩,⟨Z2783,Z7242,Z2783,Z2783⟩⟩,⟨⟨(R Z348 u72 72),Z3763,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1194,(R (R Z4853 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2162,Z6471,Z2162,Z2162⟩,⟨(R u57 Z2915 57),Z7438,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z657,(R (R Z4022 u8 8) u72 72),Z657,Z657⟩,⟨(R u91 Z1380 91),Z5356,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2369,(R (R Z6820 u4 4) u35 35),Z2369,Z2369⟩,⟨(R u121 Z3138 121),(R (R Z7706 u40 40) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u14 Z781 14),Z4412,(R u14 Z781 14),(R u14 Z781 14)⟩,⟨Z1535,Z5636,Z1535,Z1535⟩,⟨(R u34 Z2561 34),Z6986,(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1028,(R (R Z4777 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u37 Z1880 37),Z6237,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2803,Z7295,Z2803,Z2803⟩⟩,⟨⟨(R u14 Z478 14),Z3822,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1228,(R (R Z4885 u8 8) u72 72),Z1228,Z1228⟩,⟨Z2222,(R (R Z6585 u35 35) u52 52),Z2222,Z2222⟩,⟨(R u121 Z2943 121),(R Z7483 u52 52),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z682 14),Z4072,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R u27 Z1398 27),(R Z5430 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2406,Z6889,Z2406,Z2406⟩,⟨Z3181,(R (R Z7803 u40 40) u104 104),Z3181,Z3181⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4508,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u27 Z1565 27),Z5747,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2616 u52 52),Z7026,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3293⟩⟩,⟨⟨⟨Z181,Z3579,Z181,Z181⟩,⟨(R Z1067 u22 22),(R (R (R Z4800 u8 8) u22 22) u72 72),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u101 Z1902 101),Z6293,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2839,Z7338,Z2839,Z2839⟩⟩,⟨⟨Z534,Z3866,Z534,Z534⟩,⟨Z1254,Z5022,Z1254,Z1254⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z6624 u40 40) u104 104),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2977 121),(R (R Z7574 u52 52) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z733,Z4204,Z733,Z733⟩,⟨Z1446,(R Z5478 u22 22),Z1446,Z1446⟩,⟨(R u44 Z2436 44),Z6921,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3202⟩,⟨⟨Z911,Z4594,Z911,Z911⟩,⟨Z1614,Z5871,Z1614,Z1614⟩,⟨Z2680,Z7113,Z2680,Z2680⟩,Z3309⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3384,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u27 Z938 27),Z4680,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1643,(R (R Z6016 u4 4) u52 52),Z1643,Z1643⟩,⟨(R u101 Z2734 101),(R (R Z7194 u40 40) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z298 u78 78),Z3663,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1152,(R (R Z4827 u8 8) u72 72),Z1152,Z1152⟩,⟨(R u121 Z2096 121),(R (R (R Z6418 u40 40) u85 85) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2890,(R Z7411 u85 85),Z2890,Z2890⟩⟩,⟨⟨Z608,(R (R Z3994 u8 8) u72 72),Z608,Z608⟩,⟨Z1352,(R Z5318 u22 22),Z1352,Z1352⟩,⟨(R u101 Z2322 101),(R Z6752 u4 4),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3100,(R (R Z7662 u40 40) u104 104),Z3100,Z3100⟩⟩,⟨⟨Z766,(R Z4326 u22 22),Z766,Z766⟩,⟨Z1507,Z5555,Z1507,Z1507⟩,⟨(R u57 Z2490 57),(R (R Z6951 u40 40) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1000,Z4732,Z1000,Z1000⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6137 u40 40) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2790,(R Z7259 u35 35),Z2790,Z2790⟩⟩,⟨⟨Z406,Z3786,Z406,Z406⟩,⟨(R Z1198 u85 85),(R (R Z4858 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6501 u40 40) u104 104),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2931 121),(R (R (R Z7453 u35 35) u40 40) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4032 u8 8) u72 72),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u91 Z1384 91),Z5364,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2378 u78 78),(R (R Z6830 u4 4) u35 35),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u121 Z3149 121),(R (R Z7710 u40 40) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u14 Z789 14),Z4428,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨Z1544,Z5659,Z1544,Z1544⟩,⟨Z2574,(R Z7004 u35 35),Z2574,Z2574⟩,Z3275⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3551,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1032,(R (R Z4782 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1889 101),Z6252,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2811,Z7301,Z2811,Z2811⟩⟩,⟨⟨Z499,Z3828,Z499,Z499⟩,⟨Z1234,(R (R Z4890 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z6607 u40 40) u104 104),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u57 Z2947 57),(R (R Z7514 u40 40) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z686 14),Z4090,(R u14 Z686 14),(R u14 Z686 14)⟩,⟨(R u27 Z1403 27),(R Z5443 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2417,Z6902,Z2417,Z2417⟩,⟨Z3187,(R (R Z7807 u40 40) u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u65 Z859 65),Z4528,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),Z5751,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2626,(R (R Z7060 u40 40) u104 104),Z2626,Z2626⟩,Z3297⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3595,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1134,(R (R (R Z4805 u8 8) u22 22) u72 72),Z1134,Z1134⟩,⟨(R u101 Z1940 101),(R (R Z6318 u40 40) u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2851,(R Z7349 u52 52),Z2851,Z2851⟩⟩,⟨⟨(R u91 Z548 91),Z3875,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5053,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2276,Z6656,Z2276,Z2276⟩,⟨(R u121 Z2981 121),(R (R Z7600 u35 35) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z742,Z4226,Z742,Z742⟩,⟨Z1470,(R Z5482 u22 22),Z1470,Z1470⟩,⟨(R u44 Z2442 44),Z6927,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3206⟩,⟨⟨Z918,Z4608,Z918,Z918⟩,⟨Z1622,(R (R Z5922 u40 40) u104 104),Z1622,Z1622⟩,⟨Z2688,(R Z7144 u35 35),Z2688,Z2688⟩,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z964 91),Z4700,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1647,Z6053,Z1647,Z1647⟩,⟨Z2753,(R (R Z7207 u40 40) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R Z321 u8 8),Z3670,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1164,(R (R Z4838 u8 8) u72 72),Z1164,Z1164⟩,⟨(R u121 Z2109 121),(R (R Z6433 u52 52) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2898,Z7423,Z2898,Z2898⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4002 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1356,Z5340,Z1356,Z1356⟩,⟨Z2341,(R (R (R Z6785 u4 4) u40 40) u104 104),Z2341,Z2341⟩,⟨Z3105,(R (R Z7666 u40 40) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z772,(R Z4362 u22 22),Z772,Z772⟩,⟨(R u14 Z1516 14),Z5583,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R u121 Z2525 121),Z6971,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3263⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3510,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1016,(R (R Z4744 u8 8) u72 72),Z1016,Z1016⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6176,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2794,(R (R Z7269 u40 40) u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z441 65),Z3810,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1206,(R (R Z4871 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2207,Z6509,Z2207,Z2207⟩,⟨(R u121 Z2935 121),(R (R Z7463 u40 40) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u14 Z674 14),(R (R Z4040 u8 8) u72 72),(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u91 Z1389 91),Z5372,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2382,(R (R (R Z6857 u4 4) u40 40) u104 104),Z2382,Z2382⟩,⟨Z3160,(R (R (R Z7770 u35 35) u40 40) u104 104),Z3160,Z3160⟩⟩,⟨⟨Z809,Z4460,Z809,Z809⟩,⟨(R Z1551 u78 78),Z5691,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2585,(R (R Z7010 u40 40) u104 104),Z2585,Z2585⟩,Z3279⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3568,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1036,(R (R Z4786 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u101 Z1893 101),(R (R Z6264 u40 40) u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2828,Z7305,Z2828,Z2828⟩⟩,⟨⟨(R Z508 u78 78),Z3839,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1242,(R (R Z4900 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R (R Z6613 u40 40) u52 52) u104 104),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u57 Z2951 57),(R (R Z7541 u40 40) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z690 14),Z4100,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨(R u91 Z1423 91),(R Z5460 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2427,(R (R Z6909 u40 40) u104 104),Z2427,Z2427⟩,⟨Z3194,(R (R Z7811 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z883,Z4540,Z883,Z883⟩,⟨(R u91 Z1590 91),Z5848,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,(R Z7073 u35 35),Z2639,Z2639⟩,Z3301⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3613,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1138,(R (R (R Z4810 u8 8) u22 22) u72 72),Z1138,Z1138⟩,⟨(R u37 Z1972 37),Z6332,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2856,(R (R Z7372 u40 40) u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u91 Z557 91),Z3881,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5214 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2290 37),Z6684,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R (R Z7608 u40 40) u52 52) u85 85) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z752,Z4246,Z752,Z752⟩,⟨Z1483,(R Z5493 u22 22),Z1483,Z1483⟩,⟨Z2451,Z6931,Z2451,Z2451⟩,Z3210⟩,⟨⟨Z924,Z4624,Z924,Z924⟩,⟨Z1627,(R Z5973 u4 4),Z1627,Z1627⟩,⟨(R Z2696 u100 100),(R (R Z7149 u40 40) u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z973 91),Z4714,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1651,Z6060,Z1651,Z1651⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7230 u40 40) u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z326,Z3750,Z326,Z326⟩,⟨Z1182,(R (R Z4846 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u44 Z2130 44),(R (R Z6461 u40 40) u104 104),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R Z2908 u104 104),Z7429,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u14 Z621 14),(R (R Z4014 u8 8) u72 72),(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u27 Z1368 27),Z5350,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2350 u38 38),(R (R Z6806 u4 4) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3123 57),(R Z7683 u52 52),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z776,Z4394,Z776,Z776⟩,⟨Z1528,Z5604,Z1528,Z1528⟩,⟨(R u34 Z2547 34),Z6977,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3519,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1022,(R (R Z4771 u8 8) u72 72),Z1022,Z1022⟩,⟨(R Z1814 u100 100),(R (R Z6202 u40 40) u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2798,(R Z7279 u52 52),Z2798,Z2798⟩⟩,⟨⟨Z455,Z3816,Z455,Z455⟩,⟨(R Z1223 u22 22),(R (R Z4875 u8 8) u72 72),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R Z2217 u108 108),(R (R (R Z6570 u35 35) u40 40) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2939 121),(R (R Z7467 u40 40) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u14 Z678 14),(R (R Z4048 u8 8) u72 72),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u91 Z1393 91),Z5417,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2398,(R (R (R Z6861 u4 4) u40 40) u104 104),Z2398,Z2398⟩,⟨Z3173,(R (R (R Z7774 u35 35) u40 40) u104 104),Z3173,Z3173⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4486,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u27 Z1558 27),Z5734,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2591 u98 98),(R (R Z7014 u40 40) u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1041,(R (R Z4795 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u101 Z1897 101),(R Z6277 u52 52),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2833,(R Z7329 u85 85),Z2833,Z2833⟩⟩,⟨⟨Z512,Z3860,Z512,Z512⟩,⟨(R Z1250 u72 72),(R Z4953 u22 22),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 Z2236 44),(R (R Z6620 u40 40) u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2973 121),(R (R Z7545 u40 40) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z726,Z4120,Z726,Z726⟩,⟨(R u91 Z1427 91),(R Z5473 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2432,Z6916,Z2432,Z2432⟩,⟨Z3198,(R (R Z7815 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R Z906 u22 22),Z4548,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u91 Z1597 91),Z5852,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2674,Z7107,Z2674,Z2674⟩,Z3305⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3619,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1142 u85 85),(R (R Z4815 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1996 101),(R (R Z6369 u40 40) u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2861,(R (R Z7376 u40 40) u104 104),Z2861,Z2861⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z3974 u8 8) u72 72),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1330,Z5233,Z1330,Z1330⟩,⟨(R u101 Z2304 101),(R Z6719 u4 4),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7620 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z757,Z4272,Z757,Z757⟩,⟨Z1496,(R Z5505 u22 22),Z1496,Z1496⟩,⟨Z2471,(R Z6937 u35 35),Z2471,Z2471⟩,Z3234⟩,⟨⟨Z929,Z4648,Z929,Z929⟩,⟨Z1631,(R (R Z5993 u4 4) u35 35),Z1631,Z1631⟩,⟨Z2700,Z7174,Z2700,Z2700⟩,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3378,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,Z4668,Z934,Z934⟩,⟨Z1640,(R Z6005 u4 4),Z1640,Z1640⟩,⟨(R u37 Z2720 37),Z7187,(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3639,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1147,(R (R Z4824 u8 8) u72 72),Z1147,Z1147⟩,⟨(R Z2009 u104 104),(R Z6405 u85 85),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2886,(R Z7392 u52 52),Z2886,Z2886⟩⟩,⟨⟨Z602,(R (R Z3988 u8 8) u72 72),Z602,Z602⟩,⟨Z1348,Z5308,Z1348,Z1348⟩,⟨(R u101 Z2316 101),(R Z6728 u4 4),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3089,(R (R (R Z7652 u35 35) u40 40) u104 104),Z3089,Z3089⟩⟩,⟨⟨Z763,(R Z4314 u22 22),Z763,Z763⟩,⟨(R u14 Z1503 14),Z5533,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R Z2485 u104 104),Z6943,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3247⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z4726,Z985,Z985⟩,⟨Z1656,(R Z6088 u52 52),Z1656,Z1656⟩,⟨Z2784,(R Z7244 u52 52),Z2784,Z2784⟩⟩,⟨⟨(R Z349 u72 72),Z3780,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1195 u85 85),(R (R Z4855 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6477 u52 52),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2923 57),Z7439,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4024 u8 8) u72 72),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u91 Z1381 91),Z5360,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2372,(R (R (R Z6821 u4 4) u40 40) u104 104),Z2372,Z2372⟩,⟨(R u121 Z3142 121),(R (R Z7707 u40 40) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z783,Z4416,Z783,Z783⟩,⟨Z1537,Z5637,Z1537,Z1537⟩,⟨(R Z2563 u52 52),(R Z6988 u52 52),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3272⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1029,(R (R Z4778 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u37 Z1881 37),(R Z6241 u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2804,Z7296,Z2804,Z2804⟩⟩,⟨⟨Z483,Z3823,Z483,Z483⟩,⟨Z1229,(R (R Z4886 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u44 Z2224 44),(R (R Z6588 u35 35) u52 52),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2944 121),(R (R (R Z7493 u40 40) u85 85) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z683 14),Z4078,(R u14 Z683 14),(R u14 Z683 14)⟩,⟨(R u27 Z1399 27),(R Z5431 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2409,(R Z6892 u35 35),Z2409,Z2409⟩,⟨Z3183,(R (R (R Z7804 u40 40) u52 52) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z830,Z4512,Z830,Z830⟩,⟨(R u27 Z1566 27),Z5748,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2618 u35 35) u52 52),(R (R Z7045 u40 40) u104 104),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3294⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3589,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1068,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1068,Z1068⟩,⟨(R u101 Z1903 101),(R Z6297 u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2840,(R Z7344 u35 35),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z541 91),Z3868,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5029,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R (R Z6625 u40 40) u104 104),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2978 121),(R (R Z7579 u35 35) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z737,Z4206,Z737,Z737⟩,⟨Z1447,(R Z5479 u22 22),Z1447,Z1447⟩,⟨Z2438,(R Z6923 u35 35),Z2438,Z2438⟩,Z3203⟩,⟨⟨Z913,Z4596,Z913,Z913⟩,⟨Z1615,Z5872,Z1615,Z1615⟩,⟨Z2682,(R Z7114 u52 52),Z2682,Z2682⟩,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3388,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z941 27),Z4684,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1644,Z6038,Z1644,Z1644⟩,⟨(R u101 Z2738 101),Z7196,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z300,Z3665,Z300,Z300⟩,⟨Z1154,(R (R Z4831 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u121 Z2100 121),(R (R (R Z6419 u40 40) u85 85) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2892,(R (R (R Z7415 u40 40) u85 85) u104 104),Z2892,Z2892⟩⟩,⟨⟨Z612,(R (R Z3996 u8 8) u72 72),Z612,Z612⟩,⟨Z1353,Z5329,Z1353,Z1353⟩,⟨Z2325,(R (R (R Z6756 u4 4) u40 40) u104 104),Z2325,Z2325⟩,⟨(R Z3101 u108 108),(R (R (R Z7663 u40 40) u52 52) u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z768,(R Z4336 u22 22),Z768,Z768⟩,⟨(R u14 Z1510 14),Z5557,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u57 Z2499 57),(R Z6959 u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3259⟩⟩,⟨⟨⟨Z35,Z3496,Z35,Z35⟩,⟨(R Z1011 u52 52),(R (R Z4734 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6138 u40 40) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2791,(R (R Z7266 u40 40) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u1 Z411 1),Z3787,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1199,(R (R Z4868 u8 8) u72 72),Z1199,Z1199⟩,⟨(R Z2168 u98 98),(R (R Z6502 u40 40) u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2932 121),(R Z7455 u35 35),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z670,(R (R Z4034 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1385 91),Z5366,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2379 u78 78),(R (R (R Z6831 u4 4) u40 40) u104 104),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u121 Z3150 121),(R (R Z7711 u40 40) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u14 Z793 14),Z4436,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨Z1548,Z5662,Z1548,Z1548⟩,⟨Z2578,(R (R Z7005 u35 35) u52 52),Z2578,Z2578⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3563,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1033,(R (R Z4783 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u101 Z1890 101),(R (R Z6261 u40 40) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2813,Z7302,Z2813,Z2813⟩⟩,⟨⟨Z501,Z3830,Z501,Z501⟩,⟨Z1236,(R (R Z4896 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u44 Z2229 44),(R (R Z6608 u40 40) u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2948 57),(R (R (R Z7531 u35 35) u40 40) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z687 14),Z4092,(R u14 Z687 14),(R u14 Z687 14)⟩,⟨(R u27 Z1404 27),(R Z5445 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2418,Z6905,Z2418,Z2418⟩,⟨Z3188,(R (R (R Z7808 u40 40) u52 52) u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z866 65),Z4532,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),Z5801,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2627,(R Z7069 u85 85),Z2627,Z2627⟩,Z3298⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3596,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1135,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1941 101),(R (R Z6319 u40 40) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2853,Z7350,Z2853,Z2853⟩⟩,⟨⟨(R u91 Z550 91),Z3876,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5199,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2278 37),(R Z6657 u52 52),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2982 121),(R (R Z7604 u35 35) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z747,Z4238,Z747,Z747⟩,⟨Z1473,(R Z5484 u22 22),Z1473,Z1473⟩,⟨Z2445,(R Z6928 u52 52),Z2445,Z2445⟩,Z3207⟩,⟨⟨Z920,Z4612,Z920,Z920⟩,⟨Z1623,Z5946,Z1623,Z1623⟩,⟨Z2691,(R (R Z7146 u40 40) u104 104),Z2691,Z2691⟩,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z967 91),Z4704,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1648,Z6054,Z1648,Z1648⟩,⟨Z2764,(R (R (R Z7219 u40 40) u85 85) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R Z322 u8 8),Z3706,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1173,(R (R Z4840 u8 8) u72 72),Z1173,Z1173⟩,⟨Z2112,Z6449,Z2112,Z2112⟩,⟨Z2900,(R Z7425 u35 35),Z2900,Z2900⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4004 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1357,Z5341,Z1357,Z1357⟩,⟨(R u14 Z2342 14),(R (R Z6797 u4 4) u35 35),(R u14 Z2342 14),(R u14 Z2342 14)⟩,⟨(R u57 Z3106 57),Z7673,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z773,(R Z4368 u22 22),Z773,Z773⟩,⟨(R u14 Z1519 14),Z5584,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u121 Z2529 121),(R Z6973 u35 35),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3512,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1018,(R (R Z4768 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1811,(R Z6181 u85 85),Z1811,Z1811⟩,⟨Z2795,(R (R Z7270 u40 40) u104 104),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z443 65),Z3811,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1208,(R (R Z4872 u8 8) u72 72),Z1208,Z1208⟩,⟨Z2209,Z6512,Z2209,Z2209⟩,⟨(R u121 Z2936 121),(R (R (R Z7464 u40 40) u52 52) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z4042 u8 8) u72 72),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u91 Z1390 91),Z5400,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2388,(R (R (R Z6858 u4 4) u40 40) u104 104),Z2388,Z2388⟩,⟨Z3166,(R (R (R Z7771 u35 35) u40 40) u104 104),Z3166,Z3166⟩⟩,⟨⟨Z810,Z4468,Z810,Z810⟩,⟨(R Z1552 u78 78),Z5692,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2588 u98 98),(R (R Z7011 u40 40) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3569,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1037,(R (R Z4787 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u101 Z1894 101),Z6269,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2829,(R (R Z7312 u40 40) u104 104),Z2829,Z2829⟩⟩,⟨⟨Z509,Z3854,Z509,Z509⟩,⟨Z1245,(R (R Z4901 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u44 Z2233 44),(R (R (R Z6614 u40 40) u52 52) u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2952 57),(R (R (R Z7542 u40 40) u52 52) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u14 Z691 14),Z4110,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨(R u91 Z1424 91),(R Z5461 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2429,Z6911,Z2429,Z2429⟩,⟨Z3195,(R (R (R Z7812 u40 40) u52 52) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z898,Z4542,Z898,Z898⟩,⟨(R u91 Z1591 91),Z5849,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2642,(R (R Z7074 u40 40) u104 104),Z2642,Z2642⟩,Z3302⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3614,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1139,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1139,Z1139⟩,⟨(R u37 Z1973 37),(R Z6333 u52 52),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2857,(R (R (R Z7373 u40 40) u52 52) u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u91 Z558 91),Z3882,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1307,(R Z5215 u22 22),Z1307,Z1307⟩,⟨(R u37 Z2291 37),Z6688,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7609 u40 40) u85 85) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z753,Z4250,Z753,Z753⟩,⟨Z1489,(R Z5495 u22 22),Z1489,Z1489⟩,⟨(R u44 Z2454 44),(R Z6933 u85 85),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3211⟩,⟨⟨Z925,Z4628,Z925,Z925⟩,⟨Z1628,(R (R Z5977 u4 4) u85 85),Z1628,Z1628⟩,⟨(R Z2697 u100 100),(R (R Z7150 u40 40) u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z977 91),Z4716,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1652,(R (R Z6070 u40 40) u104 104),Z1652,Z1652⟩,⟨(R (R Z2778 u22 22) u38 38),Z7232,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z345,Z3752,Z345,Z345⟩,⟨Z1183,(R (R Z4847 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u44 (R u34 Z2132 34) 44),(R (R Z6462 u40 40) u104 104),(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,⟨(R Z2909 u104 104),Z7432,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u14 Z622 14),(R (R Z4016 u8 8) u72 72),(R u14 Z622 14),(R u14 Z622 14)⟩,⟨(R u27 Z1377 27),Z5351,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2356,(R (R (R (R Z6810 u4 4) u40 40) u85 85) u104 104),Z2356,Z2356⟩,⟨(R u121 Z3132 121),(R (R (R Z7697 u35 35) u40 40) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z777,Z4404,Z777,Z777⟩,⟨Z1530,Z5618,Z1530,Z1530⟩,⟨(R u34 Z2551 34),Z6980,(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,(R (R Z4773 u8 8) u72 72),Z1025,Z1025⟩,⟨(R Z1815 u100 100),(R (R Z6203 u40 40) u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2800,Z7280,Z2800,Z2800⟩⟩,⟨⟨Z459,Z3817,Z459,Z459⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z4876 u8 8) u72 72),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R Z2219 u108 108),(R (R (R Z6571 u35 35) u40 40) u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2940 121),(R Z7475 u52 52),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u14 Z679 14),Z4054,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u27 Z1395 27),(R Z5422 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2401,(R (R (R Z6862 u4 4) u40 40) u104 104),Z2401,Z2401⟩,⟨Z3174,(R (R (R Z7775 u35 35) u40 40) u104 104),Z3174,Z3174⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4502,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u27 Z1559 27),Z5735,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2592 u98 98),(R (R Z7015 u40 40) u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1063 u22 22),(R (R Z4796 u8 8) u72 72),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u101 Z1898 101),(R Z6280 u52 52),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2834,Z7332,Z2834,Z2834⟩⟩,⟨⟨(R u27 Z518 27),Z3861,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1251 u72 72),(R Z4957 u22 22),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R Z6621 u40 40) u104 104),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2974 121),(R (R Z7569 u35 35) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z728,(R Z4194 u22 22),Z728,Z728⟩,⟨(R u91 Z1428 91),(R Z5475 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2433,Z6917,Z2433,Z2433⟩,⟨Z3199,(R (R Z7816 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R Z908 u22 22),Z4550,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u91 Z1598 91),Z5866,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2675,(R Z7109 u35 35),Z2675,Z2675⟩,Z3306⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3620,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1143 u85 85),(R (R Z4817 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1997 101),(R (R Z6370 u40 40) u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2863,Z7383,Z2863,Z2863⟩⟩,⟨⟨(R Z586 u4 4),(R (R Z3976 u8 8) u72 72),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1331,Z5282,Z1331,Z1331⟩,⟨(R u101 Z2307 101),(R (R Z6722 u4 4) u35 35),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7629 u52 52) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z758,Z4280,Z758,Z758⟩,⟨(R Z1498 u85 85),(R Z5506 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2477,(R (R Z6938 u40 40) u104 104),Z2477,Z2477⟩,Z3239⟩,⟨⟨Z930,Z4658,Z930,Z930⟩,⟨Z1632,(R (R (R Z5997 u4 4) u40 40) u104 104),Z1632,Z1632⟩,⟨(R u37 Z2703 37),Z7177,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37594 ok37594)
