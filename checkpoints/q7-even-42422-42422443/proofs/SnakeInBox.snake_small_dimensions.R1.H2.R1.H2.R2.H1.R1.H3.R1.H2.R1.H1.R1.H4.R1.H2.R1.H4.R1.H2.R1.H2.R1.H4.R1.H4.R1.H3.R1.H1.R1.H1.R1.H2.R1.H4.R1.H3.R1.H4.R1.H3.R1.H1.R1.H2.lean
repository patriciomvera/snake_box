import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s31707 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 810733704162213916) (lf 155655) (lf 155655)) (node (lf 4228243471) (lf 9372026939125384740892) (lf 4228243471) (lf 4228243471)) (node (lf 1712209) (lf 1071964471440556100) (lf 1712209) (lf 1712209)) (lf 132507192107185)) (node (node (lf 46732801187861) (lf 1116998270033264704) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123072213014) (lf 1144052855360962684) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711852185) (lf 7674692289463813898254) (lf 16711852185) (lf 16711852185)) (lf 2039929)) (node (node (lf 6862900449933387776138) (lf 117659019165736) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 288263915149099036) (lf 792711603165724686) (lf 288263915149099036) (lf 288263915149099036)) (node (lf 139652943757470) (lf 8781713109969049321492) (lf 139652943757470) (lf 139652943757470)) (lf 140203773386943)) (node (node (lf 1368227) (lf 15435874400) (lf 1368227) (lf 1368227)) (node (lf 141300197695665) (lf 1112510064575086618) (lf 141300197695665) (lf 141300197695665)) (node (lf 1941613) (lf 9445804919216218685488) (lf 1941613) (lf 1941613)) (lf 3522875))) (node (node (node (lf 1335443) (lf 1134993976845107230) (lf 1335443) (lf 1335443)) (node (lf 35737416622121) (lf 8855301938875533361192) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430150867) (lf 1153035862406725683) (lf 14430150867) (lf 14430150867)) (lf 1007699)) (node (node (lf 7822230218758660702340) (lf 126453166162016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515577) (lf 9150485886046581620800) (lf 1515577) (lf 1515577)) (node (lf 8255135771) (lf 9445669792535699652622) (lf 8255135771) (lf 8255135771)) (lf 17114816731)) (node (node (lf 10478164998020038606868) (lf 15302230116) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 103915996946589) (lf 1062927584633184270) (lf 103915996946589) (lf 103915996946589)) (node (lf 7315693637) (lf 9445579727140221845530) (lf 7315693637) (lf 7315693637)) (lf 70927023611969)) (node (node (lf 15369347205) (lf 139654889193596) (lf 15369347205) (lf 15369347205)) (node (lf 1026937276964864197) (lf 936847140595564592) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 139104127590605) (lf 8781650081564498575420) (lf 139104127590605) (lf 139104127590605)) (lf 3359091))) (node (node (node (lf 4899282969) (lf 126455381057638) (lf 4899282969) (lf 4899282969)) (node (lf 864788446912544936) (lf 9372080988917983051816) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 121510330785989) (lf 1071978769118249054) (lf 121510330785989) (lf 121510330785989)) (lf 1728691)) (node (node (lf 14429708439) (lf 131951596797976) (lf 14429708439) (lf 14429708439)) (node (lf 12953526425) (lf 1135017065582428232) (lf 12953526425) (lf 12953526425)) (node (lf 558499136593936468) (lf 9445426601454356086804) (lf 558499136593936468) (lf 558499136593936468)) (lf 114852675792886373586534460)) (node (node (lf 52231030431771) (lf 139650057355316) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228243487) (lf 882803943187972116) (lf 4228243487) (lf 4228243487)) (node (lf 6913040457) (lf 8707863086577828479002) (lf 6913040457) (lf 6913040457)) (lf 141304224751857)) (node (node (lf 11745419399) (lf 954857689472204828) (lf 11745419399) (lf 11745419399)) (node (lf 598085) (lf 1153018270221000752) (lf 598085) (lf 598085)) (node (lf 132507192058031) (lf 8781713136357328388164) (lf 132507192058031) (lf 132507192058031)) (lf 10201686040))) (node (node (node (lf 783713206178758790) (lf 1135006071473012788) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11363716799950966136882) (lf 117659287683158) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967038163) (lf 8707529813608332689422) (lf 14967038163) (lf 14967038163)) (lf 16712114357)) (node (node (lf 50031738724379) (lf 139648446742556) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001528610971) (lf 9150666049822886068324) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332690034719) (lf 8191237155624174780436) (lf 53332690034719) (lf 53332690034719)) (lf 139104127525053)) (node (node (lf 122606218076303) (lf 139650862661696) (lf 122606218076303) (lf 122606218076303)) (node (lf 70922862567473) (lf 1153019920830693396) (lf 70922862567473) (lf 70922862567473)) (node (lf 7583899689) (lf 8781532981377116962864) (lf 7583899689) (lf 7583899689)) (lf 3490073)) (node (node (lf 7114014754) (lf 9371810766343270563868) (lf 7114014754) (lf 7114014754)) (node (lf 1794187) (lf 1071960077420576828) (lf 1794187) (lf 1794187)) (node (lf 7584210993) (lf 8781713149551467921500) (lf 7584210993) (lf 7584210993)) (lf 16644137080)))) (node (node (node (node (lf 548883) (lf 1080949681804935196) (lf 548883) (lf 548883)) (node (lf 105015240155279) (lf 7822176178857304195102) (lf 105015240155279) (lf 105015240155279)) (node (lf 52781994590280) (lf 990906273405468723) (lf 52781994590280) (lf 52781994590280)) (lf 141303419347153)) (node (node (lf 99516339626131) (lf 963880280748900424) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515671) (lf 8855301945472603127860) (lf 1515671) (lf 1515671)) (node (lf 136353804877976) (lf 8781496933888400261134) (lf 136353804877976) (lf 136353804877976)) (lf 17249018041)) (node (node (lf 8043618172539877081226) (lf 131952670539816) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 558481542260097052) (lf 882783596854009870) (lf 558481542260097052) (lf 558481542260097052)) (node (lf 70925010313297) (lf 7674638252865355120666) (lf 70925010313297) (lf 70925010313297)) (lf 9445881518900173848766)) (node (node (lf 15369314467) (lf 17046683744) (lf 15369314467) (lf 15369314467)) (node (lf 565315) (lf 1112518860668239898) (lf 565315) (lf 565315)) (node (lf 68177036656740) (lf 8707746011679214305340) (lf 68177036656740) (lf 68177036656740)) (lf 3522881))) (node (node (node (lf 1613957) (lf 837761898996252712) (lf 1613957) (lf 1613957)) (node (lf 35187660800040) (lf 8855337967672552390696) (lf 35187660800040) (lf 35187660800040)) (node (lf 14430134419) (lf 999920069864292403) (lf 14430134419) (lf 14430134419)) (lf 2056437)) (node (node (lf 1677910035) (lf 139647305891936) (lf 1677910035) (lf 1677910035)) (node (lf 8120639541) (lf 1116998268757999680) (lf 8120639541) (lf 8120639541)) (node (lf 14832853147) (lf 9445723835731228196878) (lf 14832853147) (lf 14832853147)) (lf 9372081034554964132026)) (node (node (lf 103914386186389) (lf 17047060606) (lf 103914386186389) (lf 103914386186389)) (node (lf 9298023808194401697964) (lf 1071934784022142990) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369789637) (lf 8707745992987516633114) (lf 15369789637) (lf 15369789637)) (lf 70926889525345)) (node (node (lf 1026915284316078212) (lf 7895918118056491204636) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 1026937276964839556) (lf 999895880608145456) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9298240007368016167116) (lf 8117504248913009967172) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3375481))) (node (node (node (lf 4832165912) (lf 139649520590974) (lf 4832165912) (lf 4832165912)) (node (lf 1080969475564880040) (lf 1080962878159061044) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16443482325) (lf 1071986465699643500) (lf 16443482325) (lf 16443482325)) (lf 8121131109)) (node (node (lf 1677910037) (lf 11544002588) (lf 1677910037) (lf 1677910037)) (node (lf 16711622809) (lf 9150620998433449492552) (lf 16711622809) (lf 16711622809)) (node (lf 558499136593887260) (lf 8117360107336654782484) (lf 558499136593887260) (lf 558499136593887260)) (lf 139105067180253)) (node (node (lf 10551960982613777367054) (lf 12483035194) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575583) (lf 936847138716516372) (lf 12953575583) (lf 12953575583)) (node (lf 7584145449) (lf 9445804907121590779930) (lf 7584145449) (lf 7584145449)) (lf 9482770506747171700928)) (node (node (lf 1384489) (lf 1135001674567352348) (lf 1384489) (lf 1384489)) (node (lf 1712329) (lf 936852081955274803) (lf 1712329) (lf 1712329)) (node (lf 140203773452463) (lf 8707854109065387671632) (lf 140203773452463) (lf 140203773452463)) (lf 11275427880))) (node (node (node (lf 82814444134824463330082835) (lf 963872584167505978) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103916265447573) (lf 136350985551968) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761431) (lf 8117261024846317568014) (lf 1761431) (lf 1761431)) (lf 16443547861)) (node (node (lf 405355854314045467) (lf 109961766567966) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 1126003273486450842) (lf 9372063014101892137072) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825498701855) (lf 8117504222524730900500) (lf 69825498701855) (lf 69825498701855)) (lf 9445872513899808129212)) (node (node (lf 10671595673) (lf 131954818023496) (lf 10671595673) (lf 10671595673)) (node (lf 11806492703664705568816) (lf 846775146571595802) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 540493534781308968) (lf 8707800048277673082928) (lf 540493534781308968) (lf 540493534781308968)) (lf 3375413)) (node (node (lf 15906349229) (lf 963856088607408156) (lf 15906349229) (lf 15906349229)) (node (lf 14832771277) (lf 936856486645727300) (lf 14832771277) (lf 14832771277)) (node (lf 8657969261) (lf 9445795937305731367006) (lf 8657969261) (lf 8657969261)) (lf 864774700667502616)))) (node (node (node (node (lf 1138821) (lf 94568604327966) (lf 1138821) (lf 1138821)) (node (lf 131404458745999) (lf 1144008873956327454) (lf 131404458745999) (lf 131404458745999)) (node (lf 132505178579145) (lf 1112511167710609488) (lf 132505178579145) (lf 132505178579145)) (lf 1153054011731837136)) (node (node (lf 99516071190661) (lf 1144024265844047944) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466519) (lf 8412670162993851039802) (lf 1466519) (lf 1466519)) (node (lf 1794139) (lf 8191237152325639897102) (lf 1794139) (lf 1794139)) (lf 8389615707)) (node (node (lf 51129237069845) (lf 11678351406) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472891) (lf 936826793187762190) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913040483) (lf 8781442897289941483546) (lf 6913040483) (lf 6913040483)) (lf 70927023841393)) (node (node (lf 12148121769) (lf 138553766936676) (lf 12148121769) (lf 12148121769)) (node (lf 55531042054213) (lf 1153057304628690970) (lf 55531042054213) (lf 55531042054213)) (node (lf 139104127639781) (lf 8191291220809935880252) (lf 139104127639781) (lf 139104127639781)) (lf 3359063))) (node (node (node (lf 319495) (lf 1134999474403246120) (lf 319495) (lf 319495)) (node (lf 132503030849709) (lf 8486529186987256873000) (lf 132503030849709) (lf 132503030849709)) (node (lf 51132995625029) (lf 1071977669606621276) (lf 51132995625029) (lf 51132995625029)) (lf 2056439)) (node (node (lf 2080563219) (lf 1135039056821846128) (lf 2080563219) (lf 2080563219)) (node (lf 3825541145) (lf 9298239982621621616704) (lf 3825541145) (lf 3825541145)) (node (lf 14698569883) (lf 8781713106670514438158) (lf 14698569883) (lf 14698569883)) (lf 70926889492541)) (node (node (lf 14832607389) (lf 136351119769646) (lf 14832607389) (lf 14832607389)) (node (lf 9298023808193998979228) (lf 1152999578522771470) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443547845) (lf 8191291202118238208026) (lf 16443547845) (lf 16443547845)) (lf 70926621089857)) (node (node (lf 3154452519) (lf 7379454319987958022172) (lf 3154452519) (lf 3154452519)) (node (lf 15503908999) (lf 1062947930162167856) (lf 15503908999) (lf 15503908999)) (node (lf 9298226494919463764140) (lf 9445669822222513602628) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3506553))) (node (node (node (lf 25290780827654) (lf 864790093830291508) (lf 25290780827654) (lf 25290780827654)) (node (lf 483379) (lf 1135009372222488634) (lf 483379) (lf 483379)) (node (lf 16443416725) (lf 1153052358504087662) (lf 16443416725) (lf 16443416725)) (lf 8389566549)) (node (node (lf 10268893333) (lf 109961632350236) (lf 10268893333) (lf 10268893333)) (node (lf 8254890043) (lf 1080981565830070358) (lf 8254890043) (lf 8254890043)) (node (lf 139103053652125) (lf 7231970434992514236436) (lf 139103053652125) (lf 139103053652125)) (lf 141304224719069)) (node (node (lf 14966579355) (lf 139650460008506) (lf 14966579355) (lf 14966579355)) (node (lf 17114325179) (lf 1062930883168067604) (lf 17114325179) (lf 17114325179)) (node (lf 8121098341) (lf 8191201142220318539824) (lf 8121098341) (lf 8121098341)) (lf 1157563659344281792)) (node (node (lf 466985) (lf 9150395794262824747036) (lf 466985) (lf 466985)) (node (lf 745539) (lf 990895278289027123) (lf 745539) (lf 745539)) (node (lf 1144045712696983726) (lf 8781650092559614853200) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 11677491246))) (node (node (node (lf 10403111059) (lf 900825487919087680) (lf 10403111059) (lf 10403111059)) (node (lf 16443220149) (lf 1117018063457157220) (lf 16443220149) (lf 16443220149)) (node (lf 14430150857) (lf 7231916388498450808846) (lf 14430150857) (lf 14430150857)) (lf 991351)) (node (node (lf 102815008792731) (lf 138549069316126) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026781) (lf 98416223772692) (lf 35738222026781) (lf 35738222026781)) (node (lf 3542202753600629358622) (lf 9445669795834234535956) (lf 3542202753600629358622) (lf 3542202753600629358622)) (lf 70927023726687)) (node (node (lf 105563720745112) (lf 14227865684) (lf 105563720745112) (lf 105563720745112)) (node (lf 141300197744817) (lf 882790197346467866) (lf 141300197744817) (lf 141300197744817)) (node (lf 8255299691) (lf 8707854091473201627184) (lf 8255299691) (lf 8255299691)) (lf 3359031)) (node (node (lf 3288719375) (lf 1134992876326617116) (lf 3288719375) (lf 3288719375)) (node (lf 15906611405) (lf 999906881429028932) (lf 15906611405) (lf 15906611405)) (lf 70926084186161) (lf 83572212629528)))) (node (node (node (node (lf 1204359) (lf 1035914785042776094) (lf 1204359) (lf 1204359)) (node (lf 1071961176731410574) (lf 1026915284315570216) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16107839692) (lf 1112518864292118608) (lf 16107839692) (lf 16107839692)) (lf 1153054011731607728)) (node (node (lf 117110136348821) (lf 1080981567642140758) (lf 117110136348821) (lf 117110136348821)) (node (lf 1368215) (lf 9150611983537613340730) (lf 1368215) (lf 1368215)) (node (lf 6376087635) (lf 8117504219226196017166) (lf 6376087635) (lf 6376087635)) (lf 16980599019)) (node (node (lf 4093878293) (lf 13423181896) (lf 4093878293) (lf 4093878293)) (node (lf 139101174472885) (lf 990869989521514510) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504007331) (lf 8117414153830718210074) (lf 15504007331) (lf 15504007331)) (lf 70927023808609)) (node (node (lf 15369412777) (lf 138554572243056) (lf 15369412777) (lf 15369412777)) (node (lf 54981219098690) (lf 1112492473865175088) (lf 54981219098690) (lf 54981219098690)) (node (lf 132507057823917) (lf 8191345264005464424508) (lf 132507057823917) (lf 132507057823917)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 105564659540032) (lf 11208351879) (lf 11208351879)) (node (lf 106114751766697) (lf 9150620980841263448104) (lf 106114751766697) (lf 106114751766697)) (node (lf 12544308438262509879316) (lf 1062971565098647603) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2056403)) (node (node (lf 10268893319) (lf 85772107743256) (lf 10268893319) (lf 10268893319)) (node (lf 12416622761) (lf 9372081002112122585152) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057749) (lf 7231817312605183361044) (lf 68725987057749) (lf 68725987057749)) (lf 114852675792889672658419804)) (node (node (lf 17044242358287) (lf 12080382004) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523358271) (lf 792714901700608020) (lf 8523358271) (lf 8523358271)) (node (lf 16040911015) (lf 8191345245313766752282) (lf 16040911015) (lf 16040911015)) (lf 141304359002361)) (node (node (lf 11342766215) (lf 9150341751067296202780) (lf 11342766215) (lf 11342766215)) (node (lf 15436791942) (lf 1071953476324278320) (lf 15436791942) (lf 15436791942)) (node (lf 4132570630350539702318) (lf 9445723865418042146884) (lf 4132570630350539702318) (lf 4132570630350539702318)) (lf 3441021))) (node (node (node (lf 783713206178758790) (lf 1026919680415924276) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1532083) (lf 1135012670757371968) (lf 1532083) (lf 1532083)) (node (lf 9003002017000365523092) (lf 7231790287708884205582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7852433461)) (node (node (lf 12416393365) (lf 126454307012636) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665754) (lf 1135043453861691488) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135028616763637916) (lf 8781496937186935144468) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 141304224522429)) (node (node (lf 14966579343) (lf 126456722931776) (lf 14966579343) (lf 14966579343)) (node (lf 9371810785588751483038) (lf 1071955127537877012) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8120999977) (lf 7674728336952530599984) (lf 8120999977) (lf 8120999977)) (lf 3383707)) (node (node (lf 7181131823) (lf 864776896805077020) (lf 7181131823) (lf 7181131823)) (node (lf 1794253) (lf 1062952878165819452) (lf 1794253) (lf 1794253)) (node (lf 62129856946257) (lf 9445804936808404729936) (lf 62129856946257) (lf 62129856946257)) (lf 13422911560))) (node (node (node (lf 1220629) (lf 1026926277485690944) (lf 1220629) (lf 1220629)) (node (lf 516153) (lf 1135039059036438640) (lf 516153) (lf 516153)) (node (lf 14430052505) (lf 8707655914397899292686) (lf 14430052505) (lf 14430052505)) (lf 2040055)) (node (node (lf 120409073885339) (lf 98967321215016) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723570860061) (lf 666610813599121422) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699579551) (lf 9445723839029763080212) (lf 140202699579551) (lf 140202699579551)) (lf 141304358887615)) (node (node (lf 12886196376) (lf 131955757547606) (lf 12886196376) (lf 12886196376)) (node (lf 12953559217) (lf 936833392875012122) (lf 12953559217) (lf 12953559217)) (node (lf 15906726115) (lf 8781650074967428808752) (lf 15906726115) (lf 15906726115)) (lf 3522871)) (node (node (lf 34637904994319) (lf 8855473069064303984668) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465167) (lf 1062957272185798724) (lf 5436465167) (lf 5436465167)) (lf 7583965233) (lf 1143997877564981272))))) (node (node (node (node (node (lf 286727) (lf 837755301926486044) (lf 286727) (lf 286727)) (node (lf 7449468943) (lf 9298275991627431346204) (lf 7449468943) (lf 7449468943)) (node (lf 53331750412361) (lf 1112519962998456388) (lf 53331750412361) (lf 53331750412361)) (lf 141303419363537)) (node (node (lf 378317763472695314) (lf 1135012668542779456) (lf 378317763472695314) (lf 378317763472695314)) (node (lf 1515699) (lf 8855301942174068244526) (lf 1515699) (lf 1515699)) (node (lf 16711753881) (lf 8117414147233648443406) (lf 16711753881) (lf 16711753881)) (lf 13872528070710259515448)) (node (node (lf 8043492070650799079562) (lf 11275075624) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 558481542260146228) (lf 806241099852414990) (lf 558481542260146228) (lf 558481542260146228)) (node (lf 53332690051153) (lf 9445804903823055896596) (lf 53332690051153) (lf 53332690051153)) (lf 9445881521099734106334)) (node (node (lf 1859747) (lf 16107044960) (lf 1859747) (lf 1859747)) (node (lf 17248559289) (lf 999883785980239898) (lf 17248559289) (lf 17248559289)) (node (lf 558507933760831588) (lf 7674728343549600366652) (lf 558507933760831588) (lf 558507933760831588)) (lf 3375425))) (node (node (node (lf 729663413244969092) (lf 1144001176099864606) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 62125695688745) (lf 9371810772940340330536) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698586323) (lf 1153035865829670992) (lf 14698586323) (lf 14698586323)) (lf 1007667)) (node (node (lf 7822230220957683957892) (lf 131950724382816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 9371846814931498893376) (lf 4362543157) (lf 4362543157)) (node (lf 14967087323) (lf 8191345238716696985614) (lf 14967087323) (lf 14967087323)) (lf 17114816699)) (node (node (lf 10537361557) (lf 16107536496) (lf 10537361557) (lf 10537361557)) (node (lf 139100905971869) (lf 1062947927880466446) (lf 139100905971869) (lf 139100905971869)) (node (lf 7852564549) (lf 7674728324857902694426) (lf 7852564549) (lf 7852564549)) (lf 70926889590897)) (node (node (lf 15369412741) (lf 774704908015468568) (lf 15369412741) (lf 15369412741)) (node (lf 954875284611965060) (lf 1112503468981616688) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 139104127590573) (lf 9445732868219250393148) (lf 139104127590573) (lf 139104127590573)) (lf 3391859))) (node (node (node (lf 2684551174) (lf 131952939196528) (lf 2684551174) (lf 2684551174)) (node (lf 8855301943827497320616) (lf 1080959579624177710) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 121510330785941) (lf 1071978765091717214) (lf 121510330785941) (lf 121510330785941)) (lf 9224480056518695862450)) (node (node (lf 14429642887) (lf 138548666662936) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 8855464086054305038408) (lf 16711688377) (lf 16711688377)) (node (lf 432396697558745116) (lf 6936768486617095995412) (lf 432396697558745116) (lf 432396697558745116)) (lf 141304224768237)) (node (node (lf 52228882882575) (lf 105565599039546) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341855) (lf 882786898811584532) (lf 8523341855) (lf 8523341855)) (node (lf 6913040425) (lf 8781650062872800903194) (lf 6913040425) (lf 6913040425)) (lf 141304224751809)) (node (node (lf 15503581351) (lf 94568469757980) (lf 15503581351) (lf 15503581351)) (node (lf 663625) (lf 1153057306105086000) (lf 663625) (lf 663625)) (node (lf 140203907735727) (lf 9445795923012080205892) (lf 140203907735727) (lf 140203907735727)) (lf 10470121500))) (node (node (node (lf 1204243) (lf 1144013270727770164) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 1144031964640034902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761491) (lf 8781316789903305113614) (lf 1761491) (lf 1761491)) (lf 16980549861)) (node (node (lf 50031738740763) (lf 92369580261406) (lf 50031738740763) (lf 50031738740763)) (node (lf 855787295844221082) (lf 9298276031209849946212) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701911) (lf 8707745989688981749780) (lf 69825498701911) (lf 69825498701911)) (lf 9445872513900345131228)) (node (node (lf 122606218043535) (lf 116561655005256) (lf 122606218043535) (lf 122606218043535)) (node (lf 11806208975238779568176) (lf 1153057304226037780) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8120770601) (lf 9445615768031868780592) (lf 8120770601) (lf 8120770601)) (lf 3490077)) (node (node (lf 12685025453) (lf 8855337961075482624028) (lf 12685025453) (lf 12685025453)) (node (lf 1925259) (lf 1153024870713393212) (lf 1925259) (lf 1925259)) (node (lf 70926084202577) (lf 9445795936206219739228) (lf 70926084202577) (lf 70926084202577)) (lf 16912572540)))) (node (node (node (node (lf 548899) (lf 1116978478823964700) (lf 548899) (lf 548899)) (node (lf 131404458762415) (lf 9371702681051725103134) (lf 131404458762415) (lf 131404458762415)) (node (lf 61578087612488) (lf 990906279244038224) (lf 61578087612488) (lf 61578087612488)) (lf 141303419347121)) (node (node (lf 117108525670547) (lf 109960491696200) (lf 117108525670547) (lf 117108525670547)) (node (lf 2023609) (lf 8855337974269622157364) (lf 2023609) (lf 2023609)) (node (lf 1117010369560772760) (lf 9445579720543152078862) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 1153058410315284664)) (node (node (lf 1286173) (lf 136350717116456) (lf 1286173) (lf 1286173)) (node (lf 106115557187765) (lf 882803942785318926) (lf 106115557187765) (lf 106115557187765)) (node (lf 1585320401457348688) (lf 8117360110635189665818) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9408965512754617893054)) (node (node (lf 12148121763) (lf 126459138850916) (lf 12148121763) (lf 12148121763)) (node (lf 680003) (lf 1071941381091909658) (lf 680003) (lf 680003)) (node (lf 68177238007908) (lf 8781532987974186729532) (lf 68177238007908) (lf 68177238007908)) (lf 3547567))) (node (node (node (lf 1105927) (lf 864783496760524840) (lf 1105927) (lf 1105927)) (node (lf 61575939866664) (lf 9150485872852442087464) (lf 61575939866664) (lf 61575939866664)) (node (lf 14698569875) (lf 1062970465587003443) (lf 14698569875) (lf 14698569875)) (lf 2007267)) (node (node (lf 2080579607) (lf 1135032459752079460) (lf 2080579607) (lf 2080579607)) (node (lf 4362543145) (lf 1135012667535917120) (lf 4362543145) (lf 4362543145)) (node (lf 14967070931) (lf 8707863079980758712334) (lf 14967070931) (lf 14967070931)) (lf 2072701)) (node (node (lf 121506572230805) (lf 102266258800686) (lf 121506572230805) (lf 121506572230805)) (node (lf 9298023808194401697948) (lf 1071955127135223822) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134706081079493) (lf 8781532969282489057306) (lf 134706081079493) (lf 134706081079493)) (lf 70926889525313)) (node (node (lf 1026919682362589316) (lf 711654509474201628) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 15503909065) (lf 999897535378866224) (lf 15503909065) (lf 15503909065)) (node (lf 9298240007368016167084) (lf 8191291225207982391364) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3408249))) (node (node (node (lf 1171595) (lf 963865987097739310) (lf 1171595) (lf 1171595)) (node (lf 1080969475564863656) (lf 1135006073687605300) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14832803989) (lf 1071986461673111660) (lf 14832803989) (lf 14832803989)) (lf 8121131093)) (node (node (lf 3825410069) (lf 98966515908636) (lf 3825410069) (lf 3825410069)) (node (lf 9150449853405299277976) (lf 9150666034429723279432) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 121510733455517) (lf 8707655917696434176020) (lf 121510733455517) (lf 121510733455517)) (lf 139105067180221)) (node (node (lf 10671579287) (lf 131953878499386) (lf 10671579287) (lf 10671579287)) (node (lf 17114341567) (lf 1112503467102568468) (lf 17114341567) (lf 17114341567)) (node (lf 8121016393) (lf 7231970450385677025328) (lf 8121016393) (lf 8121016393)) (lf 1157564759124410560)) (node (node (lf 335911) (lf 1144008873822109724) (lf 335911) (lf 335911)) (node (lf 14027399365) (lf 936852088599216188) (lf 14027399365) (lf 14027399365)) (node (lf 1144046262788374758) (lf 8781641085360360095824) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 1409163))) (node (node (node (lf 10134659219) (lf 102263910301754) (lf 10134659219) (lf 10134659219)) (node (lf 12416622741) (lf 138550008840288) (lf 12416622741) (lf 12416622741)) (node (lf 14967038163) (lf 8707556835206096961550) (lf 14967038163) (lf 14967038163)) (lf 16443547829)) (node (node (lf 405355854179819538) (lf 117658348077086) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 1126004372998078618) (lf 9372081028500401651824) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364451359) (lf 8191291198819703324692) (lf 69825364451359) (lf 69825364451359)) (lf 9335178535360133824700)) (node (node (lf 12953313437) (lf 136352864600136) (lf 12953313437) (lf 12953313437)) (node (lf 11806492703664571351088) (lf 1112492472388780058) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1925227) (lf 8781587024572645507120) (lf 1925227) (lf 1925227)) (lf 3391797)) (node (node (lf 129754989985965) (lf 9371909845535072895004) (lf 129754989985965) (lf 129754989985965)) (node (lf 15906513101) (lf 936856482619195460) (lf 15906513101) (lf 15906513101)) (node (lf 7584194641) (lf 9445804944504986124382) (lf 7584194641) (lf 7584194641)) (lf 900803497686532120)))) (node (node (node (node (lf 1204357) (lf 864777999202385950) (lf 1204357) (lf 1204357)) (node (lf 855780697969049742) (lf 9150539910550412492830) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131955422757064) (lf 1062963868517138483) (lf 131955422757064) (lf 131955422757064)) (lf 1153054011731837104)) (node (node (lf 117110136316053) (lf 963886877818667092) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564839) (lf 8486457139288823463994) (lf 1564839) (lf 1564839)) (node (lf 6376104027) (lf 8707745986390446866446) (lf 6376104027) (lf 6376104027)) (lf 8389615675)) (node (node (lf 4093878299) (lf 12081004596) (lf 4093878299) (lf 4093878299)) (node (lf 139100906021045) (lf 936847138313863182) (lf 139100906021045) (lf 139100906021045)) (node (lf 7181475939) (lf 9445525683944693301274) (lf 7181475939) (lf 7181475939)) (lf 70927023841377)) (node (node (lf 11611218053) (lf 131956831289446) (lf 11611218053) (lf 11611218053)) (node (lf 450406147057819714) (lf 846773490995847216) (lf 450406147057819714) (lf 450406147057819714)) (node (lf 130307900350637) (lf 8707800054874742849596) (lf 130307900350637) (lf 130307900350637)) (lf 3424599))) (node (node (node (lf 1543626759) (lf 98967590363188) (lf 1543626759) (lf 1543626759)) (node (lf 106114751783081) (lf 8855464068462118993960) (lf 106114751783081) (lf 106114751783081)) (node (lf 46734814781461) (lf 1153042459476590643) (lf 46734814781461) (lf 46734814781461)) (lf 2023651)) (node (node (lf 5838725143) (lf 1144046256076603504) (lf 5838725143) (lf 5838725143)) (node (lf 8120639529) (lf 9372026958916594040896) (lf 8120639529) (lf 8120639529)) (node (lf 16846119067) (lf 9445795893325266255886) (lf 16846119067) (lf 16846119067)) (lf 70926889361469)) (node (node (lf 121508719730837) (lf 102266661453876) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362592315) (lf 1153019920428040206) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820260036) (lf 8707800036183045177370) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 70926620958785)) (node (node (lf 6912548903) (lf 8412471988117571960860) (lf 6912548903) (lf 6912548903)) (node (lf 15436792008) (lf 1062946277069520944) (lf 15436792008) (lf 15436792008)) (node (lf 9298240007367613317292) (lf 8191345268403510935620) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375485))) (node (node (node (lf 42882966872070) (lf 900818890849321012) (lf 42882966872070) (lf 42882966872070)) (node (lf 417827) (lf 105564659777600) (lf 417827) (lf 417827)) (node (lf 134705007206597) (lf 1153057310265835630) (lf 134705007206597) (lf 134705007206597)) (lf 8389566517)) (node (node (lf 1253527) (lf 116558702215196) (lf 1253527) (lf 1253527)) (node (lf 4228341787) (lf 1117024657037197408) (lf 4228341787) (lf 4228341787)) (node (lf 1135028616763703500) (lf 7674692292762348781588) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 141304224719037)) (node (node (lf 10671546511) (lf 109964048269376) (lf 10671546511) (lf 10671546511)) (node (lf 12819226783) (lf 1062947928283119636) (lf 12819226783) (lf 12819226783)) (node (lf 7584129097) (lf 8707709976285125509168) (lf 7584129097) (lf 7584129097)) (lf 3416479)) (node (node (lf 11879653543) (lf 9297969746852769595420) (lf 11879653543) (lf 11879653543)) (node (lf 876611) (lf 990895284127760444) (lf 876611) (lf 876611)) (node (lf 1974385) (lf 9445732879214366670928) (lf 1974385) (lf 1974385)) (lf 12080734260))) (node (node (node (lf 14161207443) (lf 963875882702389312) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460757) (lf 1117019162968784998) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711868629) (lf 7674638246268285353998) (lf 16711868629) (lf 16711868629)) (lf 1040503)) (node (node (lf 120407194837147) (lf 139648580960286) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723839311931) (lf 107764152983620) (lf 68723839311931) (lf 68723839311931)) (node (lf 4649011904371877330974) (lf 8191345242015231868948) (lf 4649011904371877330974) (lf 4649011904371877330974)) (lf 115457138711704186634616894)) (node (node (lf 10604478616) (lf 131955623329876) (lf 10604478616) (lf 10604478616)) (node (lf 17248559295) (lf 1112496870435356698) (lf 17248559295) (lf 17248559295)) (node (lf 909419) (lf 8781641067768174051376) (lf 909419) (lf 909419)) (lf 3408183)) (node (node (lf 7449485359) (lf 1144000075715575836) (lf 7449485359) (lf 7449485359)) (node (lf 1062970472298815684) (lf 1112511166905303108) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 62129722499121) (lf 1035911486507892760)))) (node (node (node (node (lf 1335431) (lf 1080950781316562974) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715618958) (lf 1116987276863143976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16107839688) (lf 1071971072536854608) (lf 16107839688) (lf 16107839688)) (lf 1153054011597390000)) (node (node (lf 6641530511650192507012) (lf 1135024763170685014) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023591) (lf 7896107289032050409536) (lf 2023591) (lf 2023591)) (node (lf 8255168603) (lf 8191291195521168441358) (lf 8255168603) (lf 8255168603)) (lf 16980599003)) (node (node (lf 6241361941) (lf 14228488276) (lf 6241361941) (lf 6241361941)) (node (lf 106115557073053) (lf 990890333842407438) (lf 106115557073053) (lf 106115557073053)) (node (lf 1053968771944571042) (lf 8191201130125690634266) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 70927023808577)) (node (node (lf 15369314437) (lf 139654083887216) (lf 15369314437) (lf 15369314437)) (node (lf 125908377215173) (lf 882803945067020336) (lf 125908377215173) (lf 125908377215173)) (node (lf 139104396091597) (lf 8707854098070271393852) (lf 139104396091597) (lf 139104396091597)) (lf 3490145))) (node (node (node (lf 1171591) (lf 116559776407636) (lf 1171591) (lf 1171591)) (node (lf 132503030833321) (lf 9150666016837537234984) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832804051) (lf 1062971569863491678) (lf 14832804051) (lf 14832804051)) (lf 2056371)) (node (node (lf 10671546515) (lf 11543969816) (lf 10671546515) (lf 10671546515)) (node (lf 12416622745) (lf 8855392028460266979400) (lf 12416622745) (lf 12416622745)) (node (lf 53332555767837) (lf 7674539170375017906196) (lf 53332555767837) (lf 53332555767837)) (lf 114852675792889672658419772)) (node (node (lf 52228882915351) (lf 131953475846196) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341807) (lf 806241100255068180) (lf 4228341807) (lf 4228341807)) (node (lf 1108016365720846502) (lf 8707854079378573721626) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 141304359002305)) (node (node (lf 15503532199) (lf 810742501396086812) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 1112519961656279088) (lf 1646665) (lf 1646665)) (node (lf 4649083970763082022958) (lf 8707863109667572662340) (lf 4649083970763082022958) (lf 4649083970763082022958)) (lf 3539325))) (node (node (node (lf 86871016292486) (lf 1035926879670681652) (lf 86871016292486) (lf 86871016292486)) (node (lf 1466531) (lf 1144019870012129344) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 7674512145478718750734) (lf 1761367) (lf 1761367)) (lf 16980582645)) (node (node (lf 1515673) (lf 131951865233436) (lf 1515673) (lf 1515673)) (node (lf 105016045559963) (lf 1144050653250650208) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298154428528259072156) (lf 9445579723841686962196) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139104664527069)) (node (node (lf 14966841503) (lf 131954281152576) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 1071938083161489428) (lf 1581121) (lf 1581121)) (node (lf 6778593321) (lf 8117450194722365145136) (lf 6778593321) (lf 6778593321)) (lf 3358995)) (node (node (lf 3892690978) (lf 8855301932278463594524) (lf 3892690978) (lf 3892690978)) (node (lf 1925325) (lf 1062952874139287612) (lf 1925325) (lf 1925325)) (node (lf 62129856946225) (lf 8707863122861712195676) (lf 62129856946225) (lf 62129856946225)) (lf 1138784))) (node (node (node (lf 29139004497941) (lf 1035933476740448320) (lf 29139004497941) (lf 29139004497941)) (node (lf 516147) (lf 1144046258291196016) (lf 516147) (lf 516147)) (node (lf 16711868569) (lf 8781442890692871716878) (lf 16711868569) (lf 16711868569)) (lf 2089207)) (node (node (lf 102815008776339) (lf 102265856147496) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738221977629) (lf 806225706689396750) (lf 35738221977629) (lf 35738221977629)) (node (lf 139652943790294) (lf 8707863083279293595668) (lf 139652943790294) (lf 139652943790294)) (lf 141304358756543)) (node (node (lf 12886179992) (lf 136353804124246) (lf 12886179992) (lf 12886179992)) (node (lf 141300197728433) (lf 1112503467505221658) (lf 141300197728433) (lf 141300197728433)) (node (lf 16846266603) (lf 9445732861622180626480) (lf 16846266603) (lf 16846266603)) (lf 3359035)) (node (node (lf 61027123601455) (lf 9150620974244193681436) (lf 61027123601455) (lf 61027123601455)) (node (lf 7449862223) (lf 1112518863486812228) (lf 7449862223) (lf 7449862223)) (lf 70926083956785) (lf 756690508633669660))))) (node (node (node (node (node (lf 548871) (lf 864776894858919964) (lf 548871) (lf 548871)) (node (lf 97318524477583) (lf 9372062967922403770396) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192783) (lf 1153029268759904324) (lf 62128917192783) (lf 62128917192783)) (lf 141303419363505)) (node (node (lf 378330957880664082) (lf 1144019867797536832) (lf 378330957880664082) (lf 378330957880664082)) (node (lf 1564857) (lf 9372026949020989390894) (lf 1564857) (lf 1564857)) (node (lf 136353804878024) (lf 8191201123528620867598) (lf 136353804878024) (lf 136353804878024)) (lf 17249018101)) (node (node (lf 8043618172539944263818) (lf 125355600674856) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 558481542260146204) (lf 846754799298174990) (lf 558481542260146204) (lf 558481542260146204)) (node (lf 70925010329693) (lf 6936768489915630878746) (lf 70925010329693) (lf 70925010329693)) (lf 9445881521099734106302)) (node (node (lf 11611218083) (lf 16643981408) (lf 11611218083) (lf 11611218083)) (node (lf 17248559281) (lf 1112511164086730778) (lf 17248559281) (lf 17248559281)) (node (lf 61579966890084) (lf 8117450201319434911804) (lf 61579966890084) (lf 61579966890084)) (lf 3408193))) (node (node (node (lf 1220741) (lf 94569275416616) (lf 1220741) (lf 1220741)) (node (lf 62126769446959) (lf 8412616109902717845544) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916691) (lf 1153035862407045200) (lf 14295916691) (lf 14295916691)) (lf 111830139851395718072385586)) (node (node (lf 7822230220957885309060) (lf 136348770959456) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639465) (lf 1026926274868412480) (lf 3825639465) (lf 3825639465)) (node (lf 14832853203) (lf 8707854072781503954958) (lf 14832853203) (lf 14832853203)) (lf 16846250171)) (node (node (lf 12684861595) (lf 16644407416) (lf 12684861595) (lf 12684861595)) (node (lf 139100905906333) (lf 1062927585371848718) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307497681093) (lf 8117450182627737239578) (lf 130307497681093) (lf 130307497681093)) (lf 70926889590881)) (node (node (lf 810742502202294404) (lf 1080947480969609240) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 1026932878649892996) (lf 990888681219186736) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307497500845) (lf 9445795918614033694780) (lf 130307497500845) (lf 130307497500845)) (lf 3506547))) (node (node (node (lf 4832034822) (lf 136350985707640) (lf 4832034822) (lf 4832034822)) (node (lf 1080961229026328744) (lf 837768498280611892) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 117112149942421) (lf 1153043562411065438) (lf 117112149942421) (lf 117112149942421)) (lf 2007157)) (node (node (lf 7895918115861830975622) (lf 86871887822876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416524441) (lf 9150611991234194735176) (lf 12416524441) (lf 12416524441)) (node (lf 558499136593936412) (lf 7231916391796985692180) (lf 558499136593936412) (lf 558499136593936412)) (lf 141304224768221)) (node (node (lf 52231030431759) (lf 109963645616186) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953575611) (lf 1112496870032703508) (lf 12953575611) (lf 12953575611)) (node (lf 8121098343) (lf 9445732849527552720922) (lf 8121098343) (lf 8121098343)) (lf 141303956250817)) (node (node (lf 15503515783) (lf 1080958479038808092) (lf 15503515783) (lf 15503515783)) (node (lf 14027399365) (lf 882808893070671932) (lf 14027399365) (lf 14027399365)) (node (lf 140203773485287) (lf 9445804930211334963268) (lf 140203773485287) (lf 140203773485287)) (lf 10469531676))) (node (node (node (lf 1812111379) (lf 900822189384204346) (lf 1812111379) (lf 1812111379)) (node (lf 11363716797751741530132) (lf 126455380754528) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1827031) (lf 7231817309306648477710) (lf 1827031) (lf 1827031)) (lf 16980549845)) (node (node (lf 261225272941174802) (lf 11544018974) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 1126004373065261234) (lf 9150666050922397696102) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690001951) (lf 8781532965983954173972) (lf 53332690001951) (lf 53332690001951)) (lf 9445872513900345131196)) (node (node (lf 122608365592719) (lf 117661166649416) (lf 122608365592719) (lf 122608365592719)) (node (lf 11806492703664705601592) (lf 792718200235491354) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 540493534781538376) (lf 8117504237917893689392) (lf 540493534781538376) (lf 540493534781538376)) (lf 3408159)) (node (node (lf 15906250925) (lf 9150485866255372320796) (lf 15906250925) (lf 15906250925)) (node (lf 128657491853450) (lf 1153057306910392380) (lf 128657491853450) (lf 128657491853450)) (node (lf 70926084202545) (lf 9445804943405474496604) (lf 70926084202545) (lf 70926084202545)) (lf 17046790270)))) (node (node (node (node (lf 36286165565446) (lf 1144000076588236828) (lf 36286165565446) (lf 36286165565446)) (node (lf 131403519221903) (lf 963864888861179934) (lf 131403519221903) (lf 131403519221903)) (node (lf 61579094270030) (lf 1112510068198965328) (lf 61579094270030) (lf 61579094270030)) (lf 132507057660081)) (node (node (lf 99516339658901) (lf 1035937874786959432) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564851) (lf 1080962874132398132) (lf 1564851) (lf 1564851)) (node (lf 136353804779672) (lf 7674728318260832927758) (lf 136353804779672) (lf 136353804779672)) (lf 2056315)) (node (node (lf 1946378261) (lf 138549740404776) (lf 1946378261) (lf 1946378261)) (node (lf 106115557187757) (lf 882783600276701198) (lf 106115557187757) (lf 106115557187757)) (node (lf 1585337444088922204) (lf 8191147086930162090010) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 2105473)) (node (node (lf 15369347235) (lf 131956697071716) (lf 15369347235) (lf 15369347235)) (node (lf 811075) (lf 1071955127940530202) (lf 811075) (lf 811075)) (node (lf 139104396091627) (lf 9445615774628938547260) (lf 139104396091627) (lf 139104396091627)) (lf 3391829))) (node (node (node (lf 122887) (lf 954855489308098600) (lf 122887) (lf 122887)) (node (lf 61576946524206) (lf 1134999473396383784) (lf 61576946524206) (lf 61576946524206)) (node (lf 981902380739747986) (lf 1062970470351863900) (lf 981902380739747986) (lf 981902380739747986)) (lf 2007251)) (node (node (lf 1677910023) (lf 1135033559263707238) (lf 1677910023) (lf 1677910023)) (node (lf 4362543129) (lf 1144019866924875840) (lf 4362543129) (lf 4362543129)) (node (lf 16846151899) (lf 8781650056275731136526) (lf 16846151899) (lf 16846151899)) (lf 68727732019293)) (node (node (lf 12684861589) (lf 11677728814) (lf 12684861589) (lf 12684861589)) (node (lf 9298023808194401632412) (lf 1071934784626606094) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16443613413) (lf 9445615755937240875034) (lf 16443613413) (lf 16443613413)) (lf 70926889394241)) (node (node (lf 1026919682631024772) (lf 9371657643955939688476) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 14430052487) (lf 999895882286219312) (lf 14430052487) (lf 14430052487)) (node (lf 8855504637150434525356) (lf 8707800059272789360708) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3424633))) (node (node (node (lf 1269899) (lf 95666840535086) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 864793394579767354) (lf 1466419) (lf 1466419)) (node (lf 16443416773) (lf 1112519965682810988) (lf 16443416773) (lf 16443416773)) (lf 8121131061)) (node (node (lf 1261038683667218452) (lf 102265050841116) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1531963) (lf 9372026963314640552008) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 8781442893991406600212) (lf 139103053766813) (lf 139103053766813)) (lf 139105067049149)) (node (node (lf 10671579279) (lf 136351925076026) (lf 10671579279) (lf 10671579279)) (node (lf 12819325103) (lf 990873288056397844) (lf 12819325103) (lf 12819325103)) (node (lf 8121016361) (lf 7674692308155511570480) (lf 8121016361) (lf 8121016361)) (lf 1157564759124345024)) (node (node (lf 3825606697) (lf 6862999529118679597084) (lf 3825606697) (lf 3825606697)) (node (lf 745551) (lf 936852084572684348) (lf 745551) (lf 745551)) (node (lf 1080995317913796782) (lf 9445723872015111913552) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1409091))) (node (node (node (lf 10403094675) (lf 1116994971498381370) (lf 10403094675) (lf 10403094675)) (node (lf 16443187381) (lf 139649520484448) (lf 16443187381) (lf 16443187381)) (node (lf 14430134423) (lf 8781343811501069385742) (lf 14430134423) (lf 14430134423)) (lf 16443416757)) (node (node (lf 405355854314037266) (lf 10603986974) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 1548349) (lf 9372081032898448162936) (lf 1548349) (lf 1548349)) (node (lf 69825364418591) (lf 8707800032884510294036) (lf 69825364418591) (lf 69825364418591)) (lf 9445872510601273245884)) (node (node (lf 12953313433) (lf 138551887888456) (lf 12953313433) (lf 12953313433)) (node (lf 12953575613) (lf 882790193923776538) (lf 12953575613) (lf 12953575613)) (node (lf 7449976939) (lf 9445669811227397324848) (lf 7449976939) (lf 7449976939)) (lf 3506485)) (node (node (lf 1433647) (lf 1080949679992864796) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 1112503470323793988) (lf 14832738501) (lf 14832738501)) (node (lf 7584194609) (lf 9445804952201567518828) (lf 7584194609) (lf 7584194609)) (lf 954846693215076376)))) (node (node (node (node (lf 1335429) (lf 900806796221415454) (lf 1335429) (lf 1335429)) (node (lf 1071961176731410598) (lf 1080950779504492574) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027423944) (lf 1062963873282097232) (lf 14027423944) (lf 14027423944)) (lf 1085498367919390896)) (node (node (lf 99516339626117) (lf 117657073090646) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564823) (lf 9150539925943575281722) (lf 1564823) (lf 1564823)) (node (lf 6241869907) (lf 8781532962685419290638) (lf 6241869907) (lf 6241869907)) (lf 8255266875)) (node (node (lf 6241361947) (lf 12483657786) (lf 6241361947) (lf 6241361947)) (node (lf 106115557138605) (lf 936826795805245454) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504023779) (lf 7231970438291049119770) (lf 15504023779) (lf 15504023779)) (lf 70927023841345)) (node (node (lf 15369347241) (lf 136354877866086) (lf 15369347241) (lf 15369347241)) (node (lf 46184320770114) (lf 846775148047990832) (lf 46184320770114) (lf 46184320770114)) (node (lf 139104396091621) (lf 8781587031169715273788) (lf 139104396091621) (lf 139104396091621)) (lf 3490135))) (node (node (node (lf 2617368583) (lf 102266125246522) (lf 2617368583) (lf 2617368583)) (node (lf 132503030849705) (lf 9150611973642008690728) (lf 132503030849705) (lf 132503030849705)) (node (lf 51132995510293) (lf 1153042462899437660) (lf 51132995510293) (lf 51132995510293)) (lf 2023603)) (node (node (lf 10268893331) (lf 1144050654123114616) (lf 10268893331) (lf 10268893331)) (node (lf 8120639513) (lf 9298276011418640646208) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675162) (lf 9445804900524521013262) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727329366109)) (node (node (lf 990895282651873428) (lf 105565196386356) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592303) (lf 1153057303823384590) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 8781587012478017601562) (lf 1892455) (lf 1892455)) (lf 70926084087873)) (node (node (lf 11342766243) (lf 8486258964412544385052) (lf 11342766243) (lf 11342766243)) (node (lf 14362935430) (lf 1112518862144634928) (lf 14362935430) (lf 14362935430)) (node (lf 62129856929839) (lf 8707854102468317904964) (lf 62129856929839) (lf 62129856929839)) (lf 3391869))) (node (node (node (lf 42884040613894) (lf 963869285632622644) (lf 42884040613894) (lf 42884040613894)) (node (lf 417811) (lf 1080969475228827712) (lf 417811) (lf 417811)) (node (lf 121510330671253) (lf 6493920524759159963662) (lf 121510330671253) (lf 121510330671253)) (lf 7852564565)) (node (node (lf 12416393365) (lf 10469769244) (lf 12416393365) (lf 12416393365)) (node (lf 67624193450011) (lf 1135039055815114848) (lf 67624193450011) (lf 67624193450011)) (node (lf 995415378645057692) (lf 8117414150532183326740) (lf 995415378645057692) (lf 995415378645057692)) (lf 141304224653533)) (node (node (lf 14966579351) (lf 12885688384) (lf 14966579351) (lf 14966579351)) (node (lf 17114325167) (lf 1062930883906732052) (lf 17114325167) (lf 17114325167)) (node (lf 7584129065) (lf 8781496952580097933360) (lf 7584129065) (lf 7584129065)) (lf 3514795)) (node (node (lf 12416589993) (lf 7084387479601361141788) (lf 12416589993) (lf 12416589993)) (node (lf 876635) (lf 999902477677985843) (lf 876635) (lf 876635)) (node (lf 7584211053) (lf 8781713142954398154832) (lf 7584211053) (lf 7584211053)) (lf 12483387450))) (node (node (node (lf 14161240211) (lf 105562445185088) (lf 14161240211) (lf 14161240211)) (node (lf 16443154581) (lf 1144040760733057126) (lf 16443154581) (lf 16443154581)) (node (lf 14430150809) (lf 8117360104038119899150) (lf 14430150809) (lf 14430150809)) (lf 974951)) (node (node (lf 102814874558611) (lf 11544100904) (lf 102814874558611) (lf 102814874558611)) (node (lf 33539064504349) (lf 135803645329459) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699612375) (lf 8707854076080038838292) (lf 140202699612375) (lf 140202699612375)) (lf 141304358985967)) (node (node (lf 105563720745112) (lf 138552693194836) (lf 105563720745112) (lf 105563720745112)) (node (lf 106115557171377) (lf 936833390257528858) (lf 106115557171377) (lf 106115557171377)) (node (lf 1007723) (lf 9445723854422925869104) (lf 1007723) (lf 1007723)) (lf 3424567)) (node (node (lf 26941189316623) (lf 8855464061865049227292) (lf 26941189316623) (lf 26941189316623)) (node (lf 6376005711) (lf 1062957271447273523) (lf 6376005711) (lf 6376005711)) (lf 8657969233) (lf 1080947482781679640)))) (node (node (node (node (lf 1204363) (lf 1080950779504255006) (lf 1204363) (lf 1204363)) (node (lf 1071961176664227982) (lf 8855247895680004816936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 1071971068510322768) (lf 5839167571) (lf 5839167571)) (lf 1007733)) (node (node (lf 7822122132367603810436) (lf 1144031962425442390) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2023575) (lf 900825485033406528) (lf 2023575) (lf 2023575)) (node (lf 6376087579) (lf 8707800029585975410702) (lf 6376087579) (lf 6376087579)) (lf 16980598971)) (node (node (lf 51131384569877) (lf 14362706006) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472877) (lf 999877188910473230) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876069) (lf 8707709964190497603610) (lf 1876069) (lf 1876069)) (lf 70927023743073)) (node (node (lf 12148121733) (lf 138555109113976) (lf 12148121733) (lf 12148121733)) (node (lf 125908377247941) (lf 1112496871911751728) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104396091565) (lf 9445723861019995635772) (lf 139104396091565) (lf 139104396091565)) (lf 3514795))) (node (node (node (lf 1237127) (lf 11543863392) (lf 1237127) (lf 1237127)) (node (lf 132504104607917) (lf 9298275998224501112872) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916741) (lf 1062971565836959838) (lf 14295916741) (lf 14295916741)) (lf 1859795)) (node (node (lf 14429642899) (lf 109961363914776) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 1026930672914923592) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057693) (lf 8117261028144852451348) (lf 68725987057693) (lf 68725987057693)) (lf 114852675792889672658288700)) (node (node (lf 34636696870927) (lf 136351522422836) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341791) (lf 846758097833058324) (lf 4228341791) (lf 4228341791)) (node (lf 7584145509) (lf 8781641055673546145818) (lf 7584145509) (lf 7584145509)) (lf 141304358969537)) (node (node (lf 11745419427) (lf 837764099160358940) (lf 11745419427) (lf 11745419427)) (node (lf 5436416069) (lf 1153018270220443696) (lf 5436416069) (lf 5436416069)) (node (lf 140203907735787) (lf 8781650085962545086532) (lf 140203907735787) (lf 140203907735787)) (lf 3359103))) (node (node (node (lf 95667109314694) (lf 1080962875944468532) (lf 95667109314694) (lf 95667109314694)) (node (lf 1466515) (lf 1080973873275338824) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 8117234003248553295886) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712114405)) (node (node (lf 1269787) (lf 136349911810076) (lf 1269787) (lf 1269787)) (node (lf 138001528627387) (lf 8855473108646722584676) (lf 138001528627387) (lf 138001528627387)) (node (lf 1135028616360984732) (lf 7674728321559367811092) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 139104664527037)) (node (node (lf 87421577519247) (lf 136352327729216) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738356260913) (lf 1112519959777230868) (lf 35738356260913) (lf 35738356260913)) (node (lf 8121098313) (lf 8191237171017337569328) (lf 8121098313) (lf 8121098313)) (lf 3375385)) (node (node (lf 7113916450) (lf 9150449837458353291292) (lf 7113916450) (lf 7113916450)) (node (lf 1679499) (lf 1112518862949941308) (lf 1679499) (lf 1679499)) (node (lf 8657969263) (lf 8781650099156684619868) (lf 8657969263) (lf 8657969263)) (lf 15301959780))) (node (node (node (lf 46731190542357) (lf 1080969473014235200) (lf 46731190542357) (lf 46731190542357)) (node (lf 417815) (lf 1135043457082949752) (lf 417815) (lf 417815)) (node (lf 16711852233) (lf 9445525677347623534606) (lf 16711852233) (lf 16711852233)) (lf 2023655)) (node (node (lf 120407194820755) (lf 105564391079976) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723839311925) (lf 693632411363393550) (lf 68723839311925) (lf 68723839311925)) (node (lf 122610177982622) (lf 8781650059574266019860) (lf 122610177982622) (lf 122610177982622)) (lf 140204578824415)) (node (node (lf 1335331) (lf 139652339056726) (lf 1335331) (lf 1335331)) (node (lf 17248559293) (lf 990876586591281178) (lf 17248559293) (lf 17248559293)) (node (lf 16040943843) (lf 8781713125362212110384) (lf 16040943843) (lf 16040943843)) (lf 3391803)) (node (node (lf 61026184060943) (lf 9150666010240467468316) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989263) (lf 1071964470836232243) (lf 6375989263) (lf 6375989263)) (lf 141303419363565) (lf 94568470110236))))) (node (node (node (node (node (lf 286739) (lf 85771235885084) (lf 286739) (lf 286739)) (node (lf 131403519221927) (lf 9372080982320913285148) (lf 131403519221927) (lf 131403519221927)) (node (lf 504455940260085832) (lf 1153057307447263300) (lf 504455940260085832) (lf 504455940260085832)) (lf 132507191877809)) (node (node (lf 99516071190675) (lf 954873081494143048) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515687) (lf 8855274923874838855732) (lf 1515687) (lf 1515687)) (node (lf 117661972889752) (lf 8707709957593427836942) (lf 117661972889752) (lf 117661972889752)) (lf 16712114361)) (node (node (lf 8043618171440365453450) (lf 126455112319016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 558479892791328796) (lf 846775145766289422) (lf 558479892791328796) (lf 558479892791328796)) (node (lf 70925010329681) (lf 7231916395095520575514) (lf 70925010329681) (lf 70925010329681)) (lf 9445881521099733975230)) (node (node (lf 12148088995) (lf 16912449632) (lf 12148088995) (lf 12148088995)) (node (lf 9445602264933595545776) (lf 1062947928685772826) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 68177238007914) (lf 8191237177614407335996) (lf 68177238007914) (lf 68177238007914)) (lf 3440961))) (node (node (node (lf 13221666949) (lf 810740301231980584) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446953) (lf 8486403086197690269736) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698602707) (lf 1153057308252569680) (lf 14698602707) (lf 14698602707)) (lf 2023669)) (node (node (lf 1237015) (lf 138547794247776) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 1080969471202164800) (lf 3825639449) (lf 3825639449)) (node (lf 16846135515) (lf 8781641049076476379150) (lf 16846135515) (lf 16846135515)) (lf 16846119099)) (node (node (lf 14832345243) (lf 16912842876) (lf 14832345243) (lf 14832345243)) (node (lf 7084401006900703232156) (lf 1112518859862933518) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15906676963) (lf 8191237158922709663770) (lf 15906676963) (lf 15906676963)) (lf 70926889590849)) (node (node (lf 1026919682631073954) (lf 774706007795548188) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1026937276696404100) (lf 990890336124108848) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 139104127393965) (lf 9445804925813288452156) (lf 139104127393965) (lf 139104127393965)) (lf 3539315))) (node (node (node (lf 4832165894) (lf 138550008963196) (lf 4832165894) (lf 4832165894)) (node (lf 1080969475564880044) (lf 864790096044884020) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14832804037) (lf 1153057309192093790) (lf 14832804037) (lf 14832804037)) (lf 8389599349)) (node (node (lf 1253401) (lf 92369446043676) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 8855473093253559795784) (lf 16711622825) (lf 16711622825)) (node (lf 558497487125119004) (lf 7674638249566820237332) (lf 558497487125119004) (lf 558497487125119004)) (lf 141304224768189)) (node (node (lf 10551960982613777399830) (lf 117660227125306) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 936830091722645524) (lf 12953575599) (lf 12953575599)) (node (lf 7584145481) (lf 8781713113267584204826) (lf 7584145481) (lf 7584145481)) (lf 1157564759124410608)) (node (node (lf 8486285992611741450374) (lf 1116987276057837596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646789) (lf 1112496872717058108) (lf 1646789) (lf 1646789)) (node (lf 131407411994799) (lf 8191345275000580702288) (lf 131407411994799) (lf 131407411994799)) (lf 10604339230))) (node (node (node (lf 1812127763) (lf 954865384912748602) (lf 1812127763) (lf 1812127763)) (node (lf 12685090997) (lf 131952938975328) (lf 12685090997) (lf 12685090997)) (node (lf 14967038103) (lf 7674539167076483022862) (lf 14967038103) (lf 14967038103)) (lf 16980549813)) (node (node (lf 405340461017030674) (lf 102265185058846) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 9224227824150620029082) (lf 9298276037806919712880) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332689936415) (lf 9445615752638705991700) (lf 53332689936415) (lf 53332689936415)) (lf 9445872513900345000124)) (node (node (lf 8191210140077751713934) (lf 13422559304) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664705601584) (lf 846761396367941658) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 540493534781538344) (lf 8191291214212866113584) (lf 540493534781538344) (lf 540493534781538344)) (lf 3440927)) (node (node (lf 130304812916909) (lf 9298113862040845713436) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027432133) (lf 936856480001851443) (lf 14027432133) (lf 14027432133)) (node (lf 62129856716849) (lf 8781713150650979549278) (lf 62129856716849) (lf 62129856716849)) (lf 810731505138958360)))) (node (node (node (node (lf 1106053) (lf 756691608145297438) (lf 1106053) (lf 1106053)) (node (lf 131403384938639) (lf 94568603975710) (lf 131403384938639) (lf 131403384938639)) (node (lf 61579094270024) (lf 999913478498795600) (lf 61579094270024) (lf 61579094270024)) (lf 141303419117745)) (node (node (lf 117108525703317) (lf 1080973871060746312) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466535) (lf 8855301948771138011194) (lf 1466535) (lf 1466535)) (node (lf 136353670561944) (lf 8117450176030667472910) (lf 136353670561944) (lf 136353670561944)) (lf 8523849851)) (node (node (lf 33537051025429) (lf 139649252048936) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557187741) (lf 1112496869630050318) (lf 106115557187741) (lf 106115557187741)) (node (lf 1585337444088922192) (lf 8707655920994969059354) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 70927023841401)) (node (node (lf 15369412771) (lf 136354743648356) (lf 15369412771) (lf 15369412771)) (node (lf 1613893) (lf 1153006175592538138) (lf 1613893) (lf 1613893)) (node (lf 132507057873069) (lf 8117504244514963456060) (lf 132507057873069) (lf 132507057873069)) (lf 3490133))) (node (node (node (lf 188423) (lf 92368305651752) (lf 188423) (lf 188423)) (node (lf 61576946524200) (lf 1144006672785342504) (lf 61576946524200) (lf 61576946524200)) (node (lf 1744981) (lf 1062970466325332060) (lf 1744981) (lf 1744981)) (lf 2007219)) (node (node (lf 5838675991) (lf 1117024658312331376) (lf 5838675991) (lf 5838675991)) (node (lf 8120705081) (lf 9150666030031676768320) (lf 8120705081) (lf 8120705081)) (node (lf 14967070875) (lf 9445732842930482954254) (lf 14967070875) (lf 14967070875)) (lf 70926889492573)) (node (node (lf 14832345237) (lf 131953073193006) (lf 14832345237) (lf 14832345237)) (node (lf 9298010295745849426076) (lf 1112519959374577678) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15906676933) (lf 8117504225823265783834) (lf 15906676933) (lf 15906676933)) (lf 70926621089889)) (node (node (lf 1026919682631073924) (lf 774711505353768988) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 15503794311) (lf 1062946276330856496) (lf 15503794311) (lf 15503794311)) (node (lf 9298240007368015970476) (lf 8781587035567761784900) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3449251))) (node (node (node (lf 1171471) (lf 837768496066019380) (lf 1171471) (lf 1171471)) (node (lf 434227) (lf 1080966176693944378) (lf 434227) (lf 434227)) (node (lf 14295802005) (lf 1153051258992459884) (lf 14295802005) (lf 14295802005)) (lf 8389566565)) (node (node (lf 10268893333) (lf 105563585773596) (lf 10268893333) (lf 10268893333)) (node (lf 4094124059) (lf 1080980466318442580) (lf 4094124059) (lf 4094124059)) (node (lf 139103053717661) (lf 9445525680646158417940) (lf 139103053717661) (lf 139103053717661)) (lf 141304224719085)) (node (node (lf 12819095707) (lf 138550948364346) (lf 12819095707) (lf 12819095707)) (node (lf 12819325087) (lf 999897533499818004) (lf 12819325087) (lf 12819325087)) (node (lf 6912811049) (lf 8117414165925346115632) (lf 6912811049) (lf 6912811049)) (lf 1157564758855909568)) (node (node (lf 401449) (lf 7084360458003596869660) (lf 401449) (lf 401449)) (node (lf 876623) (lf 1112503469786923068) (lf 876623) (lf 876623)) (node (lf 1144046262788374702) (lf 8707863116264642429008) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 11678081070))) (node (node (node (lf 14161191059) (lf 1144016569262653498) (lf 14161191059) (lf 14161191059)) (node (lf 12685058197) (lf 1035953270164340836) (lf 12685058197) (lf 12685058197)) (node (lf 14967038103) (lf 6936768483318561112078) (lf 14967038103) (lf 14967038103)) (lf 9298276040562678857908)) (node (node (lf 87421711769747) (lf 136350046027806) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738222026805) (lf 135799215906830) (lf 35738222026805) (lf 35738222026805)) (node (lf 4649011904371877396558) (lf 8781587009179482718228) (lf 4649011904371877396558) (lf 4649011904371877396558)) (lf 2089087)) (node (node (lf 12953297049) (lf 139651399532616) (lf 12953297049) (lf 12953297049)) (node (lf 12953575601) (lf 882803943590625306) (lf 12953575601) (lf 12953575601)) (node (lf 893035) (lf 8191345257408394657840) (lf 893035) (lf 893035)) (lf 3522869)) (node (node (lf 3288719399) (lf 1116978477548699676) (lf 3288719399) (lf 3288719399)) (node (lf 15906480325) (lf 990899682174271556) (lf 15906480325) (lf 15906480325)) (lf 70926084186193) (lf 963853892469833752)))) (node (node (node (node (lf 1138823) (lf 86870747512862) (lf 1138823) (lf 1138823)) (node (lf 1071953480082833550) (lf 963864889532268584) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131955422757064) (lf 1062963869255565392) (lf 131955422757064) (lf 131955422757064)) (lf 9445818464107209818288)) (node (node (lf 117108525670533) (lf 1035945571368353878) (lf 117108525670533) (lf 117108525670533)) (node (lf 2023615) (lf 1080966172667281466) (lf 2023615) (lf 2023615)) (node (lf 6241869851) (lf 9445615749340171108366) (lf 6241869851) (lf 6241869851)) (lf 17114833147)) (node (node (lf 51131384569883) (lf 12886310976) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557138589) (lf 1112503466699915278) (lf 106115557138589) (lf 106115557138589)) (node (lf 15772475619) (lf 7674692296060883664922) (lf 15772475619) (lf 15772475619)) (lf 70927023808625)) (node (node (lf 12148088965) (lf 136355548954736) (lf 12148088965) (lf 12148088965)) (node (lf 54980413792322) (lf 846773494955343920) (lf 54980413792322) (lf 54980413792322)) (node (lf 132507057823949) (lf 9445669817824467091516) (lf 132507057823949) (lf 132507057823949)) (lf 3375457))) (node (node (node (lf 10134610055) (lf 105564660129856) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607919) (lf 8855473075661373751336) (lf 132504104607919) (lf 132504104607919)) (node (lf 64327135043605) (lf 1153057309057876060) (lf 64327135043605) (lf 64327135043605)) (lf 2056419)) (node (node (lf 10671562903) (lf 1144052853146370172) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 9372062987713613070400) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 6936669407425293664276) (lf 1810525) (lf 1810525)) (lf 68726792364093)) (node (node (lf 1302559) (lf 109963242962996) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 693635709898276884) (lf 4362592287) (lf 4362592287)) (node (lf 16040911075) (lf 9445669799132769419290) (lf 16040911075) (lf 16040911075)) (lf 4759827492747887902816)) (node (node (lf 11745435815) (lf 8855193845887406506012) (lf 11745435815) (lf 11745435815)) (node (lf 15436677254) (lf 1071955129416925232) (lf 15436677254) (lf 15436677254)) (node (lf 4649083970763082219598) (lf 8781641078763290329156) (lf 4649083970763082219598) (lf 4649083970763082219598)) (lf 3416479))) (node (node (node (lf 42884040736783) (lf 98965375418420) (lf 42884040736783) (lf 42884040736783)) (node (lf 1482931) (lf 1116998272247857216) (lf 1482931) (lf 1482931)) (node (lf 134705007206549) (lf 6936642382528994508814) (lf 134705007206549) (lf 134705007206549)) (lf 7852564533)) (node (node (lf 1253525) (lf 125354795368476) (lf 1253525) (lf 1253525)) (node (lf 8254873627) (lf 1144046255204073568) (lf 8254873627) (lf 8254873627)) (node (lf 1135028616763703452) (lf 8707709960891962720276) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304224653501)) (node (node (lf 12819095695) (lf 125357211287616) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 1112518860265586708) (lf 17114325151) (lf 17114325151)) (node (lf 8121000009) (lf 9445579739234849751088) (lf 8121000009) (lf 8121000009)) (lf 3547567)) (node (node (lf 101166882300070) (lf 9297996768450533867548) (lf 101166882300070) (lf 101166882300070)) (node (lf 58280156708930) (lf 1062952873400696883) (lf 58280156708930) (lf 58280156708930)) (node (lf 70926084202605) (lf 9445795929609149972560) (lf 70926084202605) (lf 70926084202605)) (lf 12886040640))) (node (node (node (lf 7748434236364146507923) (lf 105559559266368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 1117024660526923888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711868617) (lf 8191147080333092323342) (lf 16711868617) (lf 16711868617)) (lf 974935)) (node (node (lf 120407060603027) (lf 95668786282536) (lf 120407060603027) (lf 120407060603027)) (node (lf 68723570860085) (lf 114361222750288) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612319) (lf 8781641052375011262484) (lf 140202699612319) (lf 140202699612319)) (lf 141304358887647)) (node (node (lf 12886196380) (lf 14362083414) (lf 12886196380) (lf 12886196380)) (node (lf 12953559225) (lf 936847139119169562) (lf 12953559225) (lf 12953559225)) (node (lf 16040960235) (lf 8707863098672456384560) (lf 16040960235) (lf 16040960235)) (lf 3506487)) (node (node (lf 61026184060967) (lf 9150611967044938924060) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449747535) (lf 1062957276212330564) (lf 7449747535) (lf 7449747535)) (lf 8657969201) (lf 1134990678310223896)))) (node (node (node (node (lf 1335435) (lf 1116979578335592478) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 7822257249148155150376) (lf 1450033) (lf 1450033)) (node (lf 5704933395) (lf 1112519963803762768) (lf 5704933395) (lf 5704933395)) (lf 958515)) (node (node (lf 7822230220957885309074) (lf 125353654517856) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361316282518) (lf 8855337980866691924032) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6107586587) (lf 8781587005880947834894) (lf 6107586587) (lf 6107586587)) (lf 17114816747)) (node (node (lf 6241624093) (lf 1409120) (lf 6241624093) (lf 6241624093)) (node (lf 139101174472861) (lf 999897533097164814) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778806341) (lf 8781496940485470027802) (lf 6778806341) (lf 6778806341)) (lf 70927023743041)) (node (node (lf 15369412781) (lf 139654620758136) (lf 15369412781) (lf 15369412781)) (node (lf 117111747289221) (lf 936845484885434416) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507057627309) (lf 8707863105269526151228) (lf 132507057627309) (lf 132507057627309)) (lf 3539297))) (node (node (node (lf 1368199) (lf 11543511107) (lf 1368199) (lf 1368199)) (node (lf 132504104607913) (lf 9372062974519473537064) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916693) (lf 1112518865231642718) (lf 14295916693) (lf 14295916693)) (lf 1859763)) (node (node (lf 10671546503) (lf 10201333784) (lf 10671546503) (lf 10671546503)) (node (lf 12953526441) (lf 1080973869248675912) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556701) (lf 8781343814799604269076) (lf 68725718556701) (lf 68725718556701)) (lf 114852675792889672121417788)) (node (node (lf 52228882915343) (lf 138550545711156) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 882786895388893204) (lf 8523341883) (lf 8523341883)) (node (lf 8121016421) (lf 9445723842328297963546) (lf 8121016421) (lf 8121016421)) (lf 141304358904001)) (node (node (lf 15503515811) (lf 864785696924631068) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 1153019922709741616) (lf 5436416069) (lf 5436416069)) (node (lf 140203907735783) (lf 9445732872617296904260) (lf 140203907735783) (lf 140203907735783)) (lf 3383707))) (node (node (node (lf 95668115988618) (lf 1116991672963498036) (lf 95668115988618) (lf 95668115988618)) (node (lf 1482805) (lf 1135017068803883080) (lf 1482805) (lf 1482805)) (node (lf 1540295950055694358) (lf 8191020979543525720078) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 16712114389)) (node (node (lf 32437673631771) (lf 138548935098396) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001394393243) (lf 9150621013826612281444) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 8117450179329202356244) (lf 1826911) (lf 1826911)) (lf 139104664395965)) (node (node (lf 105014032031887) (lf 138551351017536) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222010417) (lf 1153002877057654804) (lf 35738222010417) (lf 35738222010417)) (node (lf 8121098281) (lf 8707746005082144538672) (lf 8121098281) (lf 8121098281)) (lf 3408153)) (node (node (lf 7114014766) (lf 9298023790048298139676) (lf 7114014766) (lf 7114014766)) (node (lf 1925339) (lf 1071960072789655603) (lf 1925339) (lf 1925339)) (node (lf 7584211025) (lf 9445732885811436437596) (lf 7584211025) (lf 7584211025)) (lf 16107266160))) (node (node (node (lf 46732801155093) (lf 1080969471201927232) (lf 46732801155093) (lf 46732801155093)) (node (lf 516119) (lf 1144050656337707128) (lf 516119) (lf 516119)) (node (lf 14295834777) (lf 7231970431693979353102) (lf 14295834777) (lf 14295834777)) (lf 2023639)) (node (node (lf 120409073901723) (lf 109962437656616) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570810909) (lf 806229005224329230) (lf 68723570810909) (lf 68723570810909)) (node (lf 139652943790238) (lf 9445732846229017837588) (lf 139652943790238) (lf 139652943790238)) (lf 140204578824383)) (node (node (lf 811043) (lf 15301640288) (lf 811043) (lf 811043)) (node (lf 12953526449) (lf 990890334647713818) (lf 12953526449) (lf 12953526449)) (node (lf 16846282987) (lf 9445795912016963928112) (lf 16846282987) (lf 16846282987)) (lf 3506491)) (node (node (lf 3154436111) (lf 9298239962830412316700) (lf 3154436111) (lf 3154436111)) (node (lf 7449731087) (lf 1071964475467087940) (lf 7449731087) (lf 7449731087)) (lf 132507192107217) (lf 94568469520412))))))
set_option maxRecDepth 524288 in
private def p31707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9643f448478fb60f841ee872f0e4a1c6440d8855108e042c26c885d0f96218611e87de90bb007c00888570d2e1b940d2885b803e00442d181aa90af22cc42d8848908f215c423485584ae0adc13b481b90aa206a423c847099e20243fe885b8b3a07aa423c01f0022211c45881eb10b316640d5485790ae133c423823d1161215e404823d0ff9215639787190e66221441b887d0d2e16743724853906e1ccc41e48518a9a2282426c54d10f5212e1f083dd09b2208441883170fe920c641787251061208e1b187aa9043206c453872710e9206e392873311051fd62af854d0ab2206c392889f11461fd4450481b916222ac45687f58a2a1fd240cc67b1cb91fd600f80110fe91dc61ab8770902b32dc08a8cd49027199c37347f98cce1a5c37347f78eae1e223f9c0d701391fbe28a85328fd30d141714771809a012c0608e4883671f8400b81b308b61dc423e83b48ee31f9c3b881b30cf21f2442b87ef0cba1a2c16188510ff21cd4390885d10c6165434b86e30fd21b923f7c7e710ae116c00e83e1085a19e41f1801f10b21fbc3458283050a0b0c42887f90e6a1c8442e88630d2e190c38285bf0a351fbe33c86290cb61fe443087290e262174431834b0e0a16fc2a1885a8fcf19e433082bd0d151dc633c801f0022097c3b887e70d151fb603f80cc8f431d7406647598eb21e8431247e987c20f743f447718366116c00b877107711fa609884d48ee31dc434382c304be007c00887e903551fae1b1875e8fd3007c0088515078e14cc0d285a30b32394c4588e4d10f91e1614382850e0a18dc29d47718366116c00b83b486c71edc3b542a18d461c1a13fc7590ee20a020d9c6790fda1a2c0d9827f04fa0af416482c305420a143e487e908fa11dc449885510e61fbc44a865900fe21a439687350e420bbc44d8899113a098c34b876b0e0a1d4c2e1878506c51fa633c87ed0d1606cc16182850f921fa42398873112a222439687350e42226c44c889d0d2e1c142df854f112d1fa633c868b05920a24142804d0096121c3f487f10156206440b47e98cf21a2c164848705860a2414287f70cf21a2c16482c305120a14026804b0fd61fa4055881910251fae33c868b05120a1439a8721102a0b243f9854f0fd52056026804b01562054411881988ca059a40ac6970e0a1c1c27c88151036153c2df88188fef013402587f70156212c44188210e42059c27c88b690971cb402088708ff3218439688508fdb007c33080110fcf19740d54755803e005c38287070b8616fc2338e4e83671f2416481b308fa11cc44480410fdd0d8e1b1884a83671f243aa82c903661fb444984770082221a1b1c22106c51d5615e82c90fce215423b804110a506ce16187c90cb206cc33a87f300fe1d5423b8e448eab093c15088730eaa21a20d9c2c3050e0a143e4804b109a06cc43988691cc206c4425821d0b82172444c871f113906ce3e4884d00220af434382c307ba007c23b83a3036621c42b0855b10fa21e428a87f58a6616640d241b388ee1f2442681b30fe601fc32c82a1050e19e43fa86370a76219439a872d0ff21a5c2df88b090cb010444547f98e5a1c843fc869d116d21360d982c911191fd61428283009a0bac3e481b30fe601fc32c82a1050e012c3fa87f9115221ac38f8e61114606c442685c104391fe6127872110de1d5606682ef0ec2098c3aa876c8feb0a141418011057a1a1c33c801f0e0e1184321851503551fce16482c3050a19e43f487f30fe21fdc39a87210fea1fe434b85bf0e0906ce0d98e631cc22194434c2850506013443482eb0d461a7444e8715113522363f9889708ee01044464865850a0a0c02684770a9e222c432872105d61a8c4484e63858621cc23b854f10e1398632c824f05420ccc17782810ee21d643b482609bfb03341408dfd0eb9397e32d868a9cbb0d2c34b8e570e0d396e31d829e9cb31a5c3214e5787c205b427e4e558cf60d5438387090c76081c14f4e539ca61cd439488829ca721d439588a69103220439a88a49ca3031414f4e4f838e0a7a726c72d1145392e3aa87609c9313e40b34df784b237da723c2590cf61a8c32147f78fe21fdc39687e89bef1a8c6fb4e4580821f62721c56f0b0d39063df879084331a5c3824217842e0a4c10c4e3f81ae04bc0bd4e3d8302071a71dc4a9020538e60a7814b020e09641728631053d1bb637686290dd138de12c869d05d138d612c82e29c6719943754369866a0da4574c2811bfa1e0a28cc67d037e146429d4ae7955a2b5c3988ada955f2abc573871515d138c6651811f190938be097845509a938b6334853287030b140eb437187020dc414f4e2b88ca0ed2714c2bf03ae389e149838688bf19dc22f4e258f5e1dd2711c8b5114a1c844404e21857e0b140bc4e1f84ba02ec6fc4e1d80960172420c1c30a2a14ea412c8410a9a209270dc5ed1c2938660e7822a9c2f0e2429083969c2b14842c24e138846190a708c57707c9383e30684189c1b12ac3214e0b8bfe15dc2d641fd83fa0152704c4af07c9381e2b981f303b938163db87a29c07176c2c24e018ade16126ffc2810ed237f63df87709bf70fac2ff84168f371e743cd441d883a11726fcc67d03760a7a6fbc35105d537d60c4819b004537ce6f98ae50aaa28e26f9c53d0a8628ea6f8c1bb0a7537be0c281930045) (ReplayFast.packedGroup 6 0xce40b80330f8d205e0268d13009631f409f8d7b026e0f84423480d855a0da2019c81702d21f040b587d7055a203409b804b18fa2f040268d13177a00b40198051079a07fc073806706d1206603280e6902f1f0c406c04d1a260f841ee810b021a04546678d75006b112c26a403380a6015c01a803306d11e263c4878b0f751dee3df877a900f0d4c109480183320c9a3f9c11519711fc61898e368f33007400887f28eab0d1c3aa476b90161c5c406468b88c60ed218fc081063e1a2c417882a8eab06dc11982128d170c7c04082bf0fbe1a2c3a9c6791cbd1a2e40d87e08a1722bc45a871d11490c7e3458081003e004440c823f063a0c6418f87550c250c7e345881906320c7400f80110eaa1a2c40c8319063e0c741888081047e0afc41e82ed07c60f841ee801f0022186c200836d03ae06b414d81b70376198c2e886970e0e1b8c26f84b709aa211423f87531006213c127850a8ea7094440087d30a170aa432682610ed61d4c3af87990a161fc440b807b0199200640388010a160aa4326826106c61e62422c3dd0829206640c883c908710ec321483d810220bc3f04837803a0044412468b8d161f9c040868b04ae0ae4333827707c20f7441e8697106e1b9a41ec68b0102064442488450e3220f241bc44b106304bc26a468b81021a2c417c679058e397a3c8c3550b991a2e3f0883101021e4441582bf0d16007c008881f105e0d2c1c38239035920c6040879110560afc34588af103e0d2c1c38239106120ae41588a3115e1ccc43e482b910220ac3978874905f198c04083e307c20f7440f882b0e5e19ec34b8875105e1b9a418c6ab01020f8c1f083dd114622bc38c8733103e218443e867b0d2e20be26a82bf06961c141c3823302de1734416c48f07561222415c7310e66228a3d4c293050a075a3c8c79101021ea43f088198fb61ccc3eb47a9857e0d2c11f83868f230204374823f1c511ba63748e228d17007c00886651032133c37386ed0c621a5c34587a90f21207e429872f0e3222ca345c68b01011e4600f8011114a22d438e8791115d2066332804d1c6e020440c881f0fc219ec345481f8102207c71188298cf21a2e163868a903f020415f881f104f19e4345481f857e0f8402688a510da217c40588b505ea1c74457823f070e0d2440f84ff09d2037c68d482581ae026a40cc66510321b9c3768697104d206604086651032209434b86c9105222a438b88a3047e07ac41e48298e5e1c64459823f03d62122412c66510321b944128827803e00443d4c7a90e5e1c643c888b28f53007c00888a90e2e1ea2412c081057e19ec1a58705070e180411c884310371cbc3ed48198dd21a5c372801f0022206c43a87310f53228c3c8c5950b3a06b23aac595035906ce3d4879081031d540d980810dd21a5c40c882f10ea1cc4451867b0a9a15644508871113d20660d9873301021d54374872f10fa1a5c415480f828e1fd61408e250ecd1ba6431887881031ba406b8755036620d40b7816d0fea0c443e1880f01ae0f841ee847508f2135441b80808feb1ba43aa81b30fea203e40c87db0e321f923fac6e902de1d5406b883503660f841ee847509aa1bb43fa87db0e5e1f7a040c04d105e20b4413880f010220a23fac01f002216540d547558dd206cc410883110ca21bc160867b06962094069816d0eaa214414f82570fe921460d9886510de1ba4410834b02da19ec1f088690e12211e23284fc904b0d2c33d82c101a6209472b87070e1218ec434829e904b0f74008847508f20e8a3aac67b07c218a431787070eaa13f23b7c35110491d5e3ab876e84c7093c131483b8cf61a5c38148378ac61f623c6c7b70f1920d612b8319056e199c13b48338abe20ca3d4c7bf0f5120ce2b1888e904b013412c86a305d520461098287070d1dc611e81eb003e004442c46e98fb606cc39787190dd21dc442d886b10920c7442b47fd8b3a1bb23b8c1b30e4a1f8c37481b30e5e211c00f80110d2e1dc4421831d0dda1b9c2d1866703551dc6374834b0cf61a5c382884703661a042df877109121994373831d10491dc6374834b0cf61a5c38285bf108e06cc3b888110ffa1994373831d0f9520461a5867b04ae0adc3aa47fd803a004405087fd0dda167441247fd809a2144188831d10761ff441a88111066020604084bb01be32f2374c1b30e661c6439788470d02208441b887d110a167434b86e90dc60c9433284890ee205d243cc8850e6622a2439c7870f5b1ebc3d6482b905619ec2a6855910f621e4438c5bf0a2a14ec1498704902f02bc05588950ee2205a437c86b11521c3c453486b8e4a1c6445b4869803e005c2df85c3038d219643288a30e4a22c2432c7230e5e229a430c3e307ba22cc45886ed0d2e16b442ec6630dcd214e45187171151211e1f083dd108e1354097885290b71cbc38c88b3047a2122429c1b30d02211c24483dd07c2134c26a885110a61f6c39787cb10c207ac36d885510b5214e431885311521dc40bc4853803e004440d86670cc606aa428c31f064a214a426c01f00220692425c5590fb9211e0d9844b088e1124423813110961b3442e817510c621443978733105621f4442867b06ae1c142df884c90a306cc431882f10ea22a4398867b06ae228c38285bf10a1218e38c871b10e9217600f801106320c740d247e9809a)) (q (ReplayFast.packedGroup 6 0xfb4223802907453a061f484189c0b1adc26241af850218947028772834f06bc00a81a69cff012c01c820f00b939f60ae829e9cf71294321477985021e2c3bc48a78e9a229c3a74e6f804202820b0c04b095e05847374e79839e012273bc029074939d66c286af1b1939ce25184d49ce30afc0bd4e6f8206006402d4e6d8226047c69c486d829a21b2735c6a10e0d28f60e7822e945b28f45168719148139a637c82110b9d0b9e12c834f05cd399e4b089550e322572732c0d702e5398e06d81789cc305dc0b982c1070d397e08f8dc89c9b003c7264e5d8842190a3d1c7a30c49395e075800703c1394e1678d369c9f006c0d44e4d80360692724c51d0b0939160b5874c9c63031c0bc4e2f83da3862712c06501d51e4e3d7879285cb09641724e2385920a7a68dc4a309b132de3218e350d51317e2bf857d0c8531061e1888c9577115426e4a5f859e03aa45bc1f100a122d61f484149167031c04e48b18e0213fa457c62b0c6e1baa456c60311571bdc2e748a9899a0f92453c65b0dd522961f68e2e91471a7417248a1818e010a44fc5050989227613580a0913721f40bc4899879a206244bc1eb124522460f681dc911f111c26a488d839e011a442c4a3110121b60368e3a90d70f3c2c3486587b2101633f867b09f5100e147863f0a750e7e0738001008d0b8e1cf82e310da101420183f707f20f64432888f110921961cf82e310c700ec449439f85c60fb4436839f10ca0fd4202840307ee0fe42008ca31bba00ec1e388910c3625a2171c86d073e21941fa840507ee0fe41e783cd08020f74431888d10d632446de803b00b622445f88bf307ba05340ab805d041e216c17180db06ee2256098817a91230f74106805c911b0f6444883f30076324c23284fd026e054463283d90b0e1aac3588c7f111a21bc62c489187e60f6423284fd09f60ee40aa815902b619ec4428b0b0dfa14dc29c829f01b622442998643087610b4244801300421f9c16381aa91231124343848890df043440c4863873e0fd41fc8c9710c636fa436c39f07ea101420183f707f212dc284886f10da21aa437c86f1121224e1e38e2a90df00ec4318deb078e21bc1db486387b2218a448c3d9196a32bc447c465078e13ec1d985bf12d12236225813309ad1fd630285ce816303a407580b10fea0522443c46509f5220637b84fe873f0e7c43283f707f22204443488b8d8e1b4c321488984261742443c3d908ca13f427d86f702b2221664a83ed194d22061fb83f908020f6425b83f308ca0f1c27d83b3076a19ec37b86fb038a00ec01e8b2b053e036c43dc689091921a60e18214873f21941fa840508060fdc1fc83cf079a100443483ed073e0064007801b00560f1c01d8cab194632b43a08c8510f62204085811b18be220e06b844f013922062c184c70a3a10bc1d3487b87da328c25c80470392073c63b860503c62aec1ce81a890e3078c12047418d6e161a1cfc3ed078e0ed41db867f08c611a43a0842f073e11cc227844d10e214dc29c887b0c861bd443e874b0d561b1c4378e31098e328a43ec37307060a7a43dc3dd10eb097412d802290e30ed433f83b7195a37746f38cfd0236131c35586b71b420df43a5875110e2185429d8e1d0c6e0824385487187ba21d23a0c3c7076a19fc1db83dd0e8232b4438887583860172438cc4107ba21d4247868910e121d662083dd01b621c642d805a8e830f1c1da846908c619fc1db83ed0a6e14e43a0886f163d1d061ed83dd10ea21ec344868510e20a7c3218ca306e61d042e7874d04161b1c0f58a5c8e8332ac1ed83d90c0a1d0435482dd190a07ac35b8a5e90f7123c06d829f06e61d3c30285c1070221e463b81cf11fd21e642d806090eb1bd437c8643053e1a1406d848e90e30f6c1ee8689053e1be410880610b9e0f6c1ec87410d121a1414f8643069e1aa2437ce1d0b8225a2434c3f507f2324401d83dd00ba0fd41fb8dbd07f23244202886885c7349c5f881eb1b0e0b8c167891490cb21941f883ef07ea0fe41ec886b10da218c647486d87f20f642848863192d21ae6df85091b6521961f783f5080a0fdc1fc83dd10ca32446de803b00ba21a60f6820d1c323572432c46507de0fdc1fc83d909fa13ec37b81591929218e232886182b213f242fc02707da11541d1485b82a6055c14f485980520e9a42bc3df09f916f62de83e4854319ec1a882a08e0f19ec3834853858e075a428c257011a0aec13b476f84b21dba427c6030831212e06b817a90930134025884585120a140b347e590421f823e3c56f07ad1dbe1a782e28ec31f8c3b0803307c20f740268011003a1f6c3e0871305861f943b7834b070e211426c87c3097a342c086884919921f2c0b6831501351f063f087250fb51d861be87e907c60f743f187d50f8205ac3e3884f05ee1f4c3e581eb033e16a43a287e10ec2212a427c7c706fa0f84026804b1a0a31bc3b0813f0fc2354439e84fe8f831f6c3f183e107ba13643e184bd05f2353a3b0c6470ce20df43f487d50d261c3402680df0f8605bc3e080ab056a1a0c3d587b10f6e1e743da8761019a01e409a84b7059e1af2425c7e3009a341417b87d30f9606440cf884b0f9121263e387d501be1f0c422c31b0f950c7e386831e907b197c41442d984a2037c16c481b84a20b623dec7bf0f79205e24e813f01cd) (ReplayFast.packedGroup 6 0xb476647b587fe3ad2288c7b5026e3ac42888c808f6b0cfc6c987b51d2e3b4e55d8ea89da30e140b84e979b2615bc74b4ecb870a05e274bcd9301c2363c19f8e9707ae00147658ecf8b123b362a98555008d3b2e6c980e11b1e320474b83d707160e340058bc9179a1ab435a86250f023ab474e8ecd068204547654ecd9b260cfc0708d8f0f6a320474b83d71d3a3ab41a08ea9179a2f241c5838d0d5a1ad431287810012002c75d8d91102e3b2e40d81e09d2f124424988471b21224609187ae8f6b3a5c19fc0e11b1e1ed4640833f079a0f3c765814d1a2e045401d814d1a2e04dc073800711223872765c7b51d690cfe3da8c81067e04dc288c14d1a2e03846c781151b2615bc75b433f9b2603846c787b519020cfc6a68e1903da018401d8c80867f2aec19f8d94892b0824172433f8ada2f245e685870b0a1ab435a805f03da16ec2dc851103ba077c005833f07ae125431284970f02206a764c49307ad22de01d87f783da01823dac0e11b1e364c3da83cd079e0ffc1fe8d951b223b246a687f7026e054468b811501ce000445b47f7879e0ffc6ca83fd1b223b246a6802d0fed3b2675d85868f6b3ac43da4ec78302008a762c49701d13b0e1a281709d83048c75547b59b26390c6c9856f0f693afe29485310c853ae6257888095d32ba41b24e31886a0e623fbca3d039e0d6c71880428f6b03846c787b51b261abc6cb8eb90fee35341eb800510d93af606580428fef1ed40708d8f1b2615bc3fb4ebb8d561abc6cb887f870a181440ec6f70e991fde10f8bc9179a16142c3864f0d5e1ab46cb83850c0a3ae41eb838d0716207443f8625066e1fdc1b34eb98922124c4408d909d4b00947524eb7892e039c00483d69147125c71247b581c636523d7c06d020503866c987b51d521ebc07088a3190205646c883fb1b2a3ace01d8ea6914703841fe8d910946364c1e687af026e054468b886f19a622946f88d828f6b03841e78d930f5e1ed46408159029a364468b83fb11463654669803b1d4e35342c2851d1d660fb4013845507513a9e1068e1c8f6b364c07083fd1b220f3c3da8ea68f5f1ebc75ac7bf19013ace70d8d828f5f1ebc0704ea78b0e1aac68d83ed1c2a360a74bcea71b2520660aa829e81c3206407087b51b263aa47588c81029a345c5e58bcf11463a5a758c1371d593abe24e886e9d5b00b40294ea98bda3532750c0cf01aa0a7a40cc0e11b2617b440c4abb841a017a40ccd930f6a03846a68177070a3a82071c02d04060152070c0e11d5232040a68d171146334c0ac8d91093a1ed46c9856f07ae161c1c486ab1b060fb455d40e19d52320440c87b51b263ab46ca80e11c7612a40828019059a01840f6856f03bd038610f8d931a2e017c0f682111c6a038c2b781df03ba038400583d69d5b12dc2b685870b0a193c0f9822d045616ec19c82ab0e2a1a3c1b287890d793aae036809c80af04fc02b4ea990f2206202bc1f100ad38e6351835105c91ffe09f88170002014a3dbc0210135038e6c981eb0ade1ffc4de89a701c60f5a3dac7b7024e345c0978cd3021638e43da8c809c7338e468b4ea78baa3652731c37f1cc53a862f48d969d3b00b402a4e9b80aa000c0ee47b78f6e35340978cd3024e345c43c8c811c7300ec02d88a3826e0564437849d1b2121e6016886d83e201523dbc10b025e334c0938d17043e206444c81370f7e1edc64047bf8076016a3dbc10b025e334c0938d170f6b226409b87af87fa3a6a3d3c04d1c711e9602588788f0b19ec3c2468387120e521ccc38907310e4e1c48392872f0e241cb445d8cee117220ec677083919c633886828de719cc3794261849e0982132c24f04c91e76091886c8f17096445147818f161e023b9c7af0ee51e563ce87948f1f1e743c747638f3a1d8a3d1c7b70f451df63db87b48eef1edc3be40698f7e01a2312c7a70c491dd63d2862485031ddc14047738eea0a023adc773050101a63ad8068843319ec10c4e3b809a38ea420c67d108104160268104820301340804107809a041a084c04d021137c61e08e1680c3012c03047038cf61c0a175c25905d50ba612c82e88e1719ec38547058cf61c12081c04d02051c2633d870880ef097403b427784ae09da31ac67d1be114ee33e853a80bf012c02f405b8096016a201c6350805020638680809d1310bc26a48199a9a2f3c5e58e89009600ec70e805b040a04dc0a6815910b6345c6c8837f093a20640bd80d510de334a40cc10b025e206466941c78a72071a744cc811d3a042c0168ea1009a3a240368e9f1c753a9614f80d504d6026a744ce9d0216334c7528d83005a0f041c48e8907293a96254888e88a700a41f684531d4714c41d44ea199023a746c98ea11a2d39ee2538e7a9d43043466980d70896217c6c1802d1c2e0eec24384651b2204fc029485f878e217a74fc13700a53a7674e8e9f1a2e3a14254888f0782360a447c3ed111d3a160168e849d3f00b40298137027e3a6a74ec12f19a6049c68b8065005a014c40b81371d37364474cc4a3108d3a5e02e8cd290db012c436405d809638fc06b837f02e6216c01c820500b90166025814d1c7605dc00c807106de0dfc02c8e95840a0a7a749c3ed1d23111c1d44e8f8a3a3802746c6f10b753a2e25188609d1301f40224e87804a06a2742c04500a6031c09b81729d07))) (q (q (ReplayFast.packedGroup 6 0x49c25484d49f2710ec2248c809f23036c069829e9f1f045424b84c29f1b048c0a887ae979716cc2d6869917953e2e0158f869f1320d40d34f8782b2016a7c2c38504953e0e09b8aba9f031bdc2804f7f8daa134a7bec52f0b590906753803904813dee0ac8aba9ef3056427f42419576083442d837f03aa09027bbc5770b9d3dd6035829e85a70b4c0754f73889e02827b8c023011206b27b7c1c904893db628a86429ed712b4255852491671a0c022842f11653d762278f5c9ed315bc0ee4d95820e365408141fd87fe07f22e2c4a308ca0ee42e284fa9ecf1a8c1a887049ecb0d3c0834f63807e14ec1d94f61896612c4292c5250a56190a7afc4471ebb0f1c1d14e038ada380a7adc56f0b113d667788f1c9eaf0fec1eb4e1b8ade386a74ac05b1d2a38727aac2bb04ed3d4e1078211053d3d462218c809d2b0d4c74a4f4f83da38727a6c12b00da041a7a5c3e5020e1a941724f49831e008a7a3c5d50ada16127a2c7810c4939f624e80e6913b036444e4d8388d20a7a3c7c03700720a7a3bac3ef1b05128601483d9096612c475f83a882bf057c73e449f893e128421c878f0ee93d0e64083e49e8307940d44f3f87de113c1d14f3d803606aa79dc56f03c13aae0958eaa9e3f00fc14f4f159132014a76fc34f05c91186230842c88af0fc436d845709b53a1e2bb8e09809a38226cac34f0f15360e2978efc898300b402242d78a0a1302169c2d305ae06ba640c57b179715e4321481780ca043440b4bc9834a06a4296827681c339ec321857b07c902566408bc9179603846c183c1012936461f783e49b1f009404e4d4d88c610b268bc3fd1d3903865e680e0990332045e480e1179a360c1e08d94979b0fbc5e64cd388c601bc2164bcf804206a25e6c52f1ced02967438276813f0294009809e97930eec1e38d831b2a32045e5809587123c546c78d4d1e3e334c06b81cf1b2a320401d809517922f340128683085e364404e81ed00da018468b81371dbe04541cf4bcb812a2f2c5e78f369e2b2f3c5e580951b2a320479b80e11e4a3c5479cc42f0d053c566a680e107e202545e58bcf09aa13741ef84a7094a1b6c32181830a3614dc78a4f3780761efc70e820510b60dfc79ac0db02f536561c4802d1b2a363c78f8cd301ae3cc479a888d1a993cd61c48f1f19a6009404a80e103ca3cd404e842f07293cd6012802d004206a4799c1c9008d3cc628e83969b2b00b46ca8ef91a99365607083f1012a2f2c5e78f251dfa3c1c6ca4f2587e214b42938f249e5f1b243214f2d829a0182795c4b10c853ca636d8e7b07c93c9e0a688909e4b39ec26c84d50d92210a791c57307ad3c8608a80e89dfb15dc0f28efc9e3f10d41ca4e9180523a42441c02711053a4e014852f1d253c761d283a307ca14942958423095a190a78dc6cf0c853c3636a85a89263000c02a4881886a1a0a408c2b90cda09da04ac09517922f34408803b1c3a07b44988d83110236547538d4d1b230f040e78e19009208a402385f7055a000c017803103b60ccc5744931807638740f6804b021603841f788811b2a15dc75383e51a9a1244014852f039e0ea421784cb1b1e08ac26385d30d5616a2440c03b1c3a07b47868f111a99204604a80e1190200b47838d9503ca35340f88e9d00a20ff409b8d9112623c64408813707c222046cb85f70fbd3c662e98e1892633534070893107b2167c440892f0bee365a498c7cf1a9a03842bb83e51c12128c09a846501ae140449681790e021bdc1ad83870586365c116872f12613c5e014852f07513c360f280e09df71d443a786970e153bd61a886a30e15025677a8d8301c22f245e680951a9a3c34640803b1e2a38740f68efb07e2363c1e081cf0d060e5c02380490452195421884350a3e000c01782ad03ba03342ba87a30ebd3bee2bb83c11c320e5c2e98efa9e2b3654789c1f31e23178470c4f0f8a2a14ea786cef51b0602546a6804f005a0cfc0f88d951d3a01443e5891107fa04dc6c8881190223bde1ec8846902303842bb83e51c12128c09a80d708ca05e428083470dee204275ac0cd03b61d74169827e812b0e24070809519023bdc3df8d9502b2053475a85731b22345c785c49d07ad02567838d9501c218042bb80949e131ce43734f0787fe038a782c14d02693c0e02d8037053d3c0622783a89de70fbc0148ef29dff15dc77ec6010b590cfe1ff833e9df714742d64ef9839e0f040234ef795761804106816b048d3bd601480e107de3bce29783c707493bc62bd85791ddf10f4226864282fb125c0754095805a0e240708bc9179a0f041cb8395008e011428e81c9039607442d681a707e2363c21a8cd30246025468b81a902fa003405480cd0eba09fc09e820100a13bb623780c49dd711a40624ee98cca1b9a773c6f709f53b96032811101cd0b9e35382e69dc70a7c770c0bb017e008a76fc4970926345c0a88d909dbb053c0838edb8f16136276cc6ab0b113b5e33484589dab1abc2f8858a9da70f7c4404ebb8d5e17c42c34ea988ea0ed274bc4650765364e00581dc8f6b031c0414511885e0e8a19fc02d03f903866c980e11b1e0cfc28887b51d6a365474b8c8100763a9c7544e979d2e3ad61fd83ff1b22056464047b59b260cfc28887b51b2a03846c78eb51da6320275ac7b51d2f36541e783fd1b2217b46a68ebb0b12) (ReplayFast.packedGroup 6 0x357c2e990a9045607b40f89090a153421c0e78d5ea14f00ec011508388d214e414f501d87fa407282ec497059e420c003905c9f8715cc7e150a19b6a338c7728d28a10f428484383c31b5940562329014a14b125c84150a1a10e36b42e990a1144a324a81dce9d036200b4029804501560d0481d50a3805a031c02250a1a142411c6dd50a1a10e36b42e9909f87ea102a84ec137018e05d284bc2c90ea5421e1e486071b82183c8438bf717f6425484b8231082a0fa484e8c930f7e00ec1da83b7018221047e88e950c7a18ac0d481a7004a1f9c15d8459091d42760f6909b87fe3a7284bc607212d393e0078e4ea12f37047de8f071925425600d8519076d423e39085baa11326142b18902a10f072411a9087018e3ef4649802d0085421e84b83bb212a36d48478dad0c0e37043078dc3047e08d47de9089192605e46dd83ff026e421c24984f2a12f425c649909983923fda84bc2351f7942568478dad21270fa4821508f846a423c848cfbd1925423e2e9908d87862892845c3c30815422620a846507b20ecc27e84fb0c6a0d5c31b8704a10f140c2828dad0c1e370a44ac379112942161e8800921070b3c08b80eaa10301c40a58102a0ff09bc0d2507d825a0df4198507b822a039a83cc52d0a4e190a2b2c6810fce15a42b281c90a3a069a83bce1d03da16ea83ac50320e70fd4206507188160b8c207506f86fa0de430c506d87ee0fd46de4f9787b23e5a835c6b70ada161a834c1811d49419e2fc840ea0cb0fac37081310b62136429685271cf539de1f38e76a0c70fdc2055061859e417e07580071e75417607481db116f04dc45b505b877e1a0a82cc3e7078a0e82821c3c9082940ce0f88e18957b2af482183c919dd2af68218cef116a2af2681c05b02f200dc01c887c957b2af48198cfd07fa318c01d904319de0f241db83b51c3a105423181c307ce14ec5aec62b08b12af68198cfd07fa318c01d904319de0f241db8e1d157a33941f3884107412af65ac903319fa0ff463187bf007638741a9904319de0f241da846916ba0edc0e1829f19ee41641f58d0120b61a2468188410a0a14841e08abca0b72d645ae8f911fe54166821841519dd415e0a687bea0ab0f9c1e283a2a067410c6778b5916ba11941e48e2b0766003c01f90330a7618f4315905507ce116282ac63d0c5614541d28458a0670f2471584652066121c1648f1f02b613f4829c3d90829414603a842ca09f0fac30484129fc71efc70e84651fc60ee2826c03b1c55412e36b85aa86eb0dd40ea824aa093128c7bfc3f11efd410e1fc8c6308020fd4821904782b21efa822c5f91c31410e67583f719f91fb615387ec883b02cc20e5041855219c278fc03d1e3d40fe14c81d6a07b174c20542d185a206ba80ac4a309f501561df802d07f201540298047202a02ac1a081b120770ac46fe503982261ffa81bc0d7013d40ce1e49032a06b008400a80a09cdf009473781aca0671194242503180760ed2817c5f5081d40b646e88d70ab2231a815c3bf08113cf60078f3ca0530fdc2f3840a9047208c13243a987da0ea276fc1071dbe040a813c0250142409601081aa917322e4465807f11a5408e1de840aa0430fe4204501f8952224280ec13f1d59406e3258670a0330d5c3844ac99d7e28aa523c93b12b60bbc4a54a2b80520ea217dc2fb145626ec17789be94570bec17882f5148d289e5648a2b0a8a289a526c1e51f690bee4de8a4505f62932806c25904ae4032528c1310659292e80c8a5914960bbc5285019a032293417b8a46a0330bcc17e8a44a02f02dc0b340b9817202d40115015877e0112809c3f900a94046482855f1319403e09886d909ad4036098837d0db20caa3ffc3fd0ffd402e2909009877a0e5a803c5fd1f69401605e8022a00717b42fc8dac8f7b19f433d85d08f2f1ef43cb5001844206c41b44a2587f2102a2a9c55314493ffe1ef83d90bfa16a23abc7570f7527e62a689f89ffb1dec3d94ac98abe152456445478a8e15742b08a389ff70f7c7fcc67d0cf6172a7fbc02d008d3fd6012809a9eeb01ac04d4ac58bda3862561c025013e027412b8f748aa72b0c56285610aa628d2562cac31476156c5704ac38aba158c2ab8a32944b28945628ac30ab22b2a562c5550abe2b12512ca29145615445124ff38756123a7f8c60308253fbe28e83a68feb1bdc3fa4fed8bb6161a7f5c13709f93fa616680e89fcf046c2614fe588e60ed226ec683085e135e26b83d909b93f8e0e18fe186a60852279c6f109e53f7e1bc82469fbb049c71d4fdb895e054427e4ee5892e3b927ecc37d02f53f5e06a837f02f53f560a6805a9dbb3b74081426984d2026a7e9c47b076916ce3f381a48b5716ac1ed85b29fa317047e7c1c30a7521d62578104837b008c43a81bd053d3f3634c869b07c93f2e01383c71e7d3f26007801b03593f1e1088fc582ae017a7e1c1f303bd3f0632884bf0d793efe0b38fbd8076387219cc71506720d927ddc33706c93ee619188509f6f199c42848738e4e0abc338887306c93ed62bb85ae9f671a5c3834fb187d6104a7d7c493113d3eb625183e49f5718042e64fa9879e16127d3c3f70bbe102a7d2c503080d3e8e015805a9f43215c27d8f9f86ae1c127cec5770b513d967b287ae9f3705640bc405d825e01727ccc12700b13e5e1ef85ac9f2b)) (q (ReplayFast.packedGroup 6 0x2ce2527c25104a60fc487f85ac949309441278bd1060e04640898b4d1e4e2df2189c5ab1f2e1b841898c0902fa3e2c8a543138b561b5c7cb8a8b186605f47c58313171e293c5b243138dae093c092814d1e4e041459c8b5f062617ec5244c338b561b5c3708ba51866293e2fd8251049e29241898a4e951740dc8a69153229a40dc2b58a8b16220fac8a085ac8ad715ac8994a8b877e3cc45454d8f804a12a4036901f009a42040a787891d492a2e81b914d077e16ac5458b2907ee363c58c86d516623bfe2f1840a9b1f40dc8a683bf071205f47c58afd15f20e540368123085e035c6c74a8b8b561aac81b914d15162c14128824f1dfe0fc458c9163823e0c1a545d14d206e454c1e08f3122c60fac81b914d07822bbc126824f0b563bf42d686dd0dc21b5c5948c8116322cc40be8f8b0bba2bf457c8075025209bc0128a8b22cb3fd423f80a2a2c745341e091631e6216aa8b1d0371622093c37086d716322cc47c585f515f209bc49d514da29a3ef28b0c4630c85457e0ac805ea2bb099c0d34fab865204941754f0390b63c0a05fc20d0aee3eac75385cf048a091c02f80bf06ae0afc6fc515b8876136a060c67f01820a7a8acc6d71f65346e1f886e10262346a8abc10d01c93a361fd8e8ca2ab0dfc12551538c0218345949123162145463788928a29f1774378899aa29b07b4128825303b5452e5ba8f27168d452613781a6a003448c5ba43398e2a0ce2155c2ab200106ce32681b2855f1c9c1575147821a3892513c5f92119151e2a38a269f5708347d54eed807a3bb2034c25500d145161f38416a1bb0aa486e4461895611827aec0271eb93ae60a88eb891470444451416582ca0d540304fb98cce3ee2594c3d31651450e1f583f11811450628e913f87820e5a89ec99f12c21c9c4d050b187e242c289dc3790495029605281a6a273013425483e4a26f15cc0f051358ae644ce128825303c144c61de84dca25f12a409384d8a25b049c2548e88a25709541278084a2530d1c10d5127877a44962fc8a24a2470ef47d344f1892613c2279c50509e5442e012910a9d87048c0a78ec31d8d44861bb817aa23f0e2412a82530056003288ecea1013505f608a817ca23709bc04f417d84aa09440be511984aa094c00647918f22172a88bc14f06de05da81bc38904aa094c81b51158a2a18d2889c3e71eb944467508268a21f0f2c74148a5878e3a0a22ac3ed08aa2294886c4a5094e2b227c5c255049e10d47c5507f804a41fa885c26f0f1244267508ff4a20f09bc489510587f2336a87fc56b03c140de016800c9f17046c04243d3805a09541288253001a0f4c0f04f5f8946134a707c151095e04940814da789263f9a6d2c3eb1ebd3636303841a99b717ac2054c8b99b636341e08c8a9b2f0fac7074c8b80b2365c6ce8c8a9b470fac20c4d9d87d6410a6abc1c90091348626b84d5094e1b9433390369917336c6c68e171b492236043802280b3336c6c68389111a00ac0168c8b1f16368c1fa84090816140c6ce80591a4212742fc8d571d4e3c8c6d34f8b911a00b47c58c8a911b43fc4468c8b22073b34512488da2060fd41fb8da31b4e056455d888d1aad440e87f8ecd081544061fa850308112f965128be38aaa3fda02cc4a9024e336c6c68be517c6053402c8103020a355c00c90291b4e0184108878b09b943fe66d83971b1922ce09588b28d7b07cc70c449989321d643d986bca1fb0f0c4b44417878a105a701c51d1c05336e87d90fd0776025466d8da50bd643fc6ab910120c6369a7b7c1ed1edd44065128eb3191543fe2f58e19211a07b47de8c8aa1fb43ec04a8cdb1b4a17ac1e189690c3624641188fbd144a322a87dc3e70796105224ac4b300be125476350f98a3a0e82780c0271e013e362578f8ca1ef12a4093888ea1a33ba42d44f598592209a79fc493098d336e87880951d2636748688f59078e336c00790f699b70fbc5f28be307463cfc2178ef119b60f942488fe69eb30fbc5f28be30a06368c1e38893001e3d641d150f7a1e202544498da307ea43d61e18408a1e7003c44950d18096005c0268c8b1a4200b444990d0a1e30f145e64f5f8c1a105a78bc3ef1e2d0b9e1f68f5e81ff03fc17350ef91020332876c465090d43460278da321a243ae1fe8052a083124c7ab41b3815e41040d9845e9d8f01b40804789807e3b1a1cec39d0a660fc422c43398d1e1e2419c50e98d261af220ec4e50839439e33680931ea93ede0468fb6a1cb1eb433850e38c8e19c2720ce410f6543860608166a1bf0bac1a68242855f0abc32382f30d260d943c4c7890d7543763268260903f04c440f50db8e6643663269040a1af1a4c40d50d586aa1c22869c34d05d54346645813f1b45433e1a685cea19b077c0ed83d5000e03aa865c6710d7a43263be87aa90e7191c43950c786aa3eca83dc49720f543163fd855f1015207e36c84d88a17207c2854a4d8c02293285bd0b701cd430e2fc840aa183019404250b9857a09da056c0ad217142fe08982cf060d42f61f183dd03ca16ba85dc6071d0142e60559091216f0f3402950b58f92157c3f050b38c161b5c2d74fb7809a3edc09a50b18dc216ba7dbc08d07c20f7415d813104ee3edc33684d2a15f0f2420d50ad8cba20a2855c6df0c8542a61fe8878a123019c05580e69c97392c0665087a10e) (q (ReplayFast.packedGroup 6 0x46568ca90631af9465620583f52327459c6bb517f9c2e45fa8c8c13109ad45fe2fc840b079a0fd401d81cf147a38640238049066a0ab40f6802f006245fc02f8c3d187204dc0a6827f1a821d7443780cca31f0adc14f518d87ea379a8c5c5df1af9226609b8898a31300ec1db8fbd03862e928c3c3fb1e15461625188b0a3070b3c7e1518182b23044607885aa2ff0564030517d81921de28bdc45104ea02822dcc56d0b7145e609b87bea2ef11fc0bd517580b6006404d82b702e145ce135809ea2e30b3c466516f8cfe19ec28051678076459a8b6c12f0139454e0ac9152a2d7035c88dc12d223545a638385d0a2cf11940ac850107721724030516390fa05d27d2c3f51f49454e37b915188ca14028a6c73b0431452e0a68fdca287439c13b866709ad45060969120a26b0d1c1c35133868e0852898c56d208144b60108ff4a2570d2c384505d808a011c06381c9204d045e08b905ca23f1a9417451078a720ee2832c1830a351b7e36f90618a6a0eda81bc6d109a5400601d8fe188ca0ee27d1c6fd0d510e4e28e83928b8b17147d64f8b804206b27abc26b204d3d360e788f49e93095c12d81aa9e6711fc2694f2b8ab2265a76dc9971d2b15344c94e8984ae096c317863f0a6606aa71dc0b7053d355e24b811720c10d361a682148dbf15cc36f4c3380420692108c21100bd30a61aa83470e9530260f68fbc8b7707cc2dd4bdf818e123a5eac07102112f4603681291fe92f3e2548104974b1efc7f08fbc8dbf07cc2dc44d5973e135436f8e7a973f136426b84491cf52e3e2548f4c9717082402f8349048d2e0e0d18f4896fb004c5e74b6784ae096c0d64b6583aa09ac0d34b5f80563ccc727498b931626342a2898e969b125c08a84c4968f09bc0968b3d86f20cc259cc3d907be16ba59bc025166e069c7e481ad03a6075457a825b1e052cde12b826b16392cc601c8e94963b00ec3df81531d292c6633e867f00760ee2582c14d02092c060a684a9024e38ec082801915ea3b6a57ecd430a0e352257cc2cf226d2bd6104815700c12bbe1fb83f51bb902fe106915f1f8e15dc30085cf017e091c31d83850e0d119e0f386e10b55058e27c848881a300dc0b1846700d603440624a8b8cfa0ee2524c1e7216103861f880e0943b0fc42d483df09a51fde1378e6f034e1ae60638d568c3f069c7e482351c3915ae24985731ead13260ea915c8723125c2498d3084f7131426483cd0722102212ac25704b20cba129c25d04b2041a128c3f7157905f605d80b71fe9003681b914d04aa2c1430f8b1107d61ae4006825104a6093c2b581db226a2ca42ff817d060e0c043558221044a16a40cf8195143905f61f5810b023e044c58c8afd02fa09ea30fc61f0d7340dc8a6800d03ca2c0230fd133079e0c0e1de90c284fb141c204425583d200320bec251049e1aac36a830306c22cc2006d037001a09f4582825504a215ac0be8b1907e2187c57e811301d60394248849d026e211c58e461f82fa44e458c417d823e05f47c58afd15f2048c464427da06e0034577824d04fa2c641f886e10262187c58884d907be419230fc00d206e09f458c86e1026244c213ed037001a093c7c5910715f10526093814d1c76006402d400d801a052474085ff0c1209f412a8251223e3e1c02d8137029a055c384861f0d72044c07246b997aa2f7c8a88c8a8c3f2e3c5c591511705052600683eb0c3e2a2c006827d0d720fac88f805b029a15ac2d685b102921aac0be8c3316cd1ae61c48b3d029a3e8c88c427d801a09f43708131116a135c1dd8f3884fb00341f5827d0c3f14741cb83bb082909f600683eb0096095412891410ad616c436583e5092209f459b8b7d01d62df40868b4c84fb0944127826f1f9224cc175834d1c3909ee25484d881db01b4094802504de028a006ca8b049a003428e827d0c3e2e7c57a80950a5a149c35c914318120e6413d8e7b085e03b4269477d8cd6035c7aa427d801a1474126861f15ea14b429386b92286302437081311cf609f426d46b995ea09340be8f8b16ea2d1c793862389663caa30fc3bd1e620032189c4b120f109f6217839884f71e745a3912d023244aa006ca8b185209ec13e83f106260034076856b0b6103b6128824f0d561b54183830302260d845c7400d84aa094c1c48b67001a00ac076825104a61fdc0ed40ed84aa094409b815901da12745ea431384f612a409383f10626012c26c858d07c909f61f8825504a22e4c13e8b65022603ac1ea913284fb037409384a916be0464744912a84f730a413d8095181230cc0be8f8b0d562dd45a38a4f1e4d09ee61483130ba62a2c524814902fa2ce45b38c330d662e3c2fe90011715052681b827d04aa188c13d861f04a2093c2c08bd116722df408980e501d60c1c180849d06c2052435c877d0ec92ce61c4825304aa003401585d3029a38bc0304a49974a2cf459c8f8d149130a661483f10dc204c487fc5b107be1362614d0ff228230a459bc17d1f162cda614c25504a22df45a6810d01ca03ac09b8491093a211c6145141829a09541288253071200340ed802b0fed2ce659c8f8b174943fe096802504de2ea60d6802101ae3fd259ecb6502fa2e92527c3d907be16c2524d07517510c4e7cb85ab0d560c4c5278a4902fa3e2c6198b3d1e4e2d9a619c251049e458a5afcb651e4e) (ReplayFast.packedGroup 6 0xb4c44083011bc10b4e1808d0080d30c140128079072e148c28f851d0d0610bc70b802d09823fdc82e80c703a2072c12f8ec1060e01a41698f071a8e0c0630390ae85a71304063802d059e0c04289835b00a604dc0bc4069805a0e24183911917b634740348d9b092e02b421882d2860f0c1c089811f1a750c1e68e81151b350c161f48683085e3a04097860f1a410b4603385651c2e0e5c168830522761e9a182c56500ce0b440128e17060a01e41cb849f0d0610bc3fb8c17182613047fb80c70caa3b043c68d32860b01e41cb849f023e397c6178c2b00a90b4670b83050f4e0e5c24f81190d0610cc291851f085e1fdc60b8c13005a13047fb80cb019201fc0e5880d1a66049c26b86ab060e0c2419982d0901b205c78a90ef1b9d1fde5f28396893f2f9404a43059c2e01e41828e170d0610bc097849f232e035c355809f04be42fa24fc025072e2f94699802d11650c165eb8bdb00aa0252033ce1700ce31844408ca52126385c2b28c8700ce318408c8683085e0e5c4408ca5164e2c8c64e830518d6049c254908109ae445c790878b118e2f3c2aa8151213e32aa182c11900ca0b3c0729147026e124424e88471955019e70b8565190e00940338ca5023e1a0c21780d71d8231ac85282cf00c63b14050813704be05e41ad830080cf019c70b856507120fa485d8cb10ae60c14635918719561a0c217849e860b04bc2548b8f222e1e2c8e440679c2e15946438b21164a087c64e8305194a440403391f6860b0e5c5908b27164a2c8c09787f718d6044c8cf82cf0a26102c26e85f51d9a15543558031005e012440683048fef04bc6c745658aca1fda89dc88117ca37222b2c1e31bfa15923fbce170fee32944408dfd18c11fde70b81e321263274341842f072e14743fb8c61110232948078cb30bea102c84f83cd1956128c423813702a221bc63550a3825a212a438c43b085915961cb8ff70a8600b47668a250ab2072470b88711102428c6e4913b0792183c2b2896aa1470de409890a290e333b489d88710c0e07b484d8d00a147428c0bd50ef826e3a62790c1d503a60a7a054c3c91c5501a626080a9071200b488c839517b6366c03490ee9cbf397c04a403587d212a401a4e57879243b26fec12d23e52d56098837903ce1b841988467033244ea5a8c6d514391d7e12182870ebd1e9e5a88ced16aa01523c6c2cf0a251d7e142821c8cab0ac40168e9d00a606c46fe45758f4e040a289c3cd079e395a24fc4a3106110e608f81af8d663eba033c1150d0610c41cb8655233e429416780070002019c76281e1008a011c1a085750a260ac40d881ae883f079c82542d587be136a09ec3f7195901a620f875d0ebe09fc03487590f1a04f424f82d51e4210e26fec0ab068237f254ecabf0e562a728fbcc6b1f1a32aa8fac06d0246026a8f9c37910953dbe51285d31edd427684e8052a3e31b841f885b09edf3fdc7b78e9ca3df07b40e48242a3db178c83151eb8696173a8f1c20723c515c612e8570a3d304a43d751e785d60ca28f2c25704b606928f1c20b053d478608380750c8522ce03688b2a3bf0f24209518f84ae463a8dac02504de46d483f8021030638b405151dd82260b3c79d800701c9476e1bd8242a3b31bbc733871b0e4226128ebc11f022634ba8dfc123237d47561e483b68993078c2644f9ba2be08240ac916f1f0e00e47c88f0306fe3e6a438c37910e1101e2838406a3a7054442351d187fa0f5a8e7c1e3048547363358f54a397276c39389fca3930fa426c51c7a382322a8e2cc67021a316a8e1c509169944b6137912c802b008400a80a2a383046408f8cf8a37f01b4752512da25a41fa8dec5d70ada46ee3588586a37309ac78f51b783c602528dac1e3229146861bc91a0a36719e433d874ea3631d443a686890df23c7c841c3b521060eda8d6d1ad02f546be78f8e2aa35b02dc0bb51ab8c1e106a5a3c1e3168d46a6344829ea34f0bf448945d98ada17642c34e9b84063a6a8d2c623021124c64988f689d9704dc76551a381ae1eda8d0c1e30495467e167919d822643328cdc1ed026e0142421c4d30ceb112442146739e72134a2dbc6730cea16da5e8c26f17a146662ec90629d6b17dc70c4685859e43320edc68503b637c46b44e158ada175470a449f892e127a0edce1b03b52f3e0938bce8d2b0df4092817483b71a140ed8dd518123c420edcc1718260f040e78683085e012402380c7000600bc01881db19da00947608d331f7a07b411482ad1d69076e1cb851f0a46073c0238031005e000c0248683182e304c21980cb22ce373c8cc81ed045207740ed8695066606ba8ccc03b00be3cb409b8eaf1a65465e22584d6a32b05dc188c34506221e2a8c9c12709522c128b6c0d7089645b28bfc6af0b0d454e24e9146942f34bc7578dc6913b009444e49f58306008a2b8c2570141126e2b8849b07ad1e5e2ac89f48d0b0ef434246f38de61e5c2864a0b84ce0b2a342d17f1c2e1a141fb83f5232635f23d2cd711102332a342d1950bbe35f42fa8d7f22a635dc2e98bb1176a1a0c204842f0a0635c41cb900f0aaa14f42a88049018e1e9450586851fe607ac539468588c611a401d84770d121a141db8c5f0a7239a414f4a0b80760ee4244853910a607ac50b47a58076116c27284e30772122429c88530d121e9442d85c91415))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc206426384c604843b1876c8e8b1d144134b1b854e01fc1324b07940227f438c89ec95b72c1c58d8aa90e3e2b6a58dc71d0e6a2ada583c73115ff1cbc38b8aac95f7009413781ac95e747644c4451b8af2146a543c47d1fc929161c28c8a93bf38741a9805a8f6b0fc436a9006817b10a405e80768f1b00b48754513921223f411288f685630f0c15845118ade1d02158c2b1014a14448cc8b2a8a23144415885128cab17ac0524513814a2ccc2f78513160e1ac472180a48a2702942c0863b0c5e096412b83790f6a078c09886e3065114460528df104b6095c1c2860505622c2c01485eb0a222bfc2898b0703c63a3c0d6451384b2095c1678a8f150e0bf47214511814a17ac5a98c4916363e9458f42b1a20a029213dc03b076d06c609780d704f502c612c825d029a048c08040a5878602944ef85111f4e2ffc05881b116a62dbc0868ba5178a0b3c28991470f1a102c24e813717e2221477d41b19f4e2ffc0588bef22022fc46248b6f00ca42945e281e90362459c58541b187f228947fb8e9d005a21b42e981c903da47245cd40b195e609345a08025148a2fbc8808bf118922dbc08a849715e204b45e290a5059e467c00085131d8a011402382b1068206c432a80b095e3095c12e8824948b09748b646b987f23a7213dc44b013d02964ef8b4f1d960ef4052888104f6093412d825703ca06b40128af100aa2bea13dc9df169e3b2c1de80a51102096c12b81e5035a02fc0128fa716b102964ef8b4f1d960ef413d80a517a60fc477e8fa717c102964ef8b4f1d9609ec1de862f0506096c35c8fa71862079405280bf03923fdc58d46b9877a09ec7d38b5307e21a0c217862f0506096c12c825703ca029477e86b903922d645c68049059e01fc522427b877a397c085812d03ce096412b837906521aac6c790ab04f630d42fa91ed144a30c405f91c284f70e5c440827b0a122d82765c51d2011397e12c825706f2079c1934d8f83ce450a624c4af04b209748ab4b4f969e17e462446b9804a30b435c85709893277c5a785d3077e30ec2fa8bbf1e6230b459d8683110210bc5a88ba698770a3c14181d697571b848c84b4f93be2d3c147828303ae2eac616c25b04ae00940d54bab97560a3c14181d7077a096c12c8257004a06940f485990b4624ec4a5899905ee28945834bab804a429a5a7c9df169e0ef42058a25170e0fdc5954b4f877a2d3c5d58a2516052d3e1de8c2d051e0a0c0eb8a27039e30ec57d805f02b2427c5a74c3b8aee22047de8b1b0f920fc47d6909f163d30b6147828d03da084c70c8bab877a102c8b383f517552e960f49142970f0a3c5d24b53824e363a537c57707e23eb24efc51117ee0efc72f806713be0fdc1fa8c491ef630ea4efc51117ee397c1df806714de40ac4ef8b87026e05640b58c3b093a140c4378c2d1c7e2d4a5c3c51117ee397c1df87bf00cd277e12e8b87029a452c4ef85031859397e2008bb103b6289c5914a6f8a222fdc1df825904ba019c537913b170d29be12c87b517b2044c8b847b584b2095c1bc81e3064d144672f83f920ba144443c8bb08a2300a4173905d0a222e1c72f8029051e0a341418291185a125c76c8a6f02221ffc4378c3b026e1ed421783c71dee0e8a3dad05d185a0a3c148828d05063b645378511170e044403287b51cbe4174016828f05220a341418ed914de14445c38c2d092e0fe47f38509189e3b2c0294ed98052035c76c4da7929224e417b89868a2347cc82e8029009a096c12e80230056037472f83f9051e0a34141829104b2048c0938a6f185a014c09b810913be0f1c1ec85111b4d47ce014804d04b60974011802b1cbe0fe412c8e9f02014176014828f050641748f981e503ad42ae12c825703ce42aa85dc945126e0bbc4a949078a8a157c4834e5f805242ec8f283c316060a3c141825b04ba075c0e787c91cbe011a8f9c25b04ae14bc0d551e58052429e12d825d214d250e147828304b6250a85dc02904b6097485d90a78096429a85dc02921762c8a8e1c25904ae079c1bc914306520c9c58d86ab0dae049459991c315fd47261bc8242a2af0544084514384b2095c3708131065d44ee0a681009b4f140c6d3511783e6445a88cc1e90651445e0f88b2a9287095c0eb81a4926b24d44a182f712bd336e1e18cda93bf096412e8b8713be30ea7c9c1331f2542ee0f2905ca1571b5c194505d84b6095c29781ac9edf0fe47b74f938dc209527b9c3f11c213bee2fa8c049db3095c12e8f7293bf12bc08449d593be0bdc4ea4e5f8056008a72dc94912720bbc4aa4d8f8952094a57ccaf9000e4292690c51d1db2134a60bc0751d7d145e28b853a98270d5c02f4be587864662438c46310e10dc61b88efa8f6f1edc83f4bdb83020292438c07510e12f5e15d9142971f182c5abc6d507e228747c985a8964b32048f84b21a3ca07947444ac7826e3aba537cb5716a60a7a50cc573230d22ce5378a190a9a29c2418c10d1a3120566248c4d053d203633f84888fef2054089811f19791e9e2258f7e8f1b01948ab46318212040c09282e48acb1b34855449f8c62396a221c2fd139110c6096826f064d0c26221806f01390c1e2a38acb158e1534514430591b6233c38f88e085a70fc441842d1825a1b848cb406981ca03a400383d503c1019e033856505a201a48498e171e0e) (ReplayFast.packedGroup 6 0xfe401681111a963d946a78f719d3e3a627b2c43520b504466618b8d1a9e11947ed8d0502220f1c6bd8095078604d44684f4b9d5e3412745c5c3042915fe2bf83e49b031abc7d74b9990be353a3ffc3d90ffd2e565cc8b951b0232146c7827d1915363e36a8d529b030fc4097804b09463a2c22b83e508d632026bdd04307ce0fac6a58df100b935b61eb805309223faa338c507191519268058094873723741cd88d70c9219c21cdc8dd073635b20dac1b500450e6e0cc88c71af623742b1854d11a2236428a8d81073638b42ca90e311bd360646e901b11a535ee46e88db1af6157c4634d7b91ba06646b6d0d91195358e34f87029a273ce4824451791260f1c6c7803f0a2e3a5a667c3890ad531f60258e1097b31b5426b4bc18922211a56ec549146928ce5e08add146614fc51b4add8ab2153456e4bc18abe15142a88a30977b157c4a547ff9c6a0b9403684b317b100ce0198bc1177a333c6b18d131ada1ffc02a8c7c8fff344c6b687ff1af6333c6b183bf1f4e459c6c04d7f81ae43b46bac42f14c1333e0198ccf0ffe2f746bd4b1f8aee36423ffcf4b1afe2c7c6ba8d130ffe35b27a5c033199e3d2c7e58d629e97344c6b68b1f1aea3d0e2818ec587ea40aa689c033199e444c6b18d9d1be235fa5e1c7e7091d2c7e0198ccf025e035c0d88d531c7e05cc18c82b714db0d241c347ff8bd641d2019ca6d1aea00cc6b187ff1d0529b60198d6321f629b458f8d7b095f12bc8e94b1f9ada1ffc58f8d6d177f140c87a4b1f87f20fd463e904d1af529b66898a6d18fa2bae8bc8ee494db1ffc77280331ac62efc5e18137027e35ec71588471d2e003c76247ff80660f1c6b14033806631f401691431aea29b46898065021a1ffc85b90ef1af529b60198c7d228635d40938a61085e3e541f48d6d077e298e1fc8e8494c30f043414033a28635d48498d6d228635d45308d7b07ea076c1df8bbf00662f0c5318d13093a0e5c341886f0a3a10bc09b805f081607b42e98a1d0dc2467c6454a6387e212a48a58f9500ea11247a14a6183b60fc401984a31c2211941f2857b1f4128461f58b1e941f11247af46c1826e3b9235fcffd1035187635f861d0d810dae12b82b9053d0d9e1b5827906cd28365068a61141e13b45364a0d94c628342718a1094c713942748a62955f2ad45578aeb15652ad63778ab49d970fc47654d9b855a3eea58ec02522f50dd60f1837486672c6458e42af86660aba28dc5270a351d161618744963701b47b246598cb22c6a438c4b110e1107e305841e9b13056c8c24d53825e465a60ac0a51829321e1fd907697bf04b48854bd9809a3d2a1cac0251ee1017602e80950792017404a8c87072a354c45a8d9b17b23e6c20a91ab190a0f9c64585051b120f044b3439580ba02546438bdf082a0f9c6c4841b0ba6073c13d853507292f7e02e83c901290e561c483c1072a10bc2b480490d022f7a77cc21f0c252b0634f83e4953b2a745604c8780ba025477c83e71b12321c8b68d5322e30f04033516d80ba02541f38cd71b11450e1e08880a1e742bc2df84fa9df30174821809499af00b477c405d99ae366c02e8c851a3b0f0c8804bdd878e035c22790ec80bb347402e8d8917ba2f641e38893209a3a5c0158c8707f2014c09b88471d8b0f6425683a31d8a0e9268ec05d21e6362266bc05d1b12335c5c68c8499af01746c483ed2286321c7ae844719ae3e5468e849d22d9450e02e8d8907da3d742238cd71f2a205c68e4f99804e035c2278ec080bb10048a183bf00ce2f6402e8f9b190901761df805d2202366a02ec40122860efc0338bdd17b23e6468e805d093a335c8b6d17910dd455e1fc902aa287354c04a81db224e321a89dce7f1f8e3c0a79ac3831e6944161dd83b49edf1c041b783589dab3e3468a4e03870a1d3228dc1830a6e146a6d0c60b0daa2ce47654d9f878644126c3cfbd1aa307b48224c859b3e380c6c380950786361c04a8d511b4232140f28f6e9b43361c04a8eb31f4e36826cfcd87012a367c2f58d87012a367c76a8da12332361c7a7c3c301293b566c380950786361c04a8e031aa228947598c849c07361c04a8e03144e38bc6424e039b0e17e404a47918f22084a6ccc5cb0f2239aa6c3d13b1b32361c1e08e171b3e073c0238ff7005632141e4904f191617dc7a78e189b33450c89d90931b32380c6d090f11b3e0f1473b851d1daa3fc46454e03878a380c5e68d9e9c0744ec1e28e031ced3fb62b68feca2870f9c1f58d871be2367a89dd13b1aa1444e0139112a277365c6cf8df121f6361a855c1cf1fed38be7178fbc9cf30f0473c50098b822102407c341101d401e21a8fe69fcb046c2624fa59f4a370c2fb8d5e9f4b17b42f48d629edb341c6ae813f18e13c761a3835302f13bee5758aaf15db2bac5764ab5956a2abc5758efa956b1c5c38f871115692bb63958aec95d71cc438d8aea9df71c5c3878ab095d71c9c5754a7984660afc89a4a5594aa29e438a8a7a9def21147104ed9a076011a2e3c5c70386145a765c6d509b13b1628a8eee9cbf0b347e1493183e224c26c7c00f002e3c7261ac389092e0f5a618c00f007e2f4e78783a4869b00e41a6805e971b224c00782e696c307b48664b5981ae43b25a7c4ab095a0f7c37b85fd200e16b42e586cf1ed92cce36b9006963f17fc20c476d8bce)) (q (ReplayFast.packedGroup 6 0x2cc2335c4bb13cd19460198dd3144e32ba313c115021a33e2286c50d0a9a037c46a872511bd15364a7872512911436476872511e112fe46e894d01be23ba20ac8d505671c9446e427987ba0f8c2d841b587ba06d2048c415012206ec0dc86490771024648c82bb0efa1ebc1598279129e1ebc4a686270f5e024447d43438d1e13a41a186f281231ebc4a487af01220aec20a8293070e05b425f88e70e1a23143d8879b0a1a13a415d8091082a0a4c1c387af12a21cfc5de427985660aec04884150526189c1c3870d02da153425f865105f21a4c3fd87b90f661eb43bd82d904f205b447742d9867a0b6213cc8c5203609e440d80df11c5153648680d7057609dc33589910ab22672159d0e712ea05bc87384d712e2189c15d8091082a0a4c1c3870d02de05b43d790e7097a0acc5098a95067a037c17c8693103634643c08ec70f7609dc32287fa8567189c25e82bb0122105414983870e1a05b43d790e70c8e1afc15985590a9a219c3fd90e50f71219e87382bb10ce2a44549866b135609da3fdc2f921d11afe5048a1f067a037c17c86930d7e43a2313c2bb0c4e1df633087fa8c4f1df40b7902c882b095c3138297082a21f43f3441581220e040b784150efa40b248cc0d71069192e469864b11b9241e27f841291e726cc4dc8551136d23ae4fe855513ed2316159901a911b1c943898a0490632464492855712411ffe46a88c509d2238220ac10b0c4e0d244fc888d01221ebc873837301ae20d45eb84bb10620404082887500320f6479688eb0ffe105423c84e3190a046467947ff91e633a46798c5d0ffe33e2479c8f30232322c64280950fff141c0f8892c8977042c3ff84ba91e7317408c8c8291d7044408c8cc889ff0f6427f44e3920e25f447984e311d528067368c8493f7322c6428507012925f627284e912f9189e15d862693f30aec1a386278c4e463a4f5c05b042507061a381c1231d021e15d808713d527c601f91068a931524391870f140126d630784189063042c5eb87f7946a1fdc08d8830935b0ffc4cac56d1d35262e08d8cd085ab0f6c16a4977924e0be448a4907931225dc27688ec8a9f19e433d87468a97152c73a805c8a971acc3588db48a9327fc5018717140d151e58385470e521c444f9454794061cbc4f8409181220e143f343078a9e0c1c2a3854b0ac628da2a2c7890a7510462088549136a15144db45498abe27e2208c9b913fa15244fd40918efa0244208823d1241223633d834b231d0246483888d048a10440cf90110121241e048888d046e262c483855f1d29241e483890893170d1c33e81c3231d154e2a489948a9f0c1c2a38ae50a9e28ea048c98b124a2234208818b033e079411e87dd13ee154c4d68ae1141a0ebc0484a0d88221ebc54c883515c60be402e85e91489262e20888510cd6263a446c199047e104415d825706de37e44c54411857610440e9836f06d6189e31387fb81ae09da208c7fb0a3a1ebc1b7816d02de22341ec8105141a10445198a30946b04643fb4a0d8576062c0ce823d135a19f48c781c5135627ac011441182da0dbc28e82bb04ae393c02d8a0d082218a45ed849e941b26b4122867d0386478c10e441188f22234208823702da1ebc0b783d9020a0e141b7851d1c9e05bc0b687af0576035c13b883517ae189c8c78a0d1c7922360b7838502da0dbc28e87af0576223411e82371c9e2df408080d704ee20d45eb86270c52463c71e8a33146211e41e48a0d8a721c142808a350ab228346458095190a28b4283870f145d28364d78501141a39b251ac99d138e25344c2899f05f21c4c6454a338ab6155c4854a3192d6156447f49eb84ee18b403b488d8a3a26b41b7867d231e070c12281e5033a05b45ca85530776439c515816f070a1fec15d841901ae14e413b883517ae18b431487050f120eac03b8fdb146227ac4d48a331b7e37a46ef888d19fd28ce58385dd0bea3742518cc8b00ba025464285210bd2141c73a8ad493d7019c08f880b8232337a3fdc51d21ce0aec008801f07ba0f847db87fb035208f44d6867d01ae09dc41a862909b60dbc1c2918f0a721c1428591c68ff7202c2ac87fa93d327a42a0855b0aae28e24f4c9e90a96153c51a49e99462158c56f49ab837e26aa4d6ca331be62b8456e8ade9357071404847ff897e12f44b847af82da05bc5c983450ffe1ebc71a49a9935226ac4f484ed13e526ae27484e513d526a64d589a909c626b25cac039040a01825c9c2bb068a09dc31482e493cf12ec46a84b911a512ee46f89750976261a446c6b7023a10d44f3464988f20eda048c091111906d60dc81b4822319246a58111190a2e546a78b97198643dc6828817093a2e4c6374b978c92352c5cc8b958c92352c0888c85172a330c8898d1d01292e563248d4b172a43ec04a4b95822232142498b9318de0ff45df4b938f7e04dc0a6886f1a0919265c98111190a19246a78f4301292e4e6f88d9d00b919c61fe8ff7110240ea324c111190a424c04a83f5077e192463781db0f7e2e5409b814d1e96330a324d0930ce2192402e4671a12602541df8111190a0fd41f886711a0a013425481271c223b2c6aa8eff191519c684980950222321440b8cc322ae363c3384111822235ec04a411197ba352c8238c6f022201e45cb8b9300a92f765ee8111998635ec04a904718de) (ReplayFast.packedGroup 6 0x9145c58f208c8f231c46d8227119d093e12783371bfe18fa15ac2b50c8e432a372c2c3104d19861a58e6a8cb30d4c771464b86a638ea31fc65305fa098231dc6590fd61fb2308c4ad09f5176639d8319070d107633090b8882b03c43b740c3818640120dcc1b91bdd0ac66b1883b0b5d09661e18fa684770d0c3038257047609640d88b4084b30d0c3038259161600b42868be907f208ec5a98b6f102e3dc45f842598c0e0d0c11d8b5316de14345f4861117ee08c40868259178a40340988c050bde236a12cc607068608ec5a98b6f021a0b3c8cf8e2503da127420a423b8476096412b85d906f2107430383430a1a2fa45f7863b1682046c355841717e2411c30383430a1a2fa4158823a8c7708ec6fe85d98686181c5f7850d17d218445fb823b046218ec3178bc50dd61adc08f841717e231245b785d9169a2ffc2848c05070a2072308c3430c0e16040528be907d608c420c46079be2029428686071626429c0128b49051e0a0c82b87bf16ee04dc75791808c0f14346f880a5078230547838c1b0c0e00440128b491102302c5378b53181e40745bb4607868608ec84c8b208a9b10bc28e8b508a1b08c485744bf82ce05ca20bc4930a0613121a1c23b06862294118914504b2095c014905d056230546058b130ade00b420b85850b1217a435586b7184602541c2841d83c60ca220bc51d1d9a2d9c3a091b687ff11f43a84343847600ec7538606847708ec5d080a50bd60f0c6f88a2517364794581423b84623a041ff823b06850ffe1ff8bb104620eec7d84343974e2e6c4408b3b004a0d0a1ffc23b1be22e6a1a1cba71736095c12e88811676035c79c80a085230a3c141834284770f9c1188416846b2ad477d8ab8846308ec1188c15097e0a4420e850d014a02540f3825904ae187c2ca906f065108c611d8291097e107431f863b0c5e0a34141860d0c1e100c6278705104e3ef42728235046214cc2a683ff0a7e22ca2a6ca7514e61c64532450d85da08ec148804b097e18ec317825904ae3ef411b823114960bec2868c150c1616342cd88a90dcd143631d862f0c1a183c372423b852212fc11d82311f7908ee2c0823b083a1534308864b17ca14345f4464b85221074303c403078e09ea2a6c291083a100c2c0863f0c5e153427285328a9b12fc14882570c3d0ffe5388a1b0a8629ca148c4bf04760a442a68b1307fe1074147828d043a080c48843ff87fe07944ca8c148a9b43ec25f860d0a9a158e8b890868a9b08ec6f88f071615143625f860f0c1637c460a4291856212fa11dc41d0476306c05284bf1be22ffc8f282b08477107425f8283051a0a44147860d102a174c12d82570a1a08ec2b78df117fe00a472481ac8a1b107425f860f18a20a34148828f0506183440a85d304b6095c6f88bff005206940f18be10ade46ea25fc4bf083a2e1a27ac3c904f513961e2827a897f107425f8bb71e0e2c0a25fcc3b051e0a3420e821b039e23dc88b8bb704062c0a22ec3610459107622e84f5083a174c25f80a509c912fe22e84f5083a174c25f84e5867a386225fc5d3083a1174141828f043e075c1e18a27081613947d4445d89ea10742e9845d17424234581445d89ea117420e85d30c0a305425f82b11be22fa225fcc150562308c2b784bf0b0d13d62ff8607083a174c27a850d20662c8a286c283051e075c700903309cb147429084e5161513d6141828f0c0e075c2ff85d3176237c45cd856f0b0a1474272c0291e9110762e9828f0506096c12b841d09ca181c2ff8bb10ade075c6f88b9b005239240d544e5883a117475981db23ca2e6a25fc6b1005202542c281e30a3a2d9a22ec5810c0202945d0441d8ba638ba20ad15f17e10d0e0eb8e88867b07c458942d9927e0bbc4a74147805a0fe476c40df89ea39aa049c985130e1c3c4c44091812205b404987ad08ba035c06f847506320c54185831706da0df40cc82ed028e0b6449387af12490b6633586271a7e21d40828e6b0685037e048816d0f5a0c5418b830b06320bb406f841c828f192c20a88de81bf117406b819901220df40b680930f5a0c5c185831905da11fc16c80df11ba158c46340df81be25244a6894f128e239c2a684bd09ca189c69f88751bbd037e06f88e30ac623ba06fc0df067a12fc0a39088897f24042b1897a81271eb422e8091062e0c2c18c82bb09ae024c0c781a308fe05b41b6837d179e143425f873f0f2512fe5e78257097e3c7a16cc94512ca259c47482d911a11e4e26c83dd1705192e33588d3118e237c32588dd119a43a486488c48abb15744dc89e50ac227f22aec793136215744db47938ac6157c4f144bf8cf612fa3c0c70f121d1dde16a90b08ecf0d2c38347658d423832310c5f10bde359222ec78109021eea0a3c0b309ca051a16cc4e501be0cf40598147828e1d9c3b287930eee117431082d88f77024418a878108fe20c23dcc9250f6724842ac88f48f5f1c9448f47818f5a1e04048831510611eb6048837d0fcd1e6e67a810d1a751e06241809106320c5c23c831506160bb40b6841d923a249c48a89251192246c48f88e50d261c947e08e4108391df60ed8d5e8ef71c943898a7e8687249c492892911ca247c38783428e7f0f8401146f38952129403b44bfa2de12fa286c0bd00ee109424244bf8cf219fc2718b85188e143425f46bf8536))) (q (q (ReplayFast.packedGroup 6 0x28ec4fb84070dae219c1dd80250336004429785910b42168c2ca8f851466047c7a6823b18e233145ce802d008a031c1f284070d8641e436b8663034600941898423026a22e2519cc7f215604424fbc6630a5e101c51d819b0b4616547a68f851ab5101e51b8663004a14bc35589f71476101c6d88a351b71101e4fb852f0cc6009435584071b5636a42828a32880f27dc29788670776198c2fa84070f5e36ca203c3f5080d0c4e34d831284fb0fd413e4a4599e214146754a3199f2141c67949f78a3a14bc43383bb13ee003c5184a3b90ce0eec7984a398bea00ca3f9c0590fe528de1e488668fe71fcc66f4a3194623f82323c2fb0c8d28ce6d48cdd146636aa059c0b30c7528d66df8a3519cd28ce2498fe490cf28cc2c080a510cd28d608d8416946728cc331852f0b42165428e91df227e36a2519ca330b4216548ef80251692219e008800f0b22168443383e49467165420d8a330a3a38c2519c00f0a5e2fa45f6811b1c5636ac51a90790d8628ca51ac00f0d1528ce24986ab113e36c2518c67d002216442d083e51f9a12ac83c486790ce0ed250fc4ad20f1286e2fa8abe88c319d42304a139ac207c464a49f78b0202944fb49f98cea3532331c6630b4616842c8801113f2003c29383e510ce2a2c73d4a0d941a247c38e872f14fd283653b8a7b0e32299a504c4770859088e49188f5044624424fcc9f90475281e0e785128c8f092c3238110940b029489f8be894071ce43a98285043127e6147821f0506075c7a649f7872e2fa2433c67f0d36219a480c90107de0e923fac20b0fe9192e162864a899f133c77449f38d3a1baa3bfc349068e017a19bc0ab066e09fa3b1c7430dc9187630e875704c11d16057863a84730afc11c83868cbb19743a24121a1ae04843b1877e93cf3c7c1dc49e58cbe1b9233bc67705021e5422f49e3803a004404d478f80b232f225ec78f00c10ad639284bd05690c5615b8315070d098e067809080f701ec32982ff04c5278633e81c3053d26de2e581c30b9d06fe1f78f7c82570a7c7908e3d037e069201ac12b006926ce36a83f10c1607945c785af167214b4640843b1efd246e17b89ba9233246c48c483d890e20f42464825a0f201bc41249b18dae09bc0f4907c8c9706dc32549ab83d216aa4cac1f31d19115e37084568eef07a45924457a162115c3bb497d82b205d24b2c26f002a23ba4a7cad315aa1c9c55348b3888e464244ac987130a1c9c4aa479b8e161d2a233c5bf0e950166233909300b115967818f91224101662b2846700b2043408c80790216471404a879b0dc24644217844714c2348a3cdcb7b16ee1e6c1bc889502ee46b406d86bf10b51e6e5bd8b7703b6253c691456588ce0164086811902161e6c04a85651a1222cc69989652322403c3558d370be2390a4b2c44719ae348a459c02d1a3634c4436c3fd10d915965bd8b7703c615946998df11a460fb4014844709aa14a41d4456587e21b8479290fe89ab2e7c26a843b0ac91e6e84984668cab19fc33e83b289bb07c456244678236043402c8d2f08ce367469d4467a1f637c4692441f8ba640ca02cc4dd00b2046c086841f1de6349220fc10b021a046c02c80790fee1374233841f077e19545c08b7f1e6d107e3cd8d25077e17d469f8f31083d1e6e2e981e707de177c2fa8d3d1a7e1b5c7da4467821a046c02c8d0b0bf2289c6348467021a016408d879b204634923cdcef309bb0f0c02c811b00f21e6c2f5810d00b2046c26e8655944a31a226ec40b08cf0fd48238d3880b3043408c810b08ce016402e89651be2345202cc10b023204342338b6916d60fc402c86551a2901660858119021a119c26e83bf12fa32142518d13116601624bec11908ce0efc085810d09ba427a459c3bf07e2136418f88b320c632145378d1e89bb259468a83bf1be217d402e8c8b0daa13724b2cb6916d6253e1f68655911e111c8864467821a042c233888f088e1294253900f2322253c32a844707da25942f78b911591259637083ed12c9253e0868467088e464437086ab0216223c25183c3129d25965c48ac8929f102c1fa886b1a81119e1e18467021a253c68d89651a0e349c4bdc3f5218525963708f392321253e233810d0216253c5318c651c2e31aa4a7c40103b6341c69485f32332102c69583f522ce349a233c10d0216087c1bc823b08ce0f0c4a78965112a036c199496580ce31924a7c3f9128f00b484e84c088cf0de41f881e70dc2346c6d08b3d14a2253c23385d30786418c4a3446783ce2924233857b0332437a4a7c6011f69251e6958d4315fa3b12490c2c5058e123248ec5910b420f9248dc91b14b21c3c52b491b8e361c5453e49199502296c3938a7e861315c473d83f106123cbc26d490f8dc21dda480cf6b163d23de15b82bf035523be0f48afa85af124c35782d691db199c13b48e98dc23cc42d448e7866a21ca1d0c3e70741238e28d8cd30c85234e24991d084933c8412448c5885e43e2459c3f5077e40ac20585070ba6322c2a6c6830a9a0e5a24acf27029a048c24a48a988520ee2433c42720f120c60e788f69037206c4ee89e10e32276240dc81b140a1c844f7481b8e361ccc4f9445787be115c7a8481587d6382a3fdc28504351fb652e819514511fae01f8539076d1eee2ff85ce8f5f142481747ad88ea0ee23c9ce1d006e) (ReplayFast.packedGroup 6 0x6b483c81d51e42478c32347b78aee18047fc821f0476079428d8b850a5a188c3db9081020e38e417089b7093e3c848aa4f4b8a1233fc7188dbe98af320c63f8e3118ad2ef62bb86011ff2087c11d81e50a3601b40918f4b170a082c0a7852d177a3dda7b0c1e50b562e1447681d516f93d460f2852d033221541254b85970a16aa7a4c60104163d227a5c06d004a087c11d81e51e6e028c04d916508ea0ed400d803d1e4206927a4cf770696090a7a2d1b917053d0e300820b1eee0d2c1234bb78aee18047fc8f3904162eda79cc0c11e3e0ed279bc06d009a09d413586231636365478f8b830b553cc61db8f2f88e20ee2795c47707713c9e36e85b09e4b1a9c1724f0d9c72433c1724f0982b61c042804ec78c020834763805f1eee3c161ab8fb29dff0f047fb4efb80560ee2776c6231c213b8e489891505de245a76fc5370b953b767d98f769db704b48884ed580763cb2769c81719d13b3601683bf22060e5a763c601041a31f402f84f71eed3b164c1872313093a6e27c83b88cdb118c234866c9d2b045424b839e945300ec13d8a291d17170470e41af823a06ba480c893078e003c00b89009d13140c8ab4e758d421d1a181c3f5060539b60198d650872359a72ec1551dd939264f8829e9c830ef45128a398bf228e2336c6550fd617f443e866d152538ee09a87f70f85382e2c88e0a819f0094137812d019e3dd2618c20b06de091a5edce7f1f8e3c0c5ed8f051e6922ae2bb85fd11561bdc61881c31e3a084a713d19f1a1138967d58b3c9c1b21140bc4e0b87e236860938da09c0b07a48ae4dff8b4e37ce7e68812942f285c6744da189523b726c7cd1f0211352e24e8d4a9af7035c5a749dd8e5e27726aac059022632ea6a7c6610b9d2f0e6a981b101ae112c36a8bc29a970b3c8a34d3996962d243214b4f83d231bc0108afa916305345a747a382b622c221bc433086e1e8a5cac57f1729347e71c8f769a2b18e4314845881030c7c04081951f69342e037806d096934163e487df044e1f5a681c04d00da008a3c8c7910b992d467e68b510dcd33e60268f6107c933d60f280be8aa73b6c2af8552920b24244828551121533ce48688f905ee23ea669c023085601da664c0190201330e2bb81e9037d308e06b8c2285f314bc4d5412185f2048265ec1e3236931be137812d1fe931a67a290d698bb04c41b6817498a3047c08d8115190a3b54668446188c2190a627c6c509a526ae37089aa989341e461dc1e923e130c62bb85fd0b952f860f48be08c233bbc37e8610974f0fc42fe8ba69847113c88d4c058d121d3a1c9c26f025a3fd404f8021085e0e4c4774965825a25925ffc12505be04125fbc01320492fc62bc90648b7715cc2dd49958ae626525f7c5f913052f862fe904a97bb04c426a41e783ce3f7a39bced3115513b6357845b05ae13b421787370d02122a5d8cbb1194915f62be86748efb1df463c4b61859e2d848af4bdb9cfe3f1c7c88d0297af17ac8c54ac3a2e62b0a5e2c6b719152efe0f49148977b19ec03691a51c72391c076842323d12ede1ab8f769763076c6da4ba78aee3c325abc6d50a9e2d5a507c6db141d2e8637686b3130d2e6e7fd8404973307cc7b44b979f9a2e567fc8e0d07c92e4e847822c972318040f386cb1f692e3e27b87a0971717cc2054b8980e641e25c3c1ed233d2e167cb8d9481cb0b3c03280e497031a9c1744b7f89463b9a5b7c2f31e752dae29785aa96d3047c7024b678bde1abc284886b08192d4631684b48cdb1b0c78d4669891e19a424644db824e136a0c1c1a9034e060c3368642969f048c7634b3b827e43aa598c66d10a9151621384291c221512334c6691cb92c961de87ae964735740ed8c76958325244a8871912990bfe17f892685eb0bdc17a88de8f4339ac5608706866f0ab419b87a096430f0c8334b1f9e562632583c4670ea12c0e1f383c5076a30c41d94afd879240c235dc2fd0d752bb60db85cc8eaf0a2c14b83868d77194c31f87570d752b961be875095c7199c321480d8cf22032570c6970cb63c22326c2cf1a110aa632682a895bf07cc1018c7290470a2481f42a98552208c86c4add86aa3a2a4ebc5fb13ad17661a585d8957f079c85947658cf61d9253fc71f14fd021e05a808695330fa473947638cb61d8a54ac34b22992a4e8d991b0952303548ba4a8187b22d3a53fc5d315d9126e1fd849a94fb035c8a0439d8cd20e7253bc345056e0c2c1c34a7580b233440898cb8868f0d1c8f54a73815618ea538c095059e348a10cc3570431284e509820303e631c2532cd5b03e2323a531c0a517d129761438e268c7f0a8c31f462f850618bc4134a5b8d2e217252cc0d70141295e08a8d1480d30b3c0344a4985de322a444c67d052e0a6c33d88889477035c5e84a378d6e131a2bfc4ad0afd06760c5819d0045275e2f785e31af927564ea82ef05fa275a221c9bb088626fa51ac3ed1d2128ce02684a91ee527de092815110e9219e37a86a88f7715dc3dd47b78b223b7a304c3eb0c121062331c02504de07a409687b68b6742b42d9430981ae112c09783088c8f1bfc7bb459184ba01d483c440782962f52189c4070d861b5c33181a3004a066c008800f0a5e16442d085a30b2a28ec18983e51c3a016c4ef80ff1f0e05340a984b50fe604d432086470e860e0c4f084108627)) (q (ReplayFast.packedGroup 6 0x15dc85e8b390aba246c09587f68abb3fe471c8e3501f626dc6c791550ae915260f28601167215742a487f68c8f07943c5885d070a0bea2aec1e50c022ce448d8e350a9301c4081450b863e079405f80a7012a15dc3008ff9043e08ec2d58f9700ea069c3c581351e420bec1c287551eee35147d9431f83ca029c2bb86011ff2087c11d8775004a071c3fa8123063e035c0508549039207547908d8f1e3e42f4543846f1dd61b0c34b81370a1637346d88d3707823a522a4c025043e08ec0d2824b048a006c1bf816b08210c7e3ba81e50aee18047fc821f0476071c05f80a716ca3f240d381c903a63c847508e6f085e3bac5db83bb0d063fdc64641838c46040a095c071020d03160c38796814f15dc3008ff9043e08ec0f28647030614b40538135004a03140448099031e0664428826b1e923c7c5c1873f217a238c36186970fce26dc14f84690911031630081e51862191c0538135004a15dc3008ff9043e08ec0f281c7018a0dfc0b5816f1e3e3bac8f1812a818b079410f823b0aee18047fc8647014e04d40e380250306092c0ea81d31e42363c78f89c91d4242f4050846f0d8611a418f80c5026e2b9c0e4810b073e247a237c43f20f1104677591e2814f180441280a704160dbc7b58f771c7226ea053c647104a1fdc0c1852d043e08ec0f286010a3615dc053846f0332107442a82430822268c2ae85c9172a0eac1ec84fa88df191c71a80a7104a1fdc0c1852d0aee18047fc821f0476146c4dd83850dca15247908a7908de05547bb876509f926ee0538825030633d40f282fb07861dd428e85770c023fe410f823b03ca315c1fc840b0bea322c43f8a811dce1b0c2359078814f191c41281830a5a33d405388551eaa09dc4228174904b18040128183104a063c0f2821f047615dc7fc81991e92071c1358f1f004614b44dd83850dca42d43ef49bb8c02060c41281e50332092a4d1d0c51011029e0c1851d0c8e33d40f287750c022094053820b06de3ddc71c82fb190a315c68e8aa6814f191c0c188250fee14b467a85770c023fe410f823b03ca1dd471a8a7f177a1b942a4818903363c8453c80a71eee3ecc3b390bd0c7202e476b89c1137618ec4d1454983ca180442e854893933c7c1dd9082937b360c1da485d8b420c4c42e8fcd003e06922a4c5491237272448d89bc8a93322c2fa8411048a27f42e48548977b147417d8c851916315c55385f520e929fe3238e350306209467a85770c023fe410f823b03ca1dd41c282fb190a33543619079177a0c4c28e81e5034a006c00f891d084e441453f4cd5870a060c28e864719ea180410f823b0eea335453fcc5714fe140c5534cd587762a4a553ccd5102e3462412c5770c023fe410f823b03ca00943fa820b1eee1bfc41247f5804a087c11d81c7013645943f58ea08307191c2bb86011ff2087c11d81e51dfa16ac1ee8e3703061fd409a802516ca34fc0e38789154e0a7a69fc20b02b63dba573c1d31e422a9e7508e5c8feb060c323860103ca16ac77e83dd0aee3fe43fa87f9154e1fdc5734aa7843e08ec0128b65038e1e245c281551d491fd60c186470c0207942d58e371f2e15dc7fc821f0476069c0ea8aa70fee1fd43a98d3f06de3c846a2c46f02aa13f269fc2fb191617d44fe89db0e6627b23fac5770fea2ef61c291ad1e412a9e7e48025035a00848b28e2a8307191c30081e50b5638dc0c181350fee2ef4553820b06de3ddc17d86f9191617d44e24bbd8fee04d4573c41d11da2b6e0ea8796954f191c0c187f7026a18040f285ab1c6e15dc7fc821f0476069c7908aa71f66173c11982fb060a322a553c3852359060e30081e51862060c0f28b65004a3bf41ee86010c8e33d42bb8ff9043e08ec0e38f1f0f120e5414f8ea11dd615dc3008ff91d423c7c08581e50eea04dc0b590e1176e092c12383b9077607240c385c9206a10bc23e874f123e0e7c28385090d0636ca1cfcaa70a0634fc24e839e954f351474a8dde91d72b6c5738ad30e362a9a0c1c1e516ca009432386010b563bf41ee8cf50aee3fe410f823b17521fe40e38f1f11d62e143c480231402405c5db8187158611f421f81830d862ef448f85070a0623ca5decc8b0a0e25fc4818559130923ce0898d3e8ff318041058f770df21fe2475c1e517522d9401286470c023bf41ee8cf50aee3fe410f823b038e3c7c5c280230f12405c5db8187158611f43cbc8f311d6157c3cb4ba9804a2ea20e3c025003200840358f21034a09ac14f91e3038d2e160128789053e3c7c2348ea1018901d62bb86011ff22e147b58074956f013403680250f123cdc88e4647843e08ec5de86471ed63d9255acf4b155e17d44a74aaf872e36fc8808db894ff408462b4235956a08d45578a7f0e462ada7b5c1e50c020a147a488ed1ed306642d54f658aee18047fc8f5100e91ede1d7848e80eb07942d58f97106a01d412546478aee18047fc821f0476146c0388b850a5a188c323821f04762e14038804d0aee18047fc87b71b1f075478f8df48f6f15dc10f823b0c023fe403887b703ca363a7a5cf4b0a0e140c1cb8db89e973d2c1cb8db29b1f087c11d8207849609141bf816b02de081c78f8eeb053d2e1603885770c023fe40f285ab1f2e069c03a86478416053c6c740759e421e2c20340718aee18047fc81e5002600840388075034a) (q (ReplayFast.packedGroup 6 0x41146b7453d899e005409180251c6a15dc038888900d617f411885d3034e06ac79e859f0b3a007c0c08e111d4205e41ad83870586037c8a884f789ee2b04049853d0a0e142451e8d6e8a7b025451e864c89ef28f401940df8b7e037c1dc44cf802a048c71a806b00e205ac0b4853d10461a5c0b384cf10a611944f844cf8bfa009427b8fc9035a39bc00f888d0aba166c7e684ce911b16fc74d44f78bfa15dc2cf859d0aba0b6427b8c8b0fca0f9234bc01502d205ac03585fd00e200ec70e8e7f0b82170c429888d0d2e39ba446c59d0abb0b64482453d82d205ac09180251c6a17f40d381ab1e7a409c2cf859d003e384416c8c8b171e2a1c479450b82d205ac1188e1d04ca1704165847d04f500560388025002a1ea429e441191be223446a409b99160c7c2084015802a15dc0388025111201ac2fe82310a1606ac71485cc802b01ac2fe802500e215743d48357069e0d240ad81a703561674010801505b2026c04a8481100515760be857700e20094444806b0bfa08c448d8e35126606b40d5859f0b3a38a42ae882901ae192e228809e8abb08c40be891b0bfa16042ae864b02ce1f9470884f711e5192e1188fbd0c9605ea499c02120d1246e012804d00da1e248df467f8cfe2a2a482c8f31915222658c888891e7476489e47f98ff2025246cca391c4e17dc0af40a7812a04444bd8c8480d7029c2bb807100d60a141a988d9011a15d40bc48ed92b62bfc4ae48e386a63fe48d282e11e192366038806b0aee0d4c3d48285014e00940d580210aea2964047817891af120c7e942758f521552035c071017e029c2bb8ff900d609d41358089011a3c7c32b87558eaa22ae4db885193d6173a3aac5d902f1195e2d485ab07ba067213ac071017e15dc01280d710b609d44298657204d09d62bb8071004a02fc42d80a71ff2035c0358275011621443aa485b850e06041ca81aa90a300f47754755853e38842aac905163e157c2aa898e8d2f00ec797827a84eb01c405f857701ae01ac8138e210729057e8cf8d3680d701c405f80a70aee3fe4035827504d60264046815f04ca13e44f8848904261f9c7bb86f515c23ffc47144f98182438427c89b684cb39fc781415f817e15dc7fc826b1e3e02640448275004a01340798789033a057c2d5821311c61a5c7bb406b80e202fc06b806a817f0a3c3aa406b80e201ac05f847313e2195a05fc06b014e05ac0918e3500e215dc132815502b222ac05f8825936e202610985ce817f022c2bb8ff909f21bf44f884cf017e0a7c3c885a905b20b2c1ee809502220f0c6458def0bf60ebc4b44265814e01ac045807102d6048c71a85771ff2146c1328823072a059c7df8849007637bc2d5876b10123b8c04a48098e9e28e44914803990a322c2838af28ff30f0c6428c8b0a0e259a3b5c5c9025610841dc4265804a15dc7fc851b03560b2c0c0885b042610fc7bb812b04c901ae03880a7024600942bb80a1204e01ac0378395050e0b1c3b5821302ce058c7bb476b82d6411c4168e350aee3fe4038851b0b961dac7d9826584ca0b6404a426584ca0b6649a82d905e60bf4499426584ca32123b5c7510dea3c6a3aac28303ae30b232bc8531e7a2a1a323c3af0919029e2bb80a706a639922e6c0d702e1152646d88d70aaa231a0c5d1d70129029e053826b04ea095c2bb8ff900e2146c06b818b00d601bc14f8643136e1bd41c3817a831701c4053825704d615dc7fc80d71e3e009404e8a870b9a095c135854901ae06040c582130b563ddc2ec817a8b9b009401187dd0fc215443ef45498aee3fe42a4806b053e3d4c29c85cc8a93012c012878910b62e121cac823072a075a053c0710a92029a208c8cb05ea2332053c0710aee3fe4323882308220254012851b0b022bc406b91f513c63fd404f91d7003200840378a871c6a06b41cd80a70b4e19947e686428c8f009429e441180e21524208457586e644d41a58f768abb322c18f80a68a930a14149802503ae14f68d181aa86a70d5c1a985ce8823160405285771ff2009420881ad0a1700840c09108882316040528577004a035c7fa802100d606ac0bd839b9ff208e41c1887d072b37e4576431f823e23ca132c7510222322c2fd8507129d04ae3328e58814f27544e889cf13a60abc4e6407591b6232c46b88cf0cae0a8c13283630f5614f446c853910a62374398839a80e318040f2807100ea029c7a487f91ed101d60388601043e08ec09581351ea201d2095c0710c023d4409542079b9a33c47188db0838f047c08c8ce8825710740f285ab1ec223b43fb8ada814f01c42bb86011ff2087c11d81e5038e035c1358f1f014e04ac0cc80c508220912095c21f047615dc3008ff904d63c7c06b81e5038e009477e83dd072a1e240c3829f1dd603160b5824a814f087c11d85770c023fe4038826b1e3e035c0f281c7004a029c04a851b1e6e027471a8a8723ae03145c1846f217a202440186c30d2e1dac72940c5843e08ec2bb86011ff209ac78f81e5038e009477e83dd018a008a038c60103ca30c403840bf8b56133c737407183ca029c2bb86011ff2087c11d831f0a1602fc09a804d00e2363c10340bf83ca02fc04a821f0476180409585490f16191c17d8755070a296c7bb412b83ca02fc2bb86011ff204ac3c5864705f63c843aa838502aa3b72095c1e50c02) (ReplayFast.packedGroup 6 0x3bbc04786cf931e28f4736408f806609e42a1808f14b11a6e2ba817300e2005403580b706920e1c15b82c3034e3cf43b8859f1c2203fc06f866d8cae05440a6866d0d1647040e38da71de6263a345cc8b13f6024a336c8d5119a232c17a89fa8caf1fdc816457582f615d40bc455984f2150c2ac8aae8c8323ec486440f881e02522bac06b016e005409a804d058215dc07880f302a20f942cf81a7083a0e6c3d9894c89ef245c39389268737322c4fd84f6862b013471d42c18b3a166c6f981a684bb1f0c2bb82f3119a232407f80d38b3e0f9205bc06b00e2097405b816f02da0b042ba8e60816f097400a85771ff2274c28d80b7026a01340698fb90c81034e2bb85a907b2097400a80b702d204d406980db05c204243368bf685c33c3435182e1136e127a05bc17704ba00544e98577016e036c32b425d80e20054035825d073604d40b583150622275218aca5d0aee16a42d583d90d160c5415b85748d172fdc79e81091e1a1a8c1a28850873709741cd87630aa90e6e12e8071002a01ac2bb85a907b21a2c1cd8103020a29dc5fb468b86a60e1c16185548caf3fe41a98647853e298c23c89f084bb01c400a806b0aee3fe428d817b026a097431889d30c8e013433388131bfe188c34e8b7d0211191e00a817b026a09744e9804d0aee3fe428d8641834e169c70886230cb61552318c57706a605440a68fb30a9326dc40385ce84bb0054336825c87630ec4323425d802a05ec09a807100d605e405ac0f102a20b6404a89fb1472103a035c25d0bfa01c42bb806b07020b143d4828f072901ae03880150bfa09742bb8ff900d605b41b983830f7e274c78f80b50e76209205ac5fd06e605b40b785771ffe152432b80b5012115262d5857713a6253c1cdc7f70a9101ae00a85fd04ba15dc7fc851b00d604d40b4804d13a60e6c3678fb90c46069c2d383e4873717f47ff87510e9a107437c86f517ee18c2035c0150bfa097428d857700d61b3c7aa81a70b4e05dc1a9839b13a6270480b8e3b17290e6e2bb85fd0d86097400a86cf1eaa069c78685a71ff2146c8238c7d139a12d43208bda80d7160400a85fd04ba15dc7fc85a907de01ac3a891ad14b611ec4f8425d84ba1b0c36785770bfa3fe400a80710a360e6c3d4869b02f604d40268eb902f203c407983e50b4e274c321839505723f2434583bb1dc6029a34dc73b070626dc0eb4075917201d21cdc25d0bfa0054038857707361a6c0b588350e760dcc79e88aa8d37005409a804d0aee05e407983e50b4e069c336c41d0aa90e6e12e85fd002a01c42bb817b02e620d43b1873b034e26dc2e785a70d36201a132ca8f15120bdc558425d8bfa16ac2bb85a907de3ffc7fc801500e209940c8819310461ea41cd813504ba0a3c42d425d90a609721cdc5770b0205ec035839a84cb00542fe85771ff2099409a866d0e7a05ac1b9838313a63c7c2aa841d08ee2fdc4f88e508e7b15dc2fe8ff902f21d441a9814b08ee1a244f889d3053d19b600a8265026a17f47ff85771ff21fac12e841d1e7a0ed400a851b13a619b212ec7510e8e05ac71c810917aa097443e426580e200542fe85770b520fbc7fc858102f605cc1b9838300d60994531855508ee1cf44f8880894c71fac79c4a5b8e9a1d4437c8e2294b31934822803294a7004c7c549d5802a274c2bb8ff9009a146c4ea86671bfe2df48d249d5802a274c2bb8ff90a36069c5fb85a7234a042474386650cb620b46cc49d38b02417403549d1812a321483a8c831c8236124e7c0711c5205340ba49cd9382053412e8100938315dc7fc86cf0d86188c78691e08d37012c7e6857707ca005428d8ff912ae1e2c34d89c122ce2d424e0c5810d9e270482e8e131e2d270603586431377109c21184888d370534582810109621a6c12e8ae317ed03de02685770b3e067407b83e493470134118851b0aee069c337859f0c460f924c8c0bd0045263e2848507194639046d9497b829e3ce24acc103020e1e244038d1e92af0d4c108494fa102040c1cd8bf6926b38e48678e348d271a4c35d4729929e1ca456c873115551ca639587290e462aa2495c7350e3a2ae23dcc095022227ec2fd8ad48e231c443948aac8a8736c46e6888119e109e61e183c11b6101ae0528a631692450c605401581ae01ac2fe801504f216742cd88130f963f3213cc06b0bfa00543f3826b004a01c449a80890a8609e43c481d70f71150e00a89350112026403585fd0fce09ac11880710aee22242a18f1f1e3a23f41a587dc91fb3c740bc83570fbb1edc2e8454383221f9c0ce87dd0f9215643f042218066088448685591321088647d822112ae150c4ac422184420bcc49548fb91f60abc47e494d929a2674179895c926b01c403585fd002a242e135817314da05ea3c0c90d0f02242a29ec8cd11ba237c15788ce89ef29ac534872714a5133e1ab87a0882b05e420a83570ab9023e0f88caf20ea32a200ac071002a133c3d48f3d011e05bc8138a87004a01c426787a90356007c03581a70b3e384400a808f069617f41ad859d02462e042e984f708ca3c22047c071099e1ea479e806b0bfa009400a81ab034e167c2ce8123003e38445c0853d011e05e41ab8a870ab914f601281ab00422962267c07100d617f4267853d1c5224ce06b81788d2f12b47d1440f8786103a326c5070a12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27e079801501f247340d18071062a274c04d8b3901fa23240b887f7013e03ec4ac40fd80e2026c0e340f980e203cc18a89d3013615dc7fc80150a5a146c2c080f901fa168448e80df170103f6084809502223d3c07f870d119217e44ad893b133225a432982a307fe12ec30e40f980e203cc4e9809b0aee3fe400a852d0a3603e42d080df0fee232207cc2fb0b0203fc38680f881e7026c2bb801500e200944a180f301fa0b0449a82f184d615dc1a382631ff244ec78f82f10bb215243aa42f18aee0d1c7fc8fb516720f7413585771e3e0e1c5c1806f10ce41e2160c01501fa026c0388025128603cc16087f1038f071c170c8c9122a0bc448b42c1802a026c0388025128603cc2bb8935038e25dc46688cf05e6237a0e3c095022217e449140fd813601c401289430aee03f40dc91a3034906e63d482bf072903f600a809b00e200944a180f30aee3fe407e85a1126a0bec7a781b920f220dc7e641b980de028c8b284230fb2247207ec09b00e203f408480ff812a044464585fb124503f6038809b002a00944a180f30aee1604386893501f30bec07c40f38aee3fe4296851b0c462c6c55b409f809615dc7fc852d0a36188c0a68b05123a42040818e3905c2004c010809f083a066442a82350e9200cc8e389af138a089c4df409f834a0b1c15f82350e92471c2218c8a813715dc7fc80150a5a14bc28e80710a3616040c6819f034216942d18a0501be24d404d87f7062a384404f8789004600ec3c888cb119a0ebc17a8f4f11a1027e2bb8ff9085602f403b907913e20a2414a86a12276202204dc0150a5a06840cf8195013e212c372809b003a1f243f091651065026e04f80150a5a212c3728071033e168c28d85771ff216942c0851d0a5e281406f89351c222e546a7866103da03cc04d85470316193446c8ad5151a0bdc54b409f8aee00547fc85a50b0214742978a050b46067c07e83730706035c04f89e31c223c7c2378a871ce903f62c08071002a067c2d1851b0a5a15dc7fc85a50a3a14bc50280df126a1c3416c80f9812a04442fc895b129624ec349899881e702540888c8b13f617ec3dc8ad301df1c3c56b40df809a3bb2047c8f3191601d64a68917124e0abc48a406b91e606e200ac06b00ea01c400a831501de166c7e68ee91e2e204c708859d0ba6023c714857701be04d407980f91c121efc77189d081bf03bc038808f0f52005418a80750b363844035859d1f9a204c7e480df020238a407e80ff0fee206a07fc01500d601c40478e2900ea03bc2ce83150b363f3440987a91c223f2406f81010aee382473080ff1dc6200c04a40ef811e15dc038801513a61ea41ca807500d603bc09a86311c4103de47680f70e621c7c4cf40ef811e01c43d480750f1603ba0e0c1c7012903de4cb871b133503be047857700e200544e987a9072a0ae403581011c5203bc3fb88db119e237446588cd0e622922077c08f0aee01c400a89d30f520e5415c807501de0f642d38a531b2903be047857700e200544e987a9072a0b14143806b062a38243d085cf139e084a03ac07500e201ac04781011c52005418a857701ee04d407780f91c7203d41f288f30b3e06e415c8197036a075a0dccc8b0213245c8d3892681df005407b813500ea174c038806b011e04043d48e2910460c544e98577111206e42d88a4f07de03bc0848013004206b415c836b1bf2279c3f5847902f103be0778151029a274416c82b9030e065c78f8022837315dc2cf81911c120b643d0890481ef01d4038806b011e04047148015062a16040dc88f31c7203dc3fb853c8373322c8e080fd119e237c0c882fd119503de08087a91c5203dc082887507b2293c3d081910ab9040642989f108ee1faa07ecc8b2382232207bc7a9104615dc44480f7149e041c0098021035a0ae41b582771c3e27c40db862908ca45a207bc7a91c52167c0c88e1105b203f45c78c8b0372214c47940758aee16a41f7808f00e200544e987a9072a0ae416282c7050e01ac71480b705b238e417285cf046a18e431482132382116401d805b0ede03c403a40b7812a044464585fb012326644cb872712b5023e0388015062a01ac05b808f04ba0b0407b816f02da398414a83450122195c5fb810081ef0054035808f04ba01c407b813502d207045278b7d021238e4479840f11e9097620e847b09063cf41da41c1802a03dc09a804d016e167c70880f90aee38240388889011e01ac2e9858104ba439c78b81c1129a19042ac82bb07371ccc392895e857725244aa82f3130d097679e855d134616fc3d640f7802a01ac07b8a4f034e2df420e902d0fee040c08381511c7223cc8e0839a81ef005403580b701ee1fdc0bb88cf11be235412e872d191503de0bb80b70b3e0134708857700e22224047801500d6274c0a780ff01fa2e3c07b82bb1e3e067207bc071002a01ac0478f3d11ae19b2047c0b7002a15d4047859d1f11023e2ba835b00e2005403580b70ba615dc34d813502d601343df80f70b3e023c7088e09083a1b9432f80f91e2e07046d38cf30d9e103e0e78032838327ec20740f7949e069c5be8a770211023e038801500d602dc2ba869b02d61efc09a804d06b615dc2cf88891c22382407c84b30cc2023c07b8b31007a07043ee408f80d601c434585771112005409a80b70ba6274c28d89a31b4e) (ReplayFast.packedGroup 6 0x7a41988125065205b46fb874c858333746468dab102e348a0b6c01500da0fbc0b64255846a071a0b6c1e906520a842d5851d02da03ec54e81cd12d1074e1e08d5882db05b40c181cd12b61cb44cc41cd8e6a1c44495418392aa260c38f8988830344fc6ac40f181e2074c0ea801503d216ac0c4819b043e08ec2bb8ff907ba0de40be85cf23c6196405c817882fb0de419483510d4603d20a8c12913361c4c4cc41298e5e1c744cf40fd930626142af890281eb0de471240f1a3420052053cf1f137901b600a812d00d9028e76289868113249447a855f124501b600a83dd07b201b413781e901460cbc1988345011218042cb8bbf15f60bac41182bf0302127a044c0890147005413781e90b422ea2044c5771ff2005413781e904aa0cc404481b900e9022600a81e904de0cc419783450fe901b6137802500da04a48f48b1b0f124594129817d0caa3a9203dcceb1b8e38c46d540718b86304c735406b8a5a146c2bb8b9507c203f483c4015802a14b4038851b0aee01ec118859700d6222406f81350111027e025803b19a631f2044c06b0fee005403d8599119101ae03d85fd00e201ac3ab807100f617f40358e29002a19742ca85970b3208c42bb808901ea05bc04f826b01320e1c89a834b0ba21f2c3db8b82813f00940d280a1003e11bc70886a70afe1a84078868a811338a403a826b14ee0e1c1a580890222322c04dc1cf0f0102264bb88c880eb03e4046406b80e215dc444801500f6026c2cc806b04d602243e5807100f608c42fe87e7002a146c296859701be16542cc85811c222e0c5c08f1f011e1bfc38085bf20f2109c1d983bb00ea029a035c01500f6165c11885950b3217f404f801d00de384483c86a100d5027e04d851b002a14b403d85970462037c2ca8599013e042400a807b004a16542cc85fd1916028c00f8821034a42b43f040a380e2005403d80250b2a165c2cc85fd046214b428d85811c22028c00d81a50f5242b45c0808f0eca39aa051c01500f6165c70880710b2a16642fe852d0a5e146c2c08b810146209c543889c814708c42e9808f0eca274204fc025009600ec02d89df004637d40b4850b2069026e00a807b0b2a17f4038809b0cf219ec58c88f30066309c5138b348137005403d85950b2e16642fe82310b02026c00e806f1c2241e435386a100d61f9c047406b81f242b4035409b8a360054296807b0b2e08c406f85950b3217f4038808d0fce026c17088c91c7223cc18f409b8b2a17f464587e50b2a17f464588f304d608c45c18f1f06ae1732046c025014645947fa87eb0702069400d8ea880f7005429680710a3615dc7fc807b013e02341a3809b13a604d442a81b902d603e43df8151234903f623584fc81f72abc103409b80e201ec046857702de027c00a8025128606e404d831105e2069400f80fa813701ec04f857700e202340128943037203d41a38ff9002a3ed41ee8f4500f6027c2bb809b024624d4078c92712260bdc48a409b80f6027c2bb8071011a00944a181b901ea0054296851b01e216840b5809a81eb022407c40f1813e3ed41ee8071004a250c03d808d0aee0d1c7fc80150f1205ac3df8f45002a3d3c0388577011a027c012894300f60d1c0b78ff90142084c7bb846f0dfa029a046c09f00f615dc7fc80150a5a14bc28d8581011a274c18a81350c46247407e80f1083a06640c180f50b221a5c35486f5129a190427b8558830701c400a80f1011a0c545c1852d04ee0a1c8e6841d0305071e10383c3155d060e01d857707621e42078c0fd002a01c404683150a3615dc7fc89d30a5a01ec09a8623123a027c52580f101ea1efc471815082db0f0c10341519c72209207ec51b002a14b42bb8ff900e202344e9807b026a0c54311891d013e03fc3a686f502a2164407e415187fe2a4a07ec5771ff21d3437a8d4d20f1023604f807b00e200944a180fd04d6023404481510f9601c404f89430aee3fe428d80150a5a168406f8b830f1224745cb803d1e3e2d441a9889a82a30224046826b0aee3fe400a8fb507ba2e0c78f835302f103f604f8071004a250c2bb8ff9002a14b428d80fd0b42037c49a8ee301fa027c038802512863d3c3e5851b002a14b42bb85a100e22e5c05340fd813e01ec2bb80fd1496048c49a40fd813e01c47a780ff00e2207405340fb804a15dc7fc852d0a36168448e8b971f9a342c23780a0813f01ec2bb8ff9002a14b4297851d00e2146c2c0818d033e06842d285a3140a037c09a8935013e05ac1a387bf013603cc7088b9501f60d1c7fc80230f1200f4109887d1a9d03ce3ea87d305ee1f8a04dcf4f01e60f8404d40fb8032342c35088aa81e73d3c42380a6813f15dc28d80150a5a3fe42c0851d0a5e28142d280df126a168c0cf82d90aee146c00a852d0b0214742978a050b4a065403881111e9e341404dcb95014d01ee2bb8ff9002a14b4038809b01e6274c18a809f10aa06e41a380f900f616841898763123a21747e681a50f121cec83c801b0b9e108c21389eb02da122203dc09b01e60054296809f10aa15dc03889d3037203e47fc851b00f6232417f891280f7215404a811111921fdc06e81830bf205440b6893b133224244608c8513060734281807a81f3004c619409f81e60c544e985771ff20054296851b01f209dc04f85a1123a2e5c06f8f3516a1)) (q (ReplayFast.packedGroup 6 0x6c00a81e900da2ccc2bb80710b5a16c436e86cb00e601ec70884b5084e27c44dd83811c9e0ee42df8e6723b22bcc399899e80f7004400f86e903521ea47d94071803600540f4806d166615dc03886cb062616544a18ff9010241e4708842b1b3201ec01d89571bea45640f481831e9a02e203dc59503d215dc03d8753050a4564412407b81ee3ecc2e487a9044602e407e407180da00540f48b331f6a01ec708807d0a5a02cc03889190fce209c19482850d4e0baa059c1e901660bec41384831c1902ce4b689670e5a254a03ec01b002a07a40368b330776195405986cb062616544a19079010238442138423077601f484b848681bf09bc0968330816701b400a81e916663ed403d8e1104620eec32a83bb0a5a07a40599079084e108c2438f5900f902ce35086a711e61f9c194407b8022007c2d987e48037146c2bb86011ff2087c11d806d1dfa14b406f8a4d002a2e440f48b33003601ec08580b30b9e082c17580f1064e09bc17a40f18aee18040f48b331dfa293408580b30b9e082c28d8ff9043e08ec29680df172241e44158e11085623ac5ef80bc816707a47d982a110023d2203dc5770c023fe410f823b00da3bf428e8015172241e40f48b330eea01ec13c80fb00de035c637407b8036180400a80b3025a01ea059c10101e101ee10f823b0aee18047fc806d1dfa00545c89079003620ac7088423084e10ac0f48b331b32146c29680df149a1474763877500fa02cc03d81070a0a34bc7698c98820f18044758f431f6502ce28e87751e96180441588eb1f663d246fa83af143501f61dd84848037146c2bb86011ff2087c11d806d1dfa14b406f8a4d06261aac28e8015172241e40f48b331d8e1dd43f38753215a0b2442281a508c605d4331801b003e0ed40858a871c220eec07d849100fa01ec1cb889f1b5101f628e8f4b0bea2b444d28a15151a02cc567406d802a07a42bb807d0d9616842cd86d700da0c643b381a7136e173c15f823303ad01b600a81e900fa1b742d086d700e6166c0368fb31e8609d2080c10113fa1ccc4ed41018e6a2772078c9ef13da1cc44ec40898e62154455240738fce20a40d3406d802a01f436e85770b363fe4365851b00da01cc4e986430b420f640f4808905c2069c5be8e4f0646118c1da91770859022600a807d0dba15dc2cd8ff90d96146c036807313a6190c4db86d70b420fbc702882f0702118c4908489077610bc07b803301121a0c6d840898bf203c2039c57700fa166c2e789b71ff2005436b85a10d961b7403683ef07b2146c10f84c9041608ec3a98f1f13920a7c321846d00e60ed4216847f1dd6052c04491ac817b02f402c8a4519d102f617a85090f1e04345184089826e08340f4810b018a072407b81d301f60e7c4c18551130901f603683ef07b20f7400a81e905da146c2bb8089046217f43008597020209c413387e703020c2c18b8889020e170c2df834b0ece0bc44f38f1f0c721a340c3819708b2192401180bd01ba2c14335807d024200cc6548a271b99048609088bb124a0ad449341218566237a03ec66b125a23544c38971129222fc19d807d0241041e2bb80890c020054080818106160c5c2fe87e704ce165c118806d07b207a41708b7d020e06d417fc2f5119106d6049877b124d060604485fd0202005413382710b2e1804118806d03d2146c0c0867b0b8616fc150832d05e2065c3d481d713ce06d409280bc85f713dc49242f18cf6393c71e83b908d2118c14f86ff0c85060600a81e9011218042fe81010fce15dc118826705c2165c727867f00da0604178832c85eb189c02c8cc085e305dc0bd91ad069e191a0c0c2310ba6049489d88f303a60f0c07841018112165c30085fd0462174c036801503d215dc7e481a70cfe208c3d4810103020d6c15f81d71bf2272417081b705420cbc0928e1d05e20bd407881d285eb28f405c42f192fe261429f8980830315dc04482310c02165c00a81e9034e17f419482a103020b863d4882303ae37e40db85d083a734dc6788dd3102e32820c0c01503d20cc409280890bfa18042cb81a702023f242e9806d1dee38742e0827b077607a4198832905420494166891901e234dc67891531ba503c6838840b07ea33fc4408dde81730b8428285091acd02261ec83dd002a07a42bb8ff90b5614b4078825704ce06640c781a301720c2c1a38f1f0046074c0c086e501110b866b785071ac9074e2bb8ff9136e1aa45c4829e817300540f485ab01e2068c0c7826704ae14742bb8ff900da0fbc1ee82f10172060637a86f920f23c7c01180730852392205cc577002a07a41f7806d0b56147407882670332063c0d182e105e2095c28d82a10fce0cb4092851d1ff202e41aa822303a62ad40c041d38786074a05cc3dd1e3e1c1c0118639017a0e7403b80b909110bc63a687e702d90b8600a81e90b5603c40d1818f0332099c12b851d0aee3fe403683ef07ba3d248e789c923c6030c4f385c91c061f9c0a8c23501f503c600a81e90b5614742bb806d07de03c44e9815103721ea41ca8329058e05b43a882a082db1d2412a4151802a07a42d5852d02da0ddc1be88270111028e0a880a282db00540f480f90b5614b41ec851b065205b417083ff0e9a1d445048e4685c30fbc0b6801500da07a419482a1077616ac28e80fb0306073452a416d802a) (ReplayFast.packedGroup 6 0x87c77e8a4d047614b4040c6c908c101f600a83f10aee01f461d8ba71dfa021c0408283051a0e1a040c0150aee02341f8851b01121b6c3648f291cf602043214089802a01f451a83f11dfa15dc61d8ba7010e38a40448a33011a146c2d48d53173e05bc0b587bf012218a422482e90ece026c89a85d1105a107405980bb08ee138c6428da7013e194205dc7f91b4e027c13c893705ee2512059c8f1127e230c5398974813f1c4c4a082f712a1024673d88550ee23dca043c01507e201f477e80870f520a3414a8089146615dc61d808d174e146c2c08a35012218b431486db08920ba46a98b9f09a601dc1f080b3083a067447e81690176027c1d683af017a0d5405f82bb129a0e6c11040bf991627ec44a40bd91e60d64271803303da41146e940bb9e9e09e415d839b129902ce03e801507e23bf451985771876021c14687a901221b6c6a9862905d211243228ba70b0219bc059825d06ae05e2043c07d011200541f88efd174e15dc61d8a330b02021c12b8283051e08c405280bf0c5e075c2d480951aaa02ec2668796817728cc71a85811ee61f843ea87d70fa60abc17787e3191616747d980f6813f25144a9896d055e25aa043c07d011200541f88efd174e28cc2bb80870322208c0c981850362027c77b816705c201d40bc8fb31cd63cca043c01500fa02245198577187638d404683f1174e160404886450c521b6c22487071aa6134c04d8f1f07c202cc0ce86f3010e02ec0bc40b385b227ec4818939131225544c382a50671026e343826d0cdd02462bb8c3b011a146c73d8f730022007c18481ab04ee3d544248178811300542bb808d07e2146c2d685b104621f2c794407d802a28cc25b851b0aee160428e852f0a5a01f4048808d011207940ca819f0b46166450289351cf63dcc3b080f30fbe1f243e987e3012a0a9432985fb0c39023614b809a811300543da809100fa14b428d80891c5202cc1c3828d011902ce28d8283056e39ec4268f728113022400a409180fa14b4297851d002a28cc28d85770b0202440f28195033e168c2cc8a05111224d473d8f7301e63414088409180fa024400a82970a3614b41468e7b1ee6007c008828501120c243d48bc88123024404dc57705362c647fc87bd0c02084a048c52f0a3a00542c08a050a5a146c046ce7b0f963dca044c52d07e2146c2bb821f149a08ec3648f291cf641e4040c675003a353203ec01514660fc428d86e1174a01f41b68377011a04c403a919109aa11fc14e84be80fb00545d281310dc207a42968a3307e2146c528807d052e0b7473d915b20f101f609886e107e22eac26c8e7b053a2c6432a847f00f7059c0bc406b95a603bc56a401b8122006c39587311339006e4ae872312bd0056035801b002a07a428d857700fa01ec2d685b104621b7436580811112190a040c46b095613f41f284fb002e223203dc01503d201f4035801b0aee01ec04080891112026c3d180b28113146c04440818aee0a2c040809b8956287a044c52d0aee1f2c5ca407d802a01ac03e807b003621941ec80890f46026c059cf1f08ca13f444684fa813707a470282671c423f2444688868113005403e8be100d601ec00d886507de0f6426f81e90a3616ac36e86cb00e6190c23589f109fa3c240aa829f1c0a099c1bb8381169e0224492809b0aa200cc2fc8206811302244c189970e66256a044c0890e6a1cbc4ae40898112261203ec01500d601ec00d886507b201f438086fd20f211ac4f884fd02aa0a7c1bb8015003601ac03d807d0e02219437e907908d627c41ec84fd02aa0a7c1338fdb0b4207a48f3409b918224ec0d9897880fb165c1ec8577136e13fc2e78f79100d01ae00a801b0aee18047fc821f0476146c03e8b911dfa293483c852d00d611ac2558b9506a613ec00e8017085a1dac1bc81551e42473a03ec0150036087c11d83d90aee18047fc81e90a3601f42d584c90dba1b2c321846b13e213f4784881880fb15dc3008ff903d2146c29685a100fa27dc70782df0b2101f61ec8ff900fa26dc27f84fb06a60dd4060407d86f21c0437e817d05d6190c0cc832d08d6031427e40758fd601c632a80a680db28b43898725147d006e038801b002a07a40368b330aee01ec03a85b10d960c643b3807d034d01d600a807100f6006c0f4806d1666146c2bb852d0dca01d436583130b2a0c643b38ff9068e06e40d289b70b96190c412801f0a8a31f42118f910911023658c8377227501f615f82e080eb01c400a81e900da2ccc00d852d0dca14bc28e807b00fa15dc1b68377013602343d082e100ea071c20880bd012501d61378074811b00743ed87c3017a09bc046409b803600541bb836d00e207a40368b330a5a1b94297851d00f615dc09681c701661e8404982e1013602e2059c7c10fc501c600d83790029006e036801b00fa00540f48b330aee01c405985b10dba1b2c03980df096a109c4f889bb07022efc0d3832305fd037e2bb81e90b622ccc1f28011003e23bc0d682f506461f0a059c01b002a07a40368b3300fa01c428e852f0166037c36584b50856071c137812d0119037e00a81e900da006c03e8071166614bc13c851d01be03ea059c01503d201b42bb80818f960f9203ec01503d2146c2bb804d1c22222425884b300f6188c83c8f2680f707a412d8283051e274c0eb907e80e3))) (q (q (ReplayFast.packedGroup 6 0x5400f808f1c52028c019855507e244bc645801122561474293852d033e3c3c183808d170239ec03785f9184d023626984d9085e11c4046408f94ba00448948e2902d9022600a83f103ca16bc2bd807d167216ac293851d06de0dfc85e801101120eec04784d30cea0e5c603408f8022079403e85ab0a5a1b9489580a28113195478f80c3076e3f3c122407d816e03d404480151916004413c808f00fa067c0c8855480fb0fc4008858105b23d9c03e912f170238d4799841509b1023e1f885810b560ac42d780b3011d02de00880b50fce03d40448c8b002a0fc42c08279016e0b6403e85a9223e11f41ef84da8113006c00880b50112005407a87e707e202dc2d4857b01f20b64172834f223e1ea45fb8fdc81f327ec0c140b787e214b4413912f021102ce2bd82e5223e028614b8e0a811300541f881e50b5e15ec2d5852d0a4e00441588b39217a03d404482351916354c89784d3223e19d4525828b04ed022633c87e71052038407c89f880df252c4cc82f7127500762ee85f71ad5005600880f5002a007c03781e51c5215543ab80f5002a0044895801f00de0794714819f0342297478780890a5e0c1c28e81c701ae164c2d2818d003a00641d680a122ca10bc046c16b09c604ca00ecc8b14ba0044787852d0a4e38a489583b908c6190c059801d07ca1a9c04640b38e7e008c3f486a88113154c3c0406f802203d400a801f0b5614bc0378089039202cc59a8c27020e301a059d12b025102261458297070e0a6c008821d048901be2d58527002a03d4008806f1c5242f41b780c280df004407a8015003e44ac0378a5d225205b2037c01506fe0dbc78f90bd0b5614b42938b39002244ac07a80890346063c42a82631a0601bc6408cb6811300541bf836f1e3e42f42d585270a5e147400880f5003e44ac07c82451f9e279c1db8469077606f4012812901f5007e3f386e50c5614b42d581e514ba38a429d8f3d0255005600880150cf219ec11a8b35186e309c6238c5307f2140c2ef840c802b007c0f280f5016606443d48823011202dc00d801505b23c941728e350d4a246c6c882790a8628e407f8998811300440f287a90e12160404080888167007c07a80b30aaa079400885810102022405ac7090e060a14314882681131f9c04480b4810302045e640b58fce322c16c827900fa120c0bc817b016a1dba044c183039a022405c40b3803e0794008821701ea16942c98527033e02cc05b801b002a0b640198513026a0a4c29d8552826b3c941f240b3803e067c296852f0a3a079407a8011104e0b2414482850e12042448d80b3038d04261648e0c816702cc0bc80b502f503fe4ad82fd1275007e0a885ab01ea03fc00f81990211007e2d580f502a203fc296801102be006c00f8f670269057e0a880110066085c1114135904e04d414387fa82a316ac29685270a5e03d400890bd04960754414819901860a540a882351caa091a0a8c5ab0a3a2ce40088c8b04f2292c1a780fb11222abc0af8dd904063282099c3991b7d04ae1dc8477076d03d60f48b3901ea04ac0f485ab0a5e19541dd867b05360a5c00881330122086c0b78134826719ec33c8b4706f208d45b18c07110230da07ac1e9167203d4095c3f10262136207ac1e90b5614b4293801102560f8c64080f5042e05441bb836d1e3e04cc0b7415181ea0542099c635115237d207ac12b0af607a42d5852d19020f8c293852f00222d1c1bc8133018603d48e781a304ce3f3c10e8f1f077210a43c4412b802207a42d5812b02ce0db410b83771e3e44ac2d783dd0a5a149c59c816f031218d40cd8df507720edc21484790c861aa418782df013e05ca0b7c011225607a42d5852d0dca05b611180a30065059e095815183d216ac296852f002205441428827042e1ea428e81351dea10c400d81c682a307a42d5852d0a5e14740088709042e04d44148199066204b40b64135844600cc05c8182825707a42d5852d0a5e2d1c1bc812b02670de42d5851d050a209c0998243033205f412a4133850a0a541bc8e5504a904ae0f485af07ba16ac29685270a5e147400880c30256473a061c18903aa18d4790819b0186279a095c709043a3f3c143803f076e209c1dd8150825304ac09489970e32266a095c989130a1c5c4c140ef9f2603ba090c67b025504362538c4e820f0efc7fb40c1851e0302080c33d047503f62938bf081e70fc447440f19202145a077c13308ad037e151824e818b1c342a540c185321afa05fc41d017b291c72d80bb8e6a1c744b040b38fee04d4182409f9dc2059a037c06f087e2e0c050409b823e1312048c28b0536075a046c55319e502264fd836101122ac41508713156502261b08264810f19ec3508643084e108c245408188fa3c5a03ec96d126e25bc4a9868f0e2a1aea00fc7e70dca292a00ac7d70fc60bf43e94011802a160403e8a6f0096021c0088283051a0a3c052823b067a075c10988308023022400a807d14de021c00b867f003e004400e851b0aee020468d87e90d2e11842968ba711ee36241c34089802a01f41f88a0f010e023400a807d14de022404080170cfe0074519851b0aee118434b876f1d31023600a807d14de07a43e5408985060a3c118823b03ae3412040c01500fa29bc00b867f003a146c36d8080810f005403e8a6f002e19fc00e83f10a36) (ReplayFast.packedGroup 6 0xf1c42c40879632429c0434133878e073c4918969121206544c685410aae264c4cb81bb10a504ae4458a9281e738640f6812b19320ff4079412b80be3b5409b8a168213049446d40fb8db22b9207cc14f05b60412043c03b206209ec54384750a2a021c33440f392623262061c3fd126101ae03580c31aee03cc8058d5c81e701ac0618d77078617ac1e38968818701ac07c80c301e636ea061c0f9018601aa07cc06b01f20f0c0e785f9187a30e45138cab045e3864023840b066a07b40f78001005e0f3402f8ed5009204dc6a082ad01ce044c57440f9805201ac2f9838f07860f1c0e78b210fda2e2c17183a481e7076c5138caa818717cc8058a271c32302464840bd878e43f2043cfcd0e8e1a7c04383e481671bac7198ea2811f17b4721406b9b9e359c2f68e1903da07c47de8c9a803f02d4008870d003e0074047806b0de2022438680b900220074059870d002207a405e40b3802a0fbc3868011056229ea035c0110e1a007c00e808f1b9602cc249806b0d5600440598dcb002a0fbc7f28a6719de168c780406b80221c3400e80890dde0054040806a803f007c05ace930029007e008870d016a20ec8a780110e1a02d441d808f002a02cc0f2870d03060de400f40b583ca2dac00a40898e1a0222051d12b0035023e2fa8507130502366b187030d420f92044cad7225620ec05a8728802b02240518015011e359a00ac089014602341f8801516aa2c0464280f31a61028e00a90570112005400880a3190a030c0838d4301e730248cf40c3990a36f469385e3059e030c4a540a3811a022400a801101e617ec07c81310dc20efc051905a81f341b46de902900760eec36f40f3811a00445aa80891aba041c6bc408f80223c4c6e8408d811a415c00a408d811200540468d311b8e023c642801115f23742047c0111ba2023c6b385e50e1a07cc0f48a4321aa29ec07d8a66811f304460780f2811b0224008808d190a023c07c81078bc60fdc81140f99bba350c28486b31699023e5008c851b661acc084408d8112004404785fb011a17ec07c83f70ae607cc5c9876c81f71c8411640f9964a3772046d06d011a1032047c0f90ae603e41fb8581014a02240478d6f1aba30d468640f98b0202940448011011e35e205ec09506c2087c0f980bd21aa2acc52e821f03e644cc54240ef8bca2652044c0ef01121bc400a803b0ae6321a077c5dd0111030e3b787be811f005458c80f28113022404780c3002202541b0821f0e1a007451e40c3811e022400a801101de02cc06140ef83d2004460f8c1b043e1c3409889ab216203bc487852d190233bc00e8425138a452c02c40c3811e00446d780891b96124c0088dcb0186401c677812d11b6045406b8bd11a69030e008821f0e1a0072047c0890a0e0fd42fd840c8113004411d80c31ad603e404a80111b5e1c340f283c101120fc4158870d072e14742d5808f141903e60088015183e03ce0f38209040a0dd478140c38022030c07940f58a0e40aa079cd6103ca03e2061c3bd04f902fe28e8d7a817b2a148958a82802b02f405f870d1e0e2c4c00a40bf817a1c340088c1b002902f63868581014a005205bc217125d028e079842f05a9026e359809a811302246e540a181560cda03dcdbd192a010680e8d2a803f3c5c0df86991dd1007651c801c802b02dc00a801f0dc2010409781b101ae242a020c015003e1b8405b8011042e20ec02085a300f600cc0838c8b0bf202fc50381910f521e2c523407b802220ec07d86e107e203dc41787530fce2fdc14482850592368403d40418dc201040198223124624447148225122d010636d86e1008201cc07b88351c52069a020c6e1014203ec07b882f0fce088c7718110803f02dc00a8041014607a42d18fcb0022085c41d801f017e03dc32d882f0fce1b9c503869d017a0442051c041016e004410b80151076028c29783ef1e2e0204332844502522f2c01980910445028e02080b70022085c00a801f002220ec07d80f7105e1d4c3f38223050a030c088878b1dc5010605b8011002a01040f485a31de6085c41d801f014602fe3b18e290aa9028e07b865b105e1b9c503869d017e0442020c0b70022085c00a883b00823c5c04081bf025200cc11180911de1010605b8011002a20ec020851d011e04a400fc2170066007c083408f8cb601ca020c2171076028c02087630252023a051c217040e00744978a1315be028a020c2170082023e00f80328083085c41d80f7147220bc3a9892f121203d406d8a13011e2304020840a820b049408241098a1213141e68509082e131420684970bc6350a050c6e10d9238dc050878a81ff2a7c565871b159902de77980b704f2004408380ff20c6289465a40ff8bbe32d45f180fe820f37647838ca081ff0e5c6e240fb8ec604a205bc015016e1d8c008883b025103e62fa8922816f07940088015107602dc07b40f58a122bbc84540c381ae198a05bc82f0ebe1d4a059cdcb0a0a3742051cdcb228633ba047c3cd04a2401c577408d8a12141c6d9407d8cfe45841dc401f803e01f40f9892e811310e46e8407d8bce007e6f58cb51bca3a246e24015802a0fc407a8011003e14bc5e68f170102110422985ab0b520eec64081e51ac61d5c11a8033184e40a4629406f87e20f7c25384a520f216a200fc0f500fa022452e80112256)) (q (ReplayFast.packedGroup 6 0xaac45040bd880202f40088d1d037e071c0e6c23b0271071e6cf8d76817b3bcc2008bd70c2a02f20dfc23b027231da0cac3f9032906f624b81bc83330f1c0cc827a837b15cc84283d683471b8c16f83268273068c09c41a78056224a03dc65500f5014e12c805280f70fbc295807a83330f1c013844f10820e9a09cc3c71126119474b8655001e00fc787853b074a18dc1ec884709f6056c38291af1f2221ea078c4ed09dd03761f783c701b9021e3578bc480f7320467c405380f6014c11d8eb300962c64078803b208e3ef43df905715ea07b409b81511a86125c8cf886f190a021c67e40f19632411c7de87bf0666415c0f681371a3a379c6a1852f034a125c437919f09923362055c3f50a0613c2029c07b034e02ac5948d9f1de60f1c0de8ded070a312c0de83c3005a0fe420484c1008e051c28180cb0192072c6f380531d3a11941a082ab0cee2a6a06ec65501e102ae11d8d9f03460f0c2008011005a0fe41e39101037e18141c28a930d5602ac6a08497022a014c09c8e9d0982131c0f6863b033242fc02e40ab880200440d183c3220230e461e802d07f203740298ff7098202ac0e581d1101e3a720dfcde9037b0f0c3d741a383460f1c32a41bb885e3fbc2c441b9836a1b1c36985291d7e188c777846320a106d61e3802909920e9403a83d901f1069e03d823b034e06d465883c307de2cbc0789101195906d61e1840100222c9c0d181b3a20232aa0d5c1e32259069e1e383c30bd600a48388e8f0749068e1e387eb08ca3a5c78485371f221844876419b98da0044635407b80f609640cd8259034506960f2803b06662cdc7de837f03aa0354135884105963cac13d41a39d66067e6c5803b20ae38745c38d2a833710041e187af2202066c00881e5192a371435c8ff7070a182c8f7419b896e06740cd8c931b76421c6e186b90dee21fc1c281ed114e1a642e7419b9b3e17ac2888c7e80f701ec0cd8259168e1aac09680790802067c0088cbd03920f0c7fb81a1992617ac4358cda833f30045fe8c950786051a0cdc1e3168e0de482b84310d3a434c7de407b8476067c12c81e300f6066c7598ce483372c641208aeb1a5501ee03d8379034206740cd83cd07f20fd46498c65192221bc2328b67026e3e0464b419b8336336c649419b805a066a0cfd05700f6067a0d0cce31b3e31620cfc19f07f20fd42578c90833f0f0c84591010bd612bc6dd419d9b82367c64a407b80f60964200801106f2415c64a802d07f2066e35c81ed03330f0c84580470ba607248e7407b84b2100400881e319ca34ac24b886f026e228c3df8c9500f600b41fc86b908ca076427e88571ada0f6441f8abf0a1237120cbc74107aa2da20cac3f718f504f61fa813c8327186c0088618831f14242838dda816f284c05b418d82361abc8bf83d5098d06261bb836d053d061e1da9095132106161f68d2107510606092817682fb22147d6816b09a220720b6cc5f1049057e139864a827b0fe409e40a7814e202c6c240a7823e262a03bc0771b0a044c6924077823e295a035c07700ae00cc035816d114a35a41fa877d1abe013c0538d0f02be205c66540a7824e029a0b6c06b00ae01dc0b68d691ae2140c6b483c70786259a0b6cd691ae2140c3be91571abd03ce2f590fc80ef01ac0a8805701e600cc035807702f9021e83d806317bd01de0b68c73078e00a4611808707b201da0becd5903b631cc0b6c02d07fa0df459d8d09024a3a7c0bb40f380ae00cc0358df102a203cc6ac811102da0fb4043416d98e640e487b8d0881e703cc0a8c3f519b503ce0798d588213175483540f38222359408f86b71e7e10bc1e388590a3a3d6a053c3bf1d09015e03580a700ae03cc6d685f902da36b2079c15100ae03cc053806b1b6204240be81810076403c54380fa8303348c24e8095022629c482f417d8212049c3ce84a9029a2c1466e817d201e03ec240869482fb025408c81eb1c72269c4e184e91395015e035830300ad057e0978d530896035c71f8743091205cc1b990e080af01ac70d8dd701e6076c64e815f1a660ff402b415f83b632740af816f826e1e320afc1270952420460c8c15203e2f3c0bb817319da0df443e80c7012a046426087ff07761fac77a40f3814e01ac079815f1b6a05bc6d6415f81e6029c0af8bb1224e37220afc15f00d605be2818bee82bf01ac0ed80f302bd04ce376899881e701ac09980f282db0fd4845410981863232079c0a700d603cc2f6892303d6035c0968df11fb236c2079c0f31be23372079c5ed02da225c2f680f30212148471841098582046c084416d8bda076c70c81ed1daa017c5638d2282cf3cd44bd8176814f029c03583f50bf2422a0a8c06b02670fd41e18b8a825704b4441408780960f1c01483a5074614c40434077a06211a4231827b214e0df40958077029a3b5434a80f901b62782095d03108c609ec853803b1632012c3c489f5025614ea053c1331bae01ac0a88029014e0b9c6e440a78bc23754053815fa1523272053cc151832057c67683c71eba113c06b87eb07b6123c7348689014d057e2498029182a306408d83c720621fac234846310fa2a4c35584c7085e0e8c42c83db1d7e39a437a8c05014d0546099806b039e30547178c9d07fa00b448487a900a60f1c09b8e21067e01d46ea41338bda04ca09ac42f0a3a) (q (ReplayFast.packedGroup 6 0x14c04d8053080202ac0468055094602e42028d8902a200cc11d81870bde119480a819313e225e40d289731f221f9c46087451275061e1c784010efa0fe40c3417d82fa1b44362819e82fb391426b41518e1a0234200805301560e3c0a8810700d6174c811415180a6026c0a8416d96fe108425184050dee22146c4817d0da205b20bec4211d721bdc40e87470706197c62f84f882a3015404680ab02a205f40cac46516fd05f6200861482a3023402a8053015608ec0a886d10d8a02e45bf86f71736068205cc053011a02ac20081db077e02e20a8c4a30802076c1df84d709a60f741ed817d017306545eb840a8157023405c805500a61004008838f015610040088151029102ae055803282930efc81e821881ab128c1f890151d321e9c22581c68173015425183f10802004402983bf1a261a0c21784d30d9240547cf8e98813710bc82d4055811a100402a8033013602e4029838f01aa40ac083c40107f20fd459140d580a6023420080550066026c1c780d1802202ae30c80148137023402a803300a6100404d81071ae600448058d708137023402a803300a60efc1c784011102142404d81db07e61f6c055857f01a2035466540d181a23e3406b812d02be235437181e7130d03460198ba1022102ae200861713ae260a04dc50900a60234200801101360654815409b80a60efc440808d013647b4666409b811a056404d811122de08ec06b80d1025a25f40c4836d06ee12f40e19000813714245e0809a80ab023402980ab00aa1004008814902a20efc880840b0bbe35e20a8c3f707ea35e2071c01108ca457c42390010a020f640e18add03e1015602a8159080202ac008808d007611948af850107721bec43440558156023402980e3077e015463a910118ed01561df800d02a2220402a91011759054620080110293448c6b9414781ae02f4761814b1235038e200801101c6448c63d40e388ca10040088195077e0e240168147001a220402a8d6d01c62ee20a3c3891ae635b4071d0130b6a289206acd9f18a902ae029808d077e02ac80587a4815702342008053071e01e4055877d17662ebc02a408d81c6051c029823b011a052205dc2091f8902367cd83f1080200440258151011a00ec1df840120ae0ccc57a80d50f7e0a1c1bf80db026e08140bd810b2246081c815840b13f602ec0348d4884330efc2a64151880200ec58c801106662bd40a841f19e1e171c2d4414981c6051c029823b1be200ec58c81491d660ccc57a828706fe08147c8805d02f6042c89181f0840b04c458c856481ab112c01d8b1906662bd409780d5050e2b0a0f8cd470d0a22dc03440e3828e014c0f88401077e019c008813d040a3b340719022840b182c2a641f1828e014c1df8067039b344c1f884010022128c74c9015043219ca0e3c2191ebd06966c48e9908ca058c4f88f90834311ac0cfc64318be3b7a0cecddd0022376a0c3ceb1108d051e0298147077e10040088eb300cd051e0a380ab00a608ec0c3819d077e448c7cd8b1900760ccc57a815122022c946f5419d877e061c89190472202379a0c3c1871632448c82390570f7e377469e8137093a21bc0d28cf6830f37841c4904720ae376c50c8d3a82a30a1c14486890399051e029814702a23b341df806703ca22046318187027a1a0c1cb842f0a3a035c2328b25091232d430585ab1f2e280c4434187877e2204631802501ae408c2e980e3136232243418397085e14747608e6f0b5631b40c1c25f0d5642fa0a8cecd194d051e8918052815737c4029c0ab00a6051c6ad840102a200446af81f118e2012c01d85eb0786336c1fa8d5d20e217120a8c1470156060a03dc07b030d051e45280ab00a610040ce80111ae2051c0a88d6e833b02ac029819d1de635c20cec0ab00a62f946b9414790c622940a34199826239ca0a3c4010156014c63a83f9028e004466d8d70828f014c0558c751e0e35ca055c0ab1d6602ac029819d080200440cf8db5192606646dd83c307f22fe45fa908b028e17d440b8dc31a520e14102419f880200446cf8c8f0342336c35583f51aa6324462c84af1d32016444c8c6483331004008908707f2422c2fa81991b8506760558053047622942008011027206746528151194506761e38139080200446cf8ddb078610040088c2f185600b41fc908b0982102402381470ba617d4064855f1bc61ae4756838515260aac2748aa10e722a8a0ccc3f90d72071c75640ab80a608ec0558199033a096401d8b1906662bd40cf8287042704c42b2419d84b236da0ccc23b00a602ac0cc8259033a32541fc8c03136637142fa908a8333323c7838db6815706640554207879a0fd455e886f1a85074e1fb918c839b182c1b841998076012c82b8fbd00520f1c0cc81868157073402981d301550816093894683a704f466d40e38bbe17d465a40ab827a3bcc4528de101c63292029c0ab00a610040e980111abe08142f5907522ce3572102c0ab00a6074c63881f1880200446cf8d5e83a7014c055818384b235820b7c16f017b048c73240ab80a602f40e983c70fd640c413d88630f7e100411d8b19026e11a422d80110156062420080111f7a17042e4806b0a12060a055c111015635dc2f5908b0d6e21aa0f3c0330d5e045468741d9878e061a0e9c3c72311071e0f681370e6d02f602980bc837f) (ReplayFast.packedGroup 6 0x19f4319867901222e7471689e921550bae02789311ed906fe1fe8067037e24c412241bf902e05b410c821b07fa00b42b782eb1d3a0824469811b05920afc3c68205012a04dc0a18385024a1a540df880485d7049c1fe802d0ade1e3409b8bcf059a3cec00587c709c213ac1758ed1018e130402185610ab61612175c2a113110ba67678e4280cf00b40278df105d20f04033804685d30bbc1748df1009e0f048b88881002e0baa177cdf1009e0bbc1e08ff700cf0f040e7806719950bbe1748df1009e0bbc8b882f1878242ac6bb42ef902e013c8b883c111020bac027917119ae181c5da82e31a1d0bae8558d7085d337c402782e58782019c855824685bb0f2423282dc85c70fa4026912f1f2a44e47e6857c85c31a2424742df8c06106a0c6c5f10319005e1e48e2b002e0fa47409015094616f216ece9720a643ca16dc5d30be201aa16cc6b10d6e088a16acdf1040d0b2e00780191db63c7a164c56f057509a60968268858304b40d542bf8d6e3b3c3a042bb8bd245fa15cc5e923750ade7f883db0c061bdc456919b120d02ce7e68029016501a60898068803f137c00f42878556330a060c28701810ad63dd80108567205400842b19bf60042157ca1100210aae2ff8010835b467c04a41a9835220440d642a989662ffa152c3d9082503e631180f8853f1abc673418ba3060592017c02f0315070601781c0853b00bc6aa429b805e0e4214cc02f1a710a5e0178ade852b00bc5384101805e0402147c02f16f10a360178b74851700bc60e4285805e2bda141c02f1ba90a060178b7a84fb00bc60c4277805e303204ac02f012909d60178c0e84e700bc5a44271805e306a136c02f162909ae0178c2084cb00bc6124263805e309a12fc02f183d09760178c1084b700bc58b4259805e143a12ac02f1b9d09460178dd6849f00bc6764247805e35a2122c02f1ab1090e0178d6a846b00bc6b24233805e2e8a117c02f1b9108960178c0a844700bc6e64221805e371a10ec02f1ba5086e0178be6843300bc5f54217805e36b2104c02f1b51081e0178daa840b00bc6d841f1805e32320f3c02f19b9074e0178be8839b00bc5f641c7805e33aa0d9c02f19dd069e0178ce8834b00bc67841a1805e2d2a0cfc02f198d06760178dae833700bc6e8418f805e372a0c3c02f1bb105f60178d6682db00bc6914165805e32ea0acc02f18cd05560178d3282a300bc69a4149805e2dda09ec02f1a61041e0178d2e81ff00bc69b40f5805e3422079c02f18b5038e0178c9e81a700bc64d40bf805e326205bc02f162502be0178b10814b00bc64e409b805e328203dc02f18e5015e224903680ab1aac583405395f6445483f40498c2a01aa017c07b00aa014c02b85f3017e073c1e18a3d2116289c590904518820124156886b161a2c2419a8003005e00c413f872d0f062dbc1b2407b80aa014c10f80570b0210040e783c3078e03cc47f82310c2a064c3d4882301221fac3868e8300ea0e041b58853057e22f449b896b12a60aa486c807f0f56258c1b1844d0c7e43744b682ed13e642ea02bc057114a0154029807b0136015c5138ca50bf241d462081a71955026e779805680f7015c01d80a500f60154029809b015e087c1e3827b0fd602dc0eb8853057e3a2c200806b078603fc2e48e1c816f015c052809b00f6015402983c7015e0f0c0e78a28814b01ec02a80530136015c4528401043e185403581d3015e063c206407b80ae100400880a500520f1c81884631f960fbc01d804b00f60e9204dc86300af015402980570136289c649409b80aa014c02b84010022026c10f85e7016e284c10b83f70fa21f3c79189110922163c069409b843e284c35c8c9480af0154029809b01c603d46dd805720e503d602a80531aa2457a071c4012005026e02a80530802004404d908b208a41b4055c1ed22bd026e02a85f900a5015e10f8401210e36ec283805680ab0154513809a813f04bc71f844b01ae00943cc809d02e63aac0108349013d026e80580ab0802015410f81db013632ac1fa9023015f087c20085d30bf6015a04dc0ab00aa100410f81db224632c41c7809b1762038c6c484df164e305474c846502aa2dfc4f881931f220a7c0e7898312f2230448480af08be0ae442982bf0f2a24ec4cb895b0f62436a071cb270802305410f85d30bf632cc0b6888516fe1bdc235817c8137100410f81db077e06cc200821f03b60efc4408c610d0610bc23280d7091217e434081cf1882026c2b440b980b6003c54840ab80aa02ac05f83bf224a02e42008011039a04f481181490bf632d205fcd8700a902ae02a80ab01720efc2008011224a329c07183bf11021004008912518c602fc1cb40e3877e44941df9101110200342c08401002232245968cad023e12bc0cd85f9092e073c51e8c411cf2424407a40aba246038c02a8581080202ac181819c8157448c07180ab077e22042008011072e1a0c28e842f2202259467e40e3815600ec02a821f080200440ac846510c2140407184ad02ca1b5c38240f59d2a00c419b40ab80aa02ac05c8303001a0efc20080110b0232140ce8c43110217e40e78a3d008e0d7c1ae8031005e0a047258e7881730efc81440ab8076015410f840100223f8a04dc5351df50236091884a80ab014c04680ab00aa0544805838f020e00cc07a8d7680ab))))) (q (q (q (ReplayFast.packedGroup 6 0x3fdc1e0819c81f30f2407c8149029f107c7d8414981f242a401380f9067e0f4c10f814921260f240168ddd1886379c0e785ed1be2386451e80431b7a07e40fa80c901960f9c3bc827f08261e7c3c186130e1a09640cb836481f30524849802707923c1c07c91ab1b4a053c6ee8deb0592379a0a7c3c901f2106c6d28f072126009c0278163029e059a0b1c0271e0e0f2407c91ab1b4a205c08d81631bda37c487d8dc482c714146c081af11aa351c092805c81f3009c78381491af20ff48498d731d3a046c7568137102e34442498bb917760f4c11d83c9009e03e46be8609006606bc28281110986401c09282a9085e284c38183a11352118c29240f9805a15bc07c414f871e37c42b14149a1f6053c0a483c902c6106c6d289ad210d058e0a78149004e013c509909a829f052484980270792058c10f8185032a053c20983d9095e211c3608d2a832b0f241f384130ba640cc0b14185804e36dc1f3841f0825058e0a49093004e058c0b3d0fb1b6d058e1e48027029208ec25781391a563b9409b9053108d05261e48f070836424c01383c9009e107c0a491431ae5053e2e9814f2136009c8198d60829f009c0278a1282971e148d741499b4a45c20a2cc812271050e08d84c682430f2c73b4105893a040e16780e88203046c08a816481430fec2498f230016381a018c031014103e603a804d857e1ab435a802d11a62cec3c6800b071a0e2c0a28c6903c1009e00b90fb002e00440138c1502720134008802702aa407412a4027809e005c013813906860404562402781f202540268027020604f46ab8220820703e404a9039020603e607c8c23002d03e601380f9012a04140909039038d04860328817214a0882082c0f9020702540268027020e1adc016807481f3009c026810301f2041480e81c6820b205c0138221005a005c164821d06fa0f1c03a86ab1526174c302903302f9040e09e8165020e00b402c849307fa0a341478d8101fe0df43c68d17028607b443c81ff0f8e03d40f1860523b620e40e48ebd06d1009e00b8027088e128c0148104804f005c2238103004e035c2b8880d08a9040e00b8447009a040c00b80f907da00a42298a2b0a5239ec082c56f030902b609886cd0159040e140825d102e068207cc27304ea205c0a440c391b60c944cc40b398460252056c88f094a2b22026c4af009a00440598011009a005c05680c30e1a01ac11885d3078e03e4288809481f319543f5812506fa059a061c19300d60a7c05ec6af1c8502b6026801721ee02b2059c2552152091a056c221018608d2026c4af002e0f1c02640758ade0ba2026c017043e0d0c87b8f99009a0044014807504aa09f4127822f07fa046c75681371a2e07b40568251070a181405e8a930d5602cc79f83db085e173c1d386f50a621baa056c4930052141421c8fe7012a10bc09282a909420e9c60b810280eb005c014821f068643dc02680110fd6195403a83850c0a02f454980b307b20f6c05683a70a6227cc37584070dea173c3a7868923c502b687b88af0c0a0e1410f8343087a113409089f30b9e1d3c203820b235101d600b801100ea02542b7802d057e041203ac655043e0d0c87b8125015a06d403a85310a5203e2082c56f002e087c1a190f7044617a415c8585012a14740da40bd870a0f1c30281b9152502b60f183790992099c29881a31679005e0a582dd002e052c2328f0913e202f400881cd015a091485583bb00e502b60a580bd002e3e340b6814f0412125c08a82b701ae0414263842f21da0eec7fb84c1039202b4160863b217e02520a7c0d70362112c0ca90151d321f9c0b1414b817a005c0a583c9056200b40a78dbb1676051c694414f82960f246c680bd037e053c016801702960f246c680bd00f22cec6838b6d16e20b8a0a7c017028e052e05e8017040e00b459d816f02d902f605e82dd009e00446f882e480e70094148846501ae2d6474b8e2b091a46bc22887ef05961a240f58072817b005c05e83c9056236340a38df1005a052c59d82f08297335c687414781ae3b0c1e48123029619540a3414b84620a94129414780ea0a2448d40bd802e004401680bd04fa305412a8b3b028e055205ec2d505d6005c05e802d167621b407a40bd817a04dc0a7814b0f1a097413a891a85d70044027917085770aac84342b78022085a14fc5e900d506ae097844b1531033e10f823b025a0de406781ab02ea056c790406787123b2200bc2af00ce005c10b8091a10e42ba00bc06701220adc0f38b451682005c66f83c908ca12bc71587eb1e121fcc65c8f1f1f22125c876848d085e1a2414f84c6802f0adc0338091002e079a15bc09100ce0bac1778017005a15bc1e482b71f4a40cc6ad82bb00650bbe18082eb805a0bac104811b08ca12bc0b68f15026e3e04164820485d712bc74c816d00b204dc78a41058d561abc43f82048123019c016809116862cfc6708105198a0b8e0e785ed147a38640fa878d0142010a082c09100ce0c040f3409180ce024408281bf89ba3572082c301040d024603381bf06020ff4048802d009e3a74532849302361e346c0813705d60b8c85583c902090b8e1fe878d05d604dc048804f1d3a299408d8d81092600b41dd8931020b00cc2b787c71fe20afc00583d902223cec1668104812302441758eac81230fa45a982e31f2a) (ReplayFast.packedGroup 6 0x37a46f8910f1b7d047e157821d023e0adc01980c10c1a37a46f88dbf07ce00a427283c917a50ade15b8cff043e0abc10e82bf228636fa15fd0f10c250abe1578de9043a37c487d8dbe856f08746ce821d023e1efc0a9803b13be3ef46228de9212613d48578ddf13c217042e98a7d1bd641ac64542a59b4a00ca0b8c0db02e1036606c8f56807f00fc0a5429f898e23142c5404f82620fa4027861285230d543d0428f944629043968a2e851b00440714289829e183c08f427f8c7a2d7213ac2ab1f39096e004913084a7046c06b81aa83bf07cc0a8418b80963eb2076c18b036502ae0088df10149023e3558e42800f023c0ce80ab000e3c44122408f815603b41038007048a094c1028eb91e32077c14a82b706fa2074355808e84a7001c12282b7015617c422e80950ade390c75d86ab23220822055c0ed040e02ac0f840ed800e091426f825b04da0adc12980ec84db160416d40ed84b6174c26f8007048a0adc10b819d002a028410280ed0411077e7e181df033a15bc15b426785da05b414a919c84b707c460480071c320912076d00f17b2025408581270d0a05b2068c0d1040903ae00483d101cd001e12d816d01da07c400382170ada03ac04a811304ce2d84103426783e2461c00491791cf903ae0768007042e15b40f8825b02da074c1bc8f9b040e0fec24e80eb041204c413380591c7e079a133c7c507ad03ae1fd856d03e204548bc8eb6800f07c40e98f9b040e03b412d800702da2eac1048115093a0de40f881d306661efc264826706ea04dc2ca8fe92231001e0f8816d012a0a5408990cd226e07b4003915f01d61274103425ba0ae07c2076c1f104b6079c13680ed092909b60ce82b70ade096c0f381f104da09d42e985850a3a078c137861e84eb09b40ce81f1041a07340e981e30f2509b60b6819d03e202547c1806884b706740f88abb1ef604dc0a682071d5e05b212cc2b704a707cc0ce4017802e2cb2128c017161d082e00b8ca48407005c1364201802e096a0ffc017192507f600b8c7883f3005c63a41f1802e07c20fac0171615076600b8c6083a3005c62a41cb802e32220e4c01718c906fe00b8c6c82b3005c0ac41b9802e320a0dac01718d506be00b8ca88357005c62c41a3802e318a079c01701e5065e00b8cac832b005c63d4185802e32d20b7c017194d038e00b80e282cf005c64b4163802e32520adc01718e1053e00b8c7681a7005c069414b802e324209fc0171955047e00b8cae821b005c6584109802e32ca06ec017191d02fe00b80be81ab005c59740b7802e02da067c017161102be00b80ae814b005c052409b802e026a066c017165501ee00b807a803b007400880c98bee17a4123409980760762039c01701e610d40f8404f903e3f64807847f20a501364508fd8808b0f7c2bc857b0b1a210a020cbdd0c7a18ac2938776807f0f2423290af20a6211c27d815b019100b61e48e96804f035c06740179e0e009c022802d002e0104026803f009e43c4672404f802e444c6b081cf1fee0eec0a7403f879211947158e9700ea1954581803f0806145467280d700e61232016c0170082011401683d309be01346cb90fb1b82300467281ab1f1a035c6fe8db71a56362c62884970d6e0afc26383cf085e04241dd90ec808b005c0278045009a02640868ccc8133005c6ce8041002e0f24715803f1d2e119406b848d1e1e19541c7840300e7214c01ec46501ae12345ac8e2b007a00fc0398f3d02b602648b187e6808b365c8b840178082009c022818f009a06cc06e801701aa37c4141404581ba005c013802d07a60a2c02681b300823e3406b8151092e04541e08df11fee011414181cb03a2424406683930eba025413f8201233d0376020802701b90426016804d1db10106783804081f3124c2794041804e03e4084811f027e36dc6de8017006a010209fc027021204fc0c78df11b3a378209fc0270212047c027809e823f01340d98cfd19ee0fa43c68137027e32fc093912f232a2f3a086cabd10f1042607c8027009a042467e8ce5021a37c4680410d809a2af408688791999043602681b316b60f4c6d283bb0ce1042607c802707a604240cd828b033a0f04338410981f2009c084810d1b3a047c0a58df11a8d052e0b7810c823f124c6e08d2b01ae009451d8ec11b1610bc08f8a36829310bc8b5410d804a009c07c8dbd005a0f240868de707820e5c023851d0392073c84a8f411af1043601380f91be236f2084c027005a2cec07c8dbd005a2cec77f8df1039e379c6cb8d7881f3009c016804d01f22cec67e9113033503e602680f902a2444c65f40f9809a3e6487d81b281930f2474b86550462183c0a54057821a015c32140759ec60ed2028c1090129013607c802700a203240268ef305050136064805101f200a401680750ade009c14583d3005a0524173804d031d0146101805081930144101816300a203e4013802d07a60a2c0ce83c111021a0c1cb8045008e063c217807f0a3e032406581cb07e23e545d58151012a08041679147217e1d6c348843682c7014407c802704060a0c6f8819c80a3426c02880f9004e0a0c68b80f91be2005c0138149833603761388138802f005c0ce405181f200b400880dd0476426c0288d17026e066c74c8139031e450c0ce40dd81f2004401681fd1a2e09c40cd81cf01ba)) (q (ReplayFast.packedGroup 6 0x3ca026c027000a004401f807b039e029400188f50f52208c06984930ade1f341eb826d1c3207b402881251f7e2394273891e800700fc03d800500220294013826d1c3207bc7218df103e2073c51e80d309260144176820300060494096832102b203cc43788e7078e04ec06f87eb11f2214c49e4003807e009c0028011014a01ec1368e430d5615bc01a809b039e01441be804d00060784166832b04de0644079811b118d013601f807b006a026c0e7804d00a100fe01f81f100a2019461180f280cb001400880a50ade009c069803f03e200a401a809b0c0a124c028837d016e046c1e38a930d5606ec2634053878e14e40388f9105c1014601380d3000a004405280950d6e0144079811d0ade37c40f88589026a3cfa028c095000a00440528df103e23e646ab8158807f02ac0024035800a004416480a4802f009c0a54005806a001401f80271be2052c069914505920a22002c017007e15b41fd80510bb61d042c386b50d5a1abc82080670b0a16dc1c680050716147402980af0242033a029c7590f06073c7888a3d008607ec156836480a3005c01f8df100a615b4820825b00ca01cc0288df103e2124c04d837b05da02bc101838b071a308c079811b00ea1ad435687590ed21e0c1b388770972021404182a704c101d661180f302360f1c2b684c7085e17542c1851d10b101ce35785d71c85019687d83c900ca46ac0b3406587f6124c6c085d70a0a1bc407c825301e1014e03d815b079639dc28e8f46807f00fc03986090162023c00b803f00ca01cc03a83fb092607a41e490950152141437880a102b60f0444084ef03a2116c02983b2816300fc878807281530284019408f811e0f24039408f807e36940394075807e01cc0328017014201d42b583890872023c1e2904f0549023e304816680eb02846cb811080e7019401f8017199e3bcc0f84065807e005c01380d30c12047c2ee8d970d7a053a01fc035007e07f2020c027027d00fe8b881ff21f6029201acf13002f005c01a810d032a365c0714035807e065407183cb23563a0c0c282c902dd005e01a810d007e038c1f38016806b038c1f5801780ca058c00b8df10219005e06a80cd002e05bc01a80730082072a039c1a305da009c0cb80731a9606fa039c0d5019a36847ca84250892051201ac2d1006a06c46a981cb030606fa00bc06502c6005c0c28027032e124c2828439200e072c0d180d707820e4a032c01721e23be48ef4017802e18240864017802e009c0cb8073034637c40b183cb21ee05bc249811b0bda073c70c8a3d053e0d6c35586b71606072c473812500ea11cc3a589b9138e3bd40c8832a802f00fc0df8073034601641e58027032e1274757813b028201943868017165210642e981cf1c3228f4887816f053e1adc4398075085e430404182a31b361e1c0f7877280eb416482a851d001e41842b34073a22600fe6f88162805b00b4058814d024602e489d403d829a0602016c8b11faa05341a64027a08e023c0138073007a00fc05481cf095e0f243048e2b08ca00b40e482b102ce00ac03a8497022a18ac02180c721da123441e842f13ca209c7c784c70f0a1aac389828e815300fc01381cf0782011c01580a8807f411c039803f011e056c1e0812711020742093c0270792411c01f80731afe056a01ec03d208e00fc039815b078200f401f904700e6056c70b81fc807b12bc823803d036a411c0398df1039100f68238027024e01cc01f813903ea094406b83c908ca00b45ac8e2b091a11440e288530fde00f209ccdf1208e01cc0ff83c1208e01cc0138127027210bc06b8e5682731a0c0ff4127a08e049c047807303fe450c0ec4127824e17b4047849700e600fc01390471c3221bc09b8df10792119401688470a020f6420985bf1425049e03990471be206aa039d0fb004d00fe82380271b2e137c87d917105ba00fa013d047004e02946f8807303e1009e823802700f60a3414b8f1080e7411c0394027a08e009c039c0b70271009e8238201011e07c46f880a5051a12bc0ac8af9012a009c82381f1011e01cc530408f8332023c823812703720fa40d789b50566056c70a828703290ace0dc910f033106e682381b9208e06640479049085e3a4c53081f0835f049c0cc808f208e0fa44da81af03f9049e0cc9093024d0a1e0cc83e9109e023a093d047024e06e605281991be22e340f841278332128c04790471d96346c09381af02b20a348c18094835f18240474199a08e023c05f8609208e082c8238199208e023c05f8df1136a0f9c06e419983f237c406e9047017e023c1f381af041606642f68e191fe207cc0b741afa08e02fc04783c5209d023e823808f017e06bc15c8d9703f206e406e80bf07d606bc2978a2b1d6a3c4c0f6816f056a0aac2bb82870dfa43420dcc5f71e2628f489f816f06c214740dc81e905650ae6823808f04160ae46f880dc8573411c04790fb017d06661e280be811f424c823808f014a066425781588333346c04a90ef00d1023e82381990136128c2eb8df103e20fb48de80950262023c26c4199a08e026c14680a50ade411c0cc82b79be207c20ccc3ed088e066415c8094855f091c019801d017908760c9801d239627fa080c0590202069a08fc21d023e45146df8df11b4637a208fc2af1bd6047c7898032823f047c6ef821d0c1a) (ReplayFast.packedGroup 6 0x8a40f6805e8243035c0b98fd901fa0134017876f119a298414a4033815603540568015006503f642f844b02420354028812f01ae06c46a98bc317b20b4c12b87e70cce39ec24483ab01f900b60168206821f009c08785868243112c003402d81aa003c0038209040a10bc16b400f81aa085a001c003001e00b201ec03d00050476007826c822f003c10e411589ea000a027c00f009d044e0c580028223003c15740d1801e0342064c00f019101260078048821f003c16d410d8426000a035c00f00d50076007801c8213400400141058422000a081cafd000503e62b2800281eb1dfc00140f3801e1882078cfd5000500ce007803281d7003c7d240e5a2be000a071d13b0005038613d800281bf3cb400140dd93be000a06dd1930005001600289f481b3003c8c4800281ab000c00781da81a7452c00140cf800a0382066c0050f11032e7de80028183045c00140bf9f8e000a05dc7bf000502e673f8002816f0584001406180c2000a01cc039000502c60078d5e815f003c12340ad801e064a055c00f048902a60078242814b003c11a40a3801e08ca04fc00f1ab9026e00283e48133003c0cf4091801e3582047c00f0c29021e0078616810b003c0be4083801e085203dc00f01e901de107800280e7003c1c34071801e07aa034c00f03ad008e002802280bf017c001405b80b6000a033ce1d000501360a680028097054c001403b82ae000a01bc03b000500a600786128033000c01c81b71c39005e0028003099e0a4402f400f8006003c87d80730096005c6f880190052054c01b806700ee29d40898e811c7e2dcc11f804c80cf000c01b804b0032016408580171be2003c06090fb00e6087c11d8cd1178e01a201bc0030096006402c810b002e37c400780c121f601cc10f823b1bfa2d142b240298032042c00b8df1001e43ec0258e6502ee0de453a40198006005c00c8df1001e0c0406090fb00e6087c11d804b0052300c6958f03093a398c09b8eaf19ca37f40338d8a8053000c00b80191be2003c06090fb00e6087c11d804b07f615b47a385d50a3a2c642c38f031cc604dc01483c9212613248d580871a4900a60758f0a8033000c00b8df1001e0c0406090fb00e6009c10f823b00962fcc6938dbd1e06398c09b8f4723ba14742648c84802f003c6cb8027002e00648498dda8033000c0078d9700320c040608073043e08ec0258037189a351c78183c1093a1a0c1cb8e63085e04dc437802880d33f5c7814037802e00641c4800f1b2e012c2b99187212634ea00bc003001e365c00c8389018201cc013821f04760f048a18683072e10bc28e80290ad630fc00b8cfa8053000c28e800f1b2e0c040608073043e08ec6268d01002f005c7814019801e365c87d8090801f000c0148abb026e3a9c00c8cf5004e012c007828104ba09f424e8df100ce21bc0e6809502560682007c07103c6000c007821f047600a489d837f157604dc75380371f8e083404a82490ba618142b7804b0b0e1ac403480fe801f000c10f823b005244ec1bf8fc71cfe3e4455d81371d4e003c00c8cf5004e012c12a81551d5e093c71f8269045e045c04a40718052087c11d807080cf044c08140298006087c11d80291f7a0ccc06d837f00ce075426483751416402423b827a80cf000c10f823b06663ef401d83b910821322014c005000601ec3df81371f7a07b4013804b012a023c14e80830ae6019c07283fb010a077400583d70922026c0aa8df102da00a404c409b8006001410f823b066607541bf8b1907e207941f280450495023e001809500f63ef40f6821f04760ccc1bf80271c7e02160258573233e04f40838d930ad5020e02581c702ca0a74082407b80063ef40f6804b02a206b4001802703361efc09b821f04760ccc1bf807b214606ca03dc04b1d5e054203ac29b0442127408340738176000a038c2410005019e09e81c7021e0392032c24f034a071c6c081a680bb17a42ee828280a32c64001404d847a000c0608237231e393470e404ba0ae000a020c6b30d5e017201ac003006e057402d401783aa0362002c04b000700d40028051002e000c0328041009a0f040a48682808300d402e84390081019600180170bd2148401a86af0b15000e00b805100e20134001911300ce44fa00bc051006a0134001911300e201940b380170a0a2d340a381c880e3000c01a80050c06106c1e48002809b009c026406580ca07fa033c1090a42059a028ca110005013600183c900a20ac4033800300a2180c01a804d00e2046c8a1814b057636040b34071835637c40ec4067a15e000a032c6af02cd00d600180511422013401a80dd1be2082a028c04d006a001406e805102de3c4c0fc4051a2e2365c001404da1f6000a01fc1291076028a01ad093000500262f08389227e0f0451e8e190a46147c341833503ee126c2198e790c4a032c8be4003804e000c05f8009088e35d40f84009806a002407940358006027c05f4009800602fc0048bab012a0fc47ca81591a96034a004c0a5056e029401f8095009a000c05f83ed1f2a056401a80e30226034c24e83fb0ada3c2c0048a5e809b000c22380be807f000c05f83ed016e08044598447015900d600880a5056e00a400182e7017d000e02880350136001400880a5004e0df401f807b04da390c3558003009a2324198811b04de))) (q (q (ReplayFast.packedGroup 6 0x740088015010200fa00ec009006a08bc079801d0e1a02b44914035806a007401382550a0a247a01ac6af0ade02aa014c04d009d00763868029003a010401a8071003a00b402e85f10172305413e80bf01f1013e66480f0805300a401a802d023602142f880bc806b002401a81e9012d011603e80a100f500d60f480110052007401680950d6610e446f859d004e236c2f2819a8053002400e802d005200440f48095012e0d8446780270012063c38682210de244ac4704029801201e400e870d045e03cc0148095006a021c0c788db012202dc11080890de21c0c4cd403580121c3400e8079045e00a404a8277044a02e40228091006a0624071804d02e10116004801d045e03cc3868041815a236a014c00905da046416c86ed11bd00760048027003a088401480710e1a0112014c009005a0044077818e803b00740088027005a00a40cd85e503e607a422e80948053007421c81e901290076038801d046200241908325008200a405c8027021600b4386893f00ca3ebc12a825d031a02fc03f8f91118501063868041008b02b400ec31b02160072014c70d0216021c014804106360072014c70d010e017408580c300121c34043805d0265007600e802392b6030c39689828013424c4528008801f247c49487190e421c4c49289170ec6249a005c0bf00a50026004800b001d00260288d9d0011007e0108057118d002600f84a90b02008c0148095008a002404f82668013008c00480ad1aea2f62022c009088e2f640564029803e12942538009046201146244023803e13342659191005a007c00284a900120aac04a802901da0aac2e980a51a96028a00fc009046201141f8809a80133a040138023003e013c08f82f90011013e01380b48047004400f86e107e2008c01380fb201e207c24084a70e9a0274385402386fa007e74080230a3a007c013913f1d26081a011c01f00460fc413a8e81012a00a601680270336460c09e8e5f01b5007e7408e93003e0044011804f0012153c01485270a5a016431c80ce805300a403a405987e201bc42140098022137c03b826b04ca061c00480d0809f007c00883f10b5228742bd85790876112404c80290c862d5c1314029849a074c142800904e1008e74086d5005a00440118077030e015c2f0822b006e07b401380df00c2047c56380fe804700b404a83610db61b5400e80230dca20bc02b8a208047004436a86c9004603dc01387028047004454a8a0d004e168c51a801480270f040118013058a0b1c341842f0792123a011c05707820f2447f402180260b1473840199fa200a413f82e080270064034400b8016004c7408231009e01440584013801601c445a83bb1d02174c700851d16be019c0f680a48017009c00280d5001e081c0038083011e380428e8023001602540388d4b02da034c00980210351002e25b856f005a009c04785871c02193c10d8219040e0bb402c819d03e62e641fd85bb1d1a002c0bf8f230d1e126202cc027011e161c35580370262074c0e68083024e2a1c29b80a90cea0d6c0448b0700b2045c10240b1817e02e408640af8196170408a4009801200c2055c10f005900fe386803e80cb0014032404587b60112054ca3d0061029670c80308147077c016409f84b2009204ec03b18b902660028298812f00140e04091800a0402047c11d0059022602682a8803b1c3400e4085800a093a041c00503cd01f600281c680f700140d94079800a069a03bc005034901d6002827280c700140d04057839e00c2019c25f21f6300a018c02d019600c408a83c90b82106a018c02d07920362017d01921aa017a016c02d014a00940029143013100b601280d5005a01ec0178085002202a41c48a18805f009406a83f1022603942e38108805b009c01280d507e244e42bd85790952028c1c7823b10e219d402b8032804b009487d802d0152009c042802f014a00c4047800d00921414378808880633bcc012402f914a0092016c02521f60044057802d014a0fb4013800d1c021474748402d804a43ec00880af000a02640138085005a01ec01b83c7001a03847578137017a01842e0806a805b009487d804d002202bc01380a30476017c082800d00ee15bc08887411f221a5404a4025815600dc06591d5215e00942e08090804b009c04f83fb0156019c0f6904323aa42bc1f585350ba616e40584005800a009c0068037004a03f40028023014a02bc28880b2804b38640f680668047009c06a802d0156003c003870d0bda00dc51e8a87024e390c024806b06b61aac233400d8ba6032403540059f9603f4008802f006e019c0f680750046048c04b800700f20014031800c80473c440c74005812e004406b80250ae201d401b806700462c7400280cd212a146403e8083077211dc09086c31851003600680111e220a2c0a881cf078239e483d8047006208a203ac097000e0e2401380fd00220294054856b010900be04b80fd0022035c013802f014a02a4042803307f600944d88ec1012a06f403d402f81fa004406b80970242009c01289b1013a3b040318075005e04a40738137024904a60138107027a02840a84121804e004407e80ad002a088c0c380a1023d025e0138011085e022c09080ad01a2005413c86828117025c0458037024e14640114127806e3cc2090c42f024104960e7817506b6) (ReplayFast.packedGroup 5 0x241ad800721f6004c3048017126604dc046801b1a52421c6da907b083600041dd8057008d006e0048027000e43ec009860906b6005c0468933026e042c09680250036007c6928d85093a39f407482f300023fb400e8db6803f001c87d801306b6005c046801f16e6005200fc027000e43ec009860906b6005c0468933026e04b400d907b0002096c00e80330029007600380130c12009400b812d0c06106c03883bb1246089c023401b801236cc6dd8d271aae321200bc009000e004c87d835b0036013401e8179014e005a00dc009000e182400990fb06b61fcc00b8179026e42840038013004a006602b85ed045607b40654017818e007c0b4805b0056015c0214015801202ec025803701ba032c304850d21f60f2408a8103215e0b7c0e189e11f221a2479a801901163fca006c3c701b1001e003800b8176002403c8027044204dc0268eaf020d001e00a800f00120d6c013801100d602b40038231001a005c03e8063014a07b401b83c701be0384048800b085e2a1c02a8f3e802f003c1ad8027002201ac05680070462003405281ed006e005c06f829a802f00dc02883c701c2002c2178a8700aa050a003c009002203540138209040e020c0038493085e050c01b8a8700aa049a00ac009005a0d6c00a80051e26063a002c02d004e01140048017000a046c8a18207000e00dc249842f1a2a09fc5438127098e14ec35582930f35005e004800f044601dc8a18204802b003c0138ef30091003e00a870d001e006c00e8017063a00fa00ec50d00a60ddc020401780361c3400b80d7003a04b40af86e50042016200ec01b001e1c3407a807304720b0c02c401b802e0054007870d2146006a00bc00f002a1c340148017003700fc029801c802f002401480150026009c00790fb0e1a00f43f98017006a0c9400d88e10e42235200dc0150a1a05ec0bb803b103619e47c8803900ce07b4241841b0ba6004c1168024802f00a400a80270e1a005c479801b015e00ba00bc009002a43ec0098029007a003c3f980270a1a1c3400e8017005e01041f580bf058e1a1c15e80eb0e0e18dc2998f3d00ce170c011402980120054009800f21f6013c02e830d00521fcc00f4041804e19ec020405d801e1c3400a80f500e608e401f82c300a60166049805700d9014e013801707d601c2027c16b01750106071802e807f00243fe8da30dd900d68638f0500bd007600e896112be1c4c4aa401d803a26843968988803b1c543908986801f002400a850d21f61c340138013001e24a433d82a1005e005c05f80e307d63ecc49380c506ee0ca448b82bd0e4e2492007c6ef001d005638680ad004e)) (q (ReplayFast.packedGroup 2 0x405440038002000a003c00f000201ac001c5d301510006007835b000e43ec00980010006212c00b8ce68007003c00390fb00260004603801b19ce04b40018009001e43ec0098d2d191603046dc401b800e000400bc009001e004c87d8db9004e047c2498037017603c409b886f1a5900061ad80171096) (q (ReplayFast.packedGroup 1 0x145fd80151b85001687d8003804e000c00380110019000e0038011001600b40228003005a001c008800b0236450c0ce80bb0bc200140b588da8003) (ReplayFast.packedGroup 0 0xc400c8005000e00042e984190005001e1f58002800b000c009800f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31707 : (runProg 6 (evenMask 217) (s31707,get4 s31707 0) p31707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h21 h22 h38 h52 h72 h80 h82 h85 h99 h103 h108 h112
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u6 (R u4 (R u1 Z36 1) 4) 6)
  have u68 := (R u4 Z141 4)
  have u70 := (R u6 Z247 6)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u134 := (R (R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u22 22) u38 38)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3415 u197 197)
  have u141 := (R Z3441 u193 193)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s31707 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4138,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1162 21),Z5189,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2011,Z6563,Z2011,Z2011⟩,Z2889⟩,⟨⟨Z478,Z4542,Z478,Z478⟩,⟨(R u27 Z1377 27),(R Z5508 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2265 108),Z7120,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3052⟩,⟨⟨Z665,(R (R Z4791 u8 8) u72 72),Z665,Z665⟩,⟨(R (R Z1521 u22 22) u158 158),Z6121,(R (R Z1521 u22 22) u158 158),(R (R Z1521 u22 22) u158 158)⟩,⟨(R (R Z2433 u103 103) u112 112),Z7290,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,Z3257⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z4884 u8 8) u72 72) u112 112),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1650,Z6272,Z1650,Z1650⟩,⟨Z2753,Z7687,Z2753,Z2753⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4246,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1206,Z5369,Z1206,Z1206⟩,⟨(R u121 Z2093 121),Z6625,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2924 57)⟩,⟨⟨Z509,(R Z4654 u112 112),Z509,Z509⟩,⟨Z1394,Z5714,Z1394,Z1394⟩,⟨(R u37 Z2296 37),Z7151,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4807 u8 8) u22 22) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1543,Z6157,Z1543,Z1543⟩,⟨(R u52 Z2553 52),Z7352,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3274⟩,⟨⟨(R u82 Z928 82),(R (R Z4903 u8 8) u72 72),(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R Z1759 u97 97),Z6462,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2796,Z7725,Z2796,Z2796⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4350 u22 22),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R Z1248 u72 72),Z5417,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2148,Z6682,Z2148,Z2148⟩,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4747 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1426 91),(R Z5772 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2350 u38 38) u174 174),Z7187,(R (R Z2350 u38 38) u174 174),(R (R Z2350 u38 38) u174 174)⟩,Z3184⟩,⟨⟨Z740,(R (R Z4837 u8 8) u72 72),Z740,Z740⟩,⟨(R u27 Z1570 27),Z6194,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2650 52),Z7389,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3301⟩,⟨⟨(R u91 Z979 91),(R Z5093 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u52 (R u4 Z1834 4) 52),Z6491,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨Z2839,Z7766,Z2839,Z2839⟩,(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z352 u103 103),Z4462,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1329 u18 18),(R (R Z5481 u22 22) u112 112),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2197 108),Z7050,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z628,(R (R Z4767 u8 8) u72 72),Z628,Z628⟩,⟨Z1489,Z5857,Z1489,Z1489⟩,⟨Z2386,Z7252,Z2386,Z2386⟩,Z3204⟩,⟨⟨Z765,(R (R Z4858 u8 8) u72 72),Z765,Z765⟩,⟨Z1621,Z6230,Z1621,Z1621⟩,⟨(R u52 Z2666 52),Z7650,(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3437⟩,⟨⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149),Z5147,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149)⟩,⟨(R u101 Z1902 101),Z6526,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u52 Z2866 52),Z7840,(R u52 Z2866 52),(R u52 Z2866 52)⟩,(R (R Z4038 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4174,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1182,Z5199,Z1182,Z1182⟩,⟨(R (R (R Z2033 u8 8) u38 38) u168 168),Z6605,(R (R (R Z2033 u8 8) u38 38) u168 168),(R (R (R Z2033 u8 8) u38 38) u168 168)⟩,Z2899⟩,⟨⟨Z491,Z4558,Z491,Z491⟩,⟨(R u91 Z1381 91),Z5604,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R u108 Z2272 108) u112 112),Z7126,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,(R u108 Z3097 108)⟩,⟨⟨Z670,(R (R Z4795 u8 8) u72 72),Z670,Z670⟩,⟨(R (R Z1526 u22 22) u158 158),Z6129,(R (R Z1526 u22 22) u158 158),(R (R Z1526 u22 22) u158 158)⟩,⟨Z2449,Z7335,Z2449,Z2449⟩,Z3262⟩,⟨⟨(R u82 Z913 82),(R (R (R Z4888 u8 8) u72 72) u112 112),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6284,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u182 182),Z7694,(R (R (R Z2778 u22 22) u38 38) u182 182),(R (R (R Z2778 u22 22) u38 38) u182 182)⟩,Z3619⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4266,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u152 152),Z5378,(R (R (R Z1222 u8 8) u22 22) u152 152),(R (R (R Z1222 u8 8) u22 22) u152 152)⟩,⟨(R u121 Z2106 121),Z6653,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u27 Z515 27),(R Z4670 u112 112),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1398 27),(R Z5735 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2311 101),Z7162,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3155⟩,⟨⟨Z703,(R (R (R Z4812 u8 8) u22 22) u72 72),Z703,Z703⟩,⟨Z1548,Z6161,Z1548,Z1548⟩,⟨(R u82 Z2577 82),Z7359,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3278⟩,⟨⟨(R u82 Z932 82),Z5065,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R Z1763 u97 97),Z6473,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2800,Z7742,Z2800,Z2800⟩,Z3858⟩⟩,⟨⟨⟨(R (R (R u4 (R Z167 u2 2) 4) u8 8) u132 132),(R Z4366 u22 22),(R (R (R u4 (R Z167 u2 2) 4) u8 8) u132 132),(R (R (R u4 (R Z167 u2 2) 4) u8 8) u132 132)⟩,⟨(R Z1252 u72 72),(R Z5439 u22 22),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2155 108),Z6702,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z567 4),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u91 Z1430 91),Z5780,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2355 u38 38) u174 174),Z7232,(R (R Z2355 u38 38) u174 174),(R (R Z2355 u38 38) u174 174)⟩,Z3192⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4842 u8 8) u72 72) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1585 91),Z6202,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2654 52),Z7397,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3312⟩,⟨⟨Z989,(R Z5100 u22 22),Z989,Z989⟩,⟨(R u108 (R u99 Z1849 99) 108),Z6501,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨Z2850,Z7805,Z2850,Z2850⟩,(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨Z429,Z4482,Z429,Z429⟩,⟨Z1345,(R (R Z5491 u22 22) u112 112),Z1345,Z1345⟩,⟨(R u108 (R u99 Z2205 99) 108),Z7062,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R Z642 u5 5) u141 141),(R (R Z4774 u8 8) u72 72),(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨(R Z1498 u85 85),Z5870,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2392,Z7266,Z2392,Z2392⟩,Z3208⟩,⟨⟨(R u80 Z804 80),(R (R Z4864 u8 8) u72 72),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1631 u16 16),Z6250,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R (R u52 Z2672 52) u180 180),Z7664,(R (R u52 Z2672 52) u180 180),(R (R u52 Z2672 52) u180 180)⟩,Z3563⟩,⟨⟨(R u82 Z1139 82),(R Z5165 u112 112),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1933 101),Z6538,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u52 Z2870 52),Z7847,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4194 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1194,(R Z5221 u22 22),Z1194,Z1194⟩,⟨Z2049,Z6612,Z2049,Z2049⟩,(R Z2906 u116 116)⟩,⟨⟨Z499,Z4586,Z499,Z499⟩,⟨(R u91 Z1385 91),Z5674,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,Z7132,Z2276,Z2276⟩,(R u57 Z3111 57)⟩,⟨⟨Z678,(R (R (R Z4799 u8 8) u22 22) u72 72),Z678,Z678⟩,⟨Z1530,Z6137,Z1530,Z1530⟩,⟨(R u57 Z2490 57),Z7341,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3266⟩,⟨⟨(R u82 Z920 82),(R (R Z4892 u8 8) u72 72),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1726,Z6292,Z1726,Z1726⟩,⟨Z2784,Z7707,Z2784,Z2784⟩,Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4306,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1231,Z5403,Z1231,Z1231⟩,⟨Z2122,Z6666,Z2122,Z2122⟩,(R u121 Z2935 121)⟩,⟨⟨(R u27 Z524 27),Z4714,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1402 27),Z5748,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2320 101),Z7170,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3173⟩,⟨⟨(R u80 Z713 80),(R (R Z4823 u8 8) u72 72),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1552,Z6165,Z1552,Z1552⟩,⟨(R u82 Z2587 82),Z7372,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3282⟩,⟨⟨(R u27 Z941 27),Z5078,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u99 Z1811 99),Z6482,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2804,Z7747,Z2804,Z2804⟩,Z3863⟩⟩,⟨⟨⟨(R (R (R Z321 u5 5) u8 8) u135 135),Z4426,(R (R (R Z321 u5 5) u8 8) u135 135),(R (R (R Z321 u5 5) u8 8) u135 135)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5452 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2159 108),Z6710,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u108 Z595 108),(R (R Z4758 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u21 Z1456 21),(R Z5819 u112 112),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2375,Z7238,Z2375,Z2375⟩,Z3196⟩,⟨⟨(R u80 Z754 80),(R (R Z4848 u8 8) u72 72),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1592 91),Z6221,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2658 52),Z7638,(R u52 Z2658 52),(R u52 Z2658 52)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u52 (R u4 Z1009 4) 52),Z5124,(R u52 (R u4 Z1009 4) 52),(R u52 (R u4 Z1009 4) 52)⟩,⟨(R u37 Z1882 37),Z6509,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2858 u103 103),Z7810,(R Z2858 u103 103),(R Z2858 u103 103)⟩,(R (R Z3995 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4514,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u82 Z1351 82),(R Z5496 u22 22),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u108 Z2251 108),Z7108,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z647,(R (R Z4782 u8 8) u72 72),Z647,Z647⟩,⟨Z1503,Z5887,Z1503,Z1503⟩,⟨(R Z2404 u175 175),Z7271,(R Z2404 u175 175),(R Z2404 u175 175)⟩,Z3219⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R (R (R Z4869 u8 8) u72 72) u112 112),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1641,Z6255,Z1641,Z1641⟩,⟨(R u37 Z2714 37),Z7675,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3572⟩,⟨⟨(R u21 Z1151 21),(R Z5176 u112 112),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1939 101),Z6550,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2874,(R Z4094 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4234,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1198 u85 85),(R Z5321 u22 22),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2061 u72 72) u103 103) u112 112),Z6620,(R (R (R Z2061 u72 72) u103 103) u112 112),(R (R (R Z2061 u72 72) u103 103) u112 112)⟩,(R Z2910 u116 116)⟩,⟨⟨Z504,Z4634,Z504,Z504⟩,⟨(R u91 Z1390 91),Z5695,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2287 37),Z7146,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u6 Z688 6),(R (R (R Z4803 u8 8) u22 22) u72 72),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1539,Z6145,Z1539,Z1539⟩,⟨(R u121 Z2529 121),Z7347,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3270⟩,⟨⟨(R u82 Z924 82),(R (R Z4899 u8 8) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R (R (R Z1737 u2 2) u38 38) u162 162),Z6452,(R (R (R Z1737 u2 2) u38 38) u162 162),(R (R (R Z1737 u2 2) u38 38) u162 162)⟩,⟨Z2792,Z7718,Z2792,Z2792⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4327 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1238,Z5409,Z1238,Z1238⟩,⟨(R Z2140 u44 44),Z6677,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4733 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1422 91),Z5752,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2341,Z7178,Z2341,Z2341⟩,Z3179⟩,⟨⟨Z735,(R (R (R Z4831 u8 8) u72 72) u112 112),Z735,Z735⟩,⟨(R u27 Z1560 27),Z6185,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u99 Z2639 99),Z7383,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3291⟩,⟨⟨(R u91 Z970 91),Z5085,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6487,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R Z2829 u183 183),Z7758,(R Z2829 u183 183),(R Z2829 u183 183)⟩,Z3876⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4446,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5462 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2168,Z7043,Z2168,Z2168⟩,(R u57 Z2956 57)⟩,⟨⟨(R u108 Z607 108),(R (R Z4763 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1470,(R Z5850 u112 112),Z1470,Z1470⟩,⟨(R Z2379 u112 112),Z7246,(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3200⟩,⟨⟨(R u80 Z759 80),(R (R Z4854 u8 8) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1603,Z6226,Z1603,Z1603⟩,⟨(R u52 Z2662 52),Z7644,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3341⟩,⟨⟨(R u21 Z1057 21),(R Z5141 u112 112),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1891 101),Z6522,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2862,Z7817,Z2862,Z2862⟩,(R (R Z4010 u8 8) u72 72)⟩⟩,⟨⟨⟨Z459,Z4530,Z459,Z459⟩,⟨(R u27 Z1363 27),(R Z5504 u22 22),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2258 108),Z7115,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z654,(R (R Z4786 u8 8) u72 72),Z654,Z654⟩,⟨Z1510,Z6101,Z1510,Z1510⟩,⟨Z2427,Z7282,Z2427,Z2427⟩,Z3246⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R Z4879 u8 8) u72 72),(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨(R u80 Z1646 80),Z6263,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u101 Z2732 101),Z7680,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3579⟩,⟨⟨Z1156,Z5183,Z1156,Z1156⟩,⟨(R u37 Z1962 37),Z6559,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u52 Z2878 52),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4142,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1164 21),Z5190,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2016,Z6564,Z2016,Z2016⟩,Z2893⟩,⟨⟨(R (R Z481 u2 2) u138 138),Z4546,(R (R Z481 u2 2) u138 138),(R (R Z481 u2 2) u138 138)⟩,⟨(R u91 Z1378 91),Z5538,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2269 108),Z7122,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3075 u44 44)⟩,⟨⟨Z666,(R (R (R Z4792 u8 8) u72 72) u112 112),Z666,Z666⟩,⟨(R (R Z1522 u22 22) u158 158),Z6122,(R (R Z1522 u22 22) u158 158),(R (R Z1522 u22 22) u158 158)⟩,⟨Z2437,Z7292,Z2437,Z2437⟩,Z3258⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z4885 u8 8) u72 72) u112 112),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u80 Z1651 80),Z6273,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2774 u38 38) u182 182),Z7689,(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩,Z3614⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4250,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1208,Z5372,Z1208,Z1208⟩,⟨(R u121 Z2096 121),Z6626,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2925 57)⟩,⟨⟨Z510,(R Z4658 u112 112),Z510,Z510⟩,⟨(R u27 Z1395 27),Z5716,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2304 101),Z7158,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u80 Z698 80),(R (R (R Z4809 u8 8) u22 22) u72 72),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1545,Z6158,Z1545,Z1545⟩,⟨(R u52 Z2555 52),Z7354,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3275⟩,⟨⟨(R u82 Z929 82),(R Z4906 u22 22),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R Z1760 u97 97),Z6464,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2797,Z7726,Z2797,Z2797⟩,Z3835⟩⟩,⟨⟨⟨(R (R (R u4 (R Z162 u2 2) 4) u8 8) u132 132),(R Z4354 u22 22),(R (R (R u4 (R Z162 u2 2) 4) u8 8) u132 132),(R (R (R u4 (R Z162 u2 2) 4) u8 8) u132 132)⟩,⟨Z1249,(R Z5427 u22 22),Z1249,Z1249⟩,⟨Z2150,Z6683,Z2150,Z2150⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z558 91),(R (R Z4749 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1427 91),Z5775,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2351 u38 38) u174 174),Z7227,(R (R Z2351 u38 38) u174 174),(R (R Z2351 u38 38) u174 174)⟩,Z3186⟩,⟨⟨Z742,(R (R Z4838 u8 8) u72 72),Z742,Z742⟩,⟨(R u27 Z1572 27),Z6195,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2651 52),Z7390,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3303⟩,⟨⟨(R u91 Z980 91),(R (R Z5095 u22 22) u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u52 (R u4 Z1837 4) 52),Z6492,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨Z2841,Z7767,Z2841,Z2841⟩,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨Z406,Z4466,Z406,Z406⟩,⟨Z1330,(R Z5487 u22 22),Z1330,Z1330⟩,⟨(R u108 (R u99 Z2198 99) 108),Z7051,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z634,(R (R Z4768 u8 8) u72 72),Z634,Z634⟩,⟨(R Z1494 u85 85),Z5860,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2388,Z7254,Z2388,Z2388⟩,Z3205⟩,⟨⟨Z768,(R (R Z4859 u8 8) u72 72),Z768,Z768⟩,⟨(R Z1627 u16 16),Z6232,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u52 Z2667 52),Z7651,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3456⟩,⟨⟨(R u82 Z1132 82),Z5153,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1903 101),Z6530,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2867,Z7841,Z2867,Z2867⟩,(R (R Z4042 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4178,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1183,Z5207,Z1183,Z1183⟩,⟨(R (R (R Z2034 u8 8) u38 38) u168 168),Z6606,(R (R (R Z2034 u8 8) u38 38) u168 168),(R (R (R Z2034 u8 8) u38 38) u168 168)⟩,Z2900⟩,⟨⟨Z492,(R Z4562 u112 112),Z492,Z492⟩,⟨(R u91 Z1382 91),Z5613,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2273 108),Z7127,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R Z3100 u116 116)⟩,⟨⟨Z671,(R (R Z4796 u8 8) u72 72),Z671,Z671⟩,⟨Z1527,Z6130,Z1527,Z1527⟩,⟨(R (R Z2457 u16 16) u44 44),Z7337,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3263⟩,⟨⟨(R u82 Z914 82),(R (R Z4889 u8 8) u72 72),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6285,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u182 182),Z7695,(R (R (R Z2779 u22 22) u38 38) u182 182),(R (R (R Z2779 u22 22) u38 38) u182 182)⟩,Z3620⟩⟩,⟨⟨⟨Z88,Z4270,Z88,Z88⟩,⟨(R (R (R Z1224 u8 8) u22 22) u152 152),Z5379,(R (R (R Z1224 u8 8) u22 22) u152 152),(R (R (R Z1224 u8 8) u22 22) u152 152)⟩,⟨(R u121 Z2109 121),Z6661,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u27 Z518 27),Z4686,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1399 27),(R Z5736 u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2313 101),Z7164,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3158⟩,⟨⟨Z704,(R (R Z4814 u8 8) u72 72),Z704,Z704⟩,⟨Z1549,Z6162,Z1549,Z1549⟩,⟨Z2584,Z7360,Z2584,Z2584⟩,Z3279⟩,⟨⟨(R u82 Z933 82),(R Z5066 u112 112),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u99 Z1799 99),Z6474,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2801,Z7743,Z2801,Z2801⟩,Z3859⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4390,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1253 u72 72),(R Z5441 u22 22),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2156 108),Z6703,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z579 4),(R (R Z4755 u8 8) u72 72),(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1446,Z5783,Z1446,Z1446⟩,⟨Z2362,Z7235,Z2362,Z2362⟩,Z3193⟩,⟨⟨(R u80 Z751 80),(R (R Z4845 u8 8) u72 72),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1586 91),Z6204,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2655 52),Z7633,(R u52 Z2655 52),(R u52 Z2655 52)⟩,(R Z3313 u112 112)⟩,⟨⟨(R u52 (R u4 Z999 4) 52),(R Z5101 u22 22),(R u52 (R u4 Z999 4) 52),(R u52 (R u4 Z999 4) 52)⟩,⟨(R u108 Z1855 108),Z6502,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2853 u103 103),Z7806,(R Z2853 u103 103),(R Z2853 u103 103)⟩,(R (R (R Z3990 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z4486 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u82 Z1347 82),(R (R Z5492 u22 22) u112 112),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u99 Z2207 99),Z7065,(R u99 Z2207 99),(R u99 Z2207 99)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z643 u5 5) u141 141),(R (R Z4776 u8 8) u72 72),(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨(R Z1499 u85 85),Z5871,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2398,Z7267,Z2398,Z2398⟩,Z3209⟩,⟨⟨(R u80 Z806 80),(R (R Z4865 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1632 u16 16),Z6252,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2700,Z7665,Z2700,Z2700⟩,Z3564⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5171,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1934 101),Z6539,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u52 Z2871 52),Z7848,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4210,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1195 u85 85),Z5282,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2058 u103 103) u112 112),Z6617,(R (R Z2058 u103 103) u112 112),(R (R Z2058 u103 103) u112 112)⟩,(R Z2907 u116 116)⟩,⟨⟨Z501,Z4590,Z501,Z501⟩,⟨(R u91 Z1387 91),Z5675,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2278 37),Z7134,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u6 Z679 6),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1533,Z6138,Z1533,Z1533⟩,⟨(R u57 Z2493 57),Z7342,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3267⟩,⟨⟨(R u82 Z921 82),(R (R Z4894 u8 8) u72 72),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R (R Z1733 u38 38) u162 162),Z6449,(R (R Z1733 u38 38) u162 162),(R (R Z1733 u38 38) u162 162)⟩,⟨Z2786,Z7709,Z2786,Z2786⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4318 u22 22),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1232,Z5404,Z1232,Z1232⟩,⟨Z2126,Z6669,Z2126,Z2126⟩,(R u121 Z2936 121)⟩,⟨⟨(R u27 Z531 27),Z4718,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1403 27),Z5749,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2322 101),Z7171,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3174⟩,⟨⟨Z716,(R (R Z4826 u8 8) u72 72),Z716,Z716⟩,⟨(R u27 Z1554 27),Z6166,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2588 u116 116),Z7374,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3283⟩,⟨⟨(R u27 Z945 27),Z5082,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z6483,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨Z2805,Z7754,Z2805,Z2805⟩,Z3873⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),Z4430,(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5457 u22 22) u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2160,Z6712,Z2160,Z2160⟩,(R u57 Z2953 57)⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R (R Z4759 u8 8) u72 72),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u21 Z1461 21),(R Z5847 u112 112),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2376 u112 112),Z7240,(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3197⟩,⟨⟨(R u80 Z755 80),(R (R Z4849 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1596 91),Z6222,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2659 52),Z7640,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3331⟩,⟨⟨(R u82 Z1016 82),Z5125,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u37 Z1883 37),Z6510,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2859,Z7811,Z2859,Z2859⟩,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4522,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1352,(R Z5500 u22 22),Z1352,Z1352⟩,⟨(R u108 Z2252 108),Z7110,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z648,(R (R Z4783 u8 8) u72 72),Z648,Z648⟩,⟨Z1504,Z5915,Z1504,Z1504⟩,⟨(R Z2406 u175 175),Z7278,(R Z2406 u175 175),(R Z2406 u175 175)⟩,Z3234⟩,⟨⟨(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R Z4872 u8 8) u72 72),(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,⟨(R u80 Z1642 80),Z6256,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7676,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3574⟩,⟨⟨(R u21 Z1152 21),(R Z5177 u112 112),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z1957 u70 70),Z6552,(R Z1957 u70 70),(R Z1957 u70 70)⟩,Z2875,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4238,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1199,(R Z5324 u22 22),Z1199,Z1199⟩,⟨(R (R (R Z2062 u72 72) u103 103) u112 112),Z6622,(R (R (R Z2062 u72 72) u103 103) u112 112),(R (R (R Z2062 u72 72) u103 103) u112 112)⟩,(R Z2911 u116 116)⟩,⟨⟨Z506,Z4642,Z506,Z506⟩,⟨(R u91 Z1391 91),Z5709,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2290 37),Z7147,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u6 Z689 6),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1540,Z6146,Z1540,Z1540⟩,⟨(R Z2537 u97 97),Z7348,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3271⟩,⟨⟨(R u82 Z925 82),(R (R Z4900 u8 8) u72 72),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1752,Z6454,Z1752,Z1752⟩,⟨Z2793,Z7720,Z2793,Z2793⟩,Z3762⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4334 u22 22),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1240,Z5412,Z1240,Z1240⟩,⟨(R u108 Z2144 108),Z6678,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1423 91),Z5757,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2342,Z7180,Z2342,Z2342⟩,Z3180⟩,⟨⟨Z737,(R (R Z4834 u8 8) u72 72),Z737,Z737⟩,⟨(R u27 Z1564 27),Z6186,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2642 u116 116),Z7385,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3294⟩,⟨⟨(R u91 Z971 91),(R Z5089 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1818,Z6488,Z1818,Z1818⟩,⟨(R Z2830 u183 183),Z7760,(R Z2830 u183 183),(R Z2830 u183 183)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z4450,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5463 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2170,Z7045,Z2170,Z2170⟩,(R u121 Z2973 121)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R (R Z4764 u8 8) u72 72),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1476,(R Z5851 u112 112),Z1476,Z1476⟩,⟨Z2380,Z7247,Z2380,Z2380⟩,Z3201⟩,⟨⟨(R u80 Z760 80),(R (R Z4855 u8 8) u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1606,Z6227,Z1606,Z1606⟩,⟨(R u52 Z2663 52),Z7646,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3401⟩,⟨⟨(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u149 149),Z5144,(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u149 149)⟩,⟨(R u101 Z1892 101),Z6523,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2863,Z7834,Z2863,Z2863⟩,(R (R (R Z4022 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨Z471,Z4534,Z471,Z471⟩,⟨(R u27 Z1367 27),(R Z5505 u22 22),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2259 108),Z7116,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z656,(R (R Z4787 u8 8) u72 72),Z656,Z656⟩,⟨Z1512,Z6102,Z1512,Z1512⟩,⟨(R (R Z2429 u103 103) u112 112),Z7284,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,Z3247⟩,⟨⟨(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R Z4880 u8 8) u72 72),(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,⟨Z1647,Z6264,Z1647,Z1647⟩,⟨(R u101 Z2734 101),Z7681,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3589⟩,⟨⟨Z1157,Z5184,Z1157,Z1157⟩,⟨(R u37 Z1972 37),Z6560,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2879,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4147,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1180,Z5191,Z1180,Z1180⟩,⟨Z2019,Z6566,Z2019,Z2019⟩,Z2894⟩,⟨⟨(R (R Z484 u2 2) u138 138),Z4550,(R (R Z484 u2 2) u138 138),(R (R Z484 u2 2) u138 138)⟩,⟨(R u91 Z1379 91),Z5583,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u108 Z2270 108) u112 112),Z7123,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,(R u108 Z3090 108)⟩,⟨⟨Z668,(R (R Z4793 u8 8) u72 72),Z668,Z668⟩,⟨(R (R Z1524 u22 22) u158 158),Z6125,(R (R Z1524 u22 22) u158 158),(R (R Z1524 u22 22) u158 158)⟩,⟨Z2438,Z7332,Z2438,Z2438⟩,Z3259⟩,⟨⟨(R u82 Z910 82),(R (R (R Z4886 u8 8) u72 72) u112 112),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u80 Z1652 80),Z6276,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u182 182),Z7691,(R (R (R Z2776 u22 22) u38 38) u182 182),(R (R (R Z2776 u22 22) u38 38) u182 182)⟩,Z3615⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4254 u22 22),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1210,Z5376,Z1210,Z1210⟩,⟨(R u121 Z2100 121),Z6627,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2929 57)⟩,⟨⟨Z511,(R Z4662 u112 112),Z511,Z511⟩,⟨(R u27 Z1396 27),(R Z5732 u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2307 101),Z7160,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u80 Z700 80),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1546,Z6159,Z1546,Z1546⟩,⟨Z2573,Z7356,Z2573,Z2573⟩,Z3276⟩,⟨⟨(R u82 Z930 82),(R Z5038 u112 112),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R Z1761 u97 97),Z6469,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2798,Z7731,Z2798,Z2798⟩,Z3840⟩⟩,⟨⟨⟨(R (R (R u4 (R Z163 u2 2) 4) u8 8) u132 132),(R Z4358 u22 22),(R (R (R u4 (R Z163 u2 2) 4) u8 8) u132 132),(R (R (R u4 (R Z163 u2 2) 4) u8 8) u132 132)⟩,⟨(R Z1250 u72 72),(R Z5431 u22 22),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2152,Z6686,Z2152,Z2152⟩,Z2946⟩,⟨⟨Z560,(R (R Z4751 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1428 91),Z5776,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2353 u38 38) u174 174),Z7228,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,Z3187⟩,⟨⟨Z744,(R (R Z4839 u8 8) u72 72),Z744,Z744⟩,⟨(R u91 Z1580 91),Z6196,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2652 52),Z7391,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3308⟩,⟨⟨(R u91 Z982 91),(R Z5098 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u99 Z1845 99),Z6494,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2843,Z7768,Z2843,Z2843⟩,(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4474,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1331 u18 18),(R (R Z5489 u22 22) u112 112),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 (R u99 Z2201 99) 108),Z7058,(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z639 u5 5) u141 141),(R (R (R Z4769 u8 8) u22 22) u72 72),(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨(R Z1495 u85 85),Z5863,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2389,Z7255,Z2389,Z2389⟩,Z3206⟩,⟨⟨Z770,(R (R Z4860 u8 8) u72 72),Z770,Z770⟩,⟨(R Z1629 u16 16),Z6245,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R u52 Z2668 52) u180 180),Z7661,(R (R u52 Z2668 52) u180 180),(R (R u52 Z2668 52) u180 180)⟩,Z3462⟩,⟨⟨(R u82 Z1134 82),Z5154,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u103 103),Z6532,(R (R u101 (R Z1904 u97 97) 101) u103 103),(R (R u101 (R Z1904 u97 97) 101) u103 103)⟩,⟨Z2868,Z7842,Z2868,Z2868⟩,(R (R Z4046 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),Z4186,(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,⟨Z1184,(R Z5214 u22 22),Z1184,Z1184⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z6608,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,Z2901⟩,⟨⟨Z497,Z4570,Z497,Z497⟩,⟨(R u91 Z1383 91),(R Z5634 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R u108 Z2274 108) u112 112),Z7129,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3105⟩,⟨⟨(R u6 Z676 6),(R (R Z4797 u8 8) u72 72),(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1528,Z6131,Z1528,Z1528⟩,⟨(R (R Z2458 u16 16) u44 44),Z7338,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3264⟩,⟨⟨(R u82 Z916 82),(R (R Z4890 u8 8) u72 72),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6286,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2781,Z7696,Z2781,Z2781⟩,Z3708⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4278,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u152 152),(R Z5401 u112 112),(R (R (R Z1225 u8 8) u22 22) u152 152),(R (R (R Z1225 u8 8) u22 22) u152 152)⟩,⟨(R Z2112 u97 97),Z6662,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u27 Z520 27),Z4702,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1400 27),(R Z5737 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2316 101),Z7165,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3166⟩,⟨⟨(R u80 Z709 80),(R (R (R Z4819 u8 8) u72 72) u112 112),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1550,Z6163,Z1550,Z1550⟩,⟨(R u82 Z2585 82),Z7361,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3280⟩,⟨⟨(R u82 Z934 82),Z5072,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u99 Z1800 99),Z6475,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2802,Z7745,Z2802,Z2802⟩,Z3860⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4394 u112 112),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1254,(R Z5443 u22 22),Z1254,Z1254⟩,⟨(R u108 Z2157 108),Z6704,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4756 u8 8) u72 72),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1447,Z5785,Z1447,Z1447⟩,⟨Z2365,Z7236,Z2365,Z2365⟩,Z3194⟩,⟨⟨(R u80 Z752 80),(R (R Z4846 u8 8) u72 72),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1590 91),Z6209,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2656 52),Z7635,(R u52 Z2656 52),(R u52 Z2656 52)⟩,(R Z3314 u112 112)⟩,⟨⟨(R u52 Z1007 52),Z5115,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u37 Z1879 37),Z6503,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2855 u103 103),Z7807,(R Z2855 u103 103),(R Z2855 u103 103)⟩,(R (R (R Z3991 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4502,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u82 Z1348 82),(R (R Z5493 u22 22) u112 112),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u99 Z2211 99),Z7066,(R u99 Z2211 99),(R u99 Z2211 99)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R Z644 u5 5) u141 141),(R (R (R Z4777 u8 8) u72 72) u112 112),(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨Z1500,Z5872,Z1500,Z1500⟩,⟨Z2401,Z7269,Z2401,Z2401⟩,Z3210⟩,⟨⟨(R u80 Z809 80),(R (R Z4866 u8 8) u72 72),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1635 80),Z6253,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u37 Z2703 37),Z7666,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3569⟩,⟨⟨Z1148,(R Z5174 u112 112),Z1148,Z1148⟩,⟨(R u101 Z1936 101),Z6540,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u52 Z2872 52),Z7852,(R u52 Z2872 52),(R u52 Z2872 52)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4214,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1196 u85 85),(R Z5294 u112 112),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2059 u72 72) u103 103) u112 112),Z6618,(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R (R Z2059 u72 72) u103 103) u112 112)⟩,(R Z2908 u116 116)⟩,⟨⟨Z502,(R Z4622 u112 112),Z502,Z502⟩,⟨(R u91 Z1388 91),Z5677,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2281 37),Z7135,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u6 Z680 6),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1537,Z6139,Z1537,Z1537⟩,⟨(R u121 Z2516 121),Z7343,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3268⟩,⟨⟨(R u82 Z922 82),(R (R Z4895 u8 8) u72 72),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R (R (R Z1734 u2 2) u38 38) u162 162),Z6450,(R (R (R Z1734 u2 2) u38 38) u162 162),(R (R (R Z1734 u2 2) u38 38) u162 162)⟩,⟨Z2790,Z7710,Z2790,Z2790⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4322 u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1234,Z5405,Z1234,Z1234⟩,⟨Z2135,Z6670,Z2135,Z2135⟩,(R u121 Z2938 121)⟩,⟨⟨(R u91 Z541 91),Z4726,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1404 27),Z5750,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2325,Z7172,Z2325,Z2325⟩,Z3175⟩,⟨⟨(R Z722 u70 70),(R (R Z4827 u8 8) u72 72),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u27 Z1558 27),Z6168,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2594,Z7375,Z2594,Z2594⟩,Z3284⟩,⟨⟨(R u91 Z964 91),Z5083,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6484,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨Z2810,Z7756,Z2810,Z2810⟩,Z3874⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),Z4438,(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5460 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2161,Z7041,Z2161,Z2161⟩,(R u57 Z2954 57)⟩,⟨⟨(R u80 Z603 80),(R (R (R Z4761 u8 8) u72 72) u112 112),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1463,(R Z5848 u112 112),Z1463,Z1463⟩,⟨(R Z2377 u112 112),Z7242,(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3198⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4852 u8 8) u72 72) u112 112),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1597 91),Z6223,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2660 52),Z7641,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3337⟩,⟨⟨(R u82 Z1026 82),Z5127,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u37 Z1885 37),Z6513,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 Z2860 52),Z7815,(R u52 Z2860 52),(R u52 Z2860 52)⟩,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z4526 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 Z1353 82),(R Z5502 u22 22),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u108 Z2253 108),Z7112,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z650,(R (R (R Z4784 u8 8) u22 22) u72 72),Z650,Z650⟩,⟨Z1506,Z5922,Z1506,Z1506⟩,⟨Z2420,Z7280,Z2420,Z2420⟩,Z3239⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R (R Z4874 u8 8) u72 72),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1643,Z6261,Z1643,Z1643⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7677,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3575⟩,⟨⟨Z1154,Z5179,Z1154,Z1154⟩,⟨(R u37 Z1960 37),Z6557,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u52 Z2876 52),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4239,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1200 u85 85),Z5348,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2067 57),Z6623,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2915 57)⟩,⟨⟨Z507,Z4646,Z507,Z507⟩,⟨(R u91 Z1392 91),(R Z5710 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2291 37),Z7149,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z690,(R (R (R Z4805 u8 8) u22 22) u72 72),Z690,Z690⟩,⟨Z1541,Z6149,Z1541,Z1541⟩,⟨Z2541,Z7350,Z2541,Z2541⟩,Z3272⟩,⟨⟨(R u82 Z926 82),(R (R Z4901 u8 8) u72 72),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1755,Z6456,Z1755,Z1755⟩,⟨Z2794,Z7722,Z2794,Z2794⟩,Z3763⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4342 u22 22) u112 112),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1242,Z5415,Z1242,Z1242⟩,⟨(R u108 Z2145 108),Z6679,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4741 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1424 91),(R Z5768 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2345,Z7182,Z2345,Z2345⟩,Z3181⟩,⟨⟨Z738,(R (R Z4835 u8 8) u72 72),Z738,Z738⟩,⟨(R u27 Z1565 27),Z6189,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2648 52),Z7386,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3297⟩,⟨⟨(R u91 Z973 91),(R Z5090 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u52 Z1830 52),Z6489,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2834,Z7761,Z2834,Z2834⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z4454,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5469 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2193 u44 44),Z7047,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2974 121)⟩,⟨⟨Z618,(R (R Z4765 u8 8) u72 72),Z618,Z618⟩,⟨Z1477,Z5853,Z1477,Z1477⟩,⟨(R Z2381 u112 112),Z7249,(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3202⟩,⟨⟨Z761,(R (R Z4856 u8 8) u72 72),Z761,Z761⟩,⟨Z1608,Z6228,Z1608,Z1608⟩,⟨(R u52 Z2664 52),Z7647,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3432⟩,⟨⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u149 149),Z5145,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u149 149)⟩,⟨(R u101 Z1893 101),Z6524,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u52 Z2864 52),Z7835,(R u52 Z2864 52),(R u52 Z2864 52)⟩,(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨Z472,Z4538,Z472,Z472⟩,⟨(R u27 Z1369 27),(R Z5506 u22 22),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2263 108),Z7117,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z657,(R (R Z4788 u8 8) u72 72),Z657,Z657⟩,⟨Z1513,Z6105,Z1513,Z1513⟩,⟨(R (R Z2430 u103 103) u112 112),Z7285,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,Z3251⟩,⟨⟨Z830,(R (R Z4882 u8 8) u72 72),Z830,Z830⟩,⟨(R u80 Z1648 80),Z6269,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u101 Z2738 101),Z7685,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3591⟩,⟨⟨Z1158,Z5187,Z1158,Z1158⟩,⟨(R u37 Z1973 37),Z6561,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2887,(R Z4130 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4162 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1181,Z5192,Z1181,Z1181⟩,⟨(R (R Z2032 u38 38) u168 168),Z6568,(R (R Z2032 u38 38) u168 168),(R (R Z2032 u38 38) u168 168)⟩,Z2895⟩,⟨⟨Z488,Z4554,Z488,Z488⟩,⟨(R u91 Z1380 91),Z5594,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R u108 Z2271 108) u112 112),Z7125,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,(R u108 Z3094 108)⟩,⟨⟨Z669,(R (R Z4794 u8 8) u72 72),Z669,Z669⟩,⟨(R (R Z1525 u22 22) u158 158),Z6126,(R (R Z1525 u22 22) u158 158),(R (R Z1525 u22 22) u158 158)⟩,⟨Z2443,Z7333,Z2443,Z2443⟩,Z3260⟩,⟨⟨(R u82 Z911 82),(R (R (R Z4887 u8 8) u72 72) u112 112),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1654,Z6282,Z1654,Z1654⟩,⟨(R (R (R Z2777 u22 22) u38 38) u182 182),Z7692,(R (R (R Z2777 u22 22) u38 38) u182 182),(R (R (R Z2777 u22 22) u38 38) u182 182)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4262,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1219,Z5377,Z1219,Z1219⟩,⟨(R u121 Z2102 121),Z6628,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2930 121)⟩,⟨⟨Z512,(R Z4666 u112 112),Z512,Z512⟩,⟨(R u27 Z1397 27),(R Z5734 u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2310 101),Z7161,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u80 Z701 80),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1547,Z6160,Z1547,Z1547⟩,⟨(R u82 Z2574 82),Z7357,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3277⟩,⟨⟨(R u82 Z931 82),(R Z5058 u22 22),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R Z1762 u97 97),Z6470,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2799,Z7732,Z2799,Z2799⟩,Z3841⟩⟩,⟨⟨⟨(R (R (R u4 (R Z164 u2 2) 4) u8 8) u132 132),(R Z4362 u22 22),(R (R (R u4 (R Z164 u2 2) 4) u8 8) u132 132),(R (R (R u4 (R Z164 u2 2) 4) u8 8) u132 132)⟩,⟨(R Z1251 u72 72),(R Z5432 u22 22),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2154 108),Z6688,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z565,(R (R Z4752 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1429 91),Z5779,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2354 u38 38) u174 174),Z7230,(R (R Z2354 u38 38) u174 174),(R (R Z2354 u38 38) u174 174)⟩,Z3188⟩,⟨⟨(R Z747 u16 16),(R (R Z4841 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1584 91),Z6201,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2653 52),Z7395,(R u52 Z2653 52),(R u52 Z2653 52)⟩,(R Z3311 u112 112)⟩,⟨⟨Z985,(R Z5099 u22 22),Z985,Z985⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6496,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2845,Z7803,Z2845,Z2845⟩,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4478,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u82 Z1344 82),(R (R Z5490 u22 22) u112 112),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2203 108),Z7060,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z640 u5 5) u141 141),(R (R Z4772 u8 8) u72 72),(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨Z1496,Z5869,Z1496,Z1496⟩,⟨Z2391,Z7256,Z2391,Z2391⟩,Z3207⟩,⟨⟨Z776,(R (R (R Z4861 u8 8) u72 72) u112 112),Z776,Z776⟩,⟨(R Z1630 u16 16),Z6249,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R u52 Z2669 52) u180 180),Z7662,(R (R u52 Z2669 52) u180 180),(R (R u52 Z2669 52) u180 180)⟩,Z3463⟩,⟨⟨Z1136,Z5163,Z1136,Z1136⟩,⟨(R u101 Z1932 101),Z6537,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2869,Z7846,Z2869,Z2869⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4190,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1193,(R (R Z5215 u22 22) u112 112),Z1193,Z1193⟩,⟨(R (R (R Z2037 u8 8) u38 38) u168 168),Z6610,(R (R (R Z2037 u8 8) u38 38) u168 168),(R (R (R Z2037 u8 8) u38 38) u168 168)⟩,Z2905⟩,⟨⟨Z498,Z4574,Z498,Z498⟩,⟨(R u91 Z1384 91),Z5659,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u108 Z2275 108) u112 112),Z7131,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,(R u57 Z3106 57)⟩,⟨⟨Z677,(R (R Z4798 u8 8) u72 72),Z677,Z677⟩,⟨Z1529,Z6132,Z1529,Z1529⟩,⟨(R (R Z2460 u16 16) u44 44),Z7340,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3265⟩,⟨⟨(R u82 Z918 82),(R (R Z4891 u8 8) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1712,Z6289,Z1712,Z1712⟩,⟨Z2783,Z7706,Z2783,Z2783⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4286 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u152 152),(R Z5402 u112 112),(R (R (R Z1227 u8 8) u22 22) u152 152),(R (R (R Z1227 u8 8) u22 22) u152 152)⟩,⟨Z2117,Z6663,Z2117,Z2117⟩,(R u121 Z2934 121)⟩,⟨⟨(R u27 Z522 27),Z4710,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1401 27),Z5747,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2317 101),Z7166,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3172⟩,⟨⟨(R u80 Z710 80),(R (R Z4822 u8 8) u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1551,Z6164,Z1551,Z1551⟩,⟨(R u82 Z2586 82),Z7371,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3281⟩,⟨⟨(R u82 Z935 82),(R Z5073 u22 22),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u99 Z1801 99),Z6481,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2803,Z7746,Z2803,Z2803⟩,Z3861⟩⟩,⟨⟨⟨Z300,Z4422,Z300,Z300⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5450 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2158 108),Z6706,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u80 Z592 80),(R (R Z4757 u8 8) u72 72),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u21 Z1455 21),(R Z5798 u112 112),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2374,Z7237,Z2374,Z2374⟩,Z3195⟩,⟨⟨(R u80 Z753 80),(R (R Z4847 u8 8) u72 72),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1591 91),Z6214,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2657 52),Z7637,(R u52 Z2657 52),(R u52 Z2657 52)⟩,(R Z3315 u112 112)⟩,⟨⟨(R u52 (R u4 Z1008 4) 52),Z5116,(R u52 (R u4 Z1008 4) 52),(R u52 (R u4 Z1008 4) 52)⟩,⟨(R u37 Z1880 37),Z6504,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2856 u103 103),Z7809,(R Z2856 u103 103),(R Z2856 u103 103)⟩,(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4510,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u82 Z1350 82),(R Z5494 u22 22),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u99 Z2214 99),Z7107,(R u99 Z2214 99),(R u99 Z2214 99)⟩,Z2998⟩,⟨⟨Z645,(R (R Z4781 u8 8) u72 72),Z645,Z645⟩,⟨Z1501,Z5882,Z1501,Z1501⟩,⟨(R Z2403 u175 175),Z7270,(R Z2403 u175 175),(R Z2403 u175 175)⟩,Z3211⟩,⟨⟨(R u80 Z815 80),(R (R Z4867 u8 8) u72 72),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u80 Z1640 80),Z6254,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7673,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3570⟩,⟨⟨(R u21 Z1149 21),(R Z5175 u112 112),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1937 101),Z6546,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2873,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4226 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1197 u85 85),(R Z5319 u22 22),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2060 u72 72) u103 103),Z6619,(R (R Z2060 u72 72) u103 103),(R (R Z2060 u72 72) u103 103)⟩,Z2909⟩,⟨⟨Z503,Z4630,Z503,Z503⟩,⟨(R u91 Z1389 91),(R Z5689 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2285 37),Z7136,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z681,(R (R (R Z4802 u8 8) u22 22) u72 72),Z681,Z681⟩,⟨Z1538,Z6140,Z1538,Z1538⟩,⟨(R u121 Z2525 121),Z7345,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3269⟩,⟨⟨(R u82 Z923 82),(R (R Z4898 u8 8) u72 72),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R (R (R Z1735 u2 2) u38 38) u162 162),Z6451,(R (R (R Z1735 u2 2) u38 38) u162 162),(R (R (R Z1735 u2 2) u38 38) u162 162)⟩,⟨Z2791,Z7711,Z2791,Z2791⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4326 u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1236,Z5408,Z1236,Z1236⟩,⟨Z2137,Z6672,Z2137,Z2137⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z544 91),Z4730,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),Z5751,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2329,Z7177,Z2329,Z2329⟩,Z3178⟩,⟨⟨Z724,(R (R Z4828 u8 8) u72 72),Z724,Z724⟩,⟨(R u27 Z1559 27),Z6169,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u99 Z2632 99),Z7376,(R u99 Z2632 99),(R u99 Z2632 99)⟩,(R Z3285 u192 192)⟩,⟨⟨(R u91 Z967 91),Z5084,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6486,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R Z2827 u183 183),Z7757,(R Z2827 u183 183),(R Z2827 u183 183)⟩,Z3875⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R Z4442 u112 112),(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5461 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2162,Z7042,Z2162,Z2162⟩,(R u57 Z2955 57)⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R (R Z4762 u8 8) u72 72),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u21 Z1467 21),(R Z5849 u112 112),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2378 u112 112),Z7245,(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3199⟩,⟨⟨(R u80 Z758 80),(R (R Z4853 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1598 91),Z6224,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2661 52),Z7642,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3339⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z5136,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),Z6521,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,⟨Z2861,Z7816,Z2861,Z2861⟩,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨Z455,(R Z4527 u112 112),Z455,Z455⟩,⟨Z1356,(R Z5503 u22 22),Z1356,Z1356⟩,⟨(R u108 Z2257 108),Z7113,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z651,(R (R Z4785 u8 8) u72 72),Z651,Z651⟩,⟨Z1507,Z5923,Z1507,Z1507⟩,⟨Z2424,Z7281,Z2424,Z2424⟩,Z3245⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R (R Z4876 u8 8) u72 72) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u80 Z1644 80),Z6262,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u101 Z2729 101),Z7679,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3578⟩,⟨⟨Z1155,Z5180,Z1155,Z1155⟩,⟨(R u37 Z1961 37),Z6558,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u52 Z2877 52),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4242,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1201,Z5354,Z1201,Z1201⟩,⟨(R u57 Z2074 57),Z6624,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u57 Z2918 57)⟩,⟨⟨Z508,(R Z4650 u112 112),Z508,Z508⟩,⟨(R u91 Z1393 91),Z5713,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2294 37),Z7150,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u6 Z691 6),(R (R (R (R Z4806 u8 8) u22 22) u72 72) u112 112),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1542,Z6150,Z1542,Z1542⟩,⟨(R u52 Z2544 52),Z7351,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3273⟩,⟨⟨(R u82 Z927 82),(R (R Z4902 u8 8) u72 72),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1756,Z6461,Z1756,Z1756⟩,⟨Z2795,Z7724,Z2795,Z2795⟩,Z3764⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4343 u22 22) u112 112),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1245,Z5416,Z1245,Z1245⟩,⟨(R u108 Z2147 108),Z6680,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4744 u8 8) u72 72) u112 112),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1425 91),(R Z5770 u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2348,Z7186,Z2348,Z2348⟩,Z3182⟩,⟨⟨Z739,(R (R Z4836 u8 8) u72 72),Z739,Z739⟩,⟨(R u27 Z1566 27),Z6193,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2649 52),Z7387,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3299⟩,⟨⟨(R u91 Z977 91),(R Z5091 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u4 Z1831 4),Z6490,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2837,Z7762,Z2837,Z2837⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u103 103),Z4458,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1307,(R Z5471 u22 22),Z1307,Z1307⟩,⟨(R (R Z2195 u35 35) u44 44),Z7048,(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,(R u121 Z2975 121)⟩,⟨⟨Z621,(R (R Z4766 u8 8) u72 72),Z621,Z621⟩,⟨Z1483,Z5854,Z1483,Z1483⟩,⟨Z2382,Z7251,Z2382,Z2382⟩,Z3203⟩,⟨⟨Z764,(R (R Z4857 u8 8) u72 72),Z764,Z764⟩,⟨Z1617,Z6229,Z1617,Z1617⟩,⟨(R u52 Z2665 52),Z7649,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3433⟩,⟨⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149),Z5146,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149)⟩,⟨(R u101 Z1901 101),Z6525,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2865 52),Z7836,(R u52 Z2865 52),(R u52 Z2865 52)⟩,(R (R Z4034 u8 8) u72 72)⟩⟩,⟨⟨⟨Z475,Z4539,Z475,Z475⟩,⟨(R u27 Z1372 27),(R Z5507 u22 22),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2264 108),Z7118,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z660,(R (R Z4789 u8 8) u72 72),Z660,Z660⟩,⟨Z1519,Z6106,Z1519,Z1519⟩,⟨(R (R Z2432 u103 103) u112 112),Z7286,(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,Z3252⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z4883 u8 8) u72 72) u112 112),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u80 Z1649 80),Z6270,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u101 Z2740 101),Z7686,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3595⟩,⟨⟨(R u21 Z1160 21),Z5188,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1974 37),Z6562,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2888,(R Z4131 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31707 ok31707)
