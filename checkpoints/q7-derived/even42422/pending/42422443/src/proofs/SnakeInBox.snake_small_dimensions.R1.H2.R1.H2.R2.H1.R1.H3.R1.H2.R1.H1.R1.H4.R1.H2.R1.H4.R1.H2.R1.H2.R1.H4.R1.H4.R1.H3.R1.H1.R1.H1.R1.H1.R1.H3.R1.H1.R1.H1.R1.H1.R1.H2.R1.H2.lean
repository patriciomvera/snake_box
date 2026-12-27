import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s24414 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963877533110681628) (lf 57349) (lf 57349)) (node (lf 103915460010125) (lf 1117002670294368300) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839151175) (lf 108864268189756) (lf 5839151175) (lf 5839151175)) (lf 16174948529)) (node (node (lf 221195) (lf 125357748936804) (lf 221195) (lf 221195)) (node (lf 1564823) (lf 9150666047623862812768) (lf 1564823) (lf 1564823)) (node (lf 1135028616763703452) (lf 90170691190816) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2089087)) (node (node (lf 51131384569883) (lf 94569274638376) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905971885) (lf 8707745983091911983112) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 120958896275516) (lf 1876069) (lf 1876069)) (lf 3522857)) (node (node (lf 11208532131) (lf 138555109113976) (lf 11208532131) (lf 11208532131)) (node (lf 963880284776317062) (lf 8707745985290935238668) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941613) (lf 8781641085360360095824) (lf 1941613) (lf 1941613)) (lf 3457381))) (node (node (node (lf 1335443) (lf 109964250382376) (lf 1335443) (lf 1335443)) (node (lf 16040583343) (lf 9297996781644673400884) (lf 16040583343) (lf 16040583343)) (node (lf 8120967253) (lf 130855172161606) (lf 8120967253) (lf 8120967253)) (lf 7852564565)) (node (node (lf 1234031379621265427) (lf 1117015865977405536) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 16711622837) (lf 8707493781512778776584) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 8191237162221244547104) (lf 123710025162911) (lf 123710025162911)) (lf 8523817057)) (node (node (lf 121508719730829) (lf 136350985551916) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575599) (lf 107761535320076) (lf 12953575599) (lf 12953575599)) (node (lf 130307497435301) (lf 122060555403356) (lf 130307497435301) (lf 130307497435301)) (lf 3473719)) (node (node (lf 8412526040113556504708) (lf 9298023787849274884120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876635) (lf 96767358402586) (lf 876635) (lf 876635)) (lf 139104127590573) (lf 3482023))) (node (node (node (lf 13221798021) (lf 1144021519279570988) (lf 13221798021) (lf 13221798021)) (node (lf 11216124835161333661736) (lf 8855392024062220468288) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16846135515) (lf 8781370839695903424538) (lf 16846135515) (lf 16846135515)) (lf 2056315)) (node (node (lf 7895918115861830975622) (lf 1144050657881211000) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026781) (lf 6493947543058389352456) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338129) (lf 114360215797796) (lf 6510338129) (lf 6510338129)) (lf 14167666970339222224960)) (node (node (lf 12819095707) (lf 117660629778496) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421857) (lf 87970325725196) (lf 106115691421857) (lf 106115691421857)) (node (lf 16711999717) (lf 8781641067768174051376) (lf 16711999717) (lf 16711999717)) (lf 3211591)) (node (node (lf 10920724715757726105608) (lf 8855464059666025971736) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1513271053890756686) (lf 120957017227296) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 140203907735787) (lf 13087522846))) (node (node (node (lf 13356032135) (lf 1135014320964337722) (lf 13356032135) (lf 13356032135)) (node (lf 11363716799950966136868) (lf 1135039060915486832) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12839366271999406669852) (lf 8117414153830718210074) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8389501021)) (node (node (lf 85232590957989897477251082) (lf 139648178307096) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 95509714830349899919622172) (lf 108860778528776) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025212113) (lf 8781587017975575740452) (lf 123710025212113) (lf 123710025212113)) (lf 3326221)) (node (node (lf 106113677910173) (lf 136353669906516) (lf 106113677910173) (lf 106113677910173)) (node (lf 1728707) (lf 108861046964236) (lf 1728707) (lf 1728707)) (node (lf 16711753897) (lf 8781541999571487998020) (lf 16711753897) (lf 16711753897)) (lf 3227993)) (node (node (lf 33538393350181) (lf 7895981169550786134046) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134419) (lf 1605700) (lf 14430134419) (lf 14430134419)) (lf 7584211025) (lf 16913031292)))) (node (node (node (node (lf 155655) (lf 1135014318951071772) (lf 155655) (lf 155655)) (node (lf 846773498580074636) (lf 8855446056262632734764) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609976533143) (lf 129754989428796) (lf 122609976533143) (lf 122609976533143)) (lf 2056437)) (node (node (lf 1206988891270258698) (lf 138551888470140) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 4362543157) (lf 9372063005305799114848) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701911) (lf 107762877497376) (lf 69825498701911) (lf 69825498701911)) (lf 140204578824415)) (node (node (lf 51131384569869) (lf 131952670539816) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808194401697948) (lf 8781541966586139164680) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134604257418382426148) (lf 108864805060676) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3211569)) (node (node (lf 29140078370853) (lf 900814493674995736) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514274869385) (lf 8707754992490189996044) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314408036) (lf 8781713149551467921500) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539303))) (node (node (node (lf 1089541) (lf 1135014319756378152) (lf 1089541) (lf 1089541)) (node (lf 35737416622125) (lf 9371954894725486215220) (lf 35737416622125) (lf 35737416622125)) (node (lf 1549304248956272724) (lf 130855843250256) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 16712114405)) (node (node (lf 1237015) (lf 1080989267981631588) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 1114120) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612319) (lf 8191291205416773091360) (lf 140202699612319) (lf 140202699612319)) (lf 8523620417)) (node (node (lf 8117414157133615939724) (lf 131953073193006) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 122055186694156) (lf 12819325087) (lf 12819325087)) (node (lf 61029808365639) (lf 130856782774366) (lf 61029808365639) (lf 61029808365639)) (lf 3277117)) (node (node (lf 6912548903) (lf 8265096191712208519192) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 114359544709146) (lf 1925339) (lf 1925339)) (lf 1135037413930598572) (lf 3539315))) (node (node (node (lf 2617319431) (lf 1135014320159031342) (lf 2617319431) (lf 2617319431)) (node (lf 106114751783081) (lf 9150593972437638709312) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070875) (lf 8191093043734633545754) (lf 14967070875) (lf 14967070875)) (lf 17114833147)) (node (node (lf 2214797321) (lf 94568200896536) (lf 2214797321) (lf 2214797321)) (node (lf 68723570860085) (lf 90169080578056) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332689952801) (lf 130852890460196) (lf 53332689952801) (lf 53332689952801)) (lf 3383707)) (node (node (lf 8191210140627843104918) (lf 138551351017536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288670369) (lf 8117288045344570212364) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175128745) (lf 7305793462074738245692) (lf 16175128745) (lf 16175128745)) (lf 3162443)) (node (node (lf 11342766217) (lf 9372062965723380514840) (lf 11342766217) (lf 11342766217)) (node (lf 131956429430984) (lf 1343524) (lf 131956429430984) (lf 131956429430984)) (lf 140203907735727) (lf 13087752250))) (node (node (node (lf 1188972292462395396) (lf 963877535526600768) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 134702591025317) (lf 1144052857240010876) (lf 134702591025317) (lf 134702591025317)) (node (lf 139103322218715) (lf 8191237158922709663770) (lf 139103322218715) (lf 139103322218715)) (lf 114852565098911132447113276)) (node (node (lf 102814874558611) (lf 105563585773596) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115557187741) (lf 7305703361494888349704) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709958095056) (lf 8707863092075386617892) (lf 123709958095056) (lf 123709958095056)) (lf 3490077)) (node (node (lf 123708011454623) (lf 131955757547606) (lf 123708011454623) (lf 123708011454623)) (node (lf 1459212463387459588) (lf 129751768203276) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1117024664419893416) (lf 8707863109667572662340) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3244381)) (node (node (lf 59927477755949) (lf 6862999537914772619308) (lf 59927477755949) (lf 59927477755949)) (node (lf 5704933445) (lf 1818718) (lf 5704933445) (lf 5704933445)) (lf 7584194609) (lf 878307490654584856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109964250300446) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763625100) (lf 9150666019036560490540) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 122060220711062) (lf 120959433146436) (lf 122060220711062) (lf 122060220711062)) (lf 2056403)) (node (node (lf 11543879812) (lf 1117009268907638868) (lf 11543879812) (lf 11543879812)) (node (lf 4362543145) (lf 9372081028500401651824) (lf 4362543145) (lf 4362543145)) (node (lf 69825364418591) (lf 130852622024736) (lf 69825364418591) (lf 69825364418591)) (lf 140204511576254)) (node (node (lf 103914654638235) (lf 95669054717996) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362592315) (lf 8781650052977196253192) (lf 4362592315) (lf 4362592315)) (node (lf 15369789637) (lf 129755526299716) (lf 15369789637) (lf 15369789637)) (lf 3391797)) (node (node (lf 88255274378863047984037892) (lf 8855247886883911794712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399365) (lf 8191345237617185357836) (lf 14027399365) (lf 14027399365)) (lf 13429788193594314358828) (lf 3260781))) (node (node (node (lf 2483134469) (lf 878304193461829676) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446959) (lf 9298023806540972556346) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794139) (lf 129757271130206) (lf 1794139) (lf 1794139)) (lf 16980549845)) (node (node (lf 10268893331) (lf 1080990367493259366) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751533025091610) (lf 114358336749576) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1144037465621479582) (lf 8781641058972081029152) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 8389533793)) (node (node (lf 52229017165851) (lf 138550545711156) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325151) (lf 84671790792716) (lf 17114325151) (lf 17114325151)) (node (lf 16040911075) (lf 8781532981377116962864) (lf 16040911075) (lf 16040911075)) (lf 3547567)) (node (node (lf 11745419427) (lf 8265105198911463276568) (lf 11745419427) (lf 11745419427)) (node (lf 7449747535) (lf 130852219371546) (lf 7449747535) (lf 7449747535)) (lf 69826572574827) (lf 3219847))) (node (node (node (lf 1122439) (lf 1026927929504596020) (lf 1122439) (lf 1122439)) (node (lf 132504104607913) (lf 9298239982621621616704) (lf 132504104607913) (lf 132504104607913)) (node (lf 1810525) (lf 122056126218266) (lf 1810525) (lf 1810525)) (lf 17114816747)) (node (node (lf 101165808427158) (lf 13423018008) (lf 101165808427158) (lf 101165808427158)) (node (lf 35738221977645) (lf 7305649318299359805448) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321697) (lf 8781496945983028166692) (lf 6510321697) (lf 6510321697)) (lf 3260681)) (node (node (lf 35736342732825) (lf 15034024032) (lf 35736342732825) (lf 35736342732825)) (node (lf 869299194305052832) (lf 7231862344203410636812) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16175112393) (lf 8191246184813662093372) (lf 16175112393) (lf 16175112393)) (lf 3178833)) (node (node (lf 101716168319113) (lf 8855446047466539712540) (lf 101716168319113) (lf 101716168319113)) (node (lf 131956429430984) (lf 108862657576996) (lf 131956429430984) (lf 131956429430984)) (lf 1080995317913796782) (lf 14228676692))) (node (node (node (lf 110511187370117) (lf 1080971125838446656) (lf 110511187370117) (lf 110511187370117)) (node (lf 134153036562613) (lf 9371954912317672259668) (lf 134153036562613) (lf 134153036562613)) (node (lf 139103053766813) (lf 8117504225823265783834) (lf 139103053766813) (lf 139103053766813)) (lf 139104664527037)) (node (node (lf 981886983818403986) (lf 131951865233436) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100906021021) (lf 8781442887394336833544) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709957996704) (lf 108863462883376) (lf 123709957996704) (lf 123709957996704)) (lf 3277089)) (node (node (lf 123708011454617) (lf 131956428636256) (lf 123708011454617) (lf 123708011454617)) (node (lf 954873085387358340) (lf 8707655913298387664908) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449960547) (lf 8781587036667273412678) (lf 7449960547) (lf 7449960547)) (lf 3162463)) (node (node (lf 59927477723149) (lf 9297996777246626889772) (lf 59927477723149) (lf 59927477723149)) (node (lf 134705007206597) (lf 107763951239216) (lf 134705007206597) (lf 134705007206597)) (lf 132507192107217) (lf 1116999920173121560)))) (node (node (node (node (lf 1597573) (lf 1144021518340046878) (lf 1597573) (lf 1597573)) (node (lf 11879702695) (lf 9372080991117006307372) (lf 11879702695) (lf 11879702695)) (node (lf 5839167513) (lf 114362497499206) (lf 5839167513) (lf 5839167513)) (lf 8389599349)) (node (node (lf 1425542) (lf 1117010368419266646) (lf 1425542) (lf 1425542)) (node (lf 8120639513) (lf 7231754255613330292744) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424395685918) (lf 8707709967489032486944) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 8523849841)) (node (node (lf 121508719730843) (lf 13423181868) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228341791) (lf 90169349013516) (lf 4228341791) (lf 4228341791)) (node (lf 15906676933) (lf 130855172161606) (lf 15906676933) (lf 15906676933)) (lf 3522869)) (node (node (lf 6641602578041397330052) (lf 900825488791437336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 936859236700815496) (lf 8781713105571002810380) (lf 936859236700815496) (lf 936859236700815496)) (lf 130307900350637) (lf 3260783))) (node (node (node (lf 11074084997) (lf 1008913530458210348) (lf 11074084997) (lf 11074084997)) (node (lf 11215908654132681343016) (lf 9372026955618059157562) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6376087579) (lf 6936696432321592819738) (lf 6376087579) (lf 6376087579)) (lf 16443416757)) (node (node (lf 10671546515) (lf 1117024662070427760) (lf 10671546515) (lf 10671546515)) (node (lf 137451705688218) (lf 130851011411976) (lf 137451705688218) (lf 137451705688218)) (node (lf 6510338141) (lf 96768029491236) (lf 6510338141) (lf 6510338141)) (lf 8121098305)) (node (node (lf 10805829783) (lf 131953878499386) (lf 10805829783) (lf 10805829783)) (node (lf 4362575921) (lf 8117261023746805940236) (lf 4362575921) (lf 4362575921)) (node (lf 15503777959) (lf 8781541988576371720240) (lf 15503777959) (lf 15503777959)) (lf 3260741)) (node (node (lf 8486285992611741450374) (lf 8855446045267516456984) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712209) (lf 103364830920736) (lf 1712209) (lf 1712209)) (lf 110621361578709332567834702) (lf 3211649))) (node (node (node (lf 1237127) (lf 1144021519816441908) (lf 1237127) (lf 1237127)) (node (lf 1080969475564880044) (lf 1144031966519083094) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332555767837) (lf 8117360110635189665818) (lf 53332555767837) (lf 53332555767837)) (lf 16846119099)) (node (node (lf 32437673631771) (lf 125354526933016) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311917) (lf 8781388844198808289288) (lf 68723839311917) (lf 68723839311917)) (node (lf 794705) (lf 8191246171619522560036) (lf 794705) (lf 794705)) (lf 3195149)) (node (node (lf 10625756967207516225564) (lf 17047289982) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 581699) (lf 8707601870102859120652) (lf 581699) (lf 581699)) (node (lf 15369576617) (lf 8781713131959281877052) (lf 15369576617) (lf 15369576617)) (lf 3293521)) (node (node (lf 11879653513) (lf 9150666010240467468316) (lf 11879653513) (lf 11879653513)) (node (lf 14430150867) (lf 129753378816036) (lf 14430150867) (lf 14430150867)) (lf 1974385) (lf 15302418532))) (node (node (node (lf 900812293645844612) (lf 116561655914580) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1564857) (lf 9150593984532266614870) (lf 1564857) (lf 1564857)) (node (lf 139103053717661) (lf 8707854079378573721626) (lf 139103053717661) (lf 139103053717661)) (lf 1139548161054572732)) (node (node (lf 33537319477275) (lf 92369580261406) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115557073053) (lf 7305793433487435923464) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504023779) (lf 129754184122416) (lf 15504023779) (lf 15504023779)) (lf 3309861)) (node (node (lf 1008911880453079196) (lf 131956697071716) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12027736550504854511682) (lf 8781496932788888633356) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846266603) (lf 8707863110767084290118) (lf 16846266603) (lf 16846266603)) (lf 3318163)) (node (node (lf 130304007577765) (lf 9150449846254446313516) (lf 130304007577765) (lf 130304007577765)) (node (lf 134154714497220) (lf 122057602613296) (lf 134154714497220) (lf 134154714497220)) (lf 132507191877809) (lf 878304192388087836))))) (node (node (node (node (node (lf 90117) (lf 1008913529384468508) (lf 90117) (lf 90117)) (node (lf 130304812884133) (lf 1144024268058640428) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376054855) (lf 114361826410556) (lf 6376054855) (lf 6376054855)) (lf 1085498367919390896)) (node (node (lf 1155085) (lf 126457260564582) (lf 1155085) (lf 1155085)) (node (lf 1368215) (lf 9298240000213807661152) (lf 1368215) (lf 1368215)) (node (lf 1135030266232471708) (lf 6936714450018637217824) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8523833455)) (node (node (lf 33537319477261) (lf 95668786282536) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100905971869) (lf 8781532959386884407304) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930162520133) (lf 122058407919676) (lf 59930162520133) (lf 59930162520133)) (lf 3391789)) (node (node (lf 15235063971) (lf 139654620758136) (lf 15235063971) (lf 15235063971)) (node (lf 1035937878814244998) (lf 8781532961585907662860) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68726792478821) (lf 8781650092559614853200) (lf 68726792478821) (lf 68726792478821)) (lf 3359079))) (node (node (node (lf 1597587) (lf 1026927928699289640) (lf 1597587) (lf 1597587)) (node (lf 1071961176731410598) (lf 8855301945472603127860) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6510256153) (lf 120960238452816) (lf 6510256153) (lf 6510256153)) (lf 7852564533)) (node (node (lf 10403111059) (lf 1135030264486920288) (lf 10403111059) (lf 10403111059)) (node (lf 12953526441) (lf 8781280757807751200776) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862815) (lf 8707745996286051516448) (lf 140202833862815) (lf 140202833862815)) (lf 8523817025)) (node (node (lf 846764701413228684) (lf 138550008840236) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953575583) (lf 108861046964236) (lf 12953575583) (lf 12953575583)) (node (lf 134705543946405) (lf 129757136912476) (lf 134705543946405) (lf 134705543946405)) (lf 3522871)) (node (node (lf 8412526040113757855876) (lf 9371810764144247308312) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12175328519692063621130) (lf 103364428267546) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1135039063399416036) (lf 3359091))) (node (node (node (lf 882795696314450053) (lf 878307492130979886) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 97318524526761) (lf 9298113881832055013440) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832853147) (lf 90170288537626) (lf 14832853147) (lf 14832853147)) (lf 8523849851)) (node (node (lf 1253401) (lf 1144052856904466556) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 7305604282303086018568) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 120957285662756) (lf 794719) (lf 794719)) (lf 3195139)) (node (node (lf 14966579355) (lf 123158187999296) (lf 14966579355) (lf 14966579355)) (node (lf 106115691323553) (lf 6936696424625011425292) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023753) (lf 8707863098672456384560) (lf 15504023753) (lf 15504023753)) (lf 3227975)) (node (node (lf 97318121824421) (lf 8855473066865280729112) (lf 97318121824421) (lf 97318121824421)) (node (lf 1513271053890756686) (lf 122056528871456) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 132507192090799) (lf 13087604776))) (node (node (node (lf 1122313) (lf 1144021520219095098) (lf 1122313) (lf 1122313)) (node (lf 1387172460931514421) (lf 1144046260170244208) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 12839492374438441861148) (lf 8781496940485470027802) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8389500989)) (node (node (lf 87421711769747) (lf 94568469331996) (lf 87421711769747) (lf 87421711769747)) (node (lf 95509714830349899516968988) (lf 120955406614536) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123710025212065) (lf 8191345250811324891172) (lf 123710025212065) (lf 123710025212065)) (lf 3358995)) (node (node (lf 123705863954589) (lf 138552693194836) (lf 123705863954589) (lf 123705863954589)) (node (lf 1859779) (lf 114358605185036) (lf 1859779) (lf 1859779)) (node (lf 1117024664420122792) (lf 8191345268403510935620) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3277145)) (node (node (lf 26941055082509) (lf 8264916051025648255006) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 1622086) (lf 14698569875) (lf 14698569875)) (lf 7584210993) (lf 17047249022)))) (node (node (node (node (lf 286727) (lf 1144021518205829148) (lf 286727) (lf 286727)) (node (lf 1062952877965025444) (lf 9150593961442522431532) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 122060220809414) (lf 130854501072956) (lf 122060220809414) (lf 122060220809414)) (lf 2007267)) (node (node (lf 9887652997285959254020) (lf 139651400097918) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3825639465) (lf 9372081019704308629600) (lf 3825639465) (lf 3825639465)) (node (lf 53332690001951) (lf 108862389141536) (lf 53332690001951) (lf 53332690001951)) (lf 140203773386943)) (node (node (lf 10478164998020239958042) (lf 136350717116456) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9298023808194401632412) (lf 8117504215927661133832) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13134568224772871192612) (lf 114362363281476) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3244337)) (node (node (lf 55528357437477) (lf 9297933715856727310360) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399367) (lf 8781541968785162420236) (lf 14027399367) (lf 14027399367)) (node (lf 13429734148749317144620) (lf 8781713150650979549278) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3178861))) (node (node (node (lf 872488965) (lf 1144021519011135528) (lf 872488965) (lf 872488965)) (node (lf 62125695688749) (lf 9298239976024551850036) (lf 62125695688749) (lf 62125695688749)) (node (lf 1549291054145634328) (lf 122060555403356) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16712114389)) (node (node (lf 2080579607) (lf 1117018065000661092) (lf 2080579607) (lf 2080579607)) (node (lf 16711622825) (lf 96766150443016) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579551) (lf 8781587015776552484896) (lf 140202699579551) (lf 140202699579551)) (lf 8389599345)) (node (node (lf 990895282651873420) (lf 102266661453876) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325179) (lf 129751768203276) (lf 17114325179) (lf 17114325179)) (node (lf 61029808136231) (lf 7231970450385677025328) (lf 61029808136231) (lf 61029808136231)) (lf 3350935)) (node (node (lf 6912598055) (lf 8855392002071987912728) (lf 6912598055) (lf 6912598055)) (node (lf 15705260226) (lf 120956614574106) (lf 15705260226) (lf 15705260226)) (lf 1135039063399366828) (lf 3252619))) (node (node (node (lf 4764803079) (lf 878307492533633076) (lf 4764803079) (lf 4764803079)) (node (lf 132504104607919) (lf 9298167925027583557696) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569883) (lf 108861986488346) (lf 14698569883) (lf 14698569883)) (lf 16980599019)) (node (node (lf 88520954929289) (lf 98966247473176) (lf 88520954929289) (lf 88520954929289)) (node (lf 33539064438813) (lf 6493992579054663139336) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338081) (lf 7231916400593078714404) (lf 6510338081) (lf 6510338081)) (lf 3178761)) (node (node (lf 1318945) (lf 139650862661696) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 8191075021639542636556) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16711999689) (lf 8117450201319434911804) (lf 16711999689) (lf 16711999689)) (lf 3195211)) (node (node (lf 101716705222821) (lf 9372080980121890029592) (lf 101716705222821) (lf 101716705222821)) (node (lf 15034097864) (lf 96768029491236) (lf 15034097864) (lf 15034097864)) (lf 140203773485231) (lf 13087801408))) (node (node (node (lf 1188972293469052934) (lf 1008913531800387648) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 134702859460773) (lf 8265105231896812109908) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709890977949) (lf 8781532969282489057306) (lf 123709890977949) (lf 123709890977949)) (lf 139105067180253)) (node (node (lf 837756402579759250) (lf 13423050780) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139101174472891) (lf 8117360100739585015816) (lf 139101174472891) (lf 139101174472891)) (node (lf 1013431976714698912) (lf 8781650068370359042084) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490079)) (node (node (lf 106113677893785) (lf 136353804124246) (lf 106113677893785) (lf 106113677893785)) (node (lf 1459221259480481796) (lf 130851279847436) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1117024664285675688) (lf 8781650085962545086532) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3277149)) (node (node (lf 59926672416781) (lf 7084360466799689891884) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132995625029) (lf 1933420) (lf 51132995625029) (lf 51132995625029)) (lf 62129722499121) (lf 109964250251288)))) (node (node (node (node (lf 1106053) (lf 954870333990141982) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 9372026947921477763116) (lf 1433647) (lf 1433647)) (node (lf 999917328870719638) (lf 122058944790596) (lf 999917328870719638) (lf 999917328870719638)) (lf 1859795)) (node (node (lf 11544002701) (lf 1135023667417153620) (lf 11544002701) (lf 11544002701)) (node (lf 8120705081) (lf 76974940848136) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664186958) (lf 7231916398394055458848) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 140203706269886)) (node (node (lf 121506840682651) (lf 98967589650476) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362592303) (lf 8781713103371979554824) (lf 4362592303) (lf 4362592303)) (node (lf 15369789605) (lf 130855037943876) (lf 15369789605) (lf 15369789605)) (lf 3424565)) (node (node (lf 99517413499043) (lf 9297969744653746339864) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912455598217) (lf 8781641047976964751372) (lf 114912455598217) (lf 114912455598217)) (lf 139104396091627) (lf 3309933))) (node (node (node (lf 4630618117) (lf 878307491996762156) (lf 4630618117) (lf 4630618117)) (node (lf 35737416605737) (lf 1080973874214862906) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376104027) (lf 130856782774366) (lf 6376104027) (lf 6376104027)) (lf 16980549813)) (node (node (lf 10671562903) (lf 1117019164512288870) (lf 10671562903) (lf 10671562903)) (node (lf 104466222637210) (lf 120955406614536) (lf 104466222637210) (lf 104466222637210)) (node (lf 1144037465621446814) (lf 8707863089876363362336) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 8389533761)) (node (node (lf 86441664369572614550798358) (lf 105565599039546) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1581121) (lf 6936669403027247153164) (lf 1581121) (lf 1581121)) (node (lf 15504007367) (lf 8117459201921619902512) (lf 15504007367) (lf 15504007367)) (lf 3178821)) (node (node (lf 15503515811) (lf 8855401009271242670104) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 90170691190816) (lf 6375989319) (lf 6375989319)) (lf 69826572574823) (lf 3416479))) (node (node (node (lf 10134560903) (lf 1080971125033140276) (lf 10134560903) (lf 10134560903)) (node (lf 864788446912544936) (lf 9372026958916594040896) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 68725987057755) (lf 129752707727386) (lf 68725987057755) (lf 68725987057755)) (lf 17114816731)) (node (node (lf 101165338640520) (lf 116558433779736) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738221977629) (lf 8117306057544056471560) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321745) (lf 8191237164420267802660) (lf 6510321745) (lf 6510321745)) (lf 3293449)) (node (node (lf 53328528777241) (lf 16107765872) (lf 53328528777241) (lf 53328528777241)) (node (lf 869299194036617376) (lf 7305649320498383061004) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16175112361) (lf 8781541995173441486908) (lf 16175112361) (lf 16175112361)) (lf 3211601)) (node (node (lf 12416524453) (lf 9150593952646429409308) (lf 12416524453) (lf 12416524453)) (node (lf 5839167571) (lf 114360215797796) (lf 5839167571) (lf 5839167571)) (lf 1144046262788374702) (lf 14362894422))) (node (node (node (lf 110512261243017) (lf 1116999922857476160) (lf 110512261243017) (lf 110512261243017)) (node (lf 134152768102564) (lf 9298239993616737894484) (lf 134152768102564) (lf 134152768102564)) (node (lf 139103322218709) (lf 8191291202118238208026) (lf 139103322218709) (lf 139103322218709)) (lf 139104127525053)) (node (node (lf 981886983952621714) (lf 136349911810076) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115557138605) (lf 7305757404690416893960) (lf 106115557138605) (lf 106115557138605)) (node (lf 123709823778976) (lf 114361021104176) (lf 123709823778976) (lf 123709823778976)) (lf 3326241)) (node (node (lf 864779649745649816) (lf 136354475212896) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1026930679425286276) (lf 8781442889593360089100) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8255299691) (lf 8191345269503022563398) (lf 8255299691) (lf 8255299691)) (lf 3211615)) (node (node (lf 11068532865974057410596) (lf 900825490133614636) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1098999269653364932) (lf 108863462883376) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 132507192107185) (lf 878288799225069596)))) (node (node (node (node (lf 1204359) (lf 878296496611885096) (lf 1204359) (lf 1204359)) (node (lf 12819243183) (lf 9371954891426951331886) (lf 12819243183) (lf 12819243183)) (node (lf 8120967255) (lf 120959567364166) (lf 8120967255) (lf 8120967255)) (lf 8389566565)) (node (node (lf 1425566) (lf 1135024766928781398) (lf 1425566) (lf 1425566)) (node (lf 12953526453) (lf 7674476113383164837896) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862875) (lf 8781496943784004911136) (lf 140202833862875) (lf 140202833862875)) (lf 8523849825)) (node (node (lf 103914654638221) (lf 123156845821996) (lf 103914654638221) (lf 103914654638221)) (node (lf 4228243487) (lf 1146892) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 120960238452816) (lf 15906676901) (lf 15906676901)) (lf 3359031)) (node (node (lf 8412526040113757855906) (lf 8265006119719660945432) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 745551) (lf 87971265249306) (lf 745551) (lf 745551)) (lf 139104127639725) (lf 3285391))) (node (node (node (lf 13221568645) (lf 1026927928967725100) (lf 13221568645) (lf 13221568645)) (node (lf 91882494649641645491191848) (lf 1008916280579457088) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8255135771) (lf 7231844337501482516506) (lf 8255135771) (lf 8255135771)) (lf 2039929)) (node (node (lf 14429642899) (lf 1135039060579942512) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 5903651732698609958920) (lf 1548349) (lf 1548349)) (node (lf 53332690051153) (lf 103365099356196) (lf 53332690051153) (lf 53332690051153)) (lf 8120967233)) (node (node (lf 12819112095) (lf 138550948364346) (lf 12819112095) (lf 12819112095)) (node (lf 4362575905) (lf 8191048000041778364428) (lf 4362575905) (lf 4362575905)) (node (lf 131407143526599) (lf 8117504237917893689392) (lf 131407143526599) (lf 131407143526599)) (lf 3293509)) (node (node (lf 1384489) (lf 9150593950447406153752) (lf 1384489) (lf 1384489)) (node (lf 1513271053890756686) (lf 107762877497376) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 110620845065368920025317422) (lf 3277185))) (node (node (node (lf 1368199) (lf 878307492936286266) (lf 1368199) (lf 1368199)) (node (lf 1080969475564880040) (lf 1080987069293920352) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 68725987057693) (lf 8191147086930162090010) (lf 68725987057693) (lf 68725987057693)) (lf 9372081034554964132026)) (node (node (lf 50029859676187) (lf 131951596797976) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723839311901) (lf 96766150443016) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510223393) (lf 8781541981979301953572) (lf 6510223393) (lf 6510223393)) (lf 3244301)) (node (node (lf 10625756967207516225560) (lf 117661971955796) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 680003) (lf 96766418878476) (lf 680003) (lf 680003)) (node (lf 16712081609) (lf 8117459212916736180292) (lf 16712081609) (lf 16712081609)) (lf 3342673)) (node (node (lf 12416524425) (lf 9372026939125384740892) (lf 12416524425) (lf 12416524425)) (node (lf 14698586323) (lf 130852890460196) (lf 14698586323) (lf 14698586323)) (lf 7584211053) (lf 15436636262))) (node (node (node (lf 900812294652502150) (lf 117661167542358) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1515687) (lf 9371954913417183887446) (lf 1515687) (lf 1515687)) (node (lf 1135030266232520916) (lf 8781641055673546145818) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1139548160517701820)) (node (node (lf 51129505521691) (lf 105563719991326) (lf 51129505521691) (lf 51129505521691)) (node (lf 139101174472877) (lf 7674728314962298044424) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504007331) (lf 130853695766576) (lf 15504007331) (lf 15504007331)) (lf 3375401)) (node (node (lf 1008911880453079192) (lf 136355548954736) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12027664488512300269574) (lf 7305793435686459179020) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943843) (lf 8781650087062056714310) (lf 16040943843) (lf 16040943843)) (lf 3514795)) (node (node (lf 103915728511117) (lf 9298023798844391161900) (lf 103915728511117) (lf 103915728511117)) (node (lf 1098999269653364932) (lf 129754184122416) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16175177937) (lf 878307490923020316))))) (node (node (node (node (node (lf 155653) (lf 1080971123422527516) (lf 155653) (lf 155653)) (node (lf 130303739076749) (lf 8265105209906579554348) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839052823) (lf 120958896275516) (lf 5839052823) (lf 5839052823)) (lf 958563)) (node (node (lf 1206980094170578948) (lf 131954818703472) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 104465954029718) (lf 9372026976508780085344) (lf 104465954029718) (lf 104465954029718)) (node (lf 1826911) (lf 7674584212968361459744) (lf 1826911) (lf 1826911)) (lf 8523735135)) (node (node (lf 51129505521677) (lf 105564391079976) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100905906333) (lf 8117459179931387346952) (lf 139100905906333) (lf 139100905906333)) (node (lf 64328745918533) (lf 129754989428796) (lf 64328745918533) (lf 64328745918533)) (lf 3359023)) (node (node (lf 124255955353763) (lf 139654889193596) (lf 124255955353763) (lf 124255955353763)) (node (lf 1035945575395639430) (lf 8117459182130410602508) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930661) (lf 8707863122861712195676) (lf 68727060930661) (lf 68727060930661)) (lf 3408231))) (node (node (node (lf 1597603) (lf 1080971124227833896) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 9298023803242437673012) (lf 1450033) (lf 1450033)) (node (lf 8120868889) (lf 122059750096976) (lf 8120868889) (lf 8120868889)) (lf 7852433461)) (node (node (lf 14161240211) (lf 1144037459110920203) (lf 14161240211) (lf 14161240211)) (node (lf 12953526425) (lf 84671522357256) (lf 12953526425) (lf 12953526425)) (node (lf 140202699612375) (lf 8781532972581023940640) (lf 140202699612375) (lf 140202699612375)) (lf 8523751521)) (node (node (lf 990879889489084556) (lf 139649520484396) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114341567) (lf 114358605185036) (lf 17114341567) (lf 17114341567)) (node (lf 9003074083391570215076) (lf 130856648556636) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440955)) (node (node (lf 1368103) (lf 1117002668952191000) (lf 1368103) (lf 1368103)) (node (lf 1794243) (lf 107762474844186) (lf 1794243) (lf 1794243)) (lf 1080994218402152620) (lf 3391859))) (node (node (node (lf 1105927) (lf 1080971124630487086) (lf 1105927) (lf 1105927)) (node (lf 106114751783085) (lf 9371900858127027437632) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967070931) (lf 7231862351899992031258) (lf 14967070931) (lf 14967070931)) (lf 8389615675)) (node (node (lf 1677910025) (lf 85772107743256) (lf 1677910025) (lf 1677910025)) (node (lf 33539064504365) (lf 8191047997842755108872) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338081) (lf 122056797306916) (lf 6510338081) (lf 6510338081)) (lf 3252619)) (node (node (lf 14966579351) (lf 131954281152576) (lf 14966579351) (lf 14966579351)) (node (lf 106115557171377) (lf 7231844329804901122060) (lf 106115557171377) (lf 106115557171377)) (node (lf 16712081639) (lf 8781650074967428808752) (lf 16712081639) (lf 16712081639)) (lf 3260743)) (node (node (lf 11342766245) (lf 9150666008041444212760) (lf 11342766245) (lf 11342766245)) (node (lf 184725470445649) (lf 129753110380576) (lf 184725470445649) (lf 184725470445649)) (lf 140203907735783) (lf 13087637548))) (node (node (node (lf 9740061028098481635332) (lf 109964250579008) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1387172460663054372) (lf 1135043458961997944) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 12839492372788973043740) (lf 7305793443383040573466) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8389369917)) (node (node (lf 102815008792731) (lf 98966515908636) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557187765) (lf 122054918258696) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025113761) (lf 8707854084876131860516) (lf 123710025113761) (lf 123710025113761)) (lf 3162395)) (node (node (lf 106113677910169) (lf 139652204838996) (lf 106113677910169) (lf 106113677910169)) (node (lf 1613893) (lf 120955675049996) (lf 1613893) (lf 1613893)) (node (lf 1080990369708572840) (lf 8707854102468317904964) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3178845)) (node (node (lf 59926672416805) (lf 9371720695450234617886) (lf 59926672416805) (lf 59926672416805)) (node (lf 8043744303020015894674) (lf 1704016) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 62129856716849) (lf 878287699444989976)))) (node (node (node (node (lf 548871) (lf 878300893987373086) (lf 548871) (lf 548871)) (node (lf 1062946280693858444) (lf 9298167914032467279916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122060220809366) (lf 108864805060676) (lf 122060220809366) (lf 122060220809366)) (lf 2007251)) (node (node (lf 94568470126724) (lf 1008922877850550356) (lf 94568470126724) (lf 94568470126724)) (node (lf 3825639449) (lf 9298276037806919712880) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701855) (lf 122056528871456) (lf 69825498701855) (lf 69825498701855)) (lf 140204511707358)) (node (node (lf 10478164998020239958028) (lf 138549740404776) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 9298010295745849426076) (lf 8781641045777941495816) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13134604257418382180388) (lf 120959433146436) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3309873)) (node (node (lf 55528894308389) (lf 9371720692151699734552) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912455614601) (lf 8117504218126684389388) (lf 114912455614601) (lf 114912455614601)) (lf 13429788193594314407980) (lf 3195245))) (node (node (node (lf 2483101701) (lf 878297596391964716) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622121) (lf 9372026952319524274228) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549304248956272664) (lf 129757136912476) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 16712114357)) (node (node (lf 5838675991) (lf 1135032463510175844) (lf 5838675991) (lf 5838675991)) (node (lf 16711622809) (lf 103363220307976) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621479638) (lf 8191345248612301635616) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 8389599329)) (node (node (lf 990895282853224588) (lf 105565196386356) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819226783) (lf 130851279847436) (lf 12819226783) (lf 12819226783)) (node (lf 1612349146651181094) (lf 7305793455477668479024) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3375425)) (node (node (lf 11745435815) (lf 9150539907251877609496) (lf 11745435815) (lf 11745435815)) (node (lf 5436465223) (lf 122056126218266) (lf 5436465223) (lf 5436465223)) (lf 1957999) (lf 3449251))) (node (node (node (lf 4764917767) (lf 109964250480692) (lf 4764917767) (lf 4764917767)) (node (lf 106114751766697) (lf 9371954901322555981888) (lf 106114751766697) (lf 106114751766697)) (node (lf 16846119067) (lf 114359544709146) (lf 16846119067) (lf 16846119067)) (lf 16980599003)) (node (node (lf 101715631349897) (lf 102264782405656) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723570860077) (lf 6936714436824497684488) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321745) (lf 8707655926492527198244) (lf 6510321745) (lf 6510321745)) (lf 3211529)) (node (node (lf 18144022470681) (lf 14228717652) (lf 18144022470681) (lf 18144022470681)) (node (lf 869299194305118384) (lf 8781370831999322030092) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15503794345) (lf 8781532987974186729532) (lf 15503794345) (lf 15503794345)) (lf 3244363)) (node (node (lf 97318121808009) (lf 9297996768450533867548) (lf 97318121808009) (lf 97318121808009)) (node (lf 16107839688) (lf 103365099356196) (lf 16107839688) (lf 16107839688)) (lf 140203773452463) (lf 1638411))) (node (node (node (lf 1188972293469052932) (lf 1026927930309902400) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 103366442524836) (lf 9150548947436481200212) (lf 103366442524836) (lf 103366442524836)) (node (lf 139103053766869) (lf 8117459189826991996954) (lf 139103053766869) (lf 139103053766869)) (lf 139105067180221)) (node (node (lf 981871590655615122) (lf 116558702215196) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916399599773) (lf 8191147077034557440008) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709958095008) (lf 8781713118765142343716) (lf 123709958095008) (lf 123709958095008)) (lf 3178785)) (node (node (lf 123705863938201) (lf 138552827412566) (lf 123705863938201) (lf 123705863938201)) (node (lf 11953940565910645915652) (lf 7231916387398939181068) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 8781713136357328388164) (lf 1925227) (lf 1925227)) (lf 3293533)) (node (node (lf 33538124849165) (lf 9297969755648862617644) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241820741) (lf 1949806) (lf 6241820741) (lf 6241820741)) (lf 7583965233) (lf 954870333587488792)))) (node (node (node (node (lf 1204357) (lf 1080971123556745246) (lf 1204357) (lf 1204357)) (node (lf 1360121175547961382) (lf 9298276000423524368428) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 6510272597) (lf 129755526299716) (lf 6510272597) (lf 6510272597)) (lf 137455329886418)) (node (node (lf 11745353863) (lf 1008923970718318603) (lf 11745353863) (lf 11745353863)) (node (lf 3825541145) (lf 5903588682303826657288) (lf 3825541145) (lf 3825541145)) (node (lf 105784551419033653416149022) (lf 7231970441589584003104) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1148555359906676926)) (node (node (lf 103914386186381) (lf 102266124582956) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362592287) (lf 84671790792716) (lf 4362592287) (lf 4362592287)) (node (lf 130307497681061) (lf 120959567364166) (lf 130307497681061) (lf 130307497681061)) (lf 3473717)) (node (node (lf 99517413499013) (lf 9371756720948718764056) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490495625) (lf 8707863078881247084556) (lf 13490495625) (lf 13490495625)) (lf 132507057873069) (lf 3162479))) (node (node (node (lf 4630814725) (lf 954870334929666092) (lf 4630814725) (lf 4630814725)) (node (lf 62125695672361) (lf 9371954898024021098554) (lf 62125695672361) (lf 62125695672361)) (node (lf 6241869851) (lf 130857722298476) (lf 6241869851) (lf 6241869851)) (lf 16443547861)) (node (node (lf 10268893319) (lf 1135033563021803622) (lf 10268893319) (lf 10268893319)) (node (lf 137451705696443) (lf 122054918258696) (lf 137451705696443) (lf 137451705696443)) (node (lf 1144036915530088606) (lf 8781650066171335786528) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 8389402689)) (node (node (lf 10805829787) (lf 13423296570) (lf 10805829787) (lf 10805829787)) (node (lf 35738356260897) (lf 7231817308207136849932) (lf 35738356260897) (lf 35738356260897)) (node (lf 16040911047) (lf 8191246178216592326704) (lf 16040911047) (lf 16040911047)) (lf 3195205)) (node (node (lf 11745419399) (lf 9150548914451132366872) (lf 11745419399) (lf 11745419399)) (node (lf 7449731143) (lf 1310752) (lf 7449731143) (lf 7449731143)) (lf 69826438324327) (lf 3539325))) (node (node (node (lf 11208302727) (lf 1116999922052169780) (lf 11208302727) (lf 11208302727)) (node (lf 8855301943827497320616) (lf 9298276011418640646208) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 51133398294557) (lf 130852219371546) (lf 51133398294557) (lf 51133398294557)) (lf 17114816699)) (node (node (lf 828750302635278472) (lf 117657945423896) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311925) (lf 8191093033839028895752) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555735073) (lf 8707745998485074772004) (lf 53332555735073) (lf 53332555735073)) (lf 3326217)) (node (node (lf 10625612834976808796184) (lf 16644636792) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 869298094524989600) (lf 7674584201973245181964) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16711983305) (lf 8781641074365243818044) (lf 16711983305) (lf 16711983305)) (lf 3244369)) (node (node (lf 11342749833) (lf 9298167905236374257692) (lf 11342749833) (lf 11342749833)) (node (lf 5839151123) (lf 120957285662756) (lf 5839151123) (lf 5839151123)) (lf 1144046262788341934) (lf 15033171979))) (node (node (node (lf 756688309476966532) (lf 1135014321366990912) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 134153036538020) (lf 9372026969911710318676) (lf 134153036538020) (lf 134153036538020)) (node (lf 123709890928797) (lf 8781587012478017601562) (lf 123709890928797) (lf 123709890928797)) (lf 1139548161054703836)) (node (node (lf 1286173) (lf 138548935098396) (lf 1286173) (lf 1286173)) (node (lf 106115557138589) (lf 8117414143935113560072) (lf 106115557138589) (lf 106115557138589)) (node (lf 6913040483) (lf 120958090969136) (lf 6913040483) (lf 6913040483)) (lf 3195173)) (node (node (lf 1008894837821505688) (lf 138553498501216) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1026937276495052932) (lf 7305757406889440149516) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 8707854103567829532742) (lf 16040960235) (lf 16040960235)) (lf 3244383)) (node (node (lf 103915728511141) (lf 8265006130714777223212) (lf 103915728511141) (lf 103915728511141)) (node (lf 120960574963908) (lf 114361021104176) (lf 120960574963908) (lf 120960574963908)) (lf 16175194321) (lf 878296495806578716)))) (node (node (node (node (lf 1335431) (lf 878300894658461736) (lf 1335431) (lf 1335431)) (node (lf 16040468655) (lf 7084387492795500675124) (lf 16040468655) (lf 16040468655)) (node (lf 6510272537) (lf 122059079008326) (lf 6510272537) (lf 6510272537)) (lf 8389566549)) (node (node (lf 11678236806) (lf 1144031966183538774) (lf 11678236806) (lf 11678236806)) (node (lf 12416622761) (lf 8117197971152999383048) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195679) (lf 7305793446681575456800) (lf 123710025195679) (lf 123710025195679)) (lf 8523849793)) (node (node (lf 121506840682637) (lf 125355869110316) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523341855) (lf 96766418878476) (lf 8523341855) (lf 8523341855)) (node (lf 16443547845) (lf 122059750096976) (lf 16443547845) (lf 16443547845)) (lf 3408183)) (node (node (lf 8412490009117514285188) (lf 8412580072309605793816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 876623) (lf 90170288537626) (lf 876623) (lf 876623)) (lf 139104396091621) (lf 3309935))) (node (node (node (lf 11074117765) (lf 1035935128222482476) (lf 11074117765) (lf 11074117765)) (node (lf 11216124826914795126824) (lf 1080973874617516096) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14967087323) (lf 8117288053041151606810) (lf 14967087323) (lf 14967087323)) (lf 16712114361)) (node (node (lf 10671546503) (lf 1144046259834699888) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026805) (lf 6051225685288554807304) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338141) (lf 107763145932836) (lf 6510338141) (lf 6510338141)) (lf 7584096321)) (node (node (lf 14966595743) (lf 13423345728) (lf 14966595743) (lf 14966595743)) (node (lf 4362477601) (lf 8781343810401557757964) (lf 4362477601) (lf 4362477601)) (node (lf 1071983720075411622) (lf 8191345257408394657840) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342661)) (node (node (lf 26940786647049) (lf 9298167903037351002136) (lf 26940786647049) (lf 26940786647049)) (node (lf 184724396580942) (lf 108862389141536) (lf 184724396580942) (lf 184724396580942)) (lf 110621361578709332567638062) (lf 13087473688))) (node (node (node (lf 1630343) (lf 109964250529850) (lf 1630343) (lf 1630343)) (node (lf 1080969475564863656) (lf 1144037464077221984) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 68725718556701) (lf 7231970438291049119770) (lf 68725718556701) (lf 68725718556701)) (lf 2072701)) (node (node (lf 50031738740763) (lf 136349643374616) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570810925) (lf 103363220307976) (lf 68723570810925) (lf 68723570810925)) (node (lf 794657) (lf 8117504231320823922724) (lf 794657) (lf 794657)) (lf 3260685)) (node (node (lf 10625756967207516209176) (lf 123159530176596) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1614019) (lf 103363488743436) (lf 1614019) (lf 1614019)) (node (lf 16712081577) (lf 8191246189211708604484) (lf 16712081577) (lf 16712081577)) (lf 3162451)) (node (node (lf 6789194545579406164104) (lf 9298275991627431346204) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14295916691) (lf 1441840) (lf 14295916691) (lf 14295916691)) (lf 62129856946257) (lf 16107724912))) (node (node (node (lf 900812294652502148) (lf 123158724870155) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1515671) (lf 9372026971011221946454) (lf 1515671) (lf 1515671)) (node (lf 1008927827197329564) (lf 8707863086577828479002) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 9335178535360133824700)) (node (node (lf 33537051025421) (lf 13423067166) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472861) (lf 8117450172732132589576) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772442787) (lf 107764756545596) (lf 15772442787) (lf 15772442787)) (lf 3408169)) (node (node (lf 1008911880453062808) (lf 138554572243056) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12027736546106338197510) (lf 8117450174931155845132) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846282987) (lf 8781713137456840015942) (lf 16846282987) (lf 16846282987)) (lf 3375461)) (node (node (lf 130304812916909) (lf 9371810775139363586092) (lf 130304812916909) (lf 130304812916909)) (node (lf 134155184283844) (lf 130853695766576) (lf 134155184283844) (lf 134155184283844)) (lf 16175177905) (lf 109964250284060))))) (node (node (node (node (node (lf 90119) (lf 1116999920441557020) (lf 90119) (lf 90119)) (node (lf 130304812884109) (lf 9371909854331165917228) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609976631495) (lf 122058407919676) (lf 122609976631495) (lf 122609976631495)) (lf 1666398940121808978)) (node (node (lf 1206988890263601156) (lf 136352865214584) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1515577) (lf 9298276029010826690656) (lf 1515577) (lf 1515577)) (node (lf 69825498701915) (lf 96767761055776) (lf 69825498701915) (lf 69825498701915)) (lf 8523735103)) (node (node (lf 51131384602653) (lf 123156577386536) (lf 51131384602653) (lf 51131384602653)) (node (lf 9298023808194401697964) (lf 8191246156226359771144) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 59930162274341) (lf 130854501072956) (lf 59930162274341) (lf 59930162274341)) (lf 3440943)) (node (node (lf 1351717) (lf 7084324427007554584600) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 8191246158425383026700) (lf 13490512069) (lf 13490512069)) (node (lf 62129722662957) (lf 8781650099156684619868) (lf 62129722662957) (lf 62129722662957)) (lf 3457383))) (node (node (node (lf 873787397950718084) (lf 1116999921246863400) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26941189365801) (lf 1144024268595511348) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120967193) (lf 129756331606096) (lf 8120967193) (lf 8120967193)) (lf 16980582645)) (node (node (lf 115459056910483) (lf 1144037463741677664) (lf 115459056910483) (lf 115459056910483)) (node (lf 16711688377) (lf 90169080578056) (lf 16711688377) (lf 16711688377)) (node (lf 122610245099679) (lf 8707755003485306273824) (lf 122610245099679) (lf 122610245099679)) (lf 8523751489)) (node (node (lf 990895282853224602) (lf 105564793733166) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325103) (lf 120955675049996) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 129757271130206) (lf 1892455) (lf 1892455)) (lf 3506491)) (node (node (lf 3154452519) (lf 7896161310237346398232) (lf 3154452519) (lf 3154452519)) (node (lf 1925315) (lf 108861986488346) (lf 1925315) (lf 1925315)) (lf 1135039063399415980) (lf 3473779))) (node (node (node (lf 1543577607) (lf 1116999921649516590) (lf 1543577607) (lf 1543577607)) (node (lf 132503030849709) (lf 8855446067257749012544) (lf 132503030849709) (lf 132503030849709)) (node (lf 16846151899) (lf 7674584209669826576410) (lf 16846151899) (lf 16846151899)) (lf 8523833435)) (node (node (lf 31338296188937) (lf 92369177608216) (lf 31338296188937) (lf 31338296188937)) (node (lf 33539064504349) (lf 6936696422425988169736) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338129) (lf 129753378816036) (lf 6510338129) (lf 6510338129)) (lf 3547567)) (node (node (lf 14966841503) (lf 136352327729216) (lf 14966841503) (lf 14966841503)) (node (lf 106115557105825) (lf 7305631306099873546252) (lf 106115557105825) (lf 106115557105825)) (node (lf 16175128777) (lf 8781713125362212110384) (lf 16175128777) (lf 16175128777)) (lf 3342663)) (node (node (lf 11879653543) (lf 9372026936926361485336) (lf 11879653543) (lf 11879653543)) (node (lf 132506252353737) (lf 130852622024736) (lf 132506252353737) (lf 132506252353737)) (lf 132507192058031) (lf 13087653934))) (node (node (node (lf 1188963496369373188) (lf 954870336271843392) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 103916265447589) (lf 1144050658216755320) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839492374438441811996) (lf 8117450182627737239578) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 68726792364093)) (node (node (lf 120407194837147) (lf 102265050841116) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557187757) (lf 129751499767816) (lf 106115557187757) (lf 106115557187757)) (node (lf 123709890896033) (lf 8781641061171104284708) (lf 123709890896033) (lf 123709890896033)) (lf 3195163)) (node (node (lf 123705863954585) (lf 123159664394326) (lf 123705863954585) (lf 123705863954585)) (node (lf 1459221260487139394) (lf 122055186694156) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1117019166727536808) (lf 8781641078763290329156) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3195229)) (node (node (lf 33538393350157) (lf 9371954888128416448552) (lf 33538393350157) (lf 33538393350157)) (node (lf 1744981) (lf 1802332) (lf 1744981) (lf 1744981)) (lf 7584194641) (lf 878296495538143256)))) (node (node (node (node (lf 548883) (lf 878307491057238046) (lf 548883) (lf 548883)) (node (lf 1062952877965025420) (lf 9371954890327439704108) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 118211594469526) (lf 114362363281476) (lf 118211594469526) (lf 118211594469526)) (lf 2056419)) (node (node (lf 10470137988) (lf 1080980471888609364) (lf 10470137988) (lf 10470137988)) (node (lf 8120639541) (lf 9372063014101892137072) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451415) (lf 129753110380576) (lf 69825364451415) (lf 69825364451415)) (lf 140204511707326)) (node (node (lf 88521223397517) (lf 139649252048936) (lf 88521223397517) (lf 88521223397517)) (node (lf 9298023808193998979228) (lf 8707863076682223829000) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906676963) (lf 122058944790596) (lf 15906676963) (lf 15906676963)) (lf 3375413)) (node (node (lf 55528894341157) (lf 8412526029114077249560) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512009) (lf 8781587004781436207116) (lf 13490512009) (lf 13490512009)) (lf 13429788191944845590572) (lf 3244397))) (node (node (node (lf 4630585349) (lf 878300894926897196) (lf 4630585349) (lf 4630585349)) (node (lf 62125695688745) (lf 8855301948771138011194) (lf 62125695688745) (lf 62125695688745)) (node (lf 1549304248956256280) (lf 130856648556636) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 16980549861)) (node (node (lf 5838725143) (lf 1144039662764933220) (lf 5838725143) (lf 5838725143)) (node (lf 9150449853405299277976) (lf 107761266884616) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1008928926708973726) (lf 8707854082677108604960) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 8389599297)) (node (node (lf 1302559) (lf 131953475846196) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 5903651734897633214476) (lf 17114325167) (lf 17114325167)) (node (lf 1612345298024710182) (lf 8707746005082144538672) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3408193)) (node (node (lf 15503532199) (lf 9371900836136794882072) (lf 15503532199) (lf 15503532199)) (node (lf 6376005711) (lf 129752707727386) (lf 6376005711) (lf 6376005711)) (lf 62129856929895) (lf 3187075))) (node (node (node (lf 4765048839) (lf 954870335466537012) (lf 4765048839) (lf 4765048839)) (node (lf 132504104607917) (lf 9150666030031676768320) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224371956933029675162) (lf 120956614574106) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980598971)) (node (node (lf 87971199107208) (lf 105563317338136) (lf 87971199107208) (lf 87971199107208)) (node (lf 68723570860061) (lf 7231862342004387381256) (lf 68723570860061) (lf 68723570860061)) (node (lf 794717) (lf 8781442902787499622436) (lf 794717) (lf 794717)) (lf 3227913)) (node (node (lf 35736342749209) (lf 14362935382) (lf 35736342749209) (lf 35736342749209)) (node (lf 869299194305118368) (lf 90169349013516) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16712081637) (lf 8117459208518689669180) (lf 16712081637) (lf 16712081637)) (lf 3293515)) (node (node (lf 11879653541) (lf 1080973872201596956) (lf 11879653541) (lf 11879653541)) (node (lf 16107962577) (lf 107763145932836) (lf 16107962577) (lf 16107962577)) (lf 1144046262788374758) (lf 1638595))) (node (node (node (lf 110511187370119) (lf 1035935129564659776) (lf 110511187370119) (lf 110511187370119)) (node (lf 1098981675520925860) (lf 9150593983432754987092) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 121510733455517) (lf 8707755000186771390490) (lf 121510733455517) (lf 121510733455517)) (lf 139104664527069)) (node (node (lf 981886983952629915) (lf 123155772080156) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139100906021037) (lf 8707655911099364409352) (lf 139100906021037) (lf 139100906021037)) (node (lf 1013431976714698912) (lf 107763951239216) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211553)) (node (node (lf 123708011454621) (lf 139652339056726) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026937276696404162) (lf 7674638245168773726220) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449976939) (lf 8191291226307494019142) (lf 7449976939) (lf 7449976939)) (lf 3342685)) (node (node (lf 59926403915789) (lf 7084387488397454164012) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330785989) (lf 103365904662576) (lf 121510330785989) (lf 121510330785989)) (lf 16175194349) (lf 1080971123154092056)))) (node (node (node (node (lf 1335429) (lf 1116999920575774750) (lf 1335429) (lf 1335429)) (node (lf 1360147564766552102) (lf 9372062976718496792620) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 8120885333) (lf 130855037943876) (lf 8120885333) (lf 8120885333)) (lf 2007157)) (node (node (lf 1294470) (lf 1080981571400237142) (lf 1294470) (lf 1294470)) (node (lf 8120639529) (lf 76974940848136) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664121374) (lf 8117414157129253093408) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8523849849)) (node (node (lf 121506572230797) (lf 105564659515436) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341807) (lf 87970325725196) (lf 4228341807) (lf 4228341807)) (node (lf 16443613413) (lf 122059079008326) (lf 16443613413) (lf 16443613413)) (lf 3506485)) (node (node (lf 125906229502117) (lf 9371783742546483036184) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399305) (lf 8781650055176219508748) (lf 14027399305) (lf 14027399305)) (lf 139104127639781) (lf 3244399))) (node (node (node (lf 9463472261) (lf 963864884028997643) (lf 9463472261) (lf 9463472261)) (node (lf 62126769446953) (lf 9298239979323086733370) (lf 62126769446953) (lf 62126769446953)) (node (lf 8255168603) (lf 87971265249306) (lf 8255168603) (lf 8255168603)) (lf 16443547829)) (node (node (lf 14429659287) (lf 1144040762276560998) (lf 14429659287) (lf 14429659287)) (node (lf 137451571470490) (lf 129751499767816) (lf 137451571470490) (lf 137451571470490)) (node (lf 1843297) (lf 8781713116566119088160) (lf 1843297) (lf 1843297)) (lf 8121098337)) (node (node (lf 122606352326811) (lf 123157785346106) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221944865) (lf 7305604284502109274124) (lf 35738221944865) (lf 35738221944865)) (node (lf 16040911015) (lf 8707755012281399296048) (lf 16040911015) (lf 16040911015)) (lf 3227973)) (node (node (lf 15503581351) (lf 9371909843336049639448) (lf 15503581351) (lf 15503581351)) (node (lf 7449862223) (lf 96767761055776) (lf 7449862223) (lf 7449862223)) (lf 69826438291503) (lf 3383707))) (node (node (node (lf 13355786375) (lf 1135014320561684532) (lf 13355786375) (lf 13355786375)) (node (lf 1080961229026328744) (lf 9372062987713613070400) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 68725987057749) (lf 7305703371390492999706) (lf 68725987057749) (lf 68725987057749)) (lf 16846250171)) (node (node (lf 101165808427144) (lf 123155503644696) (lf 101165808427144) (lf 101165808427144)) (node (lf 35738221912093) (lf 8707601867903835865096) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321697) (lf 8117459195324550135844) (lf 6510321697) (lf 6510321697)) (lf 3178765)) (node (node (lf 10625756950164884652056) (lf 16913072252) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 565315) (lf 8117306059743079727116) (lf 565315) (lf 565315)) (node (lf 16711983273) (lf 8781650081564498575420) (lf 16711983273) (lf 16711983273)) (lf 3260753)) (node (node (lf 12416589993) (lf 9371954881531346681884) (lf 12416589993) (lf 12416589993)) (node (lf 102157552558725185994768402) (lf 122056797306916) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1144045712696983726) (lf 15033983072))) (node (node (node (lf 900803497552822404) (lf 1144021520621748288) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1396149973103722518) (lf 9372081013107238862932) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 139103322218653) (lf 8191345245313766752282) (lf 139103322218653) (lf 139103322218653)) (lf 1139548161054703804)) (node (node (lf 18143888236557) (lf 139648446742556) (lf 18143888236557) (lf 18143888236557)) (node (lf 139101174472885) (lf 8781496930589865377800) (lf 139101174472885) (lf 139101174472885)) (node (lf 7181492323) (lf 122057602613296) (lf 7181492323) (lf 7181492323)) (lf 3227941)) (node (node (lf 8265006124671624773784) (lf 139653010145376) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1630279) (lf 8117414146134136815628) (lf 1630279) (lf 1630279)) (node (lf 15906726115) (lf 8781641079862801956934) (lf 15906726115) (lf 15906726115)) (lf 3277151)) (node (node (lf 97318390243469) (lf 8855301941074556616748) (lf 97318390243469) (lf 97318390243469)) (node (lf 134155184283858) (lf 120958090969136) (lf 134155184283858) (lf 134155184283858)) (lf 16175194289) (lf 878300893853155356)))) (node (node (node (node (lf 1597575) (lf 878307491728326696) (lf 1597575) (lf 1597575)) (node (lf 16040452263) (lf 8855274923874838855732) (lf 16040452263) (lf 16040452263)) (node (lf 8120885273) (lf 129755660517446) (lf 8120885273) (lf 8120885273)) (lf 8389566517)) (node (node (lf 1812127763) (lf 1080987068958376032) (lf 1812127763) (lf 1812127763)) (node (lf 12416622745) (lf 8190984947447971807240) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 8117450185926272122912) (lf 140202833862871) (lf 140202833862871)) (lf 8523817073)) (node (node (lf 121508719763613) (lf 131952938975276) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953575611) (lf 103363488743436) (lf 12953575611) (lf 12953575611)) (node (lf 15369543845) (lf 130855843250256) (lf 15369543845) (lf 15369543845)) (lf 3424567)) (node (node (lf 8412526037914533249156) (lf 8855301930079440338968) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 647179) (lf 1261594) (lf 647179) (lf 647179)) (lf 139104396091565) (lf 3342703))) (node (node (node (lf 13221601413) (lf 1080971124496269356) (lf 13221601413) (lf 13221601413)) (node (lf 11216124835161333678124) (lf 1135017070146060352) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832853203) (lf 8707583863400931000346) (lf 14832853203) (lf 14832853203)) (lf 16712106168)) (node (node (lf 14429708439) (lf 1135043458626453624) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026797) (lf 84671522357256) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690051105) (lf 108862657576996) (lf 53332690051105) (lf 53332690051105)) (lf 14167666970339759226944)) (node (node (lf 10671579287) (lf 116561118134336) (lf 10671579287) (lf 10671579287)) (node (lf 96716463925156082222497824) (lf 6051252709085342334988) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16175128805) (lf 8707854091473201627184) (lf 16175128805) (lf 16175128805)) (lf 3162439)) (node (node (lf 10920724719606218145828) (lf 9371954879332323426328) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 184725470322766) (lf 114359947362336) (lf 184725470322766) (lf 184725470322766)) (lf 110621361578709332299202606) (lf 13087506460))) (node (node (node (lf 13355901063) (lf 1080971125435793466) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 1117024662405972080) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441861204) (lf 7305757414586021543962) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8389615725)) (node (node (lf 85232590831888008332066826) (lf 138548666662936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570745373) (lf 107761266884616) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510223393) (lf 8191291207615796346916) (lf 6510223393) (lf 6510223393)) (lf 3293453)) (node (node (lf 88521357631641) (lf 131955623329876) (lf 88521357631641) (lf 88521357631641)) (node (lf 1630403) (lf 107761535320076) (lf 1630403) (lf 1630403)) (node (lf 16174882985) (lf 8707755023276515573828) (lf 16174882985) (lf 16174882985)) (lf 3211609)) (node (node (lf 1417261) (lf 9372062967922403770396) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 1540156) (lf 14698602707) (lf 14698602707)) (lf 62129856946225) (lf 16644595832))) (node (node (node (lf 106507) (lf 123158725681248) (lf 106507) (lf 106507)) (node (lf 1564839) (lf 9371972933313251541088) (lf 1564839) (lf 1564839)) (node (lf 1135030266232520860) (lf 8781713113267584204826) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1139544861982818492)) (node (node (lf 51129237069837) (lf 131951999451166) (lf 51129237069837) (lf 51129237069837)) (node (lf 103915996946589) (lf 8191237149027105013768) (lf 103915996946589) (lf 103915996946589)) (node (lf 8634112179769926238370) (lf 108864268189756) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457321)) (node (node (lf 1335331) (lf 139654083887216) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 8191237151226128269324) (lf 127008023060679) (lf 127008023060679)) (node (lf 1126030764565946594) (lf 8191345275000580702288) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3391845)) (node (node (lf 130304007577741) (lf 1080973873275338796) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 107764756545596) (lf 1761367) (lf 1761367)) (lf 132507057660081) (lf 954870333855924252))))))
set_option maxRecDepth 524288 in
private def p24414 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19947534ef38122077c331839d0b1a1e443cd876b0f1a1ec4384839b1d7a32c426784629d7b0cdc11f470d9de22f8c1da839f0e1a32dc6c48b9903ce0224370872b0ede19941cd8ea68e1b3bc45f183b50e1a07a41ce839b0b1a3bb43c88b4d17261e6c3b58ea68e1b07a473b83b5044a0e7c1ce866719622e4c586833701121b7c3bc87930e1a162c11f82410a02084c0dd81bd013a3af46734ef19dde3b9a360c4dd0d813bbe21e84e10962026c744832f133e11ea776c39d0b1a1e4c3bc86df1ce905d60bc8175054a0d32775c3d90c293ba6093808e9d073a0c2c647a58f4a181a375c01d03390c5e3bd86ea85c303244674217842604bc04d409f834e0ed41cf839b05c20b8c145831701be027c10b4e75873e0222070c0f9066e0e7c1cd81e71cea1b7c36b86d90ef21ebc3d8870d0dca1bbc11f824101be03840aa81a7062e027c14a82169dcf2f8c1d68be48da31e6c3684ecd89ce10f4766847a9dcb13442304ee381663942770c33d1dbf25141e3893c9dbb03240354edb88c23b6638387529ce71e343d8875280db00cc739808680d701b4000806a9daf0fb470e4ec586ba3b1423d4ed587e20fbc7604ec587e20fbc7624ed38bea0f22768c4ad017e103a767c1ad04453b3621e84e1027a3a26257809707b23a2274ac11d1d293b2e02880989d2b3a547384e43887a390a764c051006e01e2763c75b0de71cac3794ec59d820eaa761ce2109593b062be857b0c293afe19b81589d7b004c00e820f033935c610789169adf3aec6b883b71add3aee1d883af1af53ae610789f69c0710f470184b09d6f0fb475ac4cf08bd3ace27383ca9d631a2c2584eaf8b860eaa756c64f05693aae1b186149d5300dc0474ea789a2118a752c4c51d4703240ae4ea1854a0d2a74fc4bd08c53a761cf839b0f161e4c3d787790dca1b7c06f800501153a6e107891e9d33195415a4e97811e3a56049803d04153a4e04b8013011d3a362c6878d0f621bbc7464e918cae0ad2747c72b0dc139d61cf8e749d1b03240aa4e8b8f361bc2383c7b10ecd085e38f87ad0e0e085a38fc71f04ed3a2602c840e9d0f39c4742c013012d3a0e3c88dcb08c53a0621e84b09cff137c1e24e7d8c6219da73dc35d007e147c1b94e69805639a273cc4d9078939de02880969ceb040c0444e738dc21cac3ad83c49ce304740474e6f8056021a736c3c5048239ae72a87589cd30e747304e67805601a2732c4cd09b6327a731c1b70445398672e80869cbf07d41294e5d9b3e163272dc4cd09b632b272cc535070e0e0a72bc1bb048139563bc870c9ca704f42574d7f898613642678d7e9ca301e403b82a901a1393e09c813b050939360d48d8c9c971de43c94e49875212ba2e0c5c10755391e05d840c9bfb0cac6fe4e45853e09c2721c4e308fd39061ab8033077a0da471fc7350ea538f60198e3b810e38e61de8e378dc21cac3ad4e3586520aca719c6db00d21b3e3d586ce9c63182431f4e2f8f621e32716c2ad1b6938ae19283529c5303641584e2785020d4a712c16f06a1388e70d80868e6b1ec439a4e1d86ae00cc70e80849c430f642074e1f86ae021c70ec3691c371b84395873c9c331dc43d787508e271eb43894e178a1e185270ac32306a5384e30886789c230cbc2e8459d8c5e16726d4c2a3064a09441a64719837e09dc6d486fa8d8f1b1c38c4e0f8c921a32706c2f7053618cc13846ff8f421bfa705c65505712cc65a08b6501f62cc2704c59f0cf5381e22c80d91755381631786789c07192433b459d8b3a19da700c1571bff1b643d886ee97472e8c07f8c048f4718cc33c47878f421e1a364c6c90f46181a388c7b30e2137f632a86908e371b2438d82768f071edc3c14dfb820a2e6a6fcc63704e51cb6396833e9bef03fc07b8bc09beb195430a4b5b99f207bc5ad4df3831606fa4d0c7830f6e1bea4cfc6490d1d06e60c081b88cff110c076467b8cfe182433d499d8c9e0ada1aac99f133a16144d040d78c1218441fb40cf81ae09f4067435186aa09e41a84df1949a2a1435c8a889bdf293c546869d151d37b608e8deb807e023a6f4c3250d21379e1028de5807a02426f1c78f0e6f1eac39b4de184fe0d323afc7350f621d7a6efc03f06e50e0e1af8382936b00fc04843fd936a0a0434943f587ea18341fe4ddd8c1218441f94ddb83ee02424dac40d0c221a324d8c9b1135a26d420a89ba9363269c4d884171351269e20d8421134d27264e489b7082e26ba6ecc4e50965375e05f84ab0662103430886909bab00c40f18087047a374e36c87b10e11374604b809900f201dc05f832d055206ba362c0870db61b1439b836a9b9f0a6c1a74dcd8dba372e3cd876a9b930d5c283836a9b8f0d5c283803506d537162ba83aa9b8717fc1e746f98ef21be26e0c4450c2936fe22483aa8def00c437b80869b7b17d41e6408780fe021a6ddc5fb0b4936e601a8db7837a012c0344db58c4e18fa6d9c1d900f136c615283529b5f1ecc3d2473f8f5e1cfa6d6c5df0b1536ae13b870f1b531edc38d4da7839a01e26d2c3310c9236726d1c0cb050936863d786e49b3f1e4c3bc86de8def064436d87ab0ded36762518690835f06bc1424d9b854a05ac06845cd8b9a36660db853c9b2f13d42844d958512063c16882609b2702dc2064d9183ae071c1424d8f80be0e126c6c4f50a59) (q (ReplayFast.packedGroup 6 0x2de464d86d901ee10f4270847d18c6050c744470d8e1a2d0c59980fb16ed1c3638680f7020a3182386cc9701fe30e236ccb791aaa041464d40e1813e2f8c1d980e1180d1b061d98c06873f1b3412fc7b10db1038604f8ee717c61b0407084e5027a0f3c04d80970e1a172402c872881c33b9c1cf809f04be08941a88c3d01c20f1c3c98c99067a24f23c9cabb096e08941a88ee10f2531de154828481c33b9c5f1809f073e097c36082251d2e03840a18126987b08941a8867b187a3264620c33d128930f655d83cf096e08941a88793187a0cf45284c3d8cc234023c9c39d07361e4a597c33d0cc2252255dc1df03ca37945e6476b86c20eaa1cfc09f16ba027c6828be31dce027c12f876b0bea0e7a3c9cc970f263a0a1cfc1eb073d2a561ae804106e528fe3308d4a8f27198464b476b876a0e746ac8b791aaa07ac73a86df0ef21e4c330858c84bf027c5f186c11dce138412f46c1876a302a11dc76b0f361ce20bac43d08f9027e04f8ee717c60ed41d98225047603d42388c331d2e05d409a8b6701fa2eb20bac0f50136025c110801b02ea139c36080eb01da113415a4a0d81da1ee600d80968d831b045c8810116751b0607e810918ed11c6272813d013605e4190817484773b9c04f8be307661b0469383b3076a30cc11d847104bd1e36329869088e307a43c6439f844a3a6a11dcd271d66089474a839d03d208ec73b8393025e04d4331858d16ce1e4c3bc86df073e3a74045803318d108ee0f484e7079e089474a839d08e204bc09a87b9153e2b14331823a8f7307a43318e6916cd11c61128e9501361b9411085c9041e05d423881e9044a0ce433189fb143228341a686a1054e2852360cee7013e139409e809b012e01641e786c10e1a1724394c445081e3762360cee7013e1b0409e8097002602440ef87b917c60ed461a8729185d1b06773809f044a28fc1078abb152a1b0448f4abb89ca04f404d822102ea1ee4386844902552a560f4891e947f027c09e809b042639dc5f183b5147e2e6458981e7067200ac0438dd3047d28fe773809f0f7204f473b8be3076a07a43318729172639a458649f78a02067a4fac4e5079d1ee609e809b09ca10f476683cf09621c34197899e8f1b12dc3c68d208e53133c3c6468982062ca204fc09f1dce2f8c34483b3044a0d443948c8c8d132f8c1d983b51dce027c619825f8bea0f3a051c0c900cd027e7738be3076a089404f80f504be13843dc8e9701ea20cc224814301da03bc00d80a5014602742078221096a1a2415a425f844a097c3dc80f513ea3a5c419c833020603e40838b3893eb11240a180ef09623ac474c4833906604240808b2e90672d2407e8c3c8f7303d43dc883302863a4a419c83301f2041c63d48339962040462047b98f7232c40848b4c8f73040c0838b9284bf03d421e847f08fa18c412f8e030cee18443448ed08b3b1a24761425f978e03e477781431761027e04f8ee7044a0d4412f87290b391e361ce839b0cce3a0a2cec67b044a0d442ce4729866e3b7a2cec59d195e0ce43328a3e8b3b198c19c8a3e84bf027c11283510b3a097c19b867b12921994691425f844a027c2ce867b06a20cdc12f40e181c20f3a2cec09f0cf608941a883390b3a32bc33284cf1495167619c822506a2097e331894881c3026c38680970b92111402c840f0965027e77384e1087a027c11283cf06a21c340a280e1178a0cdc12f8099003e0eac2e0857d095a388423d86770c4e0b8e4a589430d42251a12fc5c30f960eaa070c1e9013e038421e8ee709c20f3c3868145044a0e7419c86630b1a1e343c887b10f361c2439482e304be2a5404c8013003a007c04883ab0b82082c2be84ad1c4211ec2ce8e57033d1c3604d85c909611b9604b809b003e3aba070c0e10d8208943728351066e08946b846e581c2323a360c1e716d1038607086c1044a0d4433d833703d2089433186e48d831b0477384e1087a038419b81e9013e08940a183511d721c3410789f510660eac2e0857d13fa19dc31386a113f11c3621e8ef08d833b9c270843d01c20cdc0f4839d09621a04331858d0f1a1ec43dc86c081c303840f4822506a219ec33183390dcb083c4fd40e1813e3b9c372812f09c210f40f4839d0286051438680e10b1a0f3c4fb805101322a562e485c3095a0eac1b0840e93ef2a5474e8aba81c3138421e80e08e1b07a43318e6916811b96270843d096208941a881e90672083c41985c113ed038632e8ef0813f2f8c1da870d013e30d41da80e11922050c3724a3f94a20f1c51f46e58cc607a41ce858d0f1a1ec43848ebd042602640098ee881c304bc0708cb71732050c37240e1825e07a4746814303d20e7407086670b1a1e4c3bc86df1cea2cb2070cb9301c231ea746c12f073a2d3465881430cce310411dce9d0b19027e5f183b5186a3b9c5f1870d013e05140a3812f076a08941ce81e91dda0cdc74686630b1a1e343d887091572014401b8ecb042608ec0dd807501a209ec1114e8d866e07a41ce86631d193bb61da8bc6813f138421e812f076a050c04f8cb717321b960708c7e813f07a41da839d1de219742c68eed0f161e343c88b4d167a1ebc3d8879b066e1b9438487291d7a027c1204ef1824611fa386cbe31de21c341da839b012e026c00982130122077c7798cb71b123af438487b10ece) (ReplayFast.packedGroup 6 0x3c8e2d585a50c963c8a7cec5191de13e6e09e80969f33184c2bf4f97810e3e4e12f8f930ea60ef27cac5790aee0fc41f786149f27012c36b86db0e7e1b3c033841d06f53e4636187509f1f13541de4f8d8ea20eea7c5c6d50eb53e263a187549f0f38dc0424f859db2119a7c1c79b1f0338dc0434f7f886a1c827bec13d0f5d3dee14f80d09c3b00bc70e4f798aea174a7b6c6371ed93dde1b5873b0e7a1be436a8191001601a27bac65d0b513dce0168e569ee3100c24a4f6f805e0fb427d823b06d11da63ce8765828a025a1d1c7430745001627d87650ed2368439b80df000a0da27b6c19704dd3cb61ca8f2c9ed739dc1968eca9ed3051c73b4f3981e23ce407647a180ae0e0c3d083809ecf045c0474f658cc2135c2334f638506088a7a8cf510cfd11f623f847d0c62192c30a432b8caa0cac3474f61828639da7afc1ff01211b4636881569ebb035c2bf4e9186ba050c224809701360eac00d821b1d2203ca771cee300ed3b9620a837a89f70fb477241b3836613ec0c24f5b817e10426d6c56f1b591d7e1b4875f08551bc60e486f09eb30edc361479d812e1e7404c4f57843e08841424dd180a237427aac145028e0a123cec32d0f393d4e01c80511b4d0f861f0840e9e9f3d3c38e4e578e3a012c1d984031cad3d460a083ab1d2203c27a7c6cd04be269a7a6c40707c93d2e13c81489e9304c421c80de9e8f01647a2c05b05093d0e0d489a11c993d0600e819e873f0e7c38e4f3f86be3712030c06105093cf606788c49e7715d46df4f3986523ab2779c5211de53cde14f80d49e4f3c9c0424f35840a3cce01e808c9e6307fc0494f2f83c6021a78bc62d1e2d3cb628c8dd89d3300e474c4f2b827a39da794c93d1c9e39da793ce1b06d53c962bc8f238aee1852790c65d08bd3c7e201837a9e3b1e4c30a857907553c4e2f785750a363c4a78dc35d07553c660dd80688f6715d42f787b29e2f0a8431f402180420672782c1e3037a3c145064f15854209c2777ceef00cd3c4e289866a9e2339bc1cf8e669e1f165c1d54f0d88961852785c39f010d3c263d7821d127a04ec09c8e4f1b220d2412d476b8f0a1d8c284466b8b4619bc33587930ed61852783c3271d593bce2ba81f91de53c161cf8e6e9d9b3b347374f0383fe26d2780c0410a420dd277fc32b0caa1a5270bc5171c2d3bf6284877f0e913bee72780970136016410d82849df3025c77bc05905093bd62ba8ef38be61692778c5750bde1692777cd6f06d13bb62ec85a49dcf18e47224da3819a368a741c4331d053b8674780849dbf1b5c0424ed786f60da439f87329d9b00cc506818b06d53b0e24a8ebb8eee1d1275cc6310cf13abe39f86ca9d3b17f428c85a49d3700f40fb808c9d33075403a43dd87ba029a74bc2b51d5a184430483f909013a3633085e90b213a2630985249d0712e42304e758a020f9c1ba4e698cc217a42c64e599ade0daa72bc6cb0e7e0dea289c1830a25394e0ec825a9c8f00cc70ec3ed06d1380e2c68ddf8742118a6e8c039039a01d24d3c02b01091eee10e80988f6f00cc1b447b38a6a17423d8c1eb1cdd144e289853109fd1ebe10e809a8f5b017404e47ab8caa0cac15a47a98a6a0e0a3d3c05d1cb11e9602e80968f4301446e8472b875a1caa3cdc3ad077d1e5603f8ed68f0301fc70e46c586ae1b123bdc63907f11cc621389a686d30d5c1b4436d86ae0db21b3c35706cd0dae1ab836a86f30d641bc437d86b20df206fc08101bd0dee1ac837a810b01fc042408980fe0222045c07f01151ca639483ad1d751c0639887008e3f1eb438f47218f621c82008c7b100211bd63d886f48dd31dec374477f8f421e023b8c7b30f491d8e3d9877e8e071ecc38140a18f6e0282382c7b70e091d863cd87ba8ebb1e6c3b1474f8f561d823a1c7ab0e850f5e3d783d68d871ebc361474d8f5e1e523a5c7af0ee1181e3d486068e931e9c30343d78eba0f5a1d1c74d07451c863a583a28dc71d3c1d146c38e920e8a13bc72104ed028637180a080231b0c008410f821e023a6ecc03b06e5374e1f08e46870b0d7c1c24d8f86be363a1f2c36107c936563118d9487030d7c1c044ff86c613fa1b7c35d06dd0dd61ae837486e70d741b9452386ba148a6d7c35d1bbd35c61f3847c8f3316f424b87990eef1e6c3bb4d6f8e6a1b32291c04107e2148c1ba479388821e4a6acc21903711e7610c82848ef31de43ce4d558a22147430a4d278d0a16f2658c43d09c6394a362c03303de141c3624c998a4e1592395c07f0e55325e2b785bc934326840df4c619bc6162a61ec11d1d5130e620c8066966700cc599472b80562cca36ac72b0da92cce04286e18dc21cac3ad83be957707bc65d407d83b201ee03d801300f928360258e668e3b012c05141a384ee181c6d7871c8337074c14240178346005c0cd493d80b6087c04c4793887e18523b3c0330d891ca66b783b3076a360a391cd990ac51bc60ed8284813f027c5f2447184ee1cc4391409f813e0eb423846e78f621b9a368c6d10de11b662b5856909f214f2360c4630ece03243d886ef02b916761cc856488e317ac60f4371807207540d140e186ba0dc204fc09f17c61b0407080f5013e3b9c5f183b5044a11c474b80f50dca1b642ce870c8dcb11240a18a0c8b3b10f4270847d08fe0f3c31886e50cee05142ce46d981ea))) (q (ReplayFast.packedGroup 6 0x252c3578984a25b449c1df512b868e0972894c271002d449e71f836aa24b0e2c84251238ce64462890c4330929447e3a584969c2338442e741cd807207326b8c7b71ae23fb288ec03f0119407e025901ea2370eb48385119888604642404137826e112408880eca22f081c0485115898a100c1d98494a22713841e751118bfe0f326d3c0391b4d443e73b900f1d95443630586290a7a1592885c2ad0c7d442601d83951b650e3610589b480af00dc02b838ca20f1774882d01b1f19440e61c837a9d070fb4741510188d20eaa87fcd9104b943f61d784bb077940ae1d7902aa1f73c5c2b550f98866118a87bc1050f293aae1b08eaa9ea3045c221808f002a00647a850f5805e3fc27bac4630ada3dd2879c2050b51259e1cd83bc8323235c20f896680cb01940058190a1e30ec42ee83bea1df0e4454a4f97875a3e5a54ac51f152943b62fc83cca1d70d6421983b30d8543a62e885d5066215f46ce50e78d9e1d5480650e580963c7a871c3910a320dca824c461075e372c82450e18c020f4286fc3d9081543760288e7700760e4c1e590db82ce01da7acc4331eb1436602887baa1af059481e42ef85de3c1a78fc3b31e3d20ce2e583aa8e1b20cc38650d58c3e098a137c29b0c6609ba869c2a71b6907360e6819c8e271c4c13150d1865e1a4a867c3270571433671f83c0a1971204864c50107ce0db2863c50114f14316150862d04dd430e3678064a183184434750bf8ce6169a85ec35f06c240ea85dc7d7004d42e62f283c4a01701e480586f0a16f0be41a84f7188663dc285ac105011142ce09090a4a16301dc2af80749e5f00c479750af810e097c3a99034a15710f485550ad84ce074c0cc50ab89c212c283ec1e120f9429601e90a4a15313541e050a7807a080404850a584020232849c04b21261e6a851c13d1d0d428614f826ca13f061401345bf80ba1d642df8779074216e284ec21d1fb5426e097833302b1426634289588dd7004c3755097876a41c284ac3c712e5424e7c58068941b1e6c7c58a0ca12300dc048508f823607ec046508d822e3aa214ec29d04d9422e08d808c8f5301743d44799812e026409782130f3116fe3ac87510ef21d2c24b8493025e0ffc04e83850426149c2df4a6d897629b2844c6670ade3972297c4f50a5d421e1d885dd078142162fd83cca10715bc2b98efca103146c1028ef084d7067400b818304d6185283fc207012541f619b8240a0f701447714ec38096100c761837aa0f300bc1b44ee39dc639da83bc4d9077941d61ca8dd8a0e70ea42c98480a0e3012c1be506f837a01a2836c1eb010d35c607a8d70a0d700ac0828f4ea0d30da411d845ea0cf033c06488d0a0cb02fc20650638a3616aa830c1350f490e361c68077070202dc7284ee188c63b843b7505f814a0f9282ec63107ed416e1a28254a0b30d140e5825ca0af1e942508950a0ab04f43d2505382861e92030c3b117d9017e02f8060878713641e150518c0215aa827c03f06e9413626e84c31965412e26e815ca0931d5c1de50478646052413e834ea08b17b41e2504389ea068a820c0f71fd940fe02e8380a07b0a941a7503b816e103a81cc28104f203527d2cfa500cd3d060098f40a06f136c0ab5035876240ce2f283be91e723cc21088eea06304bc04e502f875a40b626d83bca05713241de5029857e24b2813c11d0125409623986310ce9408e251902186621a4a4f8c12101191c7e14c80ab0e3d27be206873093db01041ba49eb83e207b466349e993d227ec4f682bd13e127a64f489ef059227aa4f4c2c305aa27a272cc02f1cb2407a058c0b50162009a80fc02f00cd407601980869e4f386c0454e1f8a1e1e4a53cc0331e4d29be2608a6d875e0f0a535ce3f077d26c60198e1e8e6326c43988a6b083a10645374a6b94da108c53c4731884a1cc420f8a6aa03715bc1d886c2a03317ac1e05017825e0ffc24c4f919f220f0280ac3ed08bd404e21983af0e4113ee21a80fb09f5404636d825f0e6e1d4c1b483bd07ce12dc241500f865a088a806c4cd0779402e05e80b300ed40260198faea00f00dc7af50058242400e0fd80928f3f3a3c3cf4e5d9cba022a1c4c03b07121e82232c23b08c940061f68fff86d208ec2304ffd868e05ca7fdc135012d3fe609a8e769fef08646d14ff59c6e0f027f9c04b06f53fc626683ed077a3fbe71f83689fdb00cc0424feb8d261a3413c8e309fd3192424f8de89fcf11240774fe5804e06c4142464d8c9619341d54fe384423f8609d809a9fbf0e3c02b87a88ecf0d5c3b34fdd89ce0f3a7edc05d01313f6619785c9133d3f5e2e286928b8317043474e199c32124a7eac39d0eaa0efa7e9c5eb0f353f462ba85a69e8719243484e9f88663a7a6e4c6db04be1cdc6e48f4306d53f3e21e83aa9f9b00c40f780869f9717cc2e84fc99f121e6a7e3c1051f0e3e3a7e2c4d30bc20eea7e1c3e51e453f062b6865d0b4d376e01e8dda9f7f392425683310d1d3d0e02586cd0e82019c034837d052a3d0a7dec5750b453eee37f87149f7306fc3b185089f6f04f40bd4f098bee3c227dac3a90b491d8e3b186fc9f4317f401f81ff0a323e827d9cfb11c6e3e3a7d8c02b1f5f04140424fad8d9e1c727cbc02b1f2d3eae1d68fa989b63e9e38e8fa59f160ef27d1c11d1e613e86046837508f216aa7cfc44301e1) (q (ReplayFast.packedGroup 6 0x316e62d8d451f1b133488285dd1f19316669e917f18b2350426080810872441a8f9c037021e47cc2f58f2b06ae47b42668c511a5244147c6c3b11f1947d621a8baca3e700dc0878c3d23e617ac1ab8a6f0ea22eac0408439203634928f9cc3d1e5630aa04fc09f23e62b6a04fd1f50bd647cc04f8013007a3e6c5728e3f95922afe71f8a6e813f47cc8fb805d013e2afa8fcca6f1b373e2478f4abf821e17ac8fc836786ae2afc26683ed010210d41dd875306ce1c8204fc5eb073a0eb46cd809ea3f339c455951f79ce217ac8fb91ed15c547de7cd8ab49fc7014449e8fe31b4601da8facab723e700dc73b813900a224f47f181db9b460a140ed807496130ec41d78b0920aa2c4204fc09f15a2422e100908a9ed72b547b58b10a2f70e0c3d28539027604e4378c6f122f545168a28c96a3e3199c0808462a3df32c45b351ed87da13341ab8a6f0ea61cd41b383690006404a8f5c2a70ac547a63aa8a6ea3cf18dc13851e59dce09c4319848283a3014474c40cd807203340e851e38642088a0c8c19117c91c4e3898724a3c30dac6f1858ea3bf1cfc87251dd8a860e128edc56f076a1b0a8ecc56f076a1c8275ec0fb086a3dba4d0c3250d2506460c88ebd1635031e72681a9018e268275ecebd17b9475e32b82b69f4f136c01783ad1f4d454e1f684cd22a547568e88fd2a3a738745e04ebd9d7a2ed28e8c7530e6a41e43aa86cf0ea21cfc1d68ff30832407a8dcc02f236b0eb47f84cd79c3a335a75ecbeb1faa3af45e4514b800e3d6275ecbeb0bd62aa473f8ebd0ea61cd470e8be69d7b17ac73f85eb216600bc3ac8e5517be0cdc8a58ebc8ebf03243af514b84261d6c37987550d9e032426d80a302b640c60229030a20b02048824e038a6a0e122c1c56f0b1907a60f48667020e380a1b3c3a10e6a1c1c1b3858308bd1dae31e85628a5b13d43b5852c9fab17ac7ea47718ee21e147264c419f5a1d520c8cbe5236a2c6c6208190a20b10d480d50378102133421a91049ed715bc6cd4c4198822ed27b1c2811ec5164639d8e4b0b211d7e1f6875e988331045ee4ee38a0e46f2620c5eb188239fc0618e77025e40da620cc410bd600dc0288e992162473427591b8988317ac01b80511ed21d947718f6b00e6452c1ce83ad013e31045e88d9b806a141c0f28c609883080404680d11b360a7c00b85511881452e02880371ed21d947b580c31cee04bc2f583bf206f1d6c37990369ed71bc403a44fb875a0ebc69a4191978a46d458d91d103aa07240ed84fb1cee3dac77191cd00e615848db84eb12e6452c0c851d1a36a2c6c27d8e7700a200dc03a812f018640dc7458757205630c227dc4fb17f540de75480f5206d13ee8e885ed09f547468e691d1075a307a8e8cbd9185a473e01a8ff0a39b00dc75480912397048410544fb9cee04bc7b084fa9cd70efc735823ca3930a0c13d80d0a38f09fc0a451c59b8e1cdc3aa902ea387100c8d14ebd83d23af28d8c13123611e8601b838f0f4147060ef8090a37f1cd46e38bc89c7f38fc6e34fd59b8e00d428381e50e6e3f5463051bd8ade31828dad1b5163500161f6843501f600128dac38f1dc513ee26d8e7f0ea61d6c5d787070de646d427d8c2ca3770fb44ae51b5a1663aa48da8c08a37325c48dbc4c91cb546d607a8ebea3670c9c11151b181f23afa3dcc1430f7203ca8d6c435235946be1098fda8df31be4032c6cf00c946b607d8460a3570cf42658158a353020421a90a9234f406c3a8419b838a066a8d2c5370371468e0988439092945860409160a01f1e948078fda9dc7014401b8ee284830cf412051a1820605628cfc103177d37ee10d809b064609626fbcdf71bf62eaa8cec0171c1a0972010c0150041466e0228f190dd5466607880a51e49465e0f68cc0a32b00cc07f91931b9a022a3b2c0590ec9464e21a80ff08c546460a1809d003603ca8c7c347061d46361d485a69df73bec8c5c28300b61e728c4c21b0135461e02e87a502721e728b9c1f90bfa45ca839c5ab20e616a28c2cbc102122ee21e1c3b10bc20f0a70dc08b1c360da28c1c0fd173d45e68bc8cc8a303086c09d809ca2ff0ec41d78d86a2fb3f6c10d821903b20e3c8bdcda300f52c261d883ad161145e60f68d06a2e745cc10c821b22ef0f5c8bac34903ae09728b9c0990136095c02c813b1b2106be2f981aea2e307f48b7c6730b5545b60198f819f020efa8b5c4c7196945a60fe90bea2cf168c1d4847aa2cb0ed47f95163a24e40aa8b0c4390d85457e2fe90629df3072c77c4c73886a10cc639515d80a21da24b3c96708c5456e04b813f0f3945661f689b0a2af050c04b5155822604d43dc867e83a3074403a4f0d889a3c328a9c3691c7e0f128a8c3af1fe1453e7fa80848dc3021c1d886e0a29b04f404d4ef984ce005a1ebce4f1df106be10e857507ae1eec2e9825704b2026c05e8331054606ba8a5c0bf0509452618380e5061d451e2f090929c8719cc08f8e42a28b1d343a84d27876e349a8a1c34504b945061cb9084a27f1a144bf513d8066449c3cd513ba1d61d4289cc36b1c7e43f2844c1f121113b0e1d98ec2a26f0eb47c74fc587623f1289ac02f014536ce1cb8db2957707c455d43d7843a3f2a1adc35b07ad435e19190d698c331841b5426f85ee09ba899c03f01c144c605b8e208a2715ec289512f9306) (ReplayFast.packedGroup 6 0xd5c2b791bd2406141c3c58f5917ad0eee03690d91e5601448c0869306ca02f422883f509d207bc5ed8cc504a7133c1f6868514e101b678480bd0776094c1fe866120aa1e947ed8135043a01b425e919518ea179c68d4253817a0eec1298661006601fc1b283570ade46f42ed92030a023b8c3c590991eb230921ddc253039e02f40ef8589077634041fecd19240a347a1ddc365017a094c0e785890732198422883bb0a02426427483fc877700cc1dd45898cc241547ed821d0b12347c69485e723d916260f881df0066487428083bb86d6378c2c44253817a094c1dd858d1e1219842288033242e141c6e3859123c21ce42f383a11b96470c75a458d8cc200cc03f83570ade46f42ed92030a0e39743c58e4b01ea03fc7ac875919be3f143728c468777094c05e81ef2436485c2ed83ba87fb133c4a843bb997e433466042539fb608748a28ae483b718041e640bd9e12076c3008fdd017a176c61740bd83b618047ee8c2f1992073c0ed860123be3f7403e8253006646f4280817b07761a141fe858d0132096c04d805b017a0d0c1a482848b1b1a142b785810cf6084c10d8d270d261e5c54887430cc62bd48728d4e877733240e7803304a646f4280860102f63f74615417b9f3604f4272914d0eca004c00e805b0dd6086c0cf8285048a0a7c0bd41db83b6179c8fe41db84a600cc0ed836b237a318439d8737073a392c3aa8f6b0776360a0edccc9039e16340288f5303a200e48c080cb0d7e151c6ac81da8d7f01448c08da30432394c0b2809c8b3b1d4c1e1458d8a0233241298365213216340368d1b1851163666481cf0d7e477c1b285012132094c2b78ee31806198c2c68c250f160edc342874d1a4e16e410985271fb6167235fc3651992140484c825321821ca435f916d1a3d1afe66481cf04a614041b2909921820e644f98a010e5200cc2b7916d1806198c72e858d0f161e443a68761184a1a142dc85270ace18ec78b8feb0d7e0b4c5134a01868e397a4f9c2470436092c00b869313e63c5c50186a31401430601987a51fb604d409d824704320f5c77c8bed0ade1b8460191fb175142660e78f9b20aa4534009801d0dd60e6412390fb033d33267848cc90c023f7412980332132141c8de8d249ed741547b55099a132332203ec601072e39dc03e816707a142663008fdd17a90ff61c5903f07fa298a664cf0919910eee1dd8c289b07360c2f384d9242133261298ae5999200cc8de850715c93dae8608d249a370ebc8b6406d80da360a664d1ff1991337e7718cde95cb1b84660425383be07c490c81cf15ca094c680c21d0bee095a572c1cf0c023f748ef8d0084a7077c90c81cf03e22b940e88bdf00a246041a38ff704a5340e028918100723cac0e78d03068e076c10c825295cb2fb490c835715ca3dac5718d15242a346a7b5d0550f4a346c6908135241e10e46274ae58bb615bc0e781f103be00cc7b590c10e5242641b5873b0e6e1de43aa8ae51a4e084c129834718060eee26383baa133077c0f881cf1ed643041b283990a021bac8c0869321322b9668b8ae5242a3472860c4e321813dae2b7803306ae41548aa921d0a020dac399873723ee3daa90ec017230e099c5ef521b83be08742fb921304b148660f78bc8a42f338456c8cdb1cf3474473c5215a3a243c2860cf9b196204f421e914d00b2103c258821b218145160f790551fb633046648cc504261a148a244098c2219d202fc05f08120e122c4c56f0bb61622909c347157548462c5839d0775483e03f91a7a34e43c2906c1f117bd482e1d0845ea413371c5e9520787da306a75bc5071b8e478439c83a11b963ada2c8c5070b22371a902c5e72199480e2ed8582a403141c8dec5db237947fe2838766a3fb176c61451fb8cc603f472e406d8bce01b28efc34723bd47de3aa90f0a19b0eb426690cd1c8d47ce2b785dd0b153fbe7f783be9c3700cc1f681091c35477e0fa825ca113042484451c387da36028a2d0f1076217748a245258ad615a427c85249b930ecc6e451aba3be1cca6b8c25f0e6a35c28c8c1051d4d458607b9153826246aa753c6611d4d441e1f68bc0a20b110c08c847ea207012c8814e798bce39e204fc09f17b943e62ee91bc94d717741d88a6a8dc317743704c39a2ca012c61c508b898a470a04fc09f17c912fe25f90f89e53097c3a98e7880db136403640cd80a20334794506d8892464204fc09f17d600cc836825f0ea617ac73c5083875e130471e50378dfe06fa7b5cd1d15963132175c31f05d63ab22b9c3b322c110de2b984370d8506461d881909dc70ec48b645718ae2420a741c29b050938fe0f78cb898b70ebc6c54c598a021d9a584c1e3198d2bc601e908a86cf01741c18fdb036e403a087c367021d11961f68464813f027c5f2446588ca387211dce1d04763a0a565c3b722c106462b785ba813f064458d8acb013d2bb62ee8ee295972f745f58acb007a3f545e44acb97d617ac01791531ce22f9a560c3b11fe12afe09787a486cf004c7fd409f83222c6c1ab809f17d63164584836715e217745608013007a3e6c5658abf15d92b062ee810f1ce22b0481b8aea86cf027c5f58c590bd60d9c009803d1f3638fc7b5436797d6027c62c8c5b021e2c242f5836698b739c45f5809f15c631661ab8f2b006e30f408791f318b2316c8f685dd19f5)))) (q (q (ReplayFast.packedGroup 6 0x76401b91c115d9384e7098bea94d729ac6e34aed806a2bb2739cf59025a03b2729c3ed164d384e80381d983b22c6a66fc10519bd07660ec8e1a8a4b0e5c29241d9a282076470d4111826a04426ebc60d1c2507660ec8eb51bae2b745f281d91bae3fe401990d917be2fb48c1808b04be16725d1cba301fa04245d549f58d0a25da0ecce1b03b227d40ef8e72877700cc12f8735010a0dac1b480f51dc507661dd89f515ba077c0ec85fd04ba0d148ae43bb97ca394c27589f5176a0eec86c91b7006607641c789070e520ef43a9825f0e6a40241b5818b17a9394e72989f503be19cc2fe84f11a01394e56e89f5976a43644fa8be495cb2b9489b4d57820a30aa682c0b3029132ae3399104877701440ec807b077646047fb83bb1e5645f40ec807b01961044028918103b6436404e816502ce1a4c72985fd184e30d460f8c31080613046ab43bb83b63b2c10c8beb03b217f40288079003201ec86c809701663414068903f077514967658219222239dc7a990d903b2180403d83d1016632ac36c8525207e1834250840c9eb303cc07682e905da0972793c6771577182c2bf49eb957627aa682c0b30bfa034415282ad04ba15ac2cc83ab07be129c20649eb93d6341277cc3ed18593bde0e581c305093bd61b583691dc714041f390729dbb00cc75bc08704be1d4c83b4eb583f239ca74fd19718053a3e1d683bc9cff002478f41b59fca06d41424e79820a301256ecbdf03da2f22564cadd03da2b22739c5fd039e146c8ce915e9cbf43dc6114d018b564634680847e9c6f03245e24e1b83b62faa391c5fd0b56169477a825d04ae15dc86987229baf07642fe81fd225537460fe85ab0ce23c8a4b3c4d30cca259a6e4c6651d3d36ce2708dc29b07100c2618d578d0a29ea6a8c3ad1f25347e1d484809933140464c4d1b8ea640b2681c66508cd340607a90c682eb13840ba4cdf81ee31e261bc0ff186d335e65780ff187d33167da8fc298eb14048b14c618ce616a262cc5fd22dd1e5e33990728b0f040c60541db98ea161c03681d903b600e43cb8601072e36cc03d805318c2077c6558c5920a132ae15680d098c3095c12e832120791e5e5f2858721b231d490689f50f2d1d360bd8e7307851cf678b863f0c52067a382c3250ba5076e63a8033198a1c140ed8dc70e7a3a3c045810317bd076e036858718ea33143a68cd703b62f4c3a6c58721b233143a647058b0e43646628c7500da00cc66f8cd70e0a371c283873d18c23a3c04583cd1955337e2c390d9198a01b401987050a0e43e45e34cd780660e5c9048f271957467c6014c618bb21804630856f19553326210891a998b2aec63acc750b0e2f943008397079931d63cb8c750066021c12f87530f1531d62c392191ea60e5c0368bb5006631d41b587370eaa1e2c5f24c758b0e077c90c806d1ba201442808ef901a202cc04b4c4788ea0fd2572ce3720112afe02c832315c91d9e78b80168b0f055455443359b22095a10acdb50c7e18ac24041f5868a096a0aacabf0b0e1d9c10a82250c02073c0e88c4703ea055419a4ae59d06067a19ac6010066021c36d8737136201b48e983cf09c21b6c36786d70e7e01b4112803315ca2f0c19a8bbc988f140448f919d0b0a248a57ac38b0799055601980870dba3a2c36d86cf0d8a1c740518045012e04bc0aa8cfe95cb30e45de4abf8b0e085430083cd00da2afc01980870db61b3c362838b15a31c7465f4abf8d8a2eca382c06d1901161e10a87050f2e07c40ef806d0c02073c6fd825d157e29e42808587002e23c414d82f5069d2afe0e7860104ae08646fd80f717be2e7c82c8ef722b50cd60198dc882ab040c06491351dba0554023804905220cd438c4215842a2f92538c73f0dad289e06484dd01ee280e0ab8dff010919fe08c867e842b08545544a0180b646924fac4db00c238f210ac21513ea3e9c5f149f580da39e464549f3a3a21e6a10ac05d0f2e27cc3d682150bee14d47018dd70ba927ce10e821597da0ddc1128abf04291e5e0368bb48e0b1b145e442158d8a00cc2ee90f10ea61d643aa875b0e6a1de436786f306d6028c02480c91dba136c0ad8291037e1bec3c187050a5e064418982148f230a9c1a7478f89b638f23c5c5e71cfd1d8634082e30d461aa44b94111822205ca3a6cbed006643e435fc5071791164615683d68b131cfc84b43fd889e0eaa1ddc2ad0db1094e8728d2882f7198c90140bd83ea3be203ec7790eb243c2036c0bd0cc201b43008f0900fa073c8ef83bb02f627d412984bd08660fb4019906884a7386c6ab417b8c02073c8ef83bb08a2160433d8661006646f42ed908904a6140453083b5076e05ec1c58d508777077c6fd917504ae08641eb407d80da3c2403e8601017a07441dd83fd0cc227d42c484bd086616446e387391b9640522c8cad919b616368d58e1c8b1319840198eb719d50ff63308451006646f490182530a0e1e3c1da873719ae2b421ddc60103be37ec8ba83bb038e0f5a1ddc1df242609720e8c38b03b501b605e806d1e5643648be8729077607441fe82538cc200cc03f83570ade176c9018e5d0f161e3c361873708aa0da20e8c36503a2032c86c8f2b00a2460434980bd08a20fd4274917d03be07c4681825307f90eee03690d91e5602f433083bb0b122f6c61485e70b211626330803300fe) (q (ReplayFast.packedGroup 6 0xf224f1c221013912ce308844522fa12c2257c4af0966111c8be49e1834e089c6f944918d4e2a2a246c2dd059a2872245cb5b197112262448a0513c6124450744898916278424489e48917122c2468a0694430afc16c82d1144127ae4f58b5c891f03242474db78bca424a6acc02d1b6d280635191148387070c6ac41c5838a280262cc1fd18b115ce1ac85728a2b07ac71f40e38a2a038a4ecc62513b10f860fc915e817702ec1f04799876e1e622dfc3b70b7d11f61d4847ca36f19441d551aba046434404d50c3837a00ac79786f70db6002c8614dff9bfe3fb28d2c02b1aa2269a8d1c48b180d467e1d9804b1b3713046cd519d898610e47fb50e1871643820c8c5dd0321465e1ac91da9db70f9c76d519580663e0a764cec90aa6254a8c1c3951cf541be6f3902c8a7700b483745038a1e140a0c1c03f2035038e0c1853b01c5412e1ec8f24866b1eec02c821d0bee37ec19a44538ea6114c8434fa583b6027a7a4c1bd1e913b4e1d68fa494ef173c708878c94eb184c30583f694e70e447694a458bea3f72521c33d0192412a520ca41148629143598a7694871a643538a42948329cc520869d14e92c260f58b08a1b739dc02890da923b247c4918585123945f62e4916f865e1a3a8b6c32d0445394e7298b20a2cb3be460a4defa25e45bc6f7916522d945be34f86a70d3229528b2c6b90d4645928b6c69f0d2e29428b2c6af1521445634b86a11495366e6cd83bc9d773c7c75d9114a2bb045c6f54f21a09e168c1f38f20a28b463423f438187b20e024f8c20713e1450e7ca8f1aa257395411f50d9822a1b92854d15702861b0c02d91b301353b5676a90d883d313542f590a90ea61c1c71781e8a21317c41e7510581fe269a87dc02b0115377e08a90a48113022436f86dd1c96372c6ef858ea1f30a9c314863e94af09847dd81c093b30a34132477189ea1dc24e8c9db13b21a844e840b5816a295c52486a71511295e35286bd14ad02d635c86b70d3e2932059c0b3016a025a86ec69712910f763b0897681c715dc27f40b98172038c1ee50d986ba3f3a196c099065a025a866c0ff0109427e1d68fb2a13318ac31f4231921224141188902a12f15d46894fc99f92446a844c325063e196a83cc05d0705415e0fc81cf0a36005a828c11b20fd40de2ba8fcea05b076404f501b8a320e1c1b950118f0e1c5253cc03314f2021c07a90109f97032446b4fa98a32168a7ccc39b1ffd0dc6101851b06e13d262f59092925b24b449982c91291287e16a82c3143d3b3608180889ba707ec0934da1883a0ef257dc25f0e6a1b547664a9b9f1243923dcc38720591d2681f84db20ad1c661d68fa88dff08742ba8fca8da304c421c8ec28d8711243dc45b989b6250a046c207011914e618180168a5f3c8c33785aa8a0b01741af903f0706374c29c909e8a07145c78e400f81ee003a006c007001a406a247c6d100d510ee02e81c3039610ea007cda11596003c7a44467820e119a21dcf55012d10de1a2863e808f011c0bd8be282b70e1c54a4047a07a011c0ec80cf01920e1c4684155881a02fc3d240db8c223e62024c1251189011e0ec8047155e07640ed8a92808f2a6c0bd8047181a07640aa8b22808f2f842ee83b10ade0764017815514d60efc3a9873506d61414281802f07620efc3a9873506d61d643bc90790eb61bcc3aa874f0d9e1d441ab805d044a136c064913507d201ac0038049008e1b0c38c84371652455c58a80db0876056c3a48291206d10de36184370e921e1c37f852f037e16e414b848f08591c660ae815705220c5438c4a9b83b2414454d81db15f541460ec8b2502aa303a373c1030dce022270fc5171c3d3a5e7aa918905091b860f786e0988303dc63343b5839e146c3914329822e3d9c221801501da03c41948e9682f72ed48448be520a207640bd909721320ed455b8f03155d0ed61da90cd005a43646208f8ea1b330447818c2ca19b2f3c7818bd8a133076484c8aa8a18f15e415c509783b22f948448aa90bba012c3cd87550d9e425c5e450c19f4e2aa20bdc1d9155241445f2908902f642645f58fa117c142667d38be482f7401487887531c5e42646f5809303be4304576817b17fd43060bd8bcca13343c43a8873f22ca0ffc2ee87550d9e1d4c717804b0b5a3e9c5f089b503be47cc280904f08ea11bc3a19099095a3c6c3288fbea1332f5c84bc02d014542266ed9050a0e70a7c8f25051a0a22f9282cc449028612ba828cb1b03b22ed455483b51f5300ac7d449938a02459a3a1c74321c9263e4c98585131d40f60ec8aa8a05b14641b7501583fa146462c500989be17841e24ff7876a100c87286850e8a1ddc24944978262125a7f2c449028603b2753c43501f63a9a1d1c3a321c93c2e0168f0a9f870a5c0df44678cce119a7c9c63304e93dae0ec8aae9e171c740f78f0a9eb3379c60a4c619e4a31827a9c0011e3d0e4e86e83928b5f0de42d78a6e9dc71b9c043439380760e4c83d47438e8647a273fccbd03de2d7a709c82f031a20ea05bc0b70821346e2788a848eeb33f40f68cbc8dcf097c68d452583fa450a0ecc051221207645f040df880604c48d1843901f21dcc3ba86e70e8639fc06f41d98a4a376c0ec452597920764292803700a242447548ecb1cee090c0af80748a4b149486c8bec8a4b0d942928e1317ca) (ReplayFast.packedGroup 6 0x1c1c26986611cd3482c7344b77854609447154b438666176411b82309093461458b484790921abc4234b1f968639e458f8b76968746145a14fbb87b60fca6cbc3230642026a18ac0ab062a1c6a0e0c29503823eec4ec45b184c216c46cb51fd88ee3822750c16b1d410d2e151824d069547ee2ab85aaa3ef10f423f45c1a36e1702099c0d902653d1e7a3809ca3e70a3486a51ed88ba2eaa52bc623031a295a887c5210b492c7e0838b1e9a0700c40f6808696d315d42f785ce93fb135c681460583c62d7a285c50b0c0a143231bcecb035a443a245c48b0c6e2da2245c637091527e64fc89fca3d3472c6e2443f874a10fa8f3c3ed20d147960f1915898c3080c63050c395022a0c3578a469feb3fd47974fd18bd607ac7c04d558bde3f421b6c3e706d910fe8e585a2870710fc2208d5506de0fc41c144ff83c6430a1c1c3a90f2614cc27f801d0705474e3a981df077528665448a8b0d5e293250ac0410a27148c28f851306ea27ee3c983ef1d823c6a4fcca1513f61a5c4fc4a158d461a7450a49fd943227f43578a16974719cc5d151cb887e140a2a9c55300f14196017912c8cdb19b43388eaa9eef00bc7bb4fc382421e5a73ec11503f644722dbc64d1cf9129e2539064862f069c1178fc2856306ac2db8d8c82670c641588133062e1c9a8a2c1a7045a06fa7e0c7070e423f0423150d7897610cc7c850bf9ce23f7481390a18026091c04c5073805a3eaa824c44901d93fde25d84332091073e89281ce9fcf18041c883cc894b0f7c252844e91e723cc5a04f8982323e7a7bdc40707093cde22283aa876b17ec28b83b50b4d3c561968148892b0eb420184c109293b9e2f58f829ba7133471d40b18162034254ac395152911be23a846f08f23b126d2c9b51ba637aa55fc5ff1b8636941e6479588a237dc3ca437387220dca1dac66d0c29073e0fc83b4838b08740e285f7039e1eec04d825b0026007455f4da3862a36ac3ab4a3f854e42623abc61f05aa0982378c2a1147d0c0e18187a28b6b18b478a40e581ca38d2139c62d054209ca2d8c77f0e2916be75d8e0f0b4d0e764da91cb1bd5072610381210ce6451203bc12120fd015620183a1073a130402a8777092616c42da8a6f1f120de202ac403073a1d143ab85ae80a701dc02a80530de101de03b80790392368a740c4c31fed396e32e8ee086db14041b64e4588e60fca714c1350f5d064629381909c4713347704dad8a9a0f326d3c169012d367e271813d1d01352e111809a99bf1a14201896e99af39bc6cf8dac9277046c6f5493192620af449d4c5d89560cc405f86910c22104a620c97312ea1a5c4bb436d8066388c1b64c3f86c20d7423f83fa987707643ff83528cb7196c7554ba39a3e42fa598c32104960d4a4f0c3c709e127765b28cf503c6330a22bc45716f927466fb8b308917122c0f28b4e92c7337c66b48f3991e07bc64047ff86460c8412b47fd813e34ba31bcb09091516a6272835280df0a7c03785a90c6e03441a08da28c6f16a40378f3706823a0a22bcc41193d01ce03984568b530a7c068816523c10dfe1d385a8852f0c6471442718ffa009a12bc0510139048e14b89e080df048c0378ee706a205c40b588ed1e2e23ca0e6c17106a1048e14f8e45024506de0db8c09020e040461f41b98982396a0dbcc09195e03e463c4197836e065c64f80f918cd06de6a58c5d01f632520cbc107020230ea091cee71c1a01cc07a907317cd01ce07a91e512c501c6191814880df0a7c0698257053e09c430680a70c6e18b40cb8123214206dc773807300e201bc0688343039a368c122819303720dfc3ff80268247095c0b581231bb6428212bc29f01a20a7c13886370c5a182470690a1036e474c0b8834302ca05ac77b8fe70d22369c12789d0836f277407a819723a62e8c0db855121ae095c6d38f7b0ad544a608180fd18753dee14f90731c8b05c40684da781d600848504181830206720dbcba3053e479c0db4ba3839e42820dbc9dd053e06dc2b18a3f8c5a44a486241b7836e27761228f7b02ca026a2b5cba323d22c7a12bce9b2141065e72281970c6e0944127829f21421bac6d380d2832f4284722862d039e15ac2b48197036f06dc12b49d593aa28fc60449d58cca198c6b249d193a22754358869913ad27564ee86b713a906de19081b71d0503560b880d4a3d32e8c58a8101164d073614f80d31b4606040e6488d88ba116c44651e588ba116c4ae4801882e1f4a3ffc8010ffe105c40351e180b6025a8efc02b1c75476e02d82190139474e14f831f04e2182415a445792c623bc22b88ec92c723d44b1845912e90dfe1bf840ea387105c4bd51c1807a023a8dec59b0cf545be2e482228b970ea425a85cb22dd15f62be83aaa2bf00c471d511589aa40e60828e569f33133c33091929f0b38447a14da58aea087437f85430136174c6d285a298ef014449e807700f20cb40598c769da711cc1fa4ebb8ca21a3272bc3ed1f323fc271fc3911b79380626a8f851f1d37ce3d2809700b21042295c2a7042914a621c81311d75068e294852b0345037e1d980de89fb12847ad43fd804a0614309860f09fa0ff2682c4a3029132e603180d489cb09fc13c81dc8967139409e876501360f3c25784b3081d2d7681c8d0496b704c407b8e01208128760158e5693cb012c76943c989c2))) (q (ReplayFast.packedGroup 6 0x1fe2132c10d0f9504ce08681330f95042e086880f10b619141ae87fb0afa0a5c06c87270dd2042c228845d07ea219a099c7df0d5a02a40128019003e008c85d86ad04c203d40a583a5004605a40b880ed0f821f8c3de813303821f22099c0ab064a1aac3ee8645059e0c6414b81330e4a121438f89a11fae17243ed81ab0f8d09868ff816f0f7d08a618f829b05ca0d320e0c3251c15067e389829682cf12840a440a98152211c3f04151874e0e9418f865a818b0d741b0877a8153009400c81510152069c0b38f17033e215c31290f9018a22220cfc0a9034e059c30e869902a2009400c90f9110a03162b0854b033e03120b3c8930d32223a062c0c5115a22ec42b8829116a0a2c0c685b31c9a1e143888264818b1a041d385cf0d32190c42988a9104a22c4145818d09ea06a406290bd112e0f4c364870f0efa09843318508818b214c14587ef13b207045ed870f0d0e031438d40a98ab622242a7921d0ab602a40d3887881531a6c0a8836106be21fc2a2855d110620840d48f17109a0a2c0c6816710f6103c85e84fd01521fac40889d9063a36aa0b3c18d051606a434d887f0c36190c1e981670d8e1c0420c8261037e1fac15d82250399059e27a860682a3043443a869910e2053e2ad8864821b0434340869d11820544904410d821a230c0b388a1066622fc1498229115a221c205889b24060d741b0814f0b920a2442187890e02105c449855f0ef6209c42b818d2289053e08688c302ce228419988bf052608a445688870816226c90183c706ba0d841af832b10c2105c1cc889300c6151c2af877b1166209c0a788568513480c2d685c90b8a210c45981ab1b1908a61998167110e059c19985512405059e08681670aaa22220b3c10d115a059c45d81a71126188444485610a9620a478b88b5052208dc0d4885709ea06340df8fb90f061bea0d3c35d06c2486a0b3c10d02a3156c444414f83520af452b410d8d6a485c0d3814f021a485c0b381510452156c2e3888b081645f430486410caa442c2ae882110f222043f5887b10ba220c14881a90c3a02b41e98311208508a60a886b306c60d7c904888f1152102c2e6861d110a225c458856107a613d44128f1710a606343ab870f0e2a1b243bf865f0a11054635986292216153c904888f0fde102c90c414f821a485c359814f0452059c14481512412156c44541518d660e9c205902302a2190416d82a90a82153c2e842db8ab6152c87442a98b5a22144108879110221ec2e2861d07a61dc444142898ac2157444242298d6a069a0a7d2170d6a053c0d3c8a30ab621fa0b3c35d06c218ac114880707e5053e0b392170d660d8c1b09209108a20542058313112e02bc14488a90aae18a4412910b1bea0a440d3822d0fde217c0a782c3062a1cb2144c6b3110a15844128f170522069c429818d1b4508a61ae836108ea20220b3cd2b242d05461988d9c821b487c44886af1422043440b8854821b03d445088c11c8a0ccc90182db0d5e0d741b0835f05124354387810d0fe244c444c83f90c1218d48be88ab10860c4c68288270a920aa4459816703561c6a086c2db05124354388872f0e2e1ba4508845107ce2304199920324160d741b08151021a0fe4304917d10860c4c19f82291361224607a86af074a1204448845d17cd487e07a922314221acc90f845d111e156c43c521f81ea488c5f343fb8c720fea40bc0f5074a0d741b0921e82cf02a405780d102ce205a682c313051206340d3822d0eae1c3c388871b0e5e02a4057833f102e052c1988d04a44b189c9075223874a0d741b0921b0901228e91188bb0d7a228a911c6b30d6a227a910c273214a16d2722c3a5004603c472280ec9183230435786a31185487e3bd84809bfb04dc6fe4199804a00640cc81a0a43b156c440440b86c20d7c20547838f06176c72648098c560fca403c3a506ba0d8440484810d5e201c90dc62b07f1486620c8896987f0e943158c3e8e7b009400c82a70e791c161d383210e0939fe00c808e9c8b128c6fe4e139cfe30526d3c01f1b4d34ae2ad87ce8b8f0d8c1af85c71b312146709818903162142450c8a1117e1aec4514c958c623912460c8c10d3a22fa649cc931a560cf464a4c9386720cec64952178d5e1f7a90ac0750731484e20b886691431abc35a88a08fe31fc435787e8a423105c4344de184f63782205c49f0815483e3248eaa8eaf0a243ab45d7874e2ddc1518b310bad211e34b87de9087211c4214827904e20a20ccc557033122ce45988b4904f207c3578826916722cc357886e910f219444386af111142261d383a5054e42241a75203a40622ec45c86af10e1483643f88890d622212905c35d17c1482690486a70d66230a904c8bd0d3a22ea902c6a70fc5480e90188750d5621ca901c6b90d6622fa81dc7df0d561f82213c36106be1f7c213841b0f7a40ec3e951ff804a006400f8023217546162f28f80a0d3006404845a9854616a2713c01901220be40474b1f8aa21f3a50bc1bb018601d2509c11b011d28461ae83f48afb1fec42d82cf10e90656223857c8327064c0ca8026941709f471349cd857a0b544e640df898a037a504c1071b9112f621984bd20d121264248b1f0206041c593491192222824507869f1415282635286b7142d24465088a130d422822480c91f120208bc4884e799c5e) (q (ReplayFast.packedGroup 6 0xfb45f841998d3a1a8c4c041919f0e40220b8c93911e20b1c497412380321e348db869081e301747ed821303220e12054d11b14e239ba012c02b1c6643ea011c0f91759007e5d08bef02022fda00cc0251a56007c00c87ce803f05c40114019804a0d741af8023078e006400f8399216242f40cc402581e202a43e587dd004a1ae491287de804b03c43e592050fb9008e07887cb004a006400f8023217602a409186bb035506663ef88010fa1048e07887cb01521aa490787e281e302a40788631241e1f8c0cc81230fad05c6054835d06c23252091c0a906ba0d8464a80f18fa2009400c801f004603c40918171217506ae31387de82e302a4324836306c218543138426824702a40788fe90fa619241b183610c2a189c20b87de81e302a43f180f10fba1a7c86987de81e32c7c0cc87d70fb21f3c0b887c701e20ac42a387da81e305c43e38d2b0fbe03c43ec80a90f121c0409184250f8a1ef412782fb039905c669587df04960c840b884250f79066635086a50fbe34ac3ee40f181521f0c0cc80f10fc606ac3ee869f0fbe15843e741ab8abe1f3a0ccc7c3015206ac2a4855d0bae1f7c1248199241d09263f186a11b4e1f5a0d5c7c3074e09240d585ce84931c1412482a30152007c7a18f9b06a509261d38251049217440d5c54d0f9d06868bc8b6a833302a4319862f04a21524012801901e236a47ec85ad0576389c17d866d0342122c41e882f105a20ec14781ab033240446c6417182e236c2114c40f017e12c20e1c3a91f7d05960b2907a81b301fc06c41c1865e45ba0d3c2d3139906960ec8636833f081c7e141998c4a098a0b5c3611e6d035615280d4818b0ee40624165a1b60f2a0b0c2d9091905461d9908a829f39f4748414d80660daa099c30523f9043602d81c282170f7c25340f1864a267a076c5dd2351017e13e805e81b30eb459940c58b023e92060c0310dc1011e0a58046815f0d648ec40ab87524662054c7e1015202ac0128019003e008c3ef86ad217502ae06280af0156030415287cf06be0f1c1ae8c3b073103063e780c5078e02bc055835d0032007c1af80c116ee4852062c0c50d561f72062c0a9207622e2054cd2b015e0a9c05580a906c60d7c06c9089069e09fc192831f0e0a3aac78b885910c614f430b86290592222c2b080c481b302bc15380ab0152482c1d382bb0f9e15842a585551e2e18fc39e85a30c2e182406283251c561a3c2e882451c36389c58c8851104620740c7881a818b22f441588b7115e21642c2828b031a16c2057c0af021a0314425861f029e21c443285610aaa152c40f886d10de0a2c0c681a90b0a13d47dc85e30a5902be08680ab240621cc356886b015e278444340af821a21cc356886b018a212c14780a910ee127c2518869101e02bc42d864505920362057c0af021a21cc90180a910ee0d8c1b086551bea0cac8be85ad0b8a210c459831b035609dc3c38d8d082e21b431a886681b30434054887710e61ab4435849f10d2128c1ae80d9188e484a06cc10d101e21cc062884b051e187c0cf87fa818b043478b887301b221a4062921281b30d841b180a9021a21dc0768df51e2e21cc356886b01b21fec1af849f18ba364c407810b029a1fa2076c10d01563c5c43986ad10d6036490183a50c72120444383c709e5036608680a910ee036443388730816484206cc35d06c211d41fd40ab84ca04cc1d280f1034e05bc24081510156030605487e281570d0415d816f0046069c0b883a502d203b4153801f0816030414281a51c161f2478b8023074a03b4055880d0fee213c06c91ec8157008c1d280ed02c2059422e87ed0156204a0b2cbab01b21f020b0c7f30fca02ae18c828d015636ac8f9415182de008c00c808f074a05a407684b70ad60982078c13301520e941b0835f01e20a041928323063e05441a088a710c62064258862d0826216444e82c9234503c60b08133054e0d340b580f102ca389c17c8133004605ac90580250032007c8ff81990ab609c20ccc1df0bb20d7c22d855b0796306c5939195184505ae1d2811f08fd0596099816120d2153c1bf816502d60bd40cc848b10721f9c0e08423106907061ae836110110596054813302c2153c1bf81651e2e0c320b2d069004608a40cc848b108237f40e040f182c204cc078906902ca0e9c2d382890915059641c86b1107d03c60b08133054e0d341d282e705f211fc61f829102ca03c41e7829281e3008c1d280f1113e217c14b880482cb006400f81652016158403a4291879e0a4214bc88f1c0e2052149c6b11006223461185ed17ed0a461ae835f052505861ae8019003e0d7c148816120d239fc126816b079e01d4149c399241905860548291052e0d0c09982a702c238c43474161852204cc1d38161048a17442a085a30266058412683470e7a08420b0c29302c10a5e45e86b1114d0a4e09982899e2e06620b0c3a70522169c1a38133054e02a41d28023218a0a4c3d5828902c203cc84c83a5052d0a261a380a9074e0a442d38133218a0a4c3d583a508fe0a22148c34702660a9c05483a5004a0064011854f049e09441bf819d20d21bc4148816105261eac0799099052f11ec09542939082216416e89ea85230e9423f82890f56210440582df13d50a261d2802301e20a244f5856b0fe90a2614487f5059e20c2144c2df059a) (ReplayFast.packedGroup 6 0xd0a19fc33f205909961328e1f06fd0a3658d81b186fa06c41b58581084e2ed414683ab0afa2ed42d8828c8757160483983ab1ed647321d5d07315bd0a361468427176a127c27e8395075513f626d83ad077a1d4439f8aa721ca2f5a24fc3ad19a6136c1de87510e7e1d2c8728151159e4234622436b976a109c146836b093e41cc27e85090a8b076455b4509873a13f62ba85ef0a323ea482784791bd5127e24f8f7309fa089412584b089fb127c7b9824b0a91127e1258d6886d70dac26d849f0a8a142479684fc8a8b100c01f80c921ca1d143ae842b07ce0dd428c8bd8893f092c674436b84963352146c427176a0dac24f90731ed637ac10e87af007e0cfc2fb828d08ea43a41ba85432265127e5da842706d60cfc1ce9073067e473456f436b875a16e411285c10a8a136c1de875b0de617dc3d7836b0eca127a2a2c545159d17062fb83ad179e136c06483bd0eaa1d6c36786f300d606ec1b545b9867e0e745e744b189622c022a4d1cd1601109e2a48bb5238a16e40ec8427176916e61dc85b88a932ed41dc8fa70b7211bc2a445b98496027a2dbc3b9013d15261dc85488b0b132480c8ec7236115268168ab68a13092c56b41b186fa06c42c28bb50a920ee45e485090b0205ec1ce45b1a0e62aa2284cbb520e6177455784db210e1d643ad8e550de600dc1dc817b1d5201445f880f5024214245ff4585976a15242c08bdb20e62ae460b857d83b20e722a4c54914d62f222a4d1c517b514b60168f48893f051c6c841b186fa06c4296849f077215240ec80c68a93152410581211d522b9a2a4d091156d151e0bd809e8a5b06c45ec447fa05a031c04f41b183622f22209c33d06762fba0d8c41308fe07fc1038351176a0ee455481b109e214b45f784df0676250a296c33d0b7106c60ff803701633da40288ecb04463b3c13d81b1016201d223fc41321222aa2209cbb51f4e11fc02580630826146482780cf1bd611d426d8fca882707fc209447f976a3e9c0258bb5077211fc7d0817b182d11fe4da841286971ffc1a5441397e2137c209853a87f719cc10389f1024200a477a437d86fa2c6c23f8be707f62ed426a83b90a0511fe5f58bb517ce0fec296854708fe0764677447f8a0e11fa2a3c3b9205a15160ec8cca8a5b14b47ea8be08a8313ac3ea4531875a135480c875b0de603ec8a9452d877240b45e74509866e41f450b815c8a070e5401b805112a213ac3b28e5089fb0e5483a81d90756333476485e519d912c60ec8d2e894f40b466a449fa0e62ed21fdcbb507f62aa222ec17b15b5116e22480d714ea114e2bf831487f741cc5e4436b843a1ebc6f580f52136096a063c17b162501a6025802f13ca446c03480c706d50e960bd8d8886fb0e94229837d07f63cb48038b5e87f7401c1d6845a86fb0e94229837d08ba2ed21bec1ff075a2ed42fe837d093e00fc28c911d06ea16ac07a83e707f5127e56f9073179d0df62fe83ad176a0ee41b2913707320df4246d1cf154d0df63aa86cf009600bc78c837c88ff44dc01a912688a70e94229900716c90df63a987510e6a1cfc1b58c9906f9114e1d28bb50772114c5ab8a9d005a1c74365873f2236149c0bd86ff1725114e23781ff0772114c5da8fa7156511be0ff81ae88a705ec4da8d6687a710cc201849306f21a042938b68874b0e945da845307a611747968bb5074a114c1e98b5e88bb2c648398a9687a70f4c1efcf2d17c10f4e5da83d307be41cc55543df976a0f7c55443d397962ed41d68f8f07a600fc28c837507ce0eb47c787530e0e13548d6845d011a04545ce445d979a041c4fe445388a63cb46864453998633d426d83ad077a1d543678d5915c50e961d28bb508a62f9a22dd1cf1631114e1d691cf226e1d4439f87530e0e13541d68ff107da00048d68f1f173a3d845eb43a5976a0eb41d291cf084f3e9c55343a5884e40bc3aa86cf074a2aca213cfa715a5104e7c590448817370418a43fb8cba38021efd1371f1635621e9cbcf0eaa1b3c6ac8ade875700dc63b43a781023dfa1d2cdb917ed0dfe33985a286c7130471d41938bce064a1b0c8f51f2623920c9c4d3229d006600c8192832b00640ca435f80323c3a1aec0190b810d3e00c85b6869b006488041b5803206d2058c01901610d0e00c8dc48683006479d433f803240da195c0190a050c9600c8f1c8647006441943218032193218dc0191f9d0c6600c8dbe862b00641d540278032009a189c56f0bba01fc01881ef1f9a398436b825f08a6465a188c1eb190d0bd633982df875a0b7c0ef9195136238f453c85d907ce12dc4c942df87761d4c3cd8e8f0bb212dc68042dd8406418a132c0190bde37148e5826485b7026c02c833102910b661d691ce859f323c166cdc719010ac600c8e771b8a039c75442a98cb20ada14bc4330976118a149c3ed099a3ffa0fac1d703e9092e00c85751b8a17bc81b824b239614c4148c5a3051f3e145b4428d80321eec009808f200a10f40ca8ec508de413c28e867685171d0457d8746851317f437f8531049502a637f8f9d0a4e077c05442779eaa3d1a138c3ad225a3fbc3cd8fc9212613d4310875503521b3c7dc8295203d09961048fb484c736847f94261805600bc5a24251a1ce3562127c1bd1b6d092e00c857523d219aa124c60d089d044e0898480839b18d477541ab97ee))))) (q (q (q (ReplayFast.packedGroup 6 0x3722077ced9232503b63a9875504be1b3c73782351ccd00360018b510a5a2db2001c003001a045c8e0800d01060ddc087828c80d31eac0774003801a020c1bb810f0005003600681451bb6052c0d8400d976a01a40768581001a0ee40ae8ded17c2047474d91bf0ea6179c3cd415d9bda0e92076cbeb028a03b40a583b908de05ec5f64145801a2f72076c069001a2ed45ee8fa317d500365cf8145001a03b4034837701060a348598bdf075a0ddc5da8083051a460c2c2837701060a3401f8be902ba147c1284145801a16041128144801b003412742519daa0dd2127c0ed03630ddc04181b081db01a46f680ed049e47545f0424f81da16040348c3d075503b60348ded00d204740768f3517d503b611283b901da01a47388029187a092c5e48aa9049e2fb2034cbe704a201a46d28251071a2e7c5f583591f1a0f167848bec871b09440ff89b500d301a45f0425389aa2ed2046c11b011909461288069075a094c5f88ba1086a147c4f684cd201a0f9c3a9870708c203d4852801e84a701a46f38be1007a0eb45f585eb077e1d4c4da81df04a509460418377000601a412883df071a2f82128c069075a09445f88ba1086a24ec4da801f041600fc28c8375099a3b6c806425184a22aa42968bc884a301a423f806908ce0eb41e28b9d04a22a921e2c3c5206a1d543678aa91ab22f221e2c3ad078a403421a83ad06b21d4c3aa8707074e1b3c2b68d59179e2f6c28c85ef09a63c821e2caaf1572123401f85190aea24ec7d483750c620f12233c467175a467c5524467875a0d6423390350ea61d541d386cf00aa2ad46ac8bd688cf0eb423f84670bb20efc3aa86cf091a012c29d845b17ad12362f78ab888ff30541c6c93b0719119e1d68467156a09445eb4467886a0eb41ac84bb21fa1d4c38383a70ada116c0258aaf0a323c82034c08306ee01a40014427806e445c774406980d2376c0348de70b6d01a65f391b900d10b661f6894c80d3109c7958be705b201a45eb4427884e2aca22dc3ad1b350eae11283b90755109e1d6848c80d343f43a8873f075a01a21e2c1950cf10eae04f8ade86ff44ec87e42539c5e3a3473a8e78840b111c18a42019e56358a0aecddb216600f45da8de71ece2fac10090f117be2f740ae80f9173d057619b815c8403302c5d880f918162ff419b8fd302bb1d6c37984db02ba07a60648aa880070a340018b1b1bb62ed45f381e904020eb47c787530e0e135428f904f07ce46b42338b9f1bbe2f7a100c1e90b0205161dc814483d342045f540ed813e3052057c09f1ac900366f38bea80070a34001800d163501a67a98ff0801b0eb41ac8bb500d213541028253015e177407690870ea207a4219800d23f107a66ed8bf903d2301c1008ddf21222b12057cbb500d208140578253176a13541dc85031571094e1d68359226e1d4439f825301da43946ed8bf903d2301c6ef8bac84a744dc3a8873f04a502be2c084d506b20ee4057837f0ade421c2a3875318261504809437f87720dfc1e28581075a0ee404f8d31075614c41008c6b022a3cca1bfcd6b20de2c42102c069040a376c22d837f176a13541d683590772460c28f84eb13da437c2138b0f15de100c2f28055112a435a1bfc45b040a01a48c1837f1625116e1028bb500d244dc3a8873f084e439461844278a3e27b41f38f3501ea3fdc5f4437f8a3e27b41f38f3501ea3fdc619420580d22ed41bf82050772379c23f8c14840b0ee41028426885f00bc8b144278a8e3442102c3ad176a44dc3a9870700c613541ac83b9040a3cd428d80f5084e12fc32e906321e617642b684ef21ae0e6443e44279f4e304a1bfc3b906fe379c23f8d6c86ff0dfc54d913686ff3e9c6b5406986fe01a46ed845b085e1774213442f9b0e35048c185eb0e862c32034c37f0b022ed41dc80690a8e3432034c1870772361c6b384c920de027c7478b0d044a1d4c3a880690ea90dfe617842f06fe116e8c18ab286ff0ee46f3837e885f0ee40bd84270bca2fda213c04b23f230aa1bfc37f1ac901a639a873f0d9e01a2001c28d00062c6a1e2c1d915710e9604f8bf0815f16040c383b9015e051604f8be0815f44dc3aa86cf0ea21cfc3a9873509aa0ee4112817b00d2305a001c145176a0eb41d2851f230627b41f384db077a1d4c3838003156646b42338aa51bbe2ab2001c3ad09b60ef43a9870707ce16047d5800317ce46b406b8a750afe0c542188449015e2ec21d2cddb077216041d28c11077216041d283ad06b2305c5f880ed03d22e946ef8bfe875734c40f48d4c874b376c04f4145976a0e940a283ad1eb2147c8c18e7b13da2adc1f383b9040a3cd407a8ab31c02197487990630af2157c2798017038618e48254145976a136c1d5851f13da0f9c0a28c2d226e1d4c38391ad08b62eba0a2c51f13da0f9c26d82051e6a03d421383c50bb216942d585790aee18c428f83b90c2a0f642178143028a051c093819b0a7110be2798e48884f032426d83ad07721d443aa875b0e7e1b3c3a786f31fe6446c035842f02ae0ffc29381bb0c7604bc3758563013a13cc25743ab976a032460a806307720e64102851b182244dc3a887550e7e1b3c88d806b0a4e06ec3b38566874b0ee483790c117690dfe1d2809e86fb00ec1ca907501c2144428e89fa86d704bc340849884cb15d42f7828904ca) (q (ReplayFast.packedGroup 6 0x32c0378d7f09d238f448382331285075e0e381d7176903360668c1683af033400041c784a22b945f341b184a22b9469241af886a47c20c5c3ef1e0106262bc820481df03f460340c183be06ba05bc439234d000600082508153110c79c8473002a0dd202ac441062900362748970800717844b84001801a00041d691d120ed00060018001001a076c0ec83b915ae01545da817b15ca2b641448ad28007003401983ad0006012c14591d106f63a3c20e84151ddd000e0068033075a3fc400081db03b20ee402a8bb502f61e3c0f6800280ab000400681d900660eb47f88ae3001a00040ec83b906ee0d941cc8055203a076c57382f5159101561d683770dae1b6c12f873f0e6e1d4c3db8e8f082a108c772894f11a201147cd80b680072b8c0018ae704ca0bd457b400d979200340188001018240f405480551f2e077c0f68377213e2ed402583ad1aa2133480690cd13ca1d5406186cf1cce06ec07785190e4503be60483470222314a054c3b900aa348c2fe80a91f2e077c692919f02f634846fd91751f361d947a240c7838e075c13b40c1801a00c400083ad0182136c1de875304be3ebc68640c1976a03047b580c71f2e077c0d78d12818f0ee41bb8063073217f416f40c18362076457e8b01062603ba006c001018200340f781df176a000c06381891f3a1c642a24189844a099438c84b0818f0004060800d03da07bc5da8225077206240638f2d0e3211745f640c7976a0ee40ec8719018d06260c485fd02f6425c8b48d4c831305ec6b6400d818200345da40c180020eb406085fd0512062c80a825903123e5c2f0917884b340540ec803104b1062e00080c1051207642fe83ad07720ddc1b1804b0732254c7cb81df06fa062c1de87510eaa1cfc36790711cce149c0dd85650ad243e412e437d9c861dd20c5c5e1098e35aa0c4c031075a3e0484981df031606248ba89791bf224ba1b1c28903b217f41dc8b0307320b7e2f0895284b32b2475b40c18002030416f85d91f2e077c0f781ed22ea30241a3825d04b2071c10d83d685bf00c41d68f8103de2faa0d8c0031c263e5a060cf0903b22adc0ec80c1157103be7848b0280ab07bc7cb400180aa11fc02a8bcb000201541b181b100660eb41be80ef00660eb47f88f9715d506c61b18055000206c45da82df15ca000c1d684df13ba38f216fc3ad05be19cc5f781ed0f1d06c61b18055000200cc001837d1e560e3469e89dd03610e3601991b486fb0eb416f867317de07b476e436380021b1402a836507721ff2146cff11725015602a825180062c6a02ac251000201541d6803301dd0946000824f875a00cc1b142019e560fb48418d86815f3fc4057405580aa0004100824f05be19cc2f69195227a077c0f385011de23342127c3ad00663f446634201875a000401983a482bb136c5da4055875a0004019807f0bca40cc8c280d9227a3fbc0ef81e303ce01542db820102ba4744569415d8c420eb41ac83eb08b211540ae4201875a00cc7f783e7227a140406c80f50f2e47445664055875a0004019918500aa00041d680ef9fe203ba0aec5711f2103be00189dc80ab0ee41d680331fa20d948c281e3094e17947f783e7227a140406c80f503ce077c3cb8cba800300045ee400d80620eb47714001801a2f24000803103c603ba000c0550002305a02ac00d1792078c018805501df17947c14055801a2f240008f0515723cb41c68c3480771354082914e801b015401d815d000203bc2f28377051a000c100800d152d08062f28003009611848fc83ff23dd03be0018b2c807700ec02ac00316bd00ee0ae8377051a000c01d8b6480a70154077403b875a13341de87550d9e35640018a9700760e54028832d00a503be1d684cd077a1d441ac914b08b5003601d8051072a37642a98952800300340008cef179608041be8003049e099400180ef15dd093e01881ef0bce3e0a100cbcb075a080401884671e5a2ed426d8e3b077a07bc3a98d3f04be3eba100c031075a080457584cd1c76077c0f78f9d15dd08067cb81df03de093a077c48b1f2d00060068003075a0004077803103c6080412881b11fa238ec26d8bb51e5609946b44251875a09947e883de8403003407781e31e0a00c400083ad04a206c471d84cd04023992128c3ad1ba62bf2077c00d197a00061288003000209941be83d28003000c1d6800108ce3cb45da84db077a1d4c12f80ef19ca122c85a40ef83d642d45ea4001875a00041e985750bde3e747d481df0cba3e5c5698ad5099a0d041de80ef15790f4e553802b1aa22c247374001875a467c260845b15a60ef400087511fa21cfc3a583d315ad0e960f183638bda3e020d8c3ad06c5003600183ad06ee0a340d88b5116da0e945be8265170200342f58a99077e3fe47958e770ea22cd45bf812f0e9610e424a43a580060eb426683bd0ea21d543a586cf1ab22a647958e77074a2dfa0d8c00303622c7223fc00316390e960978f7083630ddc1468467000605740d885750bde3e740ef8a93075a06f46ac86d30d96395439f90710a4e174410985ed047906c600181b10749119e01d83951fc511861d68d591d5e3fca1efccd51e0a2c021d5c3ad00563f421d2c003154206f401685ed21250e360f780311dcd094601881e30bda3e0a127cf9d19f106c62968a9682bb000c5a741458212) (ReplayFast.packedGroup 6 0x35bc29d40c79226245415e891680172f941328bc900ce031c571800b1636031c84e8fdb042633d40de85ed1ba9031e06384330976002c1d7805d0a6a2da41c2868107fe38641de40c78016031c02e87a50a6a2da407ec4ab0709031e0058b1b213a1e9c67b91e51a1d03061ff849280d303245a0400b8016004460d400b829a01a400591e503ad002e0a68069018e133403380c10062004407e8f2f0dba372c0f181bd0bde00c42ba8e3b1e220e6c00586f70a0234247d481ed0cba041408480ff08be2ed41f38375002a30746008137174d03f62f785751a5a34d40f6834102fd031e0a68069002212ec1d78176818300440188ae91e5e097c3a991e50bde43f407e4069806203040348f0921ee2ed2034c5750be608742e986ff00223c2429b8bb509aa3ebc08286dd1b9607b46ae868b018e09dc0f88d4900d219948c98c6483e307f482d41ed9e363ea42188e5a818300c41d784bb018238ea07ecb07068215d45618af91f5203fc21a865d1c45019e7ef801118323f7c0088bd101fa092c03341cd9e2a025a07ecfdf002207340f6833f1a2a073401a80fd040244545da41ed84022ed407e81cd06ca00440f881e3043e09940f641f1839a099410440fd839a00d41008bb501fa004459b8249067e07c45c24249806a2e1c1d782651fe22e120e6c01103990806008814d04023cbc12f87530492099460d42499e5643f460e420183b22fca0e6cf2d181903f600882011fbe03f40ec81cd1646456468a41ed9ae60ebc0f6421f89aa00d481c42098022076401a8d3309f63fc2100c575063208247ef80fd00223cb45bd8d5d0402356a0bbc17722bd08267fc8bb4840b00cc88a4201806207ce1d78fc683e3135407d8e5683db2e143c78d5a83af00445f941cd82ee2d820e3ccbf19fe0784678419d997e06745b041bf806a0a4a0d8c2090b5506a60088be2833b07b467f418b81ae07320bfc0ff18ad05de0f18cf0829b00445b0410d8c22029a07ec443068503b622280ec80d317cc10e8143089201a47bc40ed832a385c77840cd8b460db423d40c5832a102a033c2b100ce109a046c519209e0f6c0624067806e02340338342818b14647d4905d209d01a60968068815b041464240a18642092433c406f89a203244cd406780a23b2c73b80371d52087c07381271e5604e41fe802707c6029a029c3410d2205044f1801b01d501061fa8e5311d900465f2800180820314000801100a6285403385dd17d9019e00080c50082285428f825100de0044015804b075a0ee439583bf1f923e0407a87550a4e07c45ef86cf021a2fb405e806702f6393c0618ffc80a70944037801107562f72020c05317cd00460208001018a147c07680cd186a17840084041800203140768053008205345ee40419d6a2fda008c25100de00ac0258001018a010403f8187075a0d64506872b077e3f247c081bb0ea61d443aa81a903be067439f86cf02fe3fcc0338011052a02b41ea81bf0df61bf4050870301fa07ca076cbeb0002031428f805304a201bc06280011f2e079c5f38bdf0a46062c63040cd80a6031400081d70082144c616405384a201bc02980cd01fe03d40d8807f173e2fb4372856f06fe2fa2029c25100de0eb47d98bb50002014c8b98bea80a70944100810901fe03d40d8806f075a3ecc5da802b018a00040768bfd17f62e845f78521026a080c0298bf9228e071c82440ed84a201bc02583ad01da0004062851f04a2080408480ff01ea01bc1d68fb3176a1144015804b077228341df8f8103761d540ef86cf002e008403380c3173e2f7c09a80eb20920b94274817683630eb4128806f03620eac06680ff1f662ed45ee8e29173d075e062806f049e0942076c0ed201906c60d881d7018a01bc1288205049f3e740ef8f96840b17b45fd4201819a01ba0ebc0c504a201bc01583ad1f02077c7ce8bea836301bc1d682511f662ed406280011de6033407f87af026a2eba0a6c523031607e47928e9c818b2f840a680c504a1053603783ad040201bc0eb822504a200ac000818704e22fac03782510e6a0534280825f203a077c2ec81b11f6a35c425b91d11d1d075e037820503ae01bc4f982338bda178467d4205875a080636687410ea6098c80f41d783ae09441dc825f203a080460481e70ff9080603782510e6a0534280825f203a077c2ba8eed13e5075e0eb825103620bd470d41d784a206c417a806f07721ff42f689f280df01bc55441c7837600820dac1b51e8d03368d2825080df07640378a95000101be5f083ad00de09440198fd117b901be5f581d91e5a03340378be117ba094417a8033075a46140f38bde81b33c9418a40cd97ce094406680d9176a03fc7fc8b9e83632f9c5f0838d04a103660828be6819b0764796806f17c2094406c87810bca06aa037c1d900de3cb45f540cba2da0262057c105185d01be0658c15019601bc00080af1e2634c2057c00104a20eb40668f131a9a071c37380ae819b19cc1018d55182d032e1dc809f00de094400083ad019633ec28d8ef103be3b72065c25105ea032c0e3824e81970944000851b1de2077c127406f80de2f82057c0cd176901be1dc806f04a200cc1d680ae80df075c5fe825100de06c45da80cb038f079c68340cb840226c2037c0010a36075412883ad04060dc437581c7176a07541dc8e991e56))) (q (ReplayFast.packedGroup 6 0x952198c1fd04ae13bc1bf84cb03e6002c1c183850b5e0c2c34283b7114a41fc07a81150662308c1ab8fc117521dcc24b438587060dfc0f98e5f16c50e0e0f98c0e86ff095c0f98bbe86fb16bc50741c989e2072417143719d761a343298314851b00cc80e8fed03be03d42d5918d219507ce12b81f30bda0a3219fc4f103910c3e3d281cd208e02fc6c7825d0a9a40fa0f9c25703e60a3627882de83e70a340f98257001617845fe85e1098e002c19f81ff0b5e01dc7af80930026045c18784770b56025c823825d0aae37ba19fc00b16590a3612b84ef051a0b7a171c3510826291a16fc4c712e10a3612b84ef03e6002c2f082df17fa17845e3828d098e0ebc5e383bd0ea61c1c171830f83fe16bc11a8dfb0f22098a171cb9314122de2146c1d9157207f41d784c7005e10bc28085ab1c1e0a3483f82fd04c507ce1d784c704ae002c0f982e3061e0cfc5fe800107820db45f9433f80660ebc263800b067e05ec5da819107820d8c0818c0106db017434283af098e0df219fc033075e0db2187c2e3075e131c005830f1a621a1400083c11a5a1d4402e833e861f0ebc26382570016076460b868502f62ed41e087530ea2097c3a5837106fe0174060830f0b7d0dfe6a48af90206269a1bec751067f03042df874b061f084c29387ad202e0e12171c1f304ae1784171830f0bc2002c648803306fa0ebc263800b1816040c19f437d98ea45c21b1c1fd00660f048a7875301ea1cd41b14371801607f42d78d1a86db32441e0914f0ea603d412f8735203a077c2c38363a2e243245d1433989e232aa0f9c25709de07cc263800283e7095c00581f306710cfe71c8fec83e7002c5e38c2f006607ca19cc3af194a34c46b381d91f662c0a19bc39b1dc1095e12b8be881c7383c13c80e31eda168a198cc73087231c212bc25717c90b968c381fd22e9095e189800b0bc20b9434989a11c1e434412b813b0f5a3fac1cc8a5f14c21abc51e40c180ba178426383b70d0a1d643a885bf0ef21d2c2938d27070a0e840604319880629f2172c2e50625095e34990d10276095a189c00b17d90c3e0058bfc861b2a144d08a468617002c61442f58ce645a408f81fd068e463c75d8f171bdd0b962f0913e828b340c6e6814485c7002c16fc5e11a250b5e780910f0c963ae20bfc5770a7902d605a817f05ae1aec3548a8e85af05fc05a8a530d42293a168ca5b14761a9c52e417782ee1adc35289de845f25d434c8976845b08c41168b43045d08b64a2822d12510b2e23d816f09010afe52f8a630d2e2982050c0a1062908d615f823512f61a844bf42bf92ee25cc34f89708563103c398429789be45aa10bc6b3042d044e2218112852b11147a642938a1e0ed2147c38707050a2e2668e5684934154259422f845e249a0e9cf171b6a074c00b4011802204240808b368337182c307867880232dd462f80ff1a9d002e008800b17c5017e02f8cfe81c70ce4124405f99e2079c5b0400b80160a2c29a8b690c9217bc2ba8e110a36038c147805f0336158c78b86271e823dec30a428f8bde15d429a828e851717bc2ba800b0a36168a144c6111bba27ba128ca8104a22a0a13bc2770d661ae44c04277928e1aac4a442398d6208e2115c2e30ec20f7435d898282bb05745f24227920208ac4848227125109c64bd897f0d2e25f2132ca8515061a745234263928625c43538976846b1adc3528982845708d4115890284b3096413182d7059624ca131c9150582245a12cc8e711c60afc47442518d2e2a120e3c1c704a21ae4353898284a325ec351897e849f24dc4a182c312e9031e0eb80c6849328bc51182c914a108e635b86bd14a9087e861821f150e1ae4525421f8d661ac43558a48842f1a643588a4c833344bc0cc90dd128d082619881228403184420641ed980613640f641f192ae255434b895883db28645008a870d3a29220ebc1d7058a40a20ebc92b05a224ca0e3c945128e1a7c4a541bf943e28ac15e8a36832b24b449882c305aa24aa0bfc0b51be22a043518a4682ef274c34f89d682c32ffc1f68c04829b05344f48161144a0b14518414d866628844f440ed80ce09e418f8df9061d019e186830b053637e2005cbe50496002a029c4430629002e008806717a2002c02982071e7e03b40a6405380ce00440298bd08143196415a406780ce0284005820701db15d40768314814306a40a68f3e811b0ce40eb40678022014c0338ae10016023400880531a2a05dc008800b00a602846008343088a065421885750bde385c2d1865d02fe2ed47cd8013008a023c07a853b0d9a1b3c383875512cd05fe083833709aa1b020bbc0110016014c23780a1180200b41a18341086234cc6968c5702020a4a050c0a1001602361a185750bde0232050c01100a6019c57085750022002c029834308de071c0bb85ef17e606f405085a30a023ddc60641778022014c00583430862019c0878bb502ee2c145798af9020e06fa0bbc0530016043c5da834308961134008846f038e10c42ba85ef1c2e168c32e8c0102ee06f419b817f1ae613240ebc5ed1cd905fe19b810709aa118c3b6876f1caa1bcc11c82171d7d05de6998d35020e40ac76c8296829b15d42f7853514ed014e02e8f3f02ee3cfc22687b30a6a08845b482b5029a014a0bbc53516d20e1432984a4829b039c3d241379c3a) (q (ReplayFast.packedGroup 6 0x19c001800d00de4054601800b01de14641b2858106161a1453f837d015202d41758e0d058901be28c8fa91f2a459a033cd7f000600341858685001603bc28c806714fe01bc0fe81f9180602b4126826f13ce28a40c68cc0815b02d45268627218a19e4514864f057a28d2037c00d0006146400580ef00ce0c2c3428e9d06fa15e403789b50a3229fc05687a31d3e28a40c78b54815b146453f8a8506ca160405480b505fa0bdc1a381771452063c5aa80ad19b902a68698f17149a28a46ca8623031e1c543bf850c80df146482b82d703a60bdc05a406787c216ac0fe8c0300ce1a145428a7f1516038c3558665049a2a2466e89e7218a0634514406783fe002c6c08b8f001607f40fc8c03028a3382018c30b001b019c0058e0f006244fc000800300ce01bc0548031001a0ebc263800b01f211cc78087b9015d03e6274806e819b0a3c8a187b8815f336c5c58ff51a7102a605485a1136902a601f837508e613a2037c03105bd019e0018fa90a3200c400682df09e213a47ca8f01209e347c08f81b0806300340058232801b131c01884f112e2000c01884f1001603bc00684c700ce17841d784c700de3e8408482350a32074c0d080f880df08d46eb865d0a323cb42638f170c4e434c7168f2320ae077c0ff80cd178e2de45c98aa3067601ba033c00b000603bc278822e806300342638003001600c434285e10a3203bc542806709d219bc23b847313b602a4780899d04ea2f7c51c82c71459019e005800301de0f847d483a909d2045c7d483a9152243147ca8a2d0596294c16a8bde806302bc0018f03075e131c005800100ce077c0fc811305be13a401884730f722e2a089c0670016000c0778001015e00342638971022613a2018c3c10ea6097c043803117b503b68c583d6815f000c781800d075e131c005800100ce03b40778109015e044e0fc8fa90752044c08bcdef1f2a0b2a089c579075243147ca87b902260b2c6a982b7032904260ef822f046a03e600090d301f22e2c1c382d081f33cb48ef8ab881db019c0068003001603bc27480ec81df3aec7078fa881db07e40ef84c7045e197478184c7165a033679680ed15ee2c3456c843302120332076c3af23bd038e10b84911495019e00080030016019c27485190b5602be23980ae80cf000c00585af001a019c74e80011f2a02be3dc8c2080cf00047818e9d0a3215e42d58eb90cf20b5c3dc8627033a2442006c0af00ce002c0fe85af098e0034278817a815f002c17a800d80ce131c0064067800640542f080030016019c00081831841019e03384ef0006002c0fe85af0bc207f42638bc70a3216ac07180af1659038e13182fd21a605da033c5e10016052c17a800b178e131c2748066819b00c47704067801607f42d7834704c5000e0668c250046000c12b80f909be019c07185e10391038e07c800304ae008c03380cd09be002c6a285ed0391019e07c80cd04ae002c2778c330bc2137c4b84023819a347406680f9001634a40118c071a1e2d9c08181908047002c06680f91a52038c339802320121d4c12f8735051a2ca2011c0cd1a1d000e0668c2501de000c0ff80cd04ae002c07c8023022e024a011c067180e0cec01180ed09be0004804875b0de6056409787a5183903b60ff80011ebe35ec009830e80cf07fc339916922e242cc090806701da431a077c0cd184a000c066825701de03e419c8c070d12033407c800b182630cc0c88b2881f3033412b8bc281df000c0668257001603bc0f98c07040a34a4128810301f22cea128c3b1180e0cec26f819103b22a7c1de875b0de63a8a0c8c033032108165bf8d6b2252064401581d915fd07ce00580cd0006095c0778c13186617841d884df06c62d9a0bdc1fd0ce6463423d8251147e0992077cb4b196a32845cd83b10bc21364019836301de453a001c0cd04ae002c0ae84ef184a000c61940e3819a2ca4066817b0016038c60980331aae06420bdc257019a002c5a58cb5195232b465080331581038e6b58b97040a361a066c25703e60dfc171817b019a0cfc1a884131806002c12a8c290d0a038c6794255801616bc6148685061903361c1817b05c60dfc26581f304ae002c185868504aa0ce4601835108260e1407180cd16dd038e2f18a530d263bfc75d80e2819b077c2098351088613c400580cc870b002c2d7830d870a294a12ac1f306fe05ec1858b63076e1a146798255189903365268ebb1c1e033212ac4cb22c210e4098911f0dd905ee171837f03e6095c0058255061a07fc614817b1ebe024c0098117061e3062186c37f03e6095c171838304aa300c19d84cb001630a40bd830d164a077c019810301161b7474591a1025e1e9460c430d84ae07cc1bf800b061a30a2162ca35058a28a2186c685099613c400585af12ed095600584cb06161a1427881fd0b5e19cc8c6917104aa11ec54586350d56085c21b8a8885c70dfc26581f304ae002c277830d18060cec1c682e306a20e543328a4b1c1e29343428c28872b36042f18d3a871b0dfc0f9825709de0e340ff800b0b5e132c4fa830a871b0e0c1bf81f3061a300c19d838d171a040c0ec8b0b1fda1b747458ea4871b43dc5b14331870a2a12186c1f306fe095c277833100160c2c34284cb071a0c3419e8cf2871b0c2c1c2c5e317e909561868a850666383c868821f23f6) (ReplayFast.packedGroup 6 0x2c5a061c13d09c645347cd876523b6086c009801d008a3bdc14283491f6e030c14f89f71cb1039600c8001176a3df482a8c1f03b6060c82a8b3f14d62d3206ecdc717b502f63398c06802f002c6924003803200bc1dc8001002e000c005909d1aea02f48a88d78817b1ebc0978001213a0ee40058f7d02862ed40028c6e8007005c0a7801901ba000c05e8365077213ac0dc83f5237503761dc8019029e005c00180bd021e03743948001015e07fc79880f51a2e000401784bb227214040bb8ba681bb461c1a4827d00ba46040a78019002e000c05e80dd005e04ac7f84003817a0d941dc8c2d0bfa000a06ec1ff01c902f6054805d0ed20ee41b280bd01ba03e40fd834502ba0174196876501ca30d20aec18b017903e602e9157005e05640db828a81bb41547cd839907ea004c4a68f5f22c902f63b28001017a03746ba81ff1ebe024c009832d0ed2455c093834501c9037606e805d0ed20d140fd832d0eca30b4072c5fd21fd037602e9157000202f40ac8d22817b41547cd8d7500263d7a00bc017213a02a200bc14f0032037407c801703162fb200bd17f002e07ec0ce8e9b022a30bc000802f06ae15bc2ee90f120ca1d443aa85010d9e02f48cd879d012e02fc03e8d73159631b200bd17f06ae06740c78c2f1d3607dc01785810772177487890650eb21d5428087790d9e466c04c832d012e456c1098219027e03940e58c97002e1a042da8e8302ba13bc33d824f03d9063e0008d21032631ec636805d0f4a01f405f81cc81f303740a78019005e068407c90d9032206a45f640f9805e063c0c880f8831f00bc0c786e481f306a462a81a9005e0a2c07d80f9193506a61ab8f8d14d6310a0d0c0dd029e00640d481fb033a30bc01783b10bba43c483287550a021b3c05e81a0835306a40ce81271d3506a600081430f4a306a0d0d19b0ed106766928a6b198503760a78019005e043c06e819d03522bc40d086bf227106a600c814f01ba06740d48e9b01ea2fa425d843321fa1d4c38384630cce2f7a0d4c019029e03740ce810f003200bc0d084bb227243f42838753179a1c1c0d78b9e83430d5c6198f8d14d631220cec10f00020d5c690819318f631b42ee836d21e1064e0408439234e349206ec10f06ca0d5c1dc9055229a04f47cd8399043623f400987cd211e0acc49a80dd07ea0b6206ec0011aee31b406e91a683233a6c0c7c0f5051505de1ab83bd0ea61c1c21a8f75074d053e00c814f02ee0ee40058e1a82ef05dc0a7417b805e1d7a07ec21d00ba03f43d6414f8032063c5f3818b02f6053a0c7c01916ca2cb40c5c3b121e9060e0008b8b14d62d4a05ac03f2036056c1ce401997ba006455440a381922ed200cc0a90032028c5f04019830602d484e8018830702a43d3801882ef4274056414580ba0cac20380cda3ba40fa00ccbe1015200645f381450199055614191c682570ec462d40cd870e033409580cf1c6e23420a2c14517cd01f603e80f0828b05141c390790a660a3c78d903f0b0215fc3088154828b1604095838702b605145f6802b0b020ee41d880470bba23cc7c04145828a1d2464841458772011c58b412b870e41e4299828f1e3640fc82a918704fa08042bf410d864e0282083d0090bc20db207cc10702022e6a05cc0c9176d00665ee8aa917c202a400c80a3870e02e200ccbe1014602a407c80188217195c0a240f9821602a409584d5077202a408580f908a20432095c0f90f4a050c7e28b9b0ea6097c8828b16821b01748ab89d1024a13cc477410b815203e408583b9008e1e94097812b1785042e1dc80a901f2114427581b9019e235c0bb8e3681f341548c3827d0b5a043420686130c221e9408580f90b02114a086c387207d03e682a90610f4a04bc1d883ff0306062c07c810d2019060e0c58b2a8257177453687590ea21de43a580f107fe060a086c7530ea2097c3a589a703062e5200cc0190762403422888490ea6097c4d38b1a81430ad432b80a08033418402e91810566461c1a484510ad604ac5ef88e911ce09f412c82bd058623941b088f504d200640fc810d0cf9035e06b83f707b6114a0bbc5fd070e1ee480d851900260e046e840f981fe2eba051cbe1014603e40c883c5031e00ac5e3810502ed063e0a7818e83230e1c59680b9a0f2017401f8ddb2266023c0d980b90f49053e5e38fb104be1d4c030900c81f303e4051d09d17c20f1422880a3029e3694056414f976a094c22883b9015a053c27580cf1f95028e1e28bb504a608740158fb1020a1b6c36e86cf1d160324051903102ad063e5968f031869062e2fe82e482f703e482a906102f6097c3a990fd1a51060e1d784bb224105ee8828c5482ef134c3308337032505660ff8127012503f62fb853501fa17520a2c6590629019e028834b00ce01d208bcf61084d02e605c802681df03bc0d44113804e184c0c2410983ce42ba07cc001184103be028838f22f5038e1d983a2816b000460640af8002307a056c00116c102a60008be280df3d6c6f940678ffe3a82018c3871b5e44cc81f8511031500360068003001603bc03380310d0a130c19840678986019c001800d00de19bc80a8c03001603bc28c83650b0202a40fc827518521a145428a7f145202b454480b5049a09144f38a1b031a0c5c3b1850a815b434c6da8a4d04f20af47568a348153)))) (q (q (ReplayFast.packedGroup 6 0x17d457a40bda2ba02f20c8c4030321067633088de832729d47ae419186f61d143ae842c831f020c0828456831b236c0c5c8d1078e235a0c1ce171ba1046e08d9002806306f401840d78a22035a033c2f900cd038e1ac80e2806b00d490041779c6e2ada0b8c3b31ee10036242800c82bb0ea453b414f84f6462a0a2c44b20bd04f655f800a82574424005411d8be2002a084c3f113f5041e1498dba820715bc5b5401188a2004207ec3210ce903e670b8dba81e31a14470402181920082072c8e101bb237c34b88dc817b401419440b587224212057c4e123ed02b62708175069e47da054c38b1d6500060008c02811b0004613407d80022f92030c0011899017e0008d0a8077000468e403380023062018c00117a500860008ab0803300045fa401780022efa001cb250003008405480af006600c41d880030bca00ec0008be68007000400181d90062136c05480af07620392000c031002e041c000401780fa02a400b80190002017c03080bd0119017e001838f20f214cc054903f002e006420383250cde0232000c07d015200c400080170006076404183b100321e3c02f808c80fb00c400b800303b202a41d8807c802f02d40008017015a041c68440ad816a000c0ec80a90762005c0568cef09b603e2056c003015202d400080ad071e40fc00b801903b233bc6878cbd09b605140c484070072075485c875301e2037205ac3b9016a000a07cc5e51fe902a60018b1b0f4202a2078c20304d5037612f80dd03ce3b32072c0e51c8101f6019801909b61e3c1de81df0ea6097c1dd807d010903be1f68c2e81cb005c0d5402180420062018c003077200c205ac0ef0169037600b8cfc81830fb421540198772006404f80ae816b005c64440af802e2f82056c0171a1100c60778bb480330764001401780022f8c1c480039552000400b8031000603743d38b22800700c400b80ad006203741c380c1000600642f583b9044a16043018952806302bc05480310006006411280b4806302bc01880a881bb000c5af80178182000c00b80188183030405440cd93a20122060c0c117d5030e0648bc6818302bc1c383b900060064112800b06cd02be5f0800380062aa200bc5eb1e521ec2001c0170772000c112809e811b00cc81a91d3215d005e00b8aa880c300cc08440178152005c1dc800b011a02bc1fd87370eaa03042ec8061077d030609082070ce616ac0618ba2811b02bc6f380cd015e030400b80030772002c06e8c0b044a0ee400580e5052e2f6c0de81e101190396087811d204e3a1c8078e3504f6378413681950b3e05c206ec0cd0182000c1dc800b20aa2f6c6058061077e1d6472a81bd20fa2f1a066c5ed0005030e02e832b07b20332057c3b9001603040578b2c8183000c2f2802f07623fbc1f390650a02005c05780c1033e2c6a060c0030182379c0618bc903c22f7a061c5e507622f240de91af1cd503060578b1a802f005c0c58be680bf19cc02f40af815202bc010c3b90625005e01083b9002d008601783b900160082057c0031fb6084c01783b10bca40d485790651fde1d4c3ac81e30ef2188403f858106ae0fa42b887210b7a16ec32384f51df901f6081867317dd011e7b181cc8007000c5ee402180c23fc2001c01906ca0ee40018021008e02bc7d1807c815f00640018021008e03040008c1f176a00046ed80af17a103065f59005021e39c400991810566030c3dd902703be04740238ddb0132091c122836507720e6406085dd15da28f451989cf05822f32061c04706ca0ee4851807d80fa2ed2057cdc70e6e1d543c5407d8732419a023d00500ba1e941968f51008e07fc7d1807d029202fc6c7903f208e17f42a6825c80fb3d7c00a81ff012605142fe852f0b5611e414a4047a00a3d4484e8ddb008e052c03e8bed00ba0cb43d2814904fa09b405f80ae80fb052c0678bed17d60ec43d2802f0bba01f47f780c90942234446d88d70ab602de21088dc815f01f43d2805d065a052405f8d8f207e150c0598e370a9a236446388cb031a331a023cddb200a42747a880af00ba0cb43d280471fb6084c802909d1bb6409c0ef80b7186a030606e85e70e6e1d545378d28816f0304603874d186102be8518c910b3a1cd41674047829202fc5e282cd0e761de40788c908043000c00c8021008d008e10d8fe0804300841dc83650bfa008a010c0af004202dc00083b90016136c03083bd1c7a1d4c0ef825f07763fb43398103180102de0008b23004302bc1dc800b028a008462c8b1b09b6018456e8e3c815f10f41dc800b015e2ed46588d9f09c645343b28e2108f6086c4cf40af8772002c82a814518b2008458b8bb91766340c12f875307862f1a010c5fd028a10f418a818903f210ec1f0852f0042101c14a84730385011e00c800101ca006400180c3015e2fac0ed805d16520ebc81584c90ea21d2c023821d0bee380c29a87ad07fe0dac2ea40478772011c0ed8b2c815f03e405780f9176a03f478481db06ae455405b40fd83b62ca205bcb6b0bba03f404080b681fb1d0c59b40f981f242747ed8213186230d4060c0c1078503e60ed805d01fa17747ed821301f103f63dd8b6a81f32ca40608a6e8187000400c80c301cb039460f40c381862faa072c00103b62d82061c3b90032030c0ed804701fa2daa061c003003203940618bc503b6) (q (ReplayFast.packedGroup 6 0x235a066c3cb0ab60f3a024c2491e790106124801d024a2744024810d019a01a40208aa8821b033c020c39300810336124801d01990126041824900922aa47b08df7024a0e5c4754049809202ee1248bb48093092403180cf003a03240418df70091007600e80e9215102e680f9206803b0624829801d1ec211240a18249062a170c13280bb1fca03cc086826b019e07a446f88cf0d66236a00ec189044201f47b0834101d211240a18249003a0c542e1826501763f9407980a1022a0bb40c18391017100760c48143089209cc14d80bb01e63f94086808300fa04647b0834101d20924067812d05d20bb40c183150646170c3b291571eae103c009801d215a07dc14e898b130e1a744c6429d923a05da05cc0cf155226244ff80b90bd205da14dc1890892050c14d4273831211240a1827305370c8c25a4273849202ec7f28273022a2c5a139c189028611240798221014106260a1809a83072f141888b40823311240a184e121560c6c82c8eb1064615ec836818304e504361788f0681d301f4074915700b2006c22481430492062408686011b2239ca074c6c30dca03a47f281190286112411980f28533180488942978ce617ec16e42358c2208d214ac5f9079d0a4e1a685a2852307ac66b42639c3a2aa2007c00f1dbd07060918dee82df3f74273809b23c205bc6f981c1023e098a134c43304d10a3e34289b6848317a4120428d8c122aea085c10b0571068688984e10bf206820bfc57502fd0a2e1a090a8846702840a083270135070e119834c829b024c23b814c82f72cd4268817a834310f40e18229046a0682139c17507b211f20d0c40f03420a043474249849201f2137c02f1dad09b6313867484d70c7c17480a084d312e480042658752172c12684b482cf01743d2903f065a02fc0b342318d0a05c20e5c28300b2032a0d9cf311ebe058c742419b89861e620c4c1472311060e08c80a082f31a142ed817080ef091c0fd8076821b050c36190d9021a026a003c0071c8d03063478147018105c64bb8959078e25fa0b7d1e10136478c0bc416982fa0bec241415f80c6033a08bc27b019500fe08b807c8003011c01f9117008e000408bc03f21c5041e197812280ef444c093404f8952026a023c0470af201dc0008321009e17ec2d1404f808e013c03b8001031217ec1e784ed008e01dc00090850aaa17ec1e78579062a194c1908def02de05a474940778af21844103810700f9013e023860f0c1218441924047809e011c03b8000808f013c03b8f51008e07fc79885ff1f46370c8888f5f1b6611dc00985ab012e411c2ac825c808f013c03b8f51022e00dc02881cb187a02c40234117809e045c0aec5fb1fb9045e027807702e2301c5f78f511bce0d442fd9125210a0f3c0ae8047022e016c09584e502be060c09881b3012a08b20c1cac7037a320a0afc4390462300404a81b302622b1c7408c9a82bb15d41a1815d069a057a023c047013105c62fd9112809f013c5ef411797de0d446318b9b0bc6104c4a240c1865e026a027c07d009e15d41d4905120fe445c08a80150026026404b80c1039a02fc7b185ff022d030603e911700260264027809720fe04548678015075203042ff8dc30942045e1fa83e50305030688b8013013215d41969051040e379c1d480cb04f6030408b859306ba2cc418382730331045e88b8013012e005410383cf0b5612843388ed3198903062ba91170026032c13d809720a2081c6f385971bf23854183404f80fa0c54027816b089603042fd8117079a0c540b58dd702ba057e2a185a2822f0c54027816b0896030408b85fb079a0f3c0af8013011e375c3468e250b4615546f7415f8c1a0cb404c809701961a547b1827b039a05a46eb863f1bdd04ae06580590292352a060d051222e004c0e68283025617fc060412ba0a2039e27683ce81830474065404f862a013c06085fb022e385c2d185fb079e44940738de7025613b433c819b093a189c04d91e11b32088c2728562822f17ec0ff8dbb1c0a169a073ce771d52401c0288ecb02be045c07380468257043c124844e818341fc88b81150026113c04b849d0bf60f3a027c31502562f7c83f9117022a004c22781e1012d01361909024801304747de400788060ecc1f684b908661ccc39c873f0e961d746e58f1f06f205c424984290182117c0038009009a013c18e86430c320a64875835b08e213dc30341138176044c2074263841e1222030c017000603dc0304259927e251c20b894084af095c4b0841f11a5095e20c841711b906961e38a5882bf39dc0288ea9006e057c0d2807484ab0e2c1b341c383860c52129c5831bc60da2128c0fd06422aea0e1c1c3049a12b2112c581044a052c228867b06a22cba127c29d04da0a6c12e42298c22111c1268229095909362238651062908d6309857f02d508ce1908f26845f029478680d8843310e4071421785da1b0c09240218042005a044c66109ae02220c7c08308ae063c61b42058c623eea101c11d0aea152c2aa82908403475c1548314820310d4080846483f318342044137985a04dc5ec41f78c1a3a220f9c661099e39a20f6cf991735079e8838bba83c315d424e8314839715d418a8ea908d604aa0e4c4ed025506e6094870d11d106ce47f88f9046e23ea0d7c4dd035317a40c641a189c210f476890aa833f) (ReplayFast.packedGroup 6 0x2fe003838b02ce4382002c005166d017602e80bf01d5017605f805d01be01f400381d915522e4459d8b4b01f610d47b78fe716fd039e038854d21d102fe02e807d01ce444c06f8b2880e3001c038405d80fa001c242811300ba1e940e680bf071640fa089c0df16c2037c5a081d91552012c29480df000e2c52002cb47170a00145bd4111800e0b6c04c40f3969a131400381d915522cf45a686d1171503be2b98acb171503ae06f804100f903a6889803481bf01f407380de80e3026412d809b00b201c206fc00703b22aa406f8da5176a2e7c5f38ebd17c1037e802911303a22ed40038b9f17d22f7c06f8be281cf180403e40d584fa3d2a068c56f00ba1a142ed819a80ab1a543288054817b0afc05e8a690d3e299205ec6990d56299a05bc21f047202dc35a86ad149d02de11c8a510d762a32052cdff02ad001e003807c80ef025c04d8013048e024203acef91361009e03a8cb2800f03a4003821d013604d42fc80e70bf20874052814f00ee0a140fa83350136009c05e83cd079e084487485430389001e300800681631a1420181a51b05015e26184dd178501362618230800f03a403b8693000e03a4052807703b20f3c06a804d09da3fec09a816d0036026c0758d91029e097417785911bdd01360ec9155019d001e7f3807701d21a4c052802701620a1c0039155017a0f341e78af50822033402b80b7009a01d65a581db194101360ec8aa9019201340ed80751ad501365cb85db138e26cc34386830802101402689c51e2e152c2aa89911386270431181a2809b18ec20b8271009a26aa05bcd5d03b62e1a02bc0cd079e12dc0ec8aa9016e015c06480d11ac2076c5c540d180960ecc201819113661a7c4db40cd83b22aa4077802f016a028c02b8cdf194d028e06480cd1712028c5cc40cd819228740788d7c816b32cc6bc8d8b0192238438e88db0d9616cc2c440078162009c07480770d263f9c0ec8aa9016a033400380d109da4134870806f01de03cc6598d8521ee2e52079c6851b0626fc0648ca681df328c6b48d5f143a2e02068c02706920444063c3f50cf645945204007819a03a405a80b1004e01dc3498fe71b162e646b68d89018e001c8308c20819b03a405a80b1004e01dc3498fe7019a031c1a4811107ea19ec5208e5300da305a063c1d9155213b402b80c909ba031c4df869f0d4e26ec153899a80af015c5a640cd81d2176c06684ed21c225c446d806f083a25a2066c5db0ade03a405a8fe7004e0764554813522ea0d240b981df02220fd407a867b1482394c015806d13aa3972063c14b0192137427689b8816f0f3c25b8178816b043c07340b180ee02940a78284814b016409f8096804f01dc01340a388060a3a04ac1950b36031a03bc21b0282026a013d125016a073c03b8097027e17fc0a781d9050a3644051809500a615dc2bc817f0086061401380a5045e385c3b5409580ee3fec04a40a38bfe01dc04b813f029e0a146c885251ff603a46e18f5109d901de02c801b1b8617fc0a782851b22149403b8233014604d41a480f301d60ea4225844d02da385c2d187a30cf2189c15740a380b2053c1428d9100ee025607484ed1b8501de2ff85250466006c074912500de370c0a7805308863e7c0bf80f308ea02540a2825b065647aa03ac5db11b5019e04790a10125015e65281db196d00d600f80510082092402b80370eca00747548127214e0764058893d02264244182806702ca0e4c1fa805100ee01d401a856104ae256c212896a80ef0fd406882ad04b201dc4b686af12d501de1fa807704ee012203bc3c700ee425420a896080ef105c20d895c8093470c4af403580a201d446a856104ad007e020801d04922aa4067801f012e026c0098045011e0244093830500ee081c85380a3006a02dc5fd8137182900d605d8249003a0104554801f0136025c0098091011e049c03b80a3214e081c17c80cf006a03346168bfb09a20122066c041003e092400e80970026024404781271552028c18280cf016f06745f340498316043201ac4e51c7e3b3a00fcaa90492028c05b8041003e400c08c8deb07ea470412480cf006a16a408a88d2806b010405b801f20fe00740a38119021612842518deb07ea09240678035139203344694035a4420c24190826c803f00740208147016e023c00980990126046424e83150216128c0ef8deb07ea01248e08249019e1d940cb91bd003e05641238243048a1eec0db83cd0f3a0a3413a82af0aaa0d540928bcd148200d40774125837e069c4c7401f828e09241a8820b03c21654767810d003d046602080b7011e004c04c91c101260f3c08c82470bf6082a08cc041016e37ac1e783cb07ea0924067876520fe0e2c2fa855b046a0ac205bc0b702320e441e54119803a09240938041016e0aec000849d062a046471f819282330e4489940b7803a092409380cf07ea02dc25188d311c20336020849d062a128415d8001028e09240678765003a033408a81fb0216024400987bb04a21e741a2825d060e0f1c15089a50d46266208ac24909420fd406781ab022a3854153825711a9045608683c711a1043646d88cf046e231a066c249019e033446e85610aba0f32066c249019e105c46a40b787ea09240a380cf079e0f2c05b89a9071617d42ad8229135a1a3c35089ae816f092406780cd016e))) (q (q (ReplayFast.packedGroup 6 0x22200ac00500fe01dc877839100e20e4c5548007010a00541e4853f0bea41e46678b731e1634e200ac00500fe2ff4002807f010a0e4403b80070a32147428890ef00e2052c28087a90f26042418a80e10ada3b04106848b002a00a458e808707ca1b7c2088e4b04fa0a04505858f0c7e048c32e89f8810b001403b80070a320e44038839315522dc46a385f50f520f2469b8a1d1a8501fe00280070a322fec0028077163a00142ed856f000e1404877807f0dbe392c28a858a80ff00147e68bca80ef37ac1c880070796147428c913308ea38fc06b4071800e2ed412483910a3a14641e68eb30a9e004407e81f0800f0e441b783730026026471f8071000a0cb4767800680e3001408b909880db00141a8833d0371016e02d809880bb001402e4067800a09ec1338f41019501760c086eb0195011e00281ca8083016c0d680988047001413d827f06a5004610481070135001e0038566801f00141064007865a398a002c041000a008c00380111736003c09e81d915523234645919d1921008e0e8807c800b01f40a7800f0bfe008c00281fd22ed001603e8fe7001e17fc7ee81d9155200140158083000e3bec8ba81df0ad62f9c04586db0e6e2f840ec82628083003c03e8db300690046007807d000a07645548fe7224a01046d980111a1241ac686401180fa01040078db3224a001400390f71a2a0044627404180fa003c892804100fa003c6e184b7000e017462580471a2d0176002800703b22aa450e801118a1010603e800f224a3f9c00281d91552342450e8d0e807f092401d401183b22aa4002802b0021003e03e803f000a001c0078f0900da3f9c020805d00ce10cc63386011fb9019e003800500da31ac2b7804100fe076455480e301a2319202ec03f001e3c247f38041000a01b403f81d9155210e460b856f043203446064041849200140368c12804f1a140588318802303dc7a7400f9fce001401f8007001e00440c780270082001c002818f03b22aa40158c9f1e9e356a020c00503b22aa40208fb1191101060ec8aa9000a00ac00386d70db61b7439f86cf1b9601048c88ea71eca0e6c8818c648083001400381ec804f001c002800f007e00440c787a5025e322400281d9155200ac04286dd1d16032426e81568023076c002400f807e00140ed8005000e0764554800f1736032414c8c69143a319484e87a518d60dc45ae80f0801f00fc013812f0f4a026c10e81a1002232840078ca4802300140ec8aa9005603dc042839f0021009e01f8041053200140ec8aa90056020c51380268083003c02084b7098a0a54652404188720764554800500563b0c02080f70192280a020cc9d213a3292007c439000a01fc0ec8aa90ade086400780d11939003e0ec8aa9000a00ac007403f811a3f9c60a8007007e0104046814f00ba019c63c8c7f00ee31bc04b807118f9025e002800703b22aa424284c30d0a100c50e806f06e229ec2738b9a80cf01dc0334047800a07640238aa880ef01040469187017d019e0a7804100ce01c63b28e9680cf0104046805d029e019c10d828500b2025c8108077011a053c020806704360a1402c8097025e02cc1eb806f00ba07645548005005602d403884b7079d01de300808c80cf0234020814f0136393c300806680e30104046805d000a020c0ec8aa908723b0c0518ca680cf02340888007013607645ae812f008201745548005005601c405a81bb08720f3c25b8ec3194e03dc247405d829e087478485f901363d5408880711b5a1752020c08d007e001400381d91552010402e8caf18f2258c82080c909ba029436d812f0d9e1e9480f8d7480bb0104300827903b20d940028083000e444c06a81231be61e9404d821d019e0332023c0c916b50106300803f1fba30b201fc007000a1e5401f8007175d00fe00280ff049230c40ec8aa9000a00ac134400f81ee003a008c00503b22aa4015800718ca35746b0856f001d001603e8005043a026c78485f921da0f3c07480e6800b01f402380df000a01f47f3801100ce058c03b401180fa001402e803f0082037c08d80eb069200441b880c681d73bec06fc04100fa004427680478c020f3a020c07d000a00fc02e8c3500ba001403e90bf007e00448028c3103b2033c5548e37000e08046048371209a1a144df89970386323c4e5833b0592268c4ca8d971b9d004614c8034800b0174595807d000a36cc020400580fa17fc57a8b2300fa17fc57a8fe7000a370c273800703b22aa40258b2921ca03cc3a386d5233a2cd489a8b9a800b01f42ff800703b22aa47f38af5002200140238b3b17222dfc75e8b4a808f001c0ec8aa921ca100c3a28777008e05440bd8b38808f2d242c68b44800b2e1c59b8b4702620012008c1d9155201f47f385ff15ea053c003802307ae45d40fe8b65008e2e1c5bd80110475011e0ec8aa916ce16342198e81170500fe6ed80070bfe370c01f80471e623d7c0ff80e903660aec00981270402093c04b90470299017603e8fe700fa017401186010b02017403e83cf1fba037c075811b0cf60fd400382491e120d2408591ab1482070478b819502c103ae03e805d1fba037c1a483cf0b023c2412491ab000e03ec076860d0c2607e42bf83151f7603aa07dcfdd1bba0c8407540ed9fba09242278315051a09441f980eb9ca6290206fc0ed00b9) (ReplayFast.packedGroup 6 0x1046da827b04f2028405580d480b7138403e404180820f3403e4055887e0c52020c07d071601541e784e100de016c337846908e60d341af859b0ac60104073801b1989016e12584e11fba01c48d58dee80ab015403e838b0496366402d853c80ab15dc03e80e90629013605d80051785012e8728bbc809300145da40399b2e0192013cd9701d50016002802f01fe3aca002c02f02ba00bc7ee80271636045c002402f809203b40a5804900720124124810f00022f9c0178665020100be1f6802f175a199425e4049804e0124595811700ea012600f8be707da012c58d81eb0091012e2c08026809326c458d40058296020c01c85d9000e17d40258005003e09241b8901d0db61b3c36f8e55009206f436b873f136245640178055009a130c0b84055849233ac6718c3901523362026c73f21ca1a1467380a919b5012e1248371049230d40268c30809308f47338213008a026201cc01f017600e489285fb1fba01246928d190b1a34a2024c007003e02ec58d8011007244942fd908500de3f74024820316d2150c77881df203a26c436d86cf0096015434f896a80ab106405c404b92de105c4c1404992d2012c1a1820316d2150c00480f10091012e68c84031a5100e62f180110bf625fc3428be8805300bc26791e6800b001406f8249022e034408280291cde1b6c39b80391c3a35dc6c383b301c100e673786db0e6e387473786db0d9e1b5c39f802f136230e460d402981be0414068803d000a092401c802917222e141db804b0806394c1374029807a037c0828117003e092400280d10072177c014403997262e5c2c68b8a805300bc1f6866104a5001606f811709ce3f747598be1000a0154082855b003e00a401c4055800a2f8406f8eb31fba139c01e8117005a156c01cc921199226c2002c0df1fba17d406f8063007a00b40818be106ae3f742ec84e70492045c033837700de2d9c0028403076604ec41b8a0500aa281c24386e301c6392c06980390b16140402e406781a22d82031c0df008e00f40818be106ae3acc8aa8fdd09ce092405481050ab6157c2a8806f005e019c031873107ce036c1b483150e6610c403c8b8701de2cda03cc73f21ca2cec5cb8081232d00a608f8fdd0bb23acc27381171cde157c52285510dbe019c0238e5500c605f419982f3047e3d04014403d804e01f2018c031003100ae0af82e0804f2fac013802b007a01e42fa83cf003e12dc0af80c90351023e1738f88807b00ac013808f002600f404c832d020e02cc06780c100ca007c08c81bd1765046648789050d461a744858db51219033e015801f004e023c02380130132041c65c832d00ca0cf4170408f97d6023c0488079019e04640908be682332fac015801f00f2009c023808f012217a40608071017e251406484dd119e250c65c82ad02660662067c01f044a007c17c8305165d01e60138bb4806f00d4276402b80a2034c01b80ff065a36f40598078804f2fac0038117004e033c015803717c22f9c00f8e1d07da1cec39c8e4b1b9607ca067c10f0492001c8e0810501ea2f845f3866108ca10cc8fa402b8122284c015402984260262013c10f04922fac08b80cf024239c42738e871fba02a48138013005200dc09c85d90132291410981070232018c1f3817d0666007c037800702360da46878d09004e344a08dd12b0e75046604c8175008e041c03181cd09ce05a208bc1df022e379400f8beb03ca2f2208bcb1b17d607ac00f4115855a32e2089c0430a0904461528cb8821300d403e410784f609e403b41058072041407f807881a7014404c405d81660172031c06301a5010e0318042802b018c00a407980f22aa203dc07b155104160ea8aa881ff0e5c5544037806e2aa201cc039155101460288aa880db052c03640fda21a1b6207dc21702590306060837081ef08cc10040f38c0a0212068c19f01a103c6236820480f3014403c40eda2822aa2075c2a300c9036e14680db07f10086031802081830934060409b8936128c191809a804f176c0134085810a001c00c40278022009a074c3a90bf6387c14983ce81cf0d0c06540e1805e39bc4d886d70db61cfc367910281bf025c02f40d780e2233a002c00502dd0356002812a81a3001412a40cb800a032a067c0051d290336002828a818f00148f140c3800a06c205fc005082502d60028c928167001476740b1800a282a052c00513b9028e00281aa813f00148d94097800a027a044c0051ec5021e00290b6810b00145f84019800a006203fc0050c0501de002822280e300141a84065800a0d4a016c005041d00ae002820a803f00145ee4015800a0772003c01500ee001c28c90ef00e2052c1c98aa9003e00ac5ac80c9019e06ba015c02b00e200541c98aa9037a079400385010192090401687090e161bd4032402b803e01dc00385191655007e00f80070a3243bc5ec8393000e1464038814b02ee2aa401580150a0206f40f18e6f0dbe1be436d401f802a43bc1c8807107262aa400385010f621b6c367801f0f52032401584ff15a1007e00a83931552001c280829121de01c40a580c309fe2f6a00ac00500ee001c28c839100e20e4c554807f002a007c5b88d3f1a8e00ac7d787a90db63eb469b401f802a01fc03b800721de01c40a58501010a29cc2768393002a007a042c005199e2dcc6a081ef020a)) (q (ReplayFast.packedGroup 6 0x77c6aa800b0026000c03e800f0002002c010400180fa002408b800f03be000400685fb224a146c0e98dbb0032071a000c009022e01f4076800d176a000c000807d003e002405280070022045c007865d03be0014066806d0ce2005400b8593062a10c40144017803e01f400481170642003c0069125002e165c00c81c71b6a041c02d40198046009c00d817f0ac5005e03e800903be05ac07c4015823a15d406285cf09f23bc2002c0030012045c00681c90006002400080a509ae007c19e807d001a045c0ef80050027365c011802700ee17ec1134005800613b44a140018006002408b8321001a077c04880930002004c00283030576026478381d6802303cc65e400d80fa002e001802f00550026001807d000e00240178be08013002c0068009000601f401a800300fa00642768011004a005a004c003001a01f4004801509da015c00e8942804b000c70483ce803b001c05a80bf00910056001801d02520092004c00d001600540168009002100b600a8011004b000c37289d1000601f400383f511d223b4051833d03cd0056001807d002a0c1401b800300fa001c01280a303ce0cf411588e9128638b40a988ce804b000c03e800707ea259449f86a912b900560018015004313b400bc0171296252434d8942802f005c4c286b512ed005e34e86a912e9005600180090dca274447b88e90d3a23d2006c00b00fa021c038803905f60a9c0068015002d0066103803c802f000c03e800707ea13b4620807309ba2f0200ac003021100360018035000600e415282a70162001c27682891bd1002e03e8015124a002c48b86a70d52247c006891a80170054492800b00fa00e4153891912421a7c350891f078e246a00ac07d001f0044060809b0d160f3c1ae85c9009d002e124800b00222492005c00300fa00bc12480070016246c35284cf123e358c2fa86851acd002e03e800b123e00361e3891880171a6434f86a71246248486989168013000c12480fa800b0bf40384003800a002c006800f02be048400a801f002e03d4001800901921374521818d0dde17a412f8fed1655005e00b800d0006001c00781211641003e00a800b01920054002800b02be003a00bc003000e002460a808500161ec436e8e8b002a003407a8a42801b0014005815f001a002c06480158006001c0028049177500360068009002a0c8400b88cb060218cc33b4017918a001400b82bb05a6035a00bc015001a007c0018009002e02b46048c070bd2130c0c64017803e0bec46788d1002e23742ad85610219005e35c80030d76063200ac00d0006237c05780050022238434e88cf00e200e415382fb01b9003e03880bf119d0036049800f001a002c0028069003e005400489191c6e1ec436b873f0016000c003800517760e2c025804c802b0324005400f91920036004811680070014005800902be008400181171191000e005800d000a0084004815f00321144001800f030e00b415d830505f20bb417f88df119e2334465861f0c8a1d5c36387b50cd217a434e86b511b6238446b807f013613c2007c009001d000e002800b001a008400a806b0d9a097c0018019001600243d8808c802b001400b800b000a00340af8021118a00c403086e50012025c02f8003007628740ad8032801b002401e4005801200345f08005012d002e004800d01be002c0028be0801701f4028832d01a603fc6de80cb0166002a006c00700f9002e8e4807a801301f42fd8025002a00fc03e8fdd00160aec000800d162e032412580090ac2007c08680470229009600a807d1fba006e1538038802b01f47ee800b05760004006803f162e13740648673002a02c4088801b137a26e435589ba8037138400880e4802b01f40058673016e37bc270824b235500360128009808a010481f800b0ce6002403e83c91fba092c1b88def1e2e00fc00382bb00020a5c00690990c7e005488c860d04fe055405380430369003681f807d07a2002c33982790c7a041c006809d003619fc085830908ea11ac1f280d8801b09e403e83c91fba002c33981492292014c2cc800c802b005431f4045808240fc0058673001201f41e4824b06e237bc01f827d050618fc14b8015802a03f2020c07d0792092c02084111eb60164044809c808301f401f800b0792001c15d800120f20a5c29981128013092c03e800921f20f24005867306e202f2004c07d1fba0f2400586730b4616ac00483a91d76021c29580bc804b092c020807d222600fc00f8fdd001619cc14b80cb003600946cb8027018e03540478226804b032c0228047222600447ee8def00b63c5c2b08107013e0c241838cb901ea077c0868025037a03245d9404180fa444c0088fdd001619cc13d91e1004605546f79099224500fe076807c8057001c5f0400b80fa002c0a58071017e00ac076400b801600fc0058fdd2226001c0268ca0807f00fc00b400b8016015403e80ed0496010478b8fdd00e2002c2b683a900ba084c083863f042a145c07a85ab03be019403180c280cb000407b809480c7007c0038de704c22c5c5e385e301161e7c693405d80fa007c0208fdd00e2016e1e685610459003613d82ab02fe1592005c05b00ba002c0388249001a00ea005c05d001601046da810700ba01046da82ab045a006202ec3cf00b7016c234834308ee19bc03e8fdd062a) (ReplayFast.packedGroup 0 0x7d0002000c01a4001803e01f400481170002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24414 : (runProg 6 (evenMask 217) (s24414,get4 s24414 0) p24414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h71 h72 h74 h85 h102 h103 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have u64 := (R (R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85) u128 128)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s24414 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4160,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1138,(R Z5470 u36 36),Z1138,Z1138⟩,⟨(R u44 Z2172 44),(R (R Z7239 u10 10) u74 74),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u116 Z2904 116)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4568 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1388 91),Z5847,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2380 u102 102),(R (R Z7398 u21 21) u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3211⟩,⟨⟨Z681,(R (R Z4784 u8 8) u72 72),Z681,Z681⟩,⟨Z1544,Z6845,Z1544,Z1544⟩,⟨Z2541,(R (R Z7582 u21 21) u85 85),Z2541,Z2541⟩,Z3515⟩,⟨⟨(R u65 Z859 65),(R (R Z4901 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1813 u103 103),Z6998,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2753,Z7806,Z2753,Z2753⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4276 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1194 71),Z5596,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u44 Z2235 44),(R (R Z7263 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z4664,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R u91 Z1424 91),Z6728,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2415,Z7448,Z2415,Z2415⟩,(R u64 Z3270 64)⟩,⟨⟨Z717,(R (R Z4810 u8 8) u72 72),Z717,Z717⟩,⟨(R u91 Z1584 91),(R (R Z6907 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2586,(R (R Z7618 u21 21) u85 85),Z2586,Z2586⟩,Z3577⟩,⟨⟨Z934,Z5010,Z934,Z934⟩,⟨(R u37 Z1885 37),(R (R Z7176 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2797,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4368,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1227 u8 8),Z5721,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2310 101),Z7305,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3105⟩,⟨⟨Z560,Z4728,Z560,Z560⟩,⟨Z1503,Z6767,Z1503,Z1503⟩,⟨(R u44 Z2440 44),(R (R Z7493 u21 21) u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,(R u64 Z3288 64)⟩,⟨⟨(R u71 Z764 71),(R (R Z4851 u8 8) u72 72),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1635,(R (R Z6933 u21 21) u85 85),Z1635,Z1635⟩,⟨(R u116 Z2675 116),Z7676,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3644⟩,⟨⟨(R Z1013 u52 52),Z5043,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7196 u10 10) u74 74),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2834,(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4508,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1329 u25 25),(R Z5784 u36 36),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2351 u38 38),Z7347,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u64 Z3172 64)⟩,⟨⟨Z642,(R (R Z4750 u8 8) u72 72),Z642,Z642⟩,⟨Z1524,(R (R Z6809 u21 21) u85 85),Z1524,Z1524⟩,⟨Z2463,Z7544,Z2463,Z2463⟩,Z3380⟩,⟨⟨Z806,(R (R Z4873 u8 8) u72 72),Z806,Z806⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6962 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2693 116),Z7739,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3727⟩,⟨⟨Z1106,Z5214,Z1106,Z1106⟩,⟨(R u121 Z2106 121),(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u64 Z2867 64),(R (R Z4044 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4184,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1142 u85 85),Z5490,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2214,(R (R Z7245 u10 10) u74 74),Z2214,Z2214⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4584 u36 36),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u27 Z1395 27),Z5851,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2388,(R (R Z7413 u21 21) u85 85),Z2388,Z2388⟩,Z3251⟩,⟨⟨Z691,(R (R Z4795 u8 8) u72 72),Z691,Z691⟩,⟨Z1549,Z6854,Z1549,Z1549⟩,⟨(R Z2563 u52 52),(R (R Z7588 u21 21) u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3546⟩,⟨⟨Z894,(R Z4956 u36 36),Z894,Z894⟩,⟨Z1848,Z7006,Z1848,Z1848⟩,⟨(R Z2774 u38 38),Z7840,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3792⟩⟩,⟨⟨⟨Z35,Z4308,Z35,Z35⟩,⟨Z1203,Z5637,Z1203,Z1203⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z7270 u10 10) u74 74),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u121 Z2974 121)⟩,⟨⟨Z512,Z4680,Z512,Z512⟩,⟨(R u91 Z1428 91),(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2424,Z7463,Z2424,Z2424⟩,(R u64 Z3274 64)⟩,⟨⟨Z721,(R (R Z4822 u8 8) u72 72),Z721,Z721⟩,⟨(R u91 Z1591 91),(R (R Z6912 u10 10) u74 74),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2606,(R (R Z7625 u21 21) u85 85),Z2606,Z2606⟩,Z3602⟩,⟨⟨(R u27 Z945 27),Z5022,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),(R (R Z7180 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2804 u102 102),Z3841⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4416,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1232,Z5735,Z1232,Z1232⟩,⟨(R u101 Z2317 101),Z7315,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u44 Z583 44),(R (R Z4736 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1507,(R (R Z6793 u21 21) u85 85),Z1507,Z1507⟩,⟨Z2444,(R (R Z7499 u21 21) u85 85),Z2444,Z2444⟩,Z3341⟩,⟨⟨Z773,(R (R Z4857 u8 8) u72 72),Z773,Z773⟩,⟨Z1649,Z6940,Z1649,Z1649⟩,⟨(R u116 Z2680 116),Z7688,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3661⟩,⟨⟨(R u116 Z1025 116),Z5055,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z2058 u102 102) u103 103),(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,Z2841,(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4524,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1348,(R Z5788 u36 36),Z1348,Z1348⟩,⟨Z2358,Z7357,Z2358,Z2358⟩,Z3183⟩,⟨⟨Z650,(R (R Z4757 u8 8) u72 72),Z650,Z650⟩,⟨Z1529,Z6820,Z1529,Z1529⟩,⟨(R (R Z2482 u108 108) u128 128),Z7558,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3456⟩,⟨⟨Z813,(R (R Z4879 u8 8) u72 72),Z813,Z813⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6968 u21 21) u85 85),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u116 Z2698 116),Z7760,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3745⟩,⟨⟨Z1110,Z5431,Z1110,Z1110⟩,⟨(R u44 Z2119 44),(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u64 Z2874 64),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4216 u36 36),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1146 u85 85),Z5503,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7251 u10 10) u74 74),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4612,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u27 Z1399 27),Z5871,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2401,(R (R Z7421 u21 21) u85 85),Z2401,Z2401⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z700,(R (R Z4799 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1554 27),Z6876,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2570 116),(R (R Z7594 u21 21) u85 85),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3564⟩,⟨⟨Z906,Z4987,Z906,Z906⟩,⟨(R u116 Z1856 116),Z7022,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R Z2779 u38 38),Z3814⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4324,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1210,Z5661,Z1210,Z1210⟩,⟨Z2276,(R (R Z7284 u10 10) u74 74),Z2276,Z2276⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z541 91),Z4696,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1470 u25 25),(R (R Z6756 u10 10) u74 74),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R Z2432 u103 103),Z7477,(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R u64 Z3278 64)⟩,⟨⟨Z728,(R (R Z4836 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1598 91),(R (R Z6919 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2621 116),Z7650,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3620⟩,⟨⟨(R u91 Z973 91),Z5029,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1961 37),(R (R Z7186 u10 10) u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2808,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4448,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1245,Z5748,Z1245,Z1245⟩,⟨Z2329,(R (R Z7327 u21 21) u85 85),Z2329,Z2329⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R (R Z4741 u8 8) u36 36) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1511,Z6797,Z1511,Z1511⟩,⟨(R u44 Z2448 44),Z7520,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3355⟩,⟨⟨Z789,(R (R (R Z4861 u8 8) u36 36) u72 72),Z789,Z789⟩,⟨(R Z1656 u128 128),Z6949,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 Z2685 116),Z7700,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3689⟩,⟨⟨Z1029,Z5174,Z1029,Z1029⟩,⟨(R (R Z2062 u72 72) u103 103),(R (R Z7206 u10 10) u74 74),(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,(R Z2855 u103 103),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,Z4540,Z182,Z182⟩,⟨(R (R Z1356 u74 74) u89 89),Z5801,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2365,Z7371,Z2365,Z2365⟩,Z3202⟩,⟨⟨(R Z669 u69 69),(R (R Z4764 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1536,Z6827,Z1536,Z1536⟩,⟨(R (R Z2486 u108 108) u128 128),(R (R Z7569 u21 21) u85 85),(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,Z3472⟩,⟨⟨Z822,(R (R Z4885 u8 8) u72 72),Z822,Z822⟩,⟨(R Z1760 u102 102),Z6979,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u37 Z2712 37),Z7774,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3750⟩,⟨⟨Z1115,Z5452,Z1115,Z1115⟩,⟨Z2160,(R (R Z7228 u10 10) u74 74),Z2160,Z2160⟩,Z2888,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4252,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1180 71),Z5508,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 Z2227 44),(R (R Z7257 u10 10) u74 74),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z4640,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R u27 Z1404 27),Z6721,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2407,Z7441,Z2407,Z2407⟩,(R u64 Z3266 64)⟩,⟨⟨Z707,(R (R (R Z4803 u8 8) u36 36) u72 72),Z707,Z707⟩,⟨(R u27 Z1565 27),(R (R Z6903 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2579 116),(R (R Z7603 u21 21) u85 85),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3570⟩,⟨⟨Z930,(R Z5002 u36 36),Z930,Z930⟩,⟨(R Z1866 u108 108),Z7034,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2786,Z3822⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4344,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1222 u8 8),Z5704,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z2291 37),Z7296,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z550 91),Z4712,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z6762 u10 10) u74 74),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u44 Z2436 44),(R (R Z7489 u21 21) u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R u64 Z3282 64)⟩,⟨⟨(R u71 Z755 71),(R (R Z4845 u8 8) u72 72),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u64 Z1621 64),Z6926,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u116 Z2630 116),Z7658,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3637⟩,⟨⟨Z985,Z5038,Z985,Z985⟩,⟨Z2011,(R (R Z7191 u10 10) u74 74),Z2011,Z2011⟩,Z2827,Z3888⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4468,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1251 u72 72),(R Z5767 u36 36),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2342,Z7337,Z2342,Z2342⟩,(R u121 Z3150 121)⟩,⟨⟨Z621,(R (R Z4745 u8 8) u72 72),Z621,Z621⟩,⟨Z1515,Z6804,Z1515,Z1515⟩,⟨(R u64 (R u44 Z2452 44) 64),Z7534,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3373⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6956,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2689 116),Z7730,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3694⟩,⟨⟨(R u116 Z1034 116),Z5187,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u121 Z2093 121),(R (R Z7212 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2859,(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4556 u36 36),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1379 91),Z5820,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2374,Z7385,Z2374,Z2374⟩,(R Z3207 u128 128)⟩,⟨⟨Z674,(R (R Z4768 u8 8) u72 72),Z674,Z674⟩,⟨Z1540,Z6839,Z1540,Z1540⟩,⟨(R u121 Z2516 121),(R (R Z7575 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3495⟩,⟨⟨(R Z827 u72 72),(R (R Z4890 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1786 u36 36),Z6990,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u101 Z2734 101),Z7788,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3756⟩,⟨⟨Z1134,Z5461,Z1134,Z1134⟩,⟨(R (R Z2167 u74 74) u108 108),(R (R Z7233 u10 10) u74 74),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,Z2895,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4164,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1139,(R Z5472 u36 36),Z1139,Z1139⟩,⟨(R u44 Z2175 44),(R (R Z7240 u10 10) u74 74),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R Z2909 u128 128)⟩,⟨⟨Z247,(R Z4572 u36 36),Z247,Z247⟩,⟨(R u91 Z1390 91),Z5848,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2381 u102 102),Z7400,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u64 Z3213 64)⟩,⟨⟨Z685,(R (R Z4785 u8 8) u72 72),Z685,Z685⟩,⟨Z1545,Z6846,Z1545,Z1545⟩,⟨Z2547,(R (R Z7583 u21 21) u85 85),Z2547,Z2547⟩,Z3528⟩,⟨⟨(R u65 Z866 65),(R (R Z4902 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1814 u103 103),Z6999,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2758,Z7810,Z2758,Z2758⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4292,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1196 u85 85),Z5604,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2236 44),(R (R Z7266 u10 10) u74 74),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z443 65),Z4668,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1425 91),Z6729,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2418,Z7450,Z2418,Z2418⟩,(R u64 Z3271 64)⟩,⟨⟨(R Z718 u74 74),(R (R Z4811 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1585 91),(R (R Z6908 u10 10) u74 74),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2587,(R (R Z7620 u21 21) u85 85),Z2587,Z2587⟩,Z3579⟩,⟨⟨Z935,Z5011,Z935,Z935⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7177 u10 10) u74 74),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R Z2800 u102 102),Z3833⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4380,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1228,Z5723,Z1228,Z1228⟩,⟨(R u101 Z2311 101),(R (R Z7307 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z565,Z4732,Z565,Z565⟩,⟨Z1504,Z6770,Z1504,Z1504⟩,⟨(R u64 (R u44 Z2441 44) 64),(R (R Z7495 u21 21) u85 85),(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,Z3319⟩,⟨⟨(R u71 Z765 71),(R (R Z4852 u8 8) u72 72),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1640,Z6935,Z1640,Z1640⟩,⟨(R u116 Z2676 116),Z7679,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3645⟩,⟨⟨Z1016,Z5047,Z1016,Z1016⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z7197 u10 10) u74 74),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,Z2836,(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4512,Z141,Z141⟩,⟨(R (R Z1330 u10 10) u25 25),(R Z5785 u36 36),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2353 u38 38),Z7351,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u64 Z3173 64)⟩,⟨⟨Z645,(R (R Z4753 u8 8) u72 72),Z645,Z645⟩,⟨Z1526,(R (R Z6812 u21 21) u85 85),Z1526,Z1526⟩,⟨Z2465,Z7552,Z2465,Z2465⟩,Z3401⟩,⟨⟨Z807,(R (R Z4874 u8 8) u72 72),Z807,Z807⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6963 u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2695 116),Z7754,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3729⟩,⟨⟨Z1107,Z5215,Z1107,Z1107⟩,⟨(R u121 Z2109 121),(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u64 Z2868 64),(R (R Z4048 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4188,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1143 u85 85),Z5491,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7246 u10 10) u74 74),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z272 u38 38),(R Z4588 u36 36),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z1396 27),Z5852,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2389,(R (R Z7414 u21 21) u85 85),Z2389,Z2389⟩,Z3257⟩,⟨⟨(R Z694 u10 10),(R (R Z4796 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1550,Z6857,Z1550,Z1550⟩,⟨(R Z2564 u52 52),(R (R Z7589 u21 21) u85 85),(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3547⟩,⟨⟨Z896,Z4964,Z896,Z896⟩,⟨(R u116 Z1850 116),Z7007,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2776 u38 38),Z7846,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4312,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1205,Z5648,Z1205,Z1205⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7278 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u27 Z518 27),Z4684,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1429 91),(R (R Z6752 u10 10) u74 74),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2427,Z7466,Z2427,Z2427⟩,(R u64 Z3275 64)⟩,⟨⟨(R Z722 u74 74),(R (R Z4826 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1592 91),(R (R Z6914 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2613,Z7633,Z2613,Z2613⟩,Z3613⟩,⟨⟨(R u27 Z954 27),Z5025,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R Z7182 u10 10) u74 74),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,(R Z2805 u102 102),Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4428,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1236,Z5736,Z1236,Z1236⟩,⟨(R u101 Z2320 101),(R (R Z7323 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z596,(R (R Z4738 u8 8) u72 72),Z596,Z596⟩,⟨Z1508,Z6794,Z1508,Z1508⟩,⟨(R u64 Z2445 64),Z7502,(R u64 Z2445 64),(R u64 Z2445 64)⟩,Z3351⟩,⟨⟨Z777,(R (R Z4858 u8 8) u72 72),Z777,Z777⟩,⟨Z1653,Z6941,Z1653,Z1653⟩,⟨(R u116 Z2681 116),Z7691,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3663⟩,⟨⟨Z1026,Z5056,Z1026,Z1026⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z7203 u10 10) u74 74),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,Z2847,(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4528,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1351,Z5789,Z1351,Z1351⟩,⟨Z2359,Z7360,Z2359,Z2359⟩,Z3192⟩,⟨⟨(R Z665 u69 69),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1530,Z6823,Z1530,Z1530⟩,⟨(R Z2483 u108 108),Z7559,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3465⟩,⟨⟨Z815,(R (R Z4880 u8 8) u72 72),Z815,Z815⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6969 u21 21) u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u116 Z2699 116),Z7761,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3746⟩,⟨⟨Z1111,Z5432,Z1111,Z1111⟩,⟨Z2122,(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),Z2122,Z2122⟩,Z2875,(R Z4084 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4220,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,Z5505,Z1148,Z1148⟩,⟨(R Z2222 u123 123),(R (R Z7252 u10 10) u74 74),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4616,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u27 Z1401 27),(R (R Z6714 u10 10) u74 74),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2403,Z7424,Z2403,Z2403⟩,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z701,(R (R Z4800 u8 8) u72 72),Z701,Z701⟩,⟨(R u27 Z1558 27),Z6881,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2571 116),(R (R Z7595 u21 21) u85 85),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3566⟩,⟨⟨Z914,Z4989,Z914,Z914⟩,⟨Z1857,Z7025,Z1857,Z1857⟩,Z2781,Z3816⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4328,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1212,(R Z5668 u36 36),Z1212,Z1212⟩,⟨(R u37 Z2278 37),(R (R Z7285 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z544 91),Z4700,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z6758 u10 10) u74 74),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R Z2433 u103 103),Z7480,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R u64 Z3279 64)⟩,⟨⟨Z747,(R (R Z4838 u8 8) u72 72),Z747,Z747⟩,⟨Z1606,Z6921,Z1606,Z1606⟩,⟨(R u116 Z2623 116),Z7654,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3632⟩,⟨⟨(R u91 Z977 91),Z5032,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1969 37),(R (R Z7188 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2811,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4456,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1248 u72 72),Z5749,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2332,(R (R Z7329 u21 21) u85 85),Z2332,Z2332⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4742 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1512,Z6800,Z1512,Z1512⟩,⟨(R u64 Z2449 64),Z7526,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3357⟩,⟨⟨Z790,(R (R (R Z4864 u8 8) u36 36) u72 72),Z790,Z790⟩,⟨(R Z1657 u128 128),Z6950,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2686 116),Z7703,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3690⟩,⟨⟨(R u116 Z1030 116),Z5175,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u57 Z2067 57),(R (R Z7207 u10 10) u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z2856 u103 103),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z4544,Z187,Z187⟩,⟨(R (R Z1357 u74 74) u89 89),Z5812,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2367,Z7372,Z2367,Z2367⟩,Z3204⟩,⟨⟨(R Z670 u69 69),(R (R Z4765 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1537,Z6830,Z1537,Z1537⟩,⟨(R (R Z2487 u108 108) u128 128),(R (R Z7570 u21 21) u85 85),(R (R Z2487 u108 108) u128 128),(R (R Z2487 u108 108) u128 128)⟩,Z3475⟩,⟨⟨(R Z824 u72 72),(R (R Z4886 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1761 u102 102),Z6980,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u37 Z2714 37),Z7782,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3752⟩,⟨⟨(R Z1117 u21 21),(R Z5454 u36 36),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R Z2164 u108 108),(R (R Z7229 u10 10) u74 74),(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z2889,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4256,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1182 71),Z5571,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u44 Z2229 44),(R (R Z7259 u10 10) u74 74),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z4644,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u91 Z1421 91),Z6723,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2411,Z7442,Z2411,Z2411⟩,(R u64 Z3267 64)⟩,⟨⟨Z711,(R (R Z4806 u8 8) u72 72),Z711,Z711⟩,⟨(R u27 Z1570 27),(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2580 116),(R (R Z7606 u21 21) u85 85),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3572⟩,⟨⟨Z931,Z5005,Z931,Z931⟩,⟨(R u37 Z1879 37),(R (R Z7173 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2788,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4348,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1223,(R Z5710 u36 36),Z1223,Z1223⟩,⟨(R u37 Z2296 37),Z7297,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3052⟩,⟨⟨(R u91 Z554 91),Z4716,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1500,Z6764,Z1500,Z1500⟩,⟨Z2437,(R (R Z7490 u21 21) u85 85),Z2437,Z2437⟩,(R u64 Z3283 64)⟩,⟨⟨(R u71 Z758 71),(R (R Z4847 u8 8) u72 72),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u64 Z1622 64),Z6927,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2632,Z7661,Z2632,Z2632⟩,Z3639⟩,⟨⟨Z989,Z5039,Z989,Z989⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z7192 u10 10) u74 74),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,Z2829,Z3890⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4472,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1252 u72 72),(R Z5770 u36 36),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2345,Z7338,Z2345,Z2345⟩,Z3155⟩,⟨⟨Z622,(R (R Z4747 u8 8) u72 72),Z622,Z622⟩,⟨Z1516,(R (R Z6806 u21 21) u85 85),Z1516,Z1516⟩,⟨(R u44 Z2453 44),Z7537,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3375⟩,⟨⟨(R Z802 u8 8),(R (R Z4868 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6959 u21 21) u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2690 116),Z7735,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3696⟩,⟨⟨(R u116 Z1035 116),Z5189,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u121 Z2096 121),(R (R Z7213 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u64 Z2861 64),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z4560 u36 36),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1380 91),Z5822,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2376 u102 102),Z7386,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R Z3208 u128 128)⟩,⟨⟨Z675,(R (R Z4773 u8 8) u72 72),Z675,Z675⟩,⟨Z1541,Z6840,Z1541,Z1541⟩,⟨(R u121 Z2529 121),(R (R Z7576 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3508⟩,⟨⟨(R Z828 u72 72),(R (R Z4898 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1787 u36 36),Z6992,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2738 101),Z7789,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3763⟩,⟨⟨Z1135,Z5462,Z1135,Z1135⟩,⟨(R Z2168 u74 74),(R (R Z7235 u10 10) u74 74),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u116 Z2897 116),Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4176,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1140,Z5481,Z1140,Z1140⟩,⟨(R u44 Z2179 44),(R (R Z7242 u10 10) u74 74),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u57 Z2916 57)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4576 u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5849,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2382,Z7403,Z2382,Z2382⟩,(R u64 Z3219 64)⟩,⟨⟨Z686,(R (R Z4788 u8 8) u72 72),Z686,Z686⟩,⟨Z1546,Z6850,Z1546,Z1546⟩,⟨Z2558,(R (R Z7585 u21 21) u85 85),Z2558,Z2558⟩,Z3536⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z4903 u8 8) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1817 u103 103),Z7003,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2764,Z7834,Z2764,Z2764⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4300,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1201,Z5606,Z1201,Z1201⟩,⟨(R u44 Z2239 44),(R (R Z7267 u10 10) u74 74),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z450 65),Z4669,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1426 91),(R (R Z6748 u10 10) u74 74),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2420,Z7451,Z2420,Z2420⟩,(R u64 Z3272 64)⟩,⟨⟨(R Z719 u74 74),(R (R Z4812 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1586 91),(R (R Z6909 u10 10) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2592,(R (R Z7621 u21 21) u85 85),Z2592,Z2592⟩,Z3593⟩,⟨⟨Z936,(R Z5018 u36 36),Z936,Z936⟩,⟨(R u101 Z1898 101),(R (R Z7178 u10 10) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2802 u102 102),Z3835⟩⟩,⟨⟨⟨Z88,Z4408,Z88,Z88⟩,⟨Z1229,Z5724,Z1229,Z1229⟩,⟨(R u101 Z2313 101),Z7310,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u44 Z574 44),(R (R Z4733 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1505,Z6774,Z1505,Z1505⟩,⟨(R u44 Z2442 44),(R (R Z7496 u21 21) u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3322⟩,⟨⟨(R u71 Z768 71),(R (R Z4855 u8 8) u72 72),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1643,Z6936,Z1643,Z1643⟩,⟨(R u116 Z2678 116),Z7680,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3647⟩,⟨⟨(R u116 Z1019 116),Z5051,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z7199 u10 10) u74 74),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z2837,(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4516 u36 36),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1331 u10 10) u25 25),(R Z5786 u36 36),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R Z2354 u38 38),Z7353,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u64 Z3174 64)⟩,⟨⟨Z647,(R (R Z4755 u8 8) u72 72),Z647,Z647⟩,⟨Z1527,(R (R Z6813 u21 21) u85 85),Z1527,Z1527⟩,⟨Z2470,Z7554,Z2470,Z2470⟩,Z3441⟩,⟨⟨Z809,(R (R Z4875 u8 8) u72 72),Z809,Z809⟩,⟨Z1712,(R (R Z6965 u21 21) u85 85),Z1712,Z1712⟩,⟨(R u116 Z2696 116),Z7756,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3742⟩,⟨⟨Z1108,Z5221,Z1108,Z1108⟩,⟨Z2112,(R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85),Z2112,Z2112⟩,Z2869,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4204,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1144 u85 85),Z5492,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7248 u10 10) u74 74),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4596,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u27 Z1397 27),Z5869,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2392,(R (R Z7418 u21 21) u85 85),Z2392,Z2392⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z697 u10 10),(R (R Z4797 u8 8) u72 72),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1551,Z6872,Z1551,Z1551⟩,⟨(R Z2567 u52 52),(R (R Z7591 u21 21) u85 85),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3550⟩,⟨⟨Z898,Z4965,Z898,Z898⟩,⟨Z1851,Z7010,Z1851,Z1851⟩,(R Z2777 u38 38),Z3811⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4316,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1206,Z5649,Z1206,Z1206⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z7280 u10 10) u74 74),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u27 Z522 27),Z4688,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1430 91),(R (R Z6753 u10 10) u74 74),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2429 u103 103),Z7474,(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R u64 Z3276 64)⟩,⟨⟨(R Z723 u74 74),(R (R Z4827 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1596 91),(R (R Z6915 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2616 u52 52) u59 59),Z7643,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,Z3614⟩,⟨⟨(R u91 Z967 91),Z5026,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1959 37),(R (R Z7183 u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2806,Z3861⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4432 u36 36),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1238,Z5737,Z1238,Z1238⟩,⟨(R u101 Z2322 101),(R (R Z7324 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z608,(R (R Z4739 u8 8) u72 72),Z608,Z608⟩,⟨Z1509,Z6795,Z1509,Z1509⟩,⟨(R u44 Z2446 44),Z7509,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3352⟩,⟨⟨Z778,(R (R (R Z4859 u8 8) u36 36) u72 72),Z778,Z778⟩,⟨(R Z1654 u128 128),Z6944,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2683 116),Z7695,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3665⟩,⟨⟨Z1027,Z5136,Z1027,Z1027⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R Z7204 u10 10) u74 74),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,Z2850,(R (R (R Z4009 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4532,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5793,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2361,Z7364,Z2361,Z2361⟩,Z3193⟩,⟨⟨(R Z666 u69 69),(R (R Z4759 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1534,Z6824,Z1534,Z1534⟩,⟨(R (R Z2484 u108 108) u128 128),Z7564,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3469⟩,⟨⟨Z816,(R (R Z4881 u8 8) u72 72),Z816,Z816⟩,⟨(R Z1737 u38 38),Z6972,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2700,Z7766,Z2700,Z2700⟩,Z3747⟩,⟨⟨Z1112,Z5441,Z1112,Z1112⟩,⟨(R u44 Z2128 44),(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u64 Z2879 64),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4240,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1169 u7 7) u21 21),Z5506,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u44 Z2224 44),(R (R Z7254 u10 10) u74 74),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u71 Z343 71),Z4621,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u27 Z1402 27),Z6716,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2404,Z7434,Z2404,Z2404⟩,(R Z3263 u123 123)⟩,⟨⟨Z705,(R (R Z4801 u8 8) u72 72),Z705,Z705⟩,⟨(R u27 Z1559 27),(R (R Z6901 u10 10) u74 74),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2574,(R (R Z7599 u21 21) u85 85),Z2574,Z2574⟩,Z3568⟩,⟨⟨Z926,Z4990,Z926,Z926⟩,⟨(R u116 Z1860 116),Z7028,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2783,Z3818⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4336,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1214,Z5692,Z1214,Z1214⟩,⟨(R u37 Z2285 37),(R (R Z7290 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z546 91),Z4704,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z6759 u10 10) u74 74),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R Z2434 u103 103),Z7481,(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u71 Z752 71),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1609,Z6922,Z1609,Z1609⟩,⟨(R u116 Z2626 116),Z7655,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3633⟩,⟨⟨(R u91 Z979 91),Z5033,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1970 37),(R (R (R (R Z7189 u10 10) u21 21) u74 74) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2817,Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4460,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1249,Z5750,Z1249,Z1249⟩,⟨Z2336,(R (R Z7330 u21 21) u85 85),Z2336,Z2336⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z616 u108 108),(R (R Z4743 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1513,Z6801,Z1513,Z1513⟩,⟨Z2450,Z7528,Z2450,Z2450⟩,Z3359⟩,⟨⟨(R Z798 u8 8),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1658 u128 128),Z6951,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2687 116),Z7721,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3691⟩,⟨⟨(R u116 Z1031 116),Z5176,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u57 Z2080 57),(R (R Z7209 u10 10) u74 74),(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R Z2857 u103 103),(R (R Z4021 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4548,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5813,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2368,Z7375,Z2368,Z2368⟩,(R Z3205 u128 128)⟩,⟨⟨Z671,(R (R Z4766 u8 8) u72 72),Z671,Z671⟩,⟨Z1538,Z6833,Z1538,Z1538⟩,⟨(R u57 Z2490 57),(R (R Z7572 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3489⟩,⟨⟨(R Z825 u72 72),(R (R Z4887 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1763 u102 102),Z6983,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u101 Z2729 101),Z7784,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3753⟩,⟨⟨Z1132,Z5457,Z1132,Z1132⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R Z7230 u10 10) u74 74),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u116 Z2891 116),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4264,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1184 71),Z5587,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u44 Z2230 44),(R (R Z7260 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z4648,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u91 Z1422 91),Z6725,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2412,Z7444,Z2412,Z2412⟩,(R u64 Z3268 64)⟩,⟨⟨Z712,(R (R Z4807 u8 8) u72 72),Z712,Z712⟩,⟨(R u27 Z1572 27),(R (R Z6905 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2581 116),(R (R Z7607 u21 21) u85 85),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3574⟩,⟨⟨Z932,Z5006,Z932,Z932⟩,⟨(R u37 Z1880 37),(R (R Z7174 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2790,Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4352,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1224 u8 8),(R Z5713 u36 36),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2304 101),Z7301,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u116 Z3093 116)⟩,⟨⟨(R u91 Z555 91),Z4720,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1501,Z6765,Z1501,Z1501⟩,⟨(R u64 Z2438 64),(R (R Z7491 u21 21) u85 85),(R u64 Z2438 64),(R u64 Z2438 64)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u71 Z759 71),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u64 Z1626 64),Z6930,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2646 u123 123),Z7673,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3641⟩,⟨⟨Z1001,Z5040,Z1001,Z1001⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7193 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2830,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4476 u36 36),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1253 u72 72),(R Z5773 u36 36),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2348,Z7343,Z2348,Z2348⟩,Z3158⟩,⟨⟨Z634,(R (R Z4748 u8 8) u72 72),Z634,Z634⟩,⟨Z1518,(R (R Z6807 u21 21) u85 85),Z1518,Z1518⟩,⟨(R u64 (R u44 Z2454 44) 64),Z7540,(R u64 (R u44 Z2454 44) 64),(R u64 (R u44 Z2454 44) 64)⟩,Z3376⟩,⟨⟨(R Z803 u8 8),(R (R Z4869 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6960 u21 21) u85 85),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2691 116),Z7736,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3697⟩,⟨⟨Z1036,Z5190,Z1036,Z1036⟩,⟨(R u121 Z2100 121),(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2862,(R (R Z4036 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z4561 u36 36),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1381 91),Z5834,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2377 u102 102),Z7389,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3209⟩,⟨⟨Z679,(R (R (R Z4774 u8 8) u36 36) u72 72),Z679,Z679⟩,⟨Z1542,Z6842,Z1542,Z1542⟩,⟨(R u121 Z2532 121),(R (R Z7578 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3509⟩,⟨⟨(R Z829 u72 72),(R (R Z4899 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1788 u36 36),Z6995,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2740 101),Z7794,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3775⟩,⟨⟨Z1136,Z5463,Z1136,Z1136⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R Z7236 u10 10) u74 74),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u116 Z2898 116),(R Z4152 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4180,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1141,Z5487,Z1141,Z1141⟩,⟨Z2207,(R (R Z7243 u10 10) u74 74),Z2207,Z2207⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4580 u36 36),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1394,Z5850,Z1394,Z1394⟩,⟨Z2385,(R (R Z7411 u21 21) u85 85),Z2385,Z2385⟩,(R u64 Z3220 64)⟩,⟨⟨Z687,(R (R Z4792 u8 8) u72 72),Z687,Z687⟩,⟨Z1548,Z6851,Z1548,Z1548⟩,⟨Z2560,(R (R Z7586 u21 21) u85 85),Z2560,Z2560⟩,Z3539⟩,⟨⟨Z883,Z4955,Z883,Z883⟩,⟨(R u116 Z1847 116),Z7004,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2766,Z7835,Z2766,Z2766⟩,Z3789⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4304,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1202,(R Z5616 u36 36),Z1202,Z1202⟩,⟨(R u44 Z2242 44),(R (R Z7269 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4672,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u91 Z1427 91),(R (R Z6750 u10 10) u74 74),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2421,Z7458,Z2421,Z2421⟩,(R u64 Z3273 64)⟩,⟨⟨(R Z720 u74 74),(R (R Z4815 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1590 91),(R (R Z6911 u10 10) u74 74),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2594,(R (R Z7624 u21 21) u85 85),Z2594,Z2594⟩,Z3595⟩,⟨⟨(R u27 Z941 27),Z5021,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1899 101),(R (R Z7179 u10 10) u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2803 u102 102),Z3839⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4412,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1231,Z5734,Z1231,Z1231⟩,⟨(R u101 Z2316 101),Z7312,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3117 57)⟩,⟨⟨Z582,(R (R Z4735 u8 8) u72 72),Z582,Z582⟩,⟨Z1506,Z6782,Z1506,Z1506⟩,⟨(R u64 Z2443 64),(R (R Z7498 u21 21) u85 85),(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3339⟩,⟨⟨(R u71 Z770 71),(R (R Z4856 u8 8) u72 72),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1646,Z6937,Z1646,Z1646⟩,⟨(R u116 Z2679 116),Z7685,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3651⟩,⟨⟨(R u116 Z1022 116),Z5053,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2054,(R (R Z7200 u10 10) u74 74),Z2054,Z2054⟩,Z2839,(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4520,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1344,(R Z5787 u36 36),Z1344,Z1344⟩,⟨(R Z2355 u38 38),Z7356,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3178⟩,⟨⟨Z648,(R (R Z4756 u8 8) u72 72),Z648,Z648⟩,⟨Z1528,(R (R Z6815 u21 21) u85 85),Z1528,Z1528⟩,⟨Z2476,Z7555,Z2476,Z2476⟩,Z3443⟩,⟨⟨Z810,(R (R Z4876 u8 8) u72 72),Z810,Z810⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6966 u21 21) u85 85),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u116 Z2697 116),Z7757,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3743⟩,⟨⟨Z1109,Z5402,Z1109,Z1109⟩,⟨Z2117,(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),Z2117,Z2117⟩,(R u64 Z2873 64),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4212,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1145 u85 85),Z5493,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7249 u10 10) u74 74),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4608,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u27 Z1398 27),Z5870,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2394,(R (R Z7420 u21 21) u85 85),Z2394,Z2394⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z699,(R (R Z4798 u8 8) u72 72),Z699,Z699⟩,⟨Z1552,Z6875,Z1552,Z1552⟩,⟨(R u116 Z2568 116),(R (R Z7592 u21 21) u85 85),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3563⟩,⟨⟨Z901,Z4985,Z901,Z901⟩,⟨(R u116 Z1854 116),Z7014,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R Z2778 u38 38),Z3813⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4320,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1208,Z5659,Z1208,Z1208⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7281 u10 10) u74 74),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u27 Z531 27),Z4692,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1446,(R (R Z6754 u10 10) u74 74),Z1446,Z1446⟩,⟨(R Z2430 u103 103),Z7476,(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R u64 Z3277 64)⟩,⟨⟨Z724,(R (R Z4834 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1597 91),Z6917,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2618 u52 52) u59 59),Z7649,(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩,Z3615⟩,⟨⟨(R u91 Z971 91),Z5028,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1960 37),(R (R Z7185 u10 10) u74 74),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2807,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4436,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1242,Z5747,Z1242,Z1242⟩,⟨Z2325,(R (R Z7326 u21 21) u85 85),Z2325,Z2325⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4740 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1510,Z6796,Z1510,Z1510⟩,⟨(R u64 (R u44 Z2447 44) 64),Z7510,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,Z3353⟩,⟨⟨Z783,(R (R (R Z4860 u8 8) u36 36) u72 72),Z783,Z783⟩,⟨(R Z1655 u128 128),(R (R Z6946 u21 21) u85 85),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2684 116),Z7699,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3668⟩,⟨⟨(R u116 Z1028 116),(R Z5153 u36 36),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R Z7205 u10 10) u74 74),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,(R Z2853 u103 103),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z176,Z4536,Z176,Z176⟩,⟨(R Z1355 u89 89),Z5799,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2362,Z7367,Z2362,Z2362⟩,Z3201⟩,⟨⟨(R Z668 u69 69),(R (R Z4761 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1535,Z6826,Z1535,Z1535⟩,⟨(R Z2485 u128 128),(R (R Z7568 u21 21) u85 85),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3470⟩,⟨⟨Z819,(R (R Z4882 u8 8) u72 72),Z819,Z819⟩,⟨(R Z1759 u102 102),Z6974,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u37 Z2703 37),Z7771,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3749⟩,⟨⟨Z1114,Z5443,Z1114,Z1114⟩,⟨Z2148,(R (R Z7227 u10 10) u74 74),Z2148,Z2148⟩,(R u116 Z2886 116),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4244,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1174 u7 7) u21 21),Z5507,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u44 Z2226 44),(R (R Z7255 u10 10) u74 74),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z2946⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z4636,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u27 Z1403 27),(R (R Z6718 u21 21) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2406,Z7438,Z2406,Z2406⟩,(R u64 Z3265 64)⟩,⟨⟨Z706,(R (R Z4802 u8 8) u72 72),Z706,Z706⟩,⟨(R u27 Z1564 27),(R (R Z6902 u10 10) u74 74),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2578 116),(R (R Z7600 u21 21) u85 85),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3569⟩,⟨⟨Z927,Z5001,Z927,Z927⟩,⟨(R u116 Z1863 116),Z7029,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2784,Z3821⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4337,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1219,Z5703,Z1219,Z1219⟩,⟨(R u37 Z2290 37),(R (R Z7294 u21 21) u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z548 91),Z4708,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z6761 u10 10) u74 74),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2435,Z7486,Z2435,Z2435⟩,(R u64 Z3281 64)⟩,⟨⟨Z754,(R (R Z4842 u8 8) u72 72),Z754,Z754⟩,⟨Z1620,Z6923,Z1620,Z1620⟩,⟨(R u116 Z2627 116),Z7657,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3635⟩,⟨⟨(R u91 Z980 91),Z5035,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1972 37),(R (R Z7190 u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2824,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4464,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1250 u72 72),Z5751,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2341,Z7334,Z2341,Z2341⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4744 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1514,Z6803,Z1514,Z1514⟩,⟨(R u64 Z2451 64),Z7533,(R u64 Z2451 64),(R u64 Z2451 64)⟩,Z3372⟩,⟨⟨(R Z799 u8 8),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6953,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2688 116),Z7725,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3692⟩,⟨⟨(R u116 Z1033 116),Z5177,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z2086,(R (R Z7210 u10 10) u74 74),Z2086,Z2086⟩,(R Z2858 u103 103),(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4552,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5816,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2371,Z7383,Z2371,Z2371⟩,(R Z3206 u128 128)⟩,⟨⟨Z673,(R (R Z4767 u8 8) u72 72),Z673,Z673⟩,⟨Z1539,Z6837,Z1539,Z1539⟩,⟨(R u57 Z2499 57),(R (R Z7573 u21 21) u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3491⟩,⟨⟨Z826,(R (R Z4888 u8 8) u72 72),Z826,Z826⟩,⟨Z1765,Z6986,Z1765,Z1765⟩,⟨(R u101 Z2732 101),Z7785,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3754⟩,⟨⟨Z1133,Z5460,Z1133,Z1133⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z7232 u10 10) u74 74),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u116 Z2892 116),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4272,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1193 71),Z5594,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u44 Z2233 44),(R (R Z7262 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u1 Z417 1),Z4660,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1423 91),Z6726,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,Z7447,Z2414,Z2414⟩,(R u64 Z3269 64)⟩,⟨⟨Z713,(R (R Z4809 u8 8) u72 72),Z713,Z713⟩,⟨(R u91 Z1580 91),(R (R Z6906 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2583 116),(R (R Z7610 u21 21) u85 85),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3575⟩,⟨⟨Z933,Z5008,Z933,Z933⟩,⟨(R u37 Z1881 37),(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2794,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4356,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1225 u8 8),(R Z5715 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2307 101),Z7304,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨(R u91 Z557 91),Z4724,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1502,(R (R Z6766 u21 21) u85 85),Z1502,Z1502⟩,⟨Z2439,(R (R Z7492 u21 21) u85 85),Z2439,Z2439⟩,(R u64 Z3286 64)⟩,⟨⟨(R u71 Z761 71),(R (R Z4850 u8 8) u72 72),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1627,Z6932,Z1627,Z1627⟩,⟨(R u116 Z2674 116),Z7675,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3642⟩,⟨⟨(R Z1011 u52 52),Z5041,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7194 u10 10) u74 74),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z2831,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4500,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,(R Z5783 u36 36),Z1307,Z1307⟩,⟨(R Z2350 u38 38),Z7344,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u64 Z3160 64)⟩,⟨⟨Z640,(R (R Z4749 u8 8) u72 72),Z640,Z640⟩,⟨Z1520,(R (R Z6808 u21 21) u85 85),Z1520,Z1520⟩,⟨(R u64 Z2455 64),Z7541,(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3378⟩,⟨⟨Z804,(R (R Z4872 u8 8) u72 72),Z804,Z804⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6961 u21 21) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2692 116),Z7738,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3726⟩,⟨⟨Z1095,Z5191,Z1095,Z1095⟩,⟨(R u121 Z2102 121),(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2863,(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4564 u36 36),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1387 91),Z5842,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2379 u102 102),Z7395,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R Z3210 u128 128)⟩,⟨⟨Z680,(R (R Z4780 u8 8) u72 72),Z680,Z680⟩,⟨Z1543,Z6843,Z1543,Z1543⟩,⟨Z2537,(R (R Z7579 u21 21) u85 85),Z2537,Z2537⟩,Z3512⟩,⟨⟨Z830,(R (R Z4900 u8 8) u72 72),Z830,Z830⟩,⟨Z1799,Z6996,Z1799,Z1799⟩,⟨(R Z2748 u85 85),Z7803,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3776⟩,⟨⟨Z1137,(R Z5469 u36 36),Z1137,Z1137⟩,⟨Z2170,(R (R Z7238 u10 10) u74 74),Z2170,Z2170⟩,Z2901,Z4156⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24414 ok24414)
