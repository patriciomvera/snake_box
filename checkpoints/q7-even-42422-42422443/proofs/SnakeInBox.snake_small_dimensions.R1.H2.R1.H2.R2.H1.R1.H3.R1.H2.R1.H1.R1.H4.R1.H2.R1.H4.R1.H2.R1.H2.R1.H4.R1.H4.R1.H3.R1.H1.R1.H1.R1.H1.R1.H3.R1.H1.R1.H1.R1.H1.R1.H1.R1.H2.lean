import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s22842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659287601196) (lf 57349) (lf 57349)) (node (lf 128104984289417) (lf 8191345235418162102280) (lf 128104984289417) (lf 128104984289417)) (node (lf 6510272597) (lf 8707863122861712195676) (lf 6510272597) (lf 6510272597)) (lf 8121032761)) (node (node (lf 85771370446980) (lf 9150296712871999160344) (lf 85771370446980) (lf 85771370446980)) (node (lf 1080961229026328744) (lf 8781713105571002810380) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 140202833862815) (lf 3211529)) (node (node (lf 103914654638235) (lf 1035937877001551916) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557138589) (lf 120960238452816) (lf 106115557138589) (lf 106115557138589)) (lf 16443547813) (lf 3227993)) (node (node (lf 1351717) (lf 1117024664285020260) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 8117360116132747804708) (lf 15638012103) (lf 15638012103)) (lf 132507057873069) (lf 864777999202385950))) (node (node (node (lf 1335431) (lf 105565599039546) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 122055186694156) (lf 59926403915789) (lf 59926403915789)) (lf 14967087323) (lf 16846119099)) (node (node (lf 5838725143) (lf 1117024659184746520) (lf 5838725143) (lf 5838725143)) (node (lf 1564823) (lf 103364830920736) (lf 1564823) (lf 1564823)) (lf 794719) (lf 3326223)) (node (node (lf 2214846491) (lf 9297996781644673400884) (lf 2214846491) (lf 2214846491)) (node (lf 17114341567) (lf 8117288053041151606810) (lf 17114341567) (lf 17114341567)) (lf 1044962122311188646) (lf 3309929)) (node (node (lf 125905424130181) (lf 90169080578056) (lf 125905424130181) (lf 125905424130181)) (node (lf 1794187) (lf 127555966140476) (lf 1794187) (lf 1794187)) (lf 13503584176538449985582) (lf 1144037459983581280))) (node (node (node (lf 73735) (lf 1966280) (lf 73735) (lf 73735)) (node (lf 1062952877965025420) (lf 6936714439023520940044) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 12839492374438441861204) (lf 1139548161054703836)) (node (node (lf 101715631349897) (lf 9298167905236374257692) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622825) (lf 129753378816036) (lf 16711622825) (lf 16711622825)) (lf 123710025113761) (lf 3457327)) (node (node (lf 999903581619609754) (lf 9298167925027583557696) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 106115557171377) (lf 8707755000186771390490) (lf 106115557171377) (lf 106115557171377)) (lf 136904835915945) (lf 3187075)) (node (node (lf 15503532199) (lf 6493974564656153624584) (lf 15503532199) (lf 15503532199)) (node (lf 22549241934) (lf 130856782774366) (lf 22549241934) (lf 22549241934)) (lf 132507192074417) (lf 92369446043676))) (node (node (node (lf 110511187370117) (lf 136354475212896) (lf 110511187370117) (lf 110511187370117)) (node (lf 1450033) (lf 8117360102938608271372) (lf 1450033) (lf 1450033)) (lf 1135030266232520860) (lf 8523849793)) (node (node (lf 8043492070650799079562) (lf 8265096200508301541416) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064504349) (lf 127555160834096) (lf 33539064504349) (lf 33539064504349)) (lf 1876069) (lf 3227975)) (node (node (lf 106113677910169) (lf 8265105231896812109908) (lf 106113677910169) (lf 106113677910169)) (node (lf 15302459524) (lf 8117414157129253093408) (lf 15302459524) (lf 15302459524)) (lf 8255283307) (lf 15033524320)) (node (node (lf 89464347826477860678582308) (lf 129751499767816) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 981902380739747986) (lf 8707908134668730171440) (lf 981902380739747986) (lf 981902380739747986)) (lf 2056403) (lf 117658348077086)))) (node (node (node (node (lf 155655) (lf 13423198254) (lf 155655) (lf 155655)) (node (lf 8560118005452542083208) (lf 8707863076682223829000) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6510272537) (lf 8781713156148537688168) (lf 6510272537) (lf 6510272537)) (lf 16712106168)) (node (node (lf 148437157003270) (lf 9150359763266782461976) (lf 148437157003270) (lf 148437157003270)) (node (lf 1387172460931514421) (lf 96767358402586) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 140202699579551) (lf 3326217)) (node (node (lf 121508719730843) (lf 9150539918246993887276) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472861) (lf 122060555403356) (lf 139101174472861) (lf 139101174472861)) (lf 57731273252903) (lf 3277149)) (node (node (lf 55528894308389) (lf 1144052859924365436) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595147913) (lf 8117414159328276348964) (lf 128106595147913) (lf 128106595147913)) (lf 139104396091565) (lf 1008898684836642856))) (node (node (node (lf 729663413244969092) (lf 138550948364346) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 97318390243469) (lf 5903651734897633214476) (lf 97318390243469) (lf 97318390243469)) (lf 14967070931) (lf 8389501021)) (node (node (lf 14429659287) (lf 9150341751067296202780) (lf 14429659287) (lf 14429659287)) (node (lf 8120705081) (lf 122056528871456) (lf 8120705081) (lf 8120705081)) (lf 6510321745) (lf 3277083)) (node (node (lf 2080595991) (lf 9298167918430513791028) (lf 2080595991) (lf 2080595991)) (node (lf 12819226783) (lf 96767358402586) (lf 12819226783) (lf 12819226783)) (lf 66527500755045) (lf 3309933)) (node (node (lf 6641602578041397330052) (lf 108860778528776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6376005711) (lf 120959567364166) (lf 6376005711) (lf 6376005711)) (lf 140203907735783) (lf 86871619387416))) (node (node (node (lf 10134560903) (lf 117661971955796) (lf 10134560903) (lf 10134560903)) (node (lf 3288719399) (lf 8191093036038052151308) (lf 3288719399) (lf 3288719399)) (lf 12839492374438441811996) (lf 9335178535360133824700)) (node (node (lf 828750302635278472) (lf 9150620974244193681436) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138001528627387) (lf 1622086) (lf 138001528627387) (lf 138001528627387)) (lf 123709958095008) (lf 3309873)) (node (node (lf 18144022470681) (lf 1008923977697722454) (lf 18144022470681) (lf 18144022470681)) (node (lf 7121298999747529801888) (lf 8707863086577828479002) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 136904835899561) (lf 3473791)) (node (node (lf 15503581351) (lf 6493992579054663139336) (lf 15503581351) (lf 15503581351)) (node (lf 132506252353737) (lf 7674737344151785357360) (lf 132506252353737) (lf 132506252353737)) (lf 132507057660081) (lf 105563585773596))) (node (node (node (lf 900812293645844612) (lf 136354743648356) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416605737) (lf 8117414146134136815628) (lf 35737416605737) (lf 35737416605737)) (lf 69825498701911) (lf 8389599329)) (node (node (lf 1286173) (lf 8412724196293774934056) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 114361826410556) (lf 35738221977645) (lf 35738221977645)) (lf 15906676963) (lf 3162443)) (node (node (lf 123705863938201) (lf 1117024663211278420) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027664488512300269574) (lf 8781641058972081029152) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16040943843) (lf 16912572540)) (node (node (lf 128104447402149) (lf 8191147077034557440008) (lf 128104447402149) (lf 128104447402149)) (node (lf 16443482325) (lf 8560226107782356140102) (lf 16443482325) (lf 16443482325)) (lf 16980582645) (lf 105564391079976)))) (node (node (node (node (lf 548899) (lf 16107552814) (lf 548899) (lf 548899)) (node (lf 33538393350181) (lf 87970325725196) (lf 33538393350181) (lf 33538393350181)) (lf 8120868889) (lf 17114833147)) (node (node (lf 1216014783430770694) (lf 1144024266716463128) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 134153036562613) (lf 120956614574106) (lf 134153036562613) (lf 134153036562613)) (lf 1144037465621446814) (lf 3260685)) (node (node (lf 121508719730829) (lf 1117024660526923820) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808194401632412) (lf 127558247841886) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 131407277777123) (lf 3211615)) (node (node (lf 95119098552483) (lf 76974940848136) (lf 95119098552483) (lf 95119098552483)) (node (lf 128107132035209) (lf 103365904662576) (lf 128107132035209) (lf 128107132035209)) (lf 1135039063399415980) (lf 1116998270033264704))) (node (node (node (lf 2483134469) (lf 136352327729216) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 8191048000041778364428) (lf 130304007577741) (lf 130304007577741)) (lf 16846119067) (lf 68726792364093)) (node (node (lf 14429708439) (lf 6862999529118679597084) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 1343524) (lf 12953526453) (lf 12953526453)) (lf 53332555735073) (lf 3211553)) (node (node (lf 86441664369572614550798358) (lf 9298167921729048674362) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1581121) (lf 130852219371546) (lf 1581121) (lf 1581121)) (lf 1621361843598311524) (lf 3285391)) (node (node (lf 8412526040113556504708) (lf 127552476479496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449731143) (lf 122059750096976) (lf 7449731143) (lf 7449731143)) (lf 1144046262788374758) (lf 98966247473176))) (node (node (node (lf 13356032135) (lf 136353669906516) (lf 13356032135) (lf 13356032135)) (node (lf 7449600047) (lf 103363488743436) (lf 7449600047) (lf 7449600047)) (lf 139103053766869) (lf 14093884496544365527102)) (node (node (lf 10404368998033204142098) (lf 9150593953745941037086) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004373065261210) (lf 1900648) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 6913040483) (lf 3473719)) (node (node (lf 53328528793625) (lf 1117015866312949856) (lf 53328528793625) (lf 53328528793625)) (node (lf 869299194036617376) (lf 96767761055776) (lf 869299194036617376) (lf 869299194036617376)) (lf 9150666052579048063144) (lf 10470121500)) (node (node (lf 57727112241161) (lf 8707601867903835865096) (lf 57727112241161) (lf 57727112241161)) (node (lf 16107962577) (lf 8707755012281399296048) (lf 16107962577) (lf 16107962577)) (lf 8892402629997261095088) (lf 123155772080156))) (node (node (node (lf 1155211) (lf 17047617662) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 8707754992490189996044) (lf 106114751783085) (lf 106114751783085)) (lf 69825364418591) (lf 1729451534465302624)) (node (node (lf 33537051025421) (lf 1080989266169593896) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810925) (lf 129754989428796) (lf 68723570810925) (lf 68723570810925)) (lf 15906709733) (lf 3293515)) (node (node (lf 1008894837821505688) (lf 9150621011627589025888) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 118210990497927) (lf 108862657576996) (lf 118210990497927) (lf 118210990497927)) (lf 68726792429613) (lf 864774700667502616)) (node (node (lf 101716705222821) (lf 8560136001704948105224) (lf 101716705222821) (lf 101716705222821)) (node (lf 6376054855) (lf 8707863110767084290118) (lf 6376054855) (lf 6376054855)) (lf 16980549861) (lf 136350717116456)))) (node (node (node (node (lf 1204357) (lf 105565196386356) (lf 1204357) (lf 1204357)) (node (lf 59927477755949) (lf 103363488743436) (lf 59927477755949) (lf 59927477755949)) (lf 1794139) (lf 17114816747)) (node (node (lf 14161240211) (lf 8265105198911463276568) (lf 14161240211) (lf 14161240211)) (node (lf 1564857) (lf 130852219371546) (lf 1564857) (lf 1564857)) (lf 53332690051153) (lf 3211535)) (node (node (lf 8117414157133615939724) (lf 9150593962542034059310) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341855) (lf 130857453863016) (lf 8523341855) (lf 8523341855)) (lf 131407143526599) (lf 3514795)) (node (node (lf 125906229436579) (lf 8559919828922833928200) (lf 125906229436579) (lf 125906229436579)) (node (lf 876611) (lf 127555160834096) (lf 876611) (lf 876611)) (lf 61030076833839) (lf 136352864755832))) (node (node (node (lf 11074117765) (lf 14362935382) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884109) (lf 8117288045344570212364) (lf 130304812884109) (lf 130304812884109)) (lf 68725987057749) (lf 139104664527069)) (node (node (lf 1677910025) (lf 9150449837458353291292) (lf 1677910025) (lf 1677910025)) (node (lf 12953526441) (lf 114360215797796) (lf 12953526441) (lf 12953526441)) (lf 794657) (lf 3326245)) (node (node (lf 122606352326807) (lf 1117002671636545600) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362543153) (lf 8117414153830718210074) (lf 4362543153) (lf 4362543153)) (lf 132506789404901) (lf 3424627)) (node (node (lf 6912548903) (lf 6493947543058389352456) (lf 6912548903) (lf 6912548903)) (node (lf 909391) (lf 127558113624156) (lf 909391) (lf 909391)) (lf 132507192107241) (lf 16107372568))) (node (node (node (lf 1188972292462395396) (lf 139652339056726) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 104465417232550) (lf 127552744914956) (lf 104465417232550) (lf 104465417232550)) (lf 139103322218653) (lf 140204511707326)) (node (node (lf 120409073885339) (lf 131954818482216) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738222026805) (lf 108863462883376) (lf 35738222026805) (lf 35738222026805)) (lf 15369789603) (lf 3350935)) (node (node (lf 10625756950164884652056) (lf 136355549610104) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 811075) (lf 129753110380576) (lf 811075) (lf 811075)) (lf 9150666052578913616040) (lf 12483387450)) (node (node (lf 57728185999397) (lf 114358336749576) (lf 57728185999397) (lf 57728185999397)) (node (lf 14295916691) (lf 8191345257408394657840) (lf 14295916691) (lf 14295916691)) (lf 2056437) (lf 139648446742556))) (node (node (node (lf 147337511018500) (lf 5829873772398985314328) (lf 147337511018500) (lf 147337511018500)) (node (lf 132504104607917) (lf 8707863078881247084556) (lf 132504104607917) (lf 132504104607917)) (lf 123710025195735) (lf 3162371)) (node (node (lf 51129505521677) (lf 9297969755648862617644) (lf 51129505521677) (lf 51129505521677)) (node (lf 139101174472891) (lf 122059079008326) (lf 139101174472891) (lf 139101174472891)) (lf 15638241445) (lf 3244369)) (node (node (lf 1008911880453062808) (lf 1144046261780856928) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 126457260597382) (lf 129753378816036) (lf 126457260597382) (lf 126457260597382)) (lf 13429788191944845590572) (lf 109961632899100)) (node (node (lf 128105521160357) (lf 8707754990291166740488) (lf 128105521160357) (lf 128105521160357)) (node (lf 122060220809414) (lf 8560280156475442823248) (lf 122060220809414) (lf 122060220809414)) (lf 16443547829) (lf 102266124582956))))) (node (node (node (node (node (lf 155653) (lf 123156845821996) (lf 155653) (lf 155653)) (node (lf 128105521160329) (lf 8560280116893024223240) (lf 128105521160329) (lf 128105521160329)) (node (lf 8120885333) (lf 8781650099156684619868) (lf 8120885333) (lf 8120885333)) (lf 136905641238713)) (node (node (lf 94567463469188) (lf 7822194189957278826520) (lf 94567463469188) (lf 94567463469188)) (node (lf 1080969475564880044) (lf 87971265249306) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 140202699612375) (lf 3227913)) (node (node (lf 121506840682651) (lf 131954818514988) (lf 121506840682651) (lf 121506840682651)) (node (lf 139101174472885) (lf 127557308317776) (lf 139101174472885) (lf 139101174472885)) (lf 9003074085041039229092) (lf 3178845)) (node (node (lf 29140078338083) (lf 1135039062794535012) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490512009) (lf 8191147092427720228900) (lf 13490512009) (lf 13490512009)) (lf 130307900350637) (lf 109961767116830))) (node (node (node (lf 1204363) (lf 116560715481146) (lf 1204363) (lf 1204363)) (node (lf 59927477723149) (lf 127552744914956) (lf 59927477723149) (lf 59927477723149)) (lf 14832853203) (lf 9372081034554964132026)) (node (node (lf 10268893331) (lf 1135039057694261272) (lf 10268893331) (lf 10268893331)) (node (lf 1368215) (lf 108862389141536) (lf 1368215) (lf 1368215)) (lf 6510338081) (lf 3424531)) (node (node (lf 2214846487) (lf 8265006135112823734324) (lf 2214846487) (lf 2214846487)) (node (lf 12819325103) (lf 8560009910810986151962) (lf 12819325103) (lf 12819325103)) (lf 1071984270166769830) (lf 3178861)) (node (node (lf 99517413499013) (lf 1114120) (lf 99517413499013) (lf 99517413499013)) (node (lf 1925259) (lf 129754989428796) (lf 1925259) (lf 1925259)) (lf 13503584176538181550126) (lf 136355549110392))) (node (node (node (lf 4764803079) (lf 16644636792) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763625100) (lf 7305649320498383061004) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 12839366271999406669852) (lf 1139548161054703804)) (node (node (lf 87971199107208) (lf 9371954881531346681884) (lf 87971199107208) (lf 87971199107208)) (node (lf 16711622809) (lf 130852890460196) (lf 16711622809) (lf 16711622809)) (lf 123709890896033) (lf 3506479)) (node (node (lf 999903581619609750) (lf 9371954901322555981888) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115557171361) (lf 8191345245313766752282) (lf 106115557171361) (lf 106115557171361)) (lf 136905372803301) (lf 3219847)) (node (node (lf 11745419427) (lf 6936696422425988169736) (lf 11745419427) (lf 11745419427)) (node (lf 184724396580942) (lf 129757942218856) (lf 184724396580942) (lf 184724396580942)) (lf 132507191877809) (lf 94568469331996))) (node (node (node (lf 110512261243017) (lf 138553498501216) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189365801) (lf 8191147079233580695564) (lf 26941189365801) (lf 26941189365801)) (lf 1135028616763703452) (lf 8523817057)) (node (node (lf 8043618172539944263818) (lf 9150539916047970631720) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860085) (lf 129754184122416) (lf 68723570860085) (lf 68723570860085)) (lf 59930430971941) (lf 3260743)) (node (node (lf 123705863954585) (lf 1080981572540874836) (lf 123705863954585) (lf 123705863954585)) (node (lf 125358554284164) (lf 8560136014899087638560) (lf 125358554284164) (lf 125358554284164)) (lf 16040960235) (lf 15436177510)) (node (node (lf 89464347826474012186542088) (lf 7305703361494888349704) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1744981) (lf 8560181066288524214332) (lf 1744981) (lf 1744981)) (lf 1859795) (lf 123155906297886)))) (node (node (node (node (lf 286727) (lf 123156980039726) (lf 286727) (lf 286727)) (node (lf 8560118009301034123400) (lf 8707908112678497615880) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8120885273) (lf 136905574121656)) (node (node (lf 148439304486918) (lf 963880281621315608) (lf 148439304486918) (lf 148439304486918)) (node (lf 103916265447589) (lf 103364428267546) (lf 103916265447589) (lf 103916265447589)) (lf 1144037465621479638) (lf 3178765)) (node (node (lf 103914654638221) (lf 8265105209906579554348) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905971869) (lf 127558113624156) (lf 139100905971869) (lf 139100905971869)) (lf 13208364209916567371814) (lf 3293533)) (node (node (lf 88255274414894044227608610) (lf 76974940848136) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15638077641) (lf 8707755005684329529380) (lf 15638077641) (lf 15638077641)) (lf 139104127590573) (lf 864785695783780396))) (node (node (node (lf 1089541) (lf 13423345728) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 84671790792716) (lf 130304007577765) (lf 130304007577765)) (lf 16846151899) (lf 8389500989)) (node (node (lf 10671546515) (lf 6641602571436743295004) (lf 10671546515) (lf 10671546515)) (node (lf 3825541145) (lf 127554087092256) (lf 3825541145) (lf 3825541145)) (lf 794717) (lf 3440927)) (node (node (lf 6375596059) (lf 8265006138411358617658) (lf 6375596059) (lf 6375596059)) (node (lf 17114325167) (lf 108861986488346) (lf 17114325167) (lf 17114325167)) (lf 57731273498665) (lf 3342701)) (node (node (lf 8412526040113757855906) (lf 114358336749576) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449747535) (lf 122059079008326) (lf 7449747535) (lf 7449747535)) (lf 140203907735727) (lf 92369177608216))) (node (node (node (lf 11208302727) (lf 123159530176596) (lf 11208302727) (lf 11208302727)) (node (lf 4228259887) (lf 8707601870102859120652) (lf 4228259887) (lf 4228259887)) (lf 123709890978005) (lf 1139544861982818492)) (node (node (lf 101165808427144) (lf 1117024659453181980) (lf 101165808427144) (lf 101165808427144)) (node (lf 138001394393243) (lf 1704016) (lf 138001394393243) (lf 138001394393243)) (lf 1013431976714698912) (lf 3375413)) (node (node (lf 35736342749213) (lf 1035945575461994582) (lf 35736342749213) (lf 35736342749213)) (node (lf 869299194305118384) (lf 8781650062872800903194) (lf 869299194305118384) (lf 869299194305118384)) (lf 136905372803273) (lf 3277185)) (node (node (lf 8486285992611741450374) (lf 7305649318299359805448) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131956429430984) (lf 8117459201921619902512) (lf 131956429430984) (lf 131956429430984)) (lf 132506789224625) (lf 13423050780))) (node (node (node (lf 7379454317793297612932) (lf 16108011622) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1369121227842879528) (lf 8560136003903971360780) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 53332690001951) (lf 8389599297)) (node (node (lf 18143888236557) (lf 9150593959243499175976) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311925) (lf 120958896275516) (lf 68723839311925) (lf 68723839311925)) (lf 130307497681061) (lf 3195211)) (node (node (lf 123708011454621) (lf 9150593984532266614870) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736546106338197510) (lf 8707863089876363362336) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16846282987) (lf 17046790270)) (node (node (lf 97318121824393) (lf 8560081958509419560968) (lf 97318121824393) (lf 97318121824393)) (node (lf 134155184283858) (lf 8191345269503022563398) (lf 134155184283858) (lf 134155184283858)) (lf 16712114405) (lf 13423149096)))) (node (node (node (node (lf 9518817198302440767492) (lf 136351119769646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26941055082509) (lf 90169349013516) (lf 26941055082509) (lf 26941055082509)) (lf 8120967193) (lf 16980599019)) (node (node (lf 1234031379621265427) (lf 7896161310237346398232) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 134152768102564) (lf 122056126218266) (lf 134152768102564) (lf 134152768102564)) (lf 1144036915530088606) (lf 3293453)) (node (node (lf 846764701413228684) (lf 1135039059036438572) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9298023808193998979228) (lf 129757271130206) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 128108608643271) (lf 3277151)) (node (node (lf 125905424130211) (lf 6493884492663606050824) (lf 125905424130211) (lf 125905424130211)) (node (lf 1044949476249747592) (lf 108863462883376) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1135037413930598572) (lf 1135012668542779456))) (node (node (node (lf 9463472261) (lf 138551351017536) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 8559982881516640485388) (lf 103915460010125) (lf 103915460010125)) (lf 9224371956933029675162) (lf 139105067180253)) (node (node (lf 14429642887) (lf 9297969746852769595420) (lf 14429642887) (lf 14429642887)) (node (lf 12416622761) (lf 96768029491236) (lf 12416622761) (lf 12416622761)) (lf 6510321697) (lf 3277089)) (node (node (lf 88521357615255) (lf 963880284305670208) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221944865) (lf 7305703371390492999706) (lf 35738221944865) (lf 35738221944865)) (lf 1621353597059760168) (lf 3309935)) (node (node (lf 8412526040113757855876) (lf 129751499767816) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 647239) (lf 127557308317776) (lf 647239) (lf 647239)) (lf 1080995317913796782) (lf 102264782405656))) (node (node (node (lf 1122313) (lf 138552693194836) (lf 1122313) (lf 1122313)) (node (lf 11142328850567662002214) (lf 108861046964236) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 121510733455517) (lf 140204578824415)) (node (node (lf 10404369013426366930962) (lf 8264925063722461151272) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 137451571470490) (lf 1933420) (lf 137451571470490) (lf 137451571470490)) (lf 7181492323) (lf 3522871)) (node (node (lf 53330676293663) (lf 1135030264822464608) (lf 53330676293663) (lf 53330676293663)) (node (lf 869298094524989600) (lf 108862389141536) (lf 869298094524989600) (lf 869298094524989600)) (lf 8855486620552901755048) (lf 10604339230)) (node (node (lf 26940786647049) (lf 96766150443016) (lf 26940786647049) (lf 26940786647049)) (node (lf 131956429430984) (lf 8117504237917893689392) (lf 131956429430984) (lf 131956429430984)) (lf 1085498367650955440) (lf 16107405340))) (node (node (node (lf 1269899) (lf 138555109113976) (lf 1269899) (lf 1269899)) (node (lf 132504104607919) (lf 8560280119092047478796) (lf 132504104607919) (lf 132504104607919)) (lf 105785658228184424664186958) (lf 1729451534465105984)) (node (node (lf 51129237069837) (lf 1117024660258488360) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810909) (lf 130854501072956) (lf 68723570810909) (lf 68723570810909)) (lf 130307766132901) (lf 3342667)) (node (node (lf 8265006124671624773784) (lf 9298194964217533874272) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 127007083520135) (lf 120957285662756) (lf 127007083520135) (lf 127007083520135)) (lf 1639378441399517284) (lf 109961364463640)) (node (node (lf 97318121808009) (lf 8117459179931387346952) (lf 97318121808009) (lf 97318121808009)) (node (lf 122609976631495) (lf 8707908146763358076998) (lf 122609976631495) (lf 122609976631495)) (lf 16980549845) (lf 138549740404776)))) (node (node (node (node (lf 1335429) (lf 123157382692916) (lf 1335429) (lf 1335429)) (node (lf 59926672416781) (lf 108861046964236) (lf 59926672416781) (lf 59926672416781)) (lf 6376104027) (lf 17114816731)) (node (node (lf 115459056910483) (lf 1080981568514342936) (lf 115459056910483) (lf 115459056910483)) (node (lf 1515687) (lf 90170691190816) (lf 1515687) (lf 1515687)) (lf 6510338141) (lf 3244303)) (node (node (lf 990895282651873420) (lf 1144046258425413678) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575611) (lf 130857722298476) (lf 12953575611) (lf 12953575611)) (lf 131407143297191) (lf 3457383)) (node (node (lf 95119098552453) (lf 8707493781512778776584) (lf 95119098552453) (lf 95119098552453)) (node (lf 876635) (lf 129754184122416) (lf 876635) (lf 876635)) (lf 69826438291503) (lf 131956428505155))) (node (node (node (lf 1155205) (lf 15034024032) (lf 1155205) (lf 1155205)) (node (lf 846773498580074636) (lf 8560009903114404757516) (lf 846773498580074636) (lf 846773498580074636)) (lf 53332555767837) (lf 139104664527037)) (node (node (lf 2214797321) (lf 9371810766343270563868) (lf 2214797321) (lf 2214797321)) (node (lf 12953526425) (lf 120957285662756) (lf 12953526425) (lf 12953526425)) (lf 6510223393) (lf 3375401)) (node (node (lf 122608365609119) (lf 1135017070146060352) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362477601) (lf 8560136011600552755226) (lf 4362477601) (lf 4362477601)) (lf 128108608659625) (lf 3539315)) (node (node (lf 6912598055) (lf 7305604282303086018568) (lf 6912598055) (lf 6912598055)) (node (lf 1712209) (lf 129757136912476) (lf 1712209) (lf 1712209)) (lf 132507192107217) (lf 136349643374616))) (node (node (node (lf 1188972293469052934) (lf 125359358771296) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 130853696299174) (lf 129751768203276) (lf 130853696299174) (lf 130853696299174)) (lf 139103053717661) (lf 140204511576254)) (node (node (lf 120407194820755) (lf 1117002670025932840) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738222026797) (lf 114361021104176) (lf 35738222026797) (lf 35738222026797)) (lf 15504007331) (lf 3547567)) (node (node (lf 10625756967207516225564) (lf 138554572865660) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15369674953) (lf 130852622024736) (lf 15369674953) (lf 15369674953)) (lf 1925227) (lf 12886040640)) (node (node (lf 57727112224777) (lf 120955406614536) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698602707) (lf 8560280138883256778800) (lf 14698602707) (lf 14698602707)) (lf 2007267) (lf 95668115193886))) (node (node (node (lf 147337511141389) (lf 900806797093486616) (lf 147337511141389) (lf 147337511141389)) (node (lf 132504104607913) (lf 8781650055176219508748) (lf 132504104607913) (lf 132504104607913)) (lf 140202833862875) (lf 3318163)) (node (node (lf 51131384602653) (lf 7084387488397454164012) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916399665309) (lf 127556637229126) (lf 103916399665309) (lf 103916399665309)) (lf 16443613413) (lf 3260753)) (node (node (lf 11208532131) (lf 9298276029010826690656) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575462789254) (lf 130852890460196) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1639378441399468076) (lf 954848892238331932)) (node (node (lf 128104447385737) (lf 8117504215927661133832) (lf 128104447385737) (lf 128104447385737)) (node (lf 122060220809366) (lf 8560289163674697580624) (lf 122060220809366) (lf 122060220809366)) (lf 16443416757) (lf 105564659515436))))) (node (node (node (node (node (lf 286725) (lf 136350985551916) (lf 286725) (lf 286725)) (node (lf 8560118009301034123428) (lf 8707854069482969071624) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5839167513) (lf 8707908158857985982556) (lf 5839167513) (lf 5839167513)) (lf 16712106216)) (node (node (lf 94568470126730) (lf 8264916047727113371672) (lf 94568470126730) (lf 94568470126730)) (node (lf 1080969475564880040) (lf 90170288537626) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 122610245099679) (lf 3260681)) (node (node (lf 103914386186381) (lf 8265096202707324796972) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557073053) (lf 129756331606096) (lf 106115557073053) (lf 106115557073053)) (lf 1892455) (lf 3195229)) (node (node (lf 55528357404707) (lf 1135043461646352504) (lf 55528357404707) (lf 55528357404707)) (node (lf 128107132035271) (lf 8707655926492527198244) (lf 128107132035271) (lf 128107132035271)) (lf 139104396091621) (lf 1008893187278503966))) (node (node (node (lf 1335435) (lf 123157785346106) (lf 1335435) (lf 1335435)) (node (lf 11068532865974057410596) (lf 129751768203276) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 16846135515) (lf 2072701)) (node (node (lf 10671562903) (lf 8412471988117571960860) (lf 10671562903) (lf 10671562903)) (node (lf 104465954029718) (lf 114359947362336) (lf 104465954029718) (lf 104465954029718)) (lf 6510338129) (lf 3162395)) (node (node (lf 4228128799) (lf 9298023803242437673012) (lf 4228128799) (lf 4228128799)) (node (lf 12819325087) (lf 90170288537626) (lf 12819325087) (lf 12819325087)) (lf 1071983720075411622) (lf 3195245)) (node (node (lf 125906229502117) (lf 96766150443016) (lf 125906229502117) (lf 125906229502117)) (node (lf 15705260170) (lf 130854501072956) (lf 15705260170) (lf 15705260170)) (lf 132507192090855) (lf 1135043454868357240))) (node (node (node (lf 188423) (lf 16913072252) (lf 188423) (lf 188423)) (node (lf 8707709976289488437388) (lf 7674584201973245181964) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 12839492374438441861148) (lf 1139548161054572732)) (node (node (lf 101165808427158) (lf 8486529180390187106332) (lf 101165808427158) (lf 101165808427158)) (node (lf 1414197357364871227) (lf 1441840) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 123709958095056) (lf 3178801)) (node (node (lf 999903581552459926) (lf 1117024661869101120) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557105825) (lf 8560280126788628873242) (lf 106115557105825) (lf 106115557105825)) (lf 132506789388489) (lf 3383707)) (node (node (lf 15503515811) (lf 8191075019440519381000) (lf 15503515811) (lf 15503515811)) (node (lf 184724396580942) (lf 130857453863016) (lf 184724396580942) (lf 184724396580942)) (lf 132507057856721) (lf 95667980976156))) (node (node (node (lf 756688309476966532) (lf 139653010145376) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 35737416622125) (lf 8560081960708442816524) (lf 35737416622125) (lf 35737416622125)) (lf 1135030266232471708) (lf 8523817025)) (node (node (lf 8043618171440365453450) (lf 8265105207707556298792) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 130853695766576) (lf 33539064438813) (lf 33539064438813)) (lf 130307766132963) (lf 3293511)) (node (node (lf 123708011454623) (lf 9150548947436481200212) (lf 123708011454623) (lf 123708011454623)) (node (lf 15302557828) (lf 8191345248612301635616) (lf 15302557828) (lf 15302557828)) (lf 15906726115) (lf 1966219)) (node (node (lf 97318121824421) (lf 7674638242969750470664) (lf 97318121824421) (lf 97318121824421)) (node (lf 7852499029) (lf 8560280145480326545468) (lf 7852499029) (lf 7852499029)) (lf 137455329886418) (lf 139648580960286)))) (node (node (node (node (lf 548871) (lf 125356003328046) (lf 548871) (lf 548871)) (node (lf 8560118009301034107016) (lf 8781713103371979554824) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8120967253) (lf 16712007864)) (node (node (lf 148439304617990) (lf 1008916277895102488) (lf 148439304617990) (lf 148439304617990)) (node (lf 103366442524836) (lf 108861986488346) (lf 103366442524836) (lf 103366442524836)) (lf 1008928926708973726) (lf 3195149)) (node (node (lf 121506840682637) (lf 1080987067414741036) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100905906333) (lf 129757136912476) (lf 139100905906333) (lf 139100905906333)) (lf 13208337187768711561254) (lf 3342685)) (node (node (lf 88255274378863047984037892) (lf 5682227753418909384712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399305) (lf 8117504231320823922724) (lf 14027399305) (lf 14027399305)) (lf 1135039063399416036) (lf 109962706640940))) (node (node (node (lf 872488965) (lf 123158187999296) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 6936669403027247153164) (lf 103915728511117) (lf 103915728511117)) (lf 14967070875) (lf 8389369917)) (node (node (lf 14429642899) (lf 6862963500321660567580) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 129753110380576) (lf 8120639529) (lf 8120639529)) (lf 6510321697) (lf 3490079)) (node (node (lf 6375596055) (lf 9298023806540972556346) (lf 6375596055) (lf 6375596055)) (node (lf 17114325151) (lf 114359544709146) (lf 17114325151) (lf 17114325151)) (lf 66527500754985) (lf 3162479)) (node (node (lf 8412490009117514285188) (lf 120955406614536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 663631) (lf 127556637229126) (lf 663631) (lf 663631)) (lf 140203773485287) (lf 94568200896536))) (node (node (node (lf 13355786375) (lf 125358553464916) (lf 13355786375) (lf 13355786375)) (node (lf 7449485359) (lf 8781388846397831544844) (lf 7449485359) (lf 7449485359)) (lf 139103322218715) (lf 2089087)) (node (node (lf 17044376608787) (lf 1144046257217454108) (lf 17044376608787) (lf 17044376608787)) (node (lf 104466222637210) (lf 1802332) (lf 104466222637210) (lf 104466222637210)) (lf 123709957996704) (lf 3359031)) (node (node (lf 53328528793629) (lf 1117010368754810966) (lf 53328528793629) (lf 53328528793629)) (node (lf 869299194305118368) (lf 8707908122574102265882) (lf 869299194305118368) (lf 869299194305118368)) (lf 132506789159081) (lf 3309953)) (node (node (lf 1384489) (lf 7674584199774221926408) (lf 1384489) (lf 1384489)) (node (lf 15034097864) (lf 8191246178216592326704) (lf 15034097864) (lf 15034097864)) (lf 1085498367919587536) (lf 116558702215196))) (node (node (node (lf 900812294652502150) (lf 16644964472) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1369129474381430828) (lf 8117459182130410602508) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 69825498701855) (lf 8389402689)) (node (node (lf 33537319477275) (lf 9298167911833444024360) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311917) (lf 122058407919676) (lf 68723839311917) (lf 68723839311917)) (lf 15369789605) (lf 3244363)) (node (node (lf 123708011454617) (lf 1117024663345496150) (lf 123708011454617) (lf 123708011454617)) (node (lf 98531217821735768159698950) (lf 96768029491236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1126030764565946594) (lf 702645114081869848)) (node (node (lf 128104984289447) (lf 8707655911099364409352) (lf 128104984289447) (lf 128104984289447)) (node (lf 1761367) (lf 8707854103567829532742) (lf 1761367) (lf 1761367)) (lf 16712114389) (lf 123156577386536)))) (node (node (node (node (lf 1106053) (lf 139649654702126) (lf 1106053) (lf 1106053)) (node (lf 59926672416805) (lf 1146892) (lf 59926672416805) (lf 59926672416805)) (lf 1549304248956272724) (lf 16980599003)) (node (node (lf 10403111059) (lf 8265096191712208519192) (lf 10403111059) (lf 10403111059)) (node (lf 134153036538020) (lf 127553684439066) (lf 134153036538020) (lf 134153036538020)) (lf 1843297) (lf 3326221)) (node (node (lf 990879889489084556) (lf 131954818531374) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228341791) (lf 130856782774366) (lf 4228341791) (lf 4228341791)) (lf 131407277777095) (lf 3318163)) (node (node (lf 99517413499043) (lf 7305541231908302716936) (lf 99517413499043) (lf 99517413499043)) (node (lf 745551) (lf 114361021104176) (lf 745551) (lf 745551)) (lf 1135039063399366828) (lf 1144019867797536832))) (node (node (node (lf 11074084997) (lf 139650862661696) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884133) (lf 87970325725196) (lf 130304812884133) (lf 130304812884133)) (lf 1810525) (lf 139105067180221)) (node (node (lf 7895918115861830975622) (lf 9297996768450533867548) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 103365099356196) (lf 12416622745) (lf 12416622745)) (lf 794705) (lf 3326241)) (node (node (lf 105014166282395) (lf 1008916280579457088) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362575921) (lf 8560081968405024210970) (lf 4362575921) (lf 4362575921)) (lf 1621361843598311464) (lf 3342703)) (node (node (lf 1368103) (lf 130851011411976) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 130855843250256) (lf 7449862223) (lf 7449862223)) (lf 1144046262788374702) (lf 13423018008))) (node (node (node (lf 9740061028098481635332) (lf 123159664394326) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403519221927) (lf 120955675049996) (lf 131403519221927) (lf 131403519221927)) (lf 139103322218709) (lf 140203773386943)) (node (node (lf 120407194837147) (lf 8265006128515753967656) (lf 120407194837147) (lf 120407194837147)) (node (lf 137451705688218) (lf 1949806) (lf 137451705688218) (lf 137451705688218)) (lf 15504023779) (lf 3326265)) (node (node (lf 53328528777241) (lf 131956832010342) (lf 53328528777241) (lf 53328528777241)) (node (lf 581699) (lf 122056528871456) (lf 581699) (lf 581699)) (lf 9150634525732254580904) (lf 11275427880)) (node (node (lf 57727649128485) (lf 103363220307976) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430150867) (lf 8191291214212866113584) (lf 14430150867) (lf 14430150867)) (lf 1085497268139327664) (lf 136349911810076))) (node (node (node (lf 1155085) (lf 139654620758136) (lf 1155085) (lf 1155085)) (node (lf 106114751766697) (lf 8707854071681992327180) (lf 106114751766697) (lf 106114751766697)) (lf 105784551419033653416149022) (lf 1729451534196670528)) (node (node (lf 51131384569883) (lf 6862999537914772619308) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570745373) (lf 114362497499206) (lf 68723570745373) (lf 68723570745373)) (lf 16443580645) (lf 3178833)) (node (node (lf 1008911880453079196) (lf 1117024664016584800) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 126458200129735) (lf 122056797306916) (lf 126458200129735) (lf 126458200129735)) (lf 1639370194860933164) (lf 1008889888743620632)) (node (node (lf 128104984289445) (lf 8191246156226359771144) (lf 128104984289445) (lf 128104984289445)) (node (lf 122609976631447) (lf 8781713137456840015942) (lf 122609976631447) (lf 122609976631447)) (lf 16980549813) (lf 95669054717996)))) (node (node (node (node (lf 1138823) (lf 16107601972) (lf 1138823) (lf 1138823)) (node (lf 33538124849165) (lf 114358605185036) (lf 33538124849165) (lf 33538124849165)) (lf 6241869851) (lf 17114816699)) (node (node (lf 2080579607) (lf 9150548914451132366872) (lf 2080579607) (lf 2080579607)) (node (lf 1515671) (lf 1310752) (lf 1515671) (lf 1515671)) (lf 53332690051105) (lf 3260687)) (node (node (lf 990895282853224588) (lf 7084387492795500675124) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12953575599) (lf 87971265249306) (lf 12953575599) (lf 12953575599)) (lf 1071984270166999238) (lf 3539303)) (node (node (lf 125905692598437) (lf 84671522357256) (lf 125905692598437) (lf 125905692598437)) (node (lf 1486246157188972610) (lf 108864268189756) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 13503584176538450182222) (lf 1117015862219309152))) (node (node (node (lf 1351813) (lf 15302459492) (lf 1351813) (lf 1351813)) (node (lf 1062952877965025444) (lf 90169349013516) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 68725987057693) (lf 139104664395965)) (node (node (lf 3825410057) (lf 1080987066340999196) (lf 3825410057) (lf 3825410057)) (node (lf 16711688377) (lf 122056797306916) (lf 16711688377) (lf 16711688377)) (lf 123710025212113) (lf 3375405)) (node (node (lf 855771900802187414) (lf 1080987068756918336) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115691421857) (lf 8191246166121964421146) (lf 106115691421857) (lf 106115691421857)) (lf 136905372803303) (lf 3252619)) (node (node (lf 11745435815) (lf 8191047997842755108872) (lf 11745435815) (lf 11745435815)) (node (lf 184724396580942) (lf 130856648556636) (lf 184724396580942) (lf 184724396580942)) (lf 132507192107185) (lf 138548666662936))) (node (node (node (lf 1188972293469052932) (lf 126458870415456) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 130854635831471) (lf 130851279847436) (lf 130854635831471) (lf 130854635831471)) (lf 1135030266232520916) (lf 140203706269886)) (node (node (lf 120409073901723) (lf 1135017068535447592) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311931) (lf 120958090969136) (lf 68723839311931) (lf 68723839311931)) (lf 15772442787) (lf 3162439)) (node (node (lf 10625756967207516209176) (lf 139654084493438) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 15302557896) (lf 8191147090228696973344) (lf 15302557896) (lf 15302557896)) (lf 7449976939) (lf 1638539)) (node (node (lf 57727649128457) (lf 122054918258696) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134419) (lf 8707854091473201627184) (lf 14430134419) (lf 14430134419)) (lf 2007251) (lf 13423067166))) (node (node (node (lf 1206988891270258692) (lf 7822131139562495524888) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 864788446912544936) (lf 8707908114877520871436) (lf 864788446912544936) (lf 864788446912544936)) (lf 123710025195679) (lf 3383707)) (node (node (lf 51131384569869) (lf 9297996777246626889772) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021037) (lf 129755660517446) (lf 139100906021037) (lf 139100906021037)) (lf 134706081079461) (lf 3293521)) (node (node (lf 15235063971) (lf 9372063005305799114848) (lf 15235063971) (lf 15235063971)) (node (lf 126458200121478) (lf 7305703376888051138596) (lf 126458200121478) (lf 126458200121478)) (lf 132507057873125) (lf 963856091493089308)) (node (node (lf 101716705222793) (lf 8191291192222633558024) (lf 101716705222793) (lf 101716705222793)) (node (lf 118211594469526) (lf 8707908152260916215888) (lf 118211594469526) (lf 118211594469526)) (lf 9298276040562678857908) (lf 13423181868))))) (node (node (node (node (node (lf 548869) (lf 138550008840236) (lf 548869) (lf 548869)) (node (lf 8560081976655523119240) (lf 8560289124092278980616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8120967255) (lf 8781713150650979549278) (lf 8120967255) (lf 8120967255)) (lf 136905574121656)) (node (node (lf 774704907278172292) (lf 1080958478769815576) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1080969475564863656) (lf 1261594) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 140202699612319) (lf 3293449)) (node (node (lf 121506572230797) (lf 1080980470344876076) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472877) (lf 130855843250256) (lf 139101174472877) (lf 139101174472877)) (lf 61029942616135) (lf 3244381)) (node (node (lf 55528357437477) (lf 1144050660901109880) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455614601) (lf 8781442902787499622436) (lf 114912455614601) (lf 114912455614601)) (lf 132507057823917) (lf 109962437615656))) (node (node (node (lf 1335443) (lf 16107651130) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 130851279847436) (lf 103915728511141) (lf 103915728511141)) (lf 14832853147) (lf 68727732019293)) (node (node (lf 10268893319) (lf 8486258964412544385052) (lf 10268893319) (lf 10268893319)) (node (lf 4362543145) (lf 120957017227296) (lf 4362543145) (lf 4362543145)) (lf 53332689952801) (lf 3195163)) (node (node (lf 6375612447) (lf 1135017069340753972) (lf 6375612447) (lf 6375612447)) (node (lf 17114325179) (lf 6493992588950267789338) (lf 17114325179) (lf 17114325179)) (lf 1908841) (lf 3260781)) (node (node (lf 125906229436549) (lf 103363220307976) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436465223) (lf 114362497499206) (lf 5436465223) (lf 5436465223)) (lf 140203907735787) (lf 1144050654123114616))) (node (node (node (lf 581639) (lf 17047289982) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 8117306059743079727116) (lf 1433647) (lf 1433647)) (lf 12839492372788973043740) (lf 1139548160517701820)) (node (node (lf 101165338640520) (lf 9150611967044938924060) (lf 101165338640520) (lf 101165338640520)) (node (lf 105016045559963) (lf 1540156) (lf 105016045559963) (lf 105016045559963)) (lf 1013431976714698912) (lf 3211569)) (node (node (lf 1318945) (lf 1135039060378615872) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 8560289133987883630618) (lf 106115288670369) (lf 106115288670369)) (lf 132506789388457) (lf 3441023)) (node (node (lf 11745419399) (lf 90169080578056) (lf 11745419399) (lf 11745419399)) (node (lf 22549364817) (lf 130857722298476) (lf 22549364817) (lf 22549364817)) (lf 132507057856689) (lf 98966515908636))) (node (node (node (lf 900803497552822404) (lf 16107995236) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737416622121) (lf 8707655913298387664908) (lf 35737416622121) (lf 35737416622121)) (lf 1826911) (lf 8523620417)) (node (node (lf 8043618172539877081226) (lf 9150548923247225389096) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860077) (lf 108864268189756) (lf 68723570860077) (lf 68723570860077)) (lf 15638241507) (lf 3342663)) (node (node (lf 106113677893785) (lf 9150593983432754987092) (lf 106113677893785) (lf 106113677893785)) (node (lf 1630279) (lf 8560280130087163756576) (lf 1630279) (lf 1630279)) (lf 16846266603) (lf 16644137080)) (node (node (lf 92919941079177) (lf 8117360100739585015816) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832804051) (lf 8191291226307494019142) (lf 14832804051) (lf 14832804051)) (lf 8389566517) (lf 95668786282536)))) (node (node (node (node (lf 548883) (lf 126455514972206) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 84671790792716) (lf 1417261) (lf 1417261)) (lf 6510256153) (lf 8389615675)) (node (node (lf 148439304618014) (lf 1117002668952191000) (lf 148439304618014) (lf 148439304618014)) (node (lf 1098981675520925860) (lf 114359544709146) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1144037465621479582) (lf 3244301)) (node (node (lf 121508719763613) (lf 9150593961442522431532) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808194401697948) (lf 130856648556636) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 13208364209916567142438) (lf 3162463)) (node (node (lf 88255274414894044227608580) (lf 6051162634893771505672) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15638012041) (lf 8707854084876131860516) (lf 15638012041) (lf 15638012041)) (lf 1080994218402152620) (lf 1008911878976176192))) (node (node (node (lf 2483101701) (lf 16107700288) (lf 2483101701) (lf 2483101701)) (node (lf 130304812916909) (lf 8117261023746805940236) (lf 130304812916909) (lf 130304812916909)) (lf 14698569883) (lf 68727329366109)) (node (node (lf 10671546503) (lf 9297933718055750565916) (lf 10671546503) (lf 10671546503)) (node (lf 94300641436780481642561560) (lf 130852622024736) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 6510321745) (lf 3178785)) (node (node (lf 6375858207) (lf 1135017069743407162) (lf 6375858207) (lf 6375858207)) (node (lf 9371810785588751483038) (lf 127553684439066) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 66527500738601) (lf 3211631)) (node (node (lf 8412526037914533249156) (lf 122054918258696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6375989319) (lf 129755660517446) (lf 6375989319) (lf 6375989319)) (lf 131407411994799) (lf 95667712540696))) (node (node (node (lf 13355901063) (lf 16107864148) (lf 13355901063) (lf 13355901063)) (node (lf 7449468967) (lf 96766418878476) (lf 7449468967) (lf 7449468967)) (lf 123709890977949) (lf 8523735135)) (node (node (lf 32437673631771) (lf 9372062967922403770396) (lf 32437673631771) (lf 32437673631771)) (node (lf 137451705696443) (lf 1818718) (lf 137451705696443) (lf 137451705696443)) (lf 123709823778976) (lf 3424567)) (node (node (lf 35736342749209) (lf 131956429357152) (lf 35736342749209) (lf 35736342749209)) (node (lf 869299194305052832) (lf 90170691190816) (lf 869299194305052832) (lf 869299194305052832)) (lf 136904835670185) (lf 10201686040)) (node (node (lf 22542605918217) (lf 8117306057544056471560) (lf 22542605918217) (lf 22542605918217)) (node (lf 16107839688) (lf 8560181059691454447664) (lf 16107839688) (lf 16107839688)) (lf 1085498367919587504) (lf 117658213859356))) (node (node (node (lf 900812294652502148) (lf 16913399932) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1369129474381414440) (lf 8560181039900245147660) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 69825364451359) (lf 8120967233)) (node (node (lf 51129505521691) (lf 9371954888128416448552) (lf 51129505521691) (lf 51129505521691)) (node (lf 33538661785629) (lf 127555966140476) (lf 33538661785629) (lf 33538661785629)) (lf 134706081112293) (lf 3260747)) (node (node (lf 864779649745649816) (lf 9298185957018279116896) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 127008023060679) (lf 103365099356196) (lf 127008023060679) (lf 127008023060679)) (lf 1941613) (lf 711652313336627224)) (node (node (lf 128104447402121) (lf 7305757404690416893960) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839151175) (lf 8781641079862801956934) (lf 5839151175) (lf 5839151175)) (lf 16712114357) (lf 16107503656)))) (node (node (node (node (lf 1138821) (lf 102266661453876) (lf 1138821) (lf 1138821)) (node (lf 33538393350157) (lf 96766418878476) (lf 33538393350157) (lf 33538393350157)) (lf 1549304248956256280) (lf 16980598971)) (node (node (lf 14161207443) (lf 9150539907251877609496) (lf 14161207443) (lf 14161207443)) (node (lf 1396149973103722518) (lf 129752707727386) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 6510338141) (lf 3162383)) (node (node (lf 990895282853224602) (lf 1080987067548958766) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228243487) (lf 129757942218856) (lf 4228243487) (lf 4228243487)) (lf 128108608413863) (lf 3342687)) (node (node (lf 125905692565667) (lf 8117197971152999383048) (lf 125905692565667) (lf 125905692565667)) (node (lf 876623) (lf 120958090969136) (lf 876623) (lf 876623)) (lf 1957999) (lf 123158725222496))) (node (node (node (lf 1122437) (lf 14228717652) (lf 1122437) (lf 1122437)) (node (lf 130303739076749) (lf 6936696424625011425292) (lf 130303739076749) (lf 130303739076749)) (lf 68725987057755) (lf 139105067049149)) (node (node (lf 1253401) (lf 8265006121918684200988) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 108862657576996) (lf 16711622837) (lf 16711622837)) (lf 6510223393) (lf 3195173)) (node (node (lf 122606352326811) (lf 131954818678848) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362575905) (lf 8707655920994969059354) (lf 4362575905) (lf 4362575905)) (lf 1621361843598295080) (lf 3482023)) (node (node (lf 3154452519) (lf 84671522357256) (lf 3154452519) (lf 3154452519)) (node (lf 778319) (lf 122060555403356) (lf 778319) (lf 778319)) (lf 1144045712696983726) (lf 123155503644696))) (node (node (node (lf 1188963496369373188) (lf 136353804124246) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131404458762415) (lf 122055186694156) (lf 131404458762415) (lf 131404458762415)) (lf 123709890928797) (lf 140204511707358)) (node (node (lf 120407060603027) (lf 1008916278968844328) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548349) (lf 103365904662576) (lf 1548349) (lf 1548349)) (lf 15772459235) (lf 3522875)) (node (node (lf 53330676293657) (lf 1117019164847833190) (lf 53330676293657) (lf 53330676293657)) (node (lf 680003) (lf 127554087092256) (lf 680003) (lf 680003)) (lf 9150666052579047833768) (lf 11678081070)) (node (node (lf 31338833158153) (lf 108860778528776) (lf 31338833158153) (lf 31338833158153)) (node (lf 14698586323) (lf 8560226095687728234544) (lf 14698586323) (lf 14698586323)) (lf 1666398940121808978) (lf 138548935098396))) (node (node (node (lf 147336437276676) (lf 139654889193596) (lf 147336437276676) (lf 147336437276676)) (node (lf 132503030833321) (lf 8781641047976964751372) (lf 132503030833321) (lf 132503030833321)) (lf 105785658228184424664121374) (lf 1729450434685042752)) (node (node (lf 33537319477261) (lf 7084360466799689891884) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557187765) (lf 120959567364166) (lf 106115557187765) (lf 106115557187765)) (lf 134705812644005) (lf 3211601)) (node (node (lf 1008911880453079192) (lf 1135039062526099552) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117661167575174) (lf 127554355527716) (lf 117661167575174) (lf 117661167575174)) (lf 1639378441399517228) (lf 711654512359882780)) (node (node (lf 101716168319113) (lf 8560181037701221892104) (lf 101716168319113) (lf 101716168319113)) (node (lf 122609976533143) (lf 8191345275000580702288) (lf 122609976533143) (lf 122609976533143)) (lf 16443547861) (lf 98967589650476)))) (node (node (node (node (lf 1204359) (lf 138550545711156) (lf 1204359) (lf 1204359)) (node (lf 59927477723173) (lf 120955675049996) (lf 59927477723173) (lf 59927477723173)) (lf 6376087579) (lf 16846250171)) (node (node (lf 5838675991) (lf 9150593950447406153752) (lf 5838675991) (lf 5838675991)) (node (lf 1564839) (lf 96767761055776) (lf 1564839) (lf 1564839)) (lf 6510338129) (lf 3293455)) (node (node (lf 1302559) (lf 8264979113515059462196) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 6936696432321592819738) (lf 12953575583) (lf 12953575583)) (lf 1071984270166999206) (lf 3211625)) (node (node (lf 125906229469349) (lf 87970057289736) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925339) (lf 120958896275516) (lf 1925339) (lf 1925339)) (lf 13503516619794991923246) (lf 1135030260728823904))) (node (node (node (lf 1105927) (lf 15436677222) (lf 1105927) (lf 1105927)) (node (lf 1062946280693858444) (lf 6493992581253686394892) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 68725718556701) (lf 139104127525053)) (node (node (lf 88520954929289) (lf 9150593952646429409308) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416524441) (lf 127554355527716) (lf 12416524441) (lf 12416524441)) (lf 123710025212065) (lf 3440943)) (node (node (lf 999887088878043286) (lf 9150593972437638709312) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 106115691323553) (lf 8560181047596826542106) (lf 106115691323553) (lf 106115691323553)) (lf 132506789404841) (lf 3449251)) (node (node (lf 11342766215) (lf 8559982879317617229832) (lf 11342766215) (lf 11342766215)) (node (lf 184724396580942) (lf 127558247841886) (lf 184724396580942) (lf 184724396580942)) (lf 132507192074449) (lf 139648178307096))) (node (node (node (lf 110511187370119) (lf 16107962464) (lf 110511187370119) (lf 110511187370119)) (node (lf 130854635823270) (lf 7305703363693911605260) (lf 130854635823270) (lf 130854635823270)) (lf 1008927827197329564) (lf 8523849849)) (node (node (lf 6862900449933387776138) (lf 7896161319033439420456) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064504365) (lf 122057602613296) (lf 33539064504365) (lf 33539064504365)) (lf 1053968771944571042) (lf 3211591)) (node (node (lf 106113677910173) (lf 1135043458961997944) (lf 106113677910173) (lf 106113677910173)) (node (lf 14228717700) (lf 8560081971703559094304) (lf 14228717700) (lf 14228717700)) (lf 7315742819) (lf 14228217940)) (node (node (lf 57728185999369) (lf 127552476479496) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698569875) (lf 8560289146082511536176) (lf 14698569875) (lf 14698569875)) (lf 2056419) (lf 116558836432926))) (node (node (node (lf 774704907278172292) (lf 7895918115857467949080) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8855301943827497320616) (lf 8781695091172493295628) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 140202833862871) (lf 3178761)) (node (node (lf 88521223397517) (lf 9298023798844391161900) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557138605) (lf 130855172161606) (lf 106115557138605) (lf 106115557138605)) (lf 15906676901) (lf 3342673)) (node (node (lf 124255955353763) (lf 9372081019704308629600) (lf 124255955353763) (lf 124255955353763)) (node (lf 14027399367) (lf 7674638258362913259556) (lf 14027399367) (lf 14027399367)) (lf 139104396091627) (lf 1116978478823964700)) (node (node (lf 128105521225897) (lf 8707800026287440527368) (lf 128105521225897) (lf 128105521225897)) (node (lf 122060220711062) (lf 8560289170271767347292) (lf 122060220711062) (lf 122060220711062)) (lf 991337) (lf 116559775957036))))))
set_option maxRecDepth 524288 in
private def p22842 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ce0fc82a4835706cc00d81aa9a3f108c2f24b61998615e2101c20305491b4e14b86db0da52ce6267848e8d4f1d0c3534b1f8ab2155c26a8524945b2c7c51b8a2d01de29a258fcb1f01d603e459c4b1f96c203cc58f4d1d8436294268dc1dd00b53466340868d8e861a3268bc03d06c133960168ce49a2b108422f4d138c36196a688c6310aed2c8626083d085a30c941684a398d1a1d0c3408a2f8176015a514ca2901ee03b407d8a2e945328e407e80f5145128e651c80f1164120b641a882d0cc620c2687c33304d934360ba817105760d2a685c3d50bc933960ee8c2e8e3300840d646ad8e321ab2392c7250e863392684c3c70886341e38286f699af1c943a186f68693335c03c405d86920a84063405b80ba000402d4d059a021172681c3e907ce33e2680c3e919ff0f9c67d45bf8b7e0f2a67ec48b01620ff2655c42119551ad636c86b499f70e9467cc56b0ad2179267bc62d17d933d6199815a99e70ea45f84cf189860f32612cc250e4933be32a848e99db185c1674ceb80660202674c4ad0889339e36c86948d671cc43594ce58d8e09b2382c7430e091b3e367829699c710842474ce1895e0f1a66fc4bb078d33762f9864299b703ec2224cd9896a0f1a66bc6950db21bfc1e34cd5821a0202669c02d00f133461e38ccf84de333636486fc9997043c0bc46038c061792664c02d00b11aa639886a8998f01341c18378989307546244cc1998201e2662c22704f9330e394870a998330542bb4b65895212dc5b24cbf8a2a0e041bc46c98e2a1b2265ec4a1096a12ac5fb4087804600640434cbb83420de215fc06900ce0afc0624cb989620f1a394c7150e5132de01e8362996b0e7c24645a78b4e0e92659c0ad07f51b3619386cc85830b041054cb1856a0a42657c0730f1d1e9608783ea8f23015c34bc6970e8219fa0a0c79102821e943ce4cad853a0a640a24cab897e1182654c041194f01e434687430d02015a379c6f30739329603c8ca3877e328634a86d90dfd1e3e19282cc8f0b12ac56e46838e7a1a0a334c7670cd21d823c0c2bd0a96183209ec3a1091e04f424547758d321dc63a1872482af0b0c616413d80e60c7c058813c82a7054c3c787850ee9054e0ab81530ee1055e0ab87808f2305043c84c9f883e04ac0684c9d85420d4264dc16b069d326636e87228a9f153c628476f87aa0ff23a7c6e10e7a1a6a0a7c753029e1d3a0a9c1530edd1e160a781570f09325e194825899231d4464887528ed71d6c3b386650ed5139627285e499030b0463b47a78be216143204795865616ca3c9c5f10f251d163ca87a683c3078435dc2970e8a1aea62ac131052e3154355479599021e5264ac0fd15dd321e1938c869927184432b4c9182961d6a645c07300e2322c0938a2101d62a4a647c303056217d41484c8d868a191a645c073155232260958a82990f01cc30e82d4990b28d452a80ef145509060388279048201c4012801704f2161c0d7823a8f43162432347958f2a19bc3d04c838be219123c0c1510f01320633186650f1d31be0398c6e95170ac4148479f81d62a2a3c9c5850c8505060a0879f0cd61e3a0a0c6690cde1e4a09fc13f0542050239bc32d0e6d31fe54580f315d531f62fa864498df0c6c166473780e602c4637471b8e6e1c6a63dc5ef056e181a63cc4d50a411b3630e865a8cfb19f4366829698ef17a43034c7581f22a0a639c5f9052531c607980eb154d31be244814491132e6c1108a4e8c1f088c5c842c58c1e0b123d2c66d0f490976308865884b7096c14f825c910722242068882839705ec0e5464b884e0382323c64b0bb2191a636c0a918d70f541fd4c698bd6225a633c5f10c9231962ef850298c717cc3244353838a136c28f40cb8bb217841f540c381960a74061434f86a60a641a74987858217b4305420985320a7c1044945928a2614330898698c3043401d808098bf0c8432d4c5d857e082a390c0c902760a9233dc67b0e41020e03882370072020a62dc2b904160a7c1a54c59857a183262bc03b06c1315639f86ce98a701c401d808298a30b0430647a78f4e1e743338790913b2274150865c91cf14dc38fc7250e861c7a472c5a7074a0f6c241861b07f60a8432d48e38452020a360c7370d8122761fd85e10cad08360e08522840f081c14d820c912f0b043054895912a225c44e8401113d2386161860c91bf0b0c30548999132239c475840111c5226644c88e50806238244cc407081a237a44ac8931132100c44a4893880e10344494c4f89aa147a626c5eb0c09312e1fd85e10cb53126018821300f2311e135868d0e861b1a622c07101051c263988708988700bc0ed80589883158c1d24c3f8b920f4261ec4290bc930ee2dd85630b1d30e60238c37849a023261ac42d074930ce2df83ce9863074c617c04300b130b62f486089857008400d8c29840201a2613c2bf04091b763a086dc984b1d0c34046cb852e1b2c3a2c7450d99308e0f980689843011c0464c1f83f601a260ec5bb079d2406283890098230cb43088c1098371a2c60cc7410d2d305e05f82a48d4b1d043524c158e521c543494c1389c615d2608c4810cb506860e082a48327064c0d08028981f0afc05483fd018e01340318378981b0aec0b380c49817070428f41ff81520fea0f6c1ff03da0a920cdc4d10a1506460c8819b0051) (q (ReplayFast.packedGroup 6 0x10241b44e5d8962396e0908e59875a39441df4e578d421bfa72ac11f091d394e33c86f49ca31bd460c8d1c9c9f04840454e4d89620efa35cc6b90e55392e6a7855d0da9392637a83bc9bc700bc6f187151c8f1a2437f4e0189fe380269bc4ff1a6d391637086f89c87328403b4e419a0e112271fc02d1c7b15d460a80789c771c5471ccca100f138de20e86d09c6b09ac04786c598321b12719c4d506f138c615a80c49c5f158c2da4e2d8726315a6b1c02f1ac538ae0e682809c5310ac2148e168d471ca435141c3838605fa713c0470766022a36ac6e10da938963508df49c1b02ec7064dd3871e374a711c24d011d379e0728de701c130de1dc8c369c43041c0404e1f8c5212cc224461d88c2117c2f986130bc90c9e30e83270cb116be1188c448aaf0a1416185af0aad38761ea83ea9c37032c2b64e19886210bc70bc4e909f6179270acd8b1bea384e350870c9c2310041b44e0f82423472706c0411bf1080e0f782029c1717c42814e09876a19e20acc40502b1381e1ee83fc9b1712746c54d639a42010c1d783f11ac53816210845c9c071a043468d488daf0fcc1f045d78dae175a6a7c3b11a9d380611581aa9473010451c46a9883a048435480d09bff00840d74dfd99f237aa6fdc4cf091937e609384a31bea0564359869c9bef01441524df5876e049c0454df381861ed26f8c047076604840758c1b8116306c03b4def8aba15d26f6c5631bd701cc61a4de988c603946f3c32519d9379627f8d909bc7076c61740c9856a03226f0c0bb1a95377e24d84409bbb00cc0404ddb846e00e403f4dd9846202126ebc51706f5375610980789b7717bc6dd4dd389e232ca65dc3f10a0e252a396ccbb0e5937462b38dcf8aca17926e6c5f90529372e1b582470a0a16ca6e4c6250881371e01b84ff045607cc1b281ab035a17ec010806501820a426e2c3f106d1370e68f85e50ace0e92388c6d10e2137062e9858e9b7f17fc3384dbd876e303a6a2c5630b72351202acd5f0d2e01526d1c3b71b4536ee15b86089b73009c0d64db789fe345a6d2c21303a636946914db5856e0a426d9c36b0e9e30826d8c21303a6334c68c8cc89b5f10bc2f24dad8b1a36ae31c8d1f074936a61918cec9b4f36946724d918ac608ac6c84da59a32334a6d1c12b0115368636f868d00f90b4601b82d09b3f1cec0324d9d870613fc6594cbb8b7a158c026803707060b441af806906ee030405f8c6d1976195412b85b48e5b013401b838305a232cc1af806909d213c40f5851f0e59366e34c868d00f5366615985fb0521365e1188c5289df00f427f836489cb13bc2724d958e360a5a6c9c5631b2316f42c74d5f8772357a6c7c5630b72163a6c6c5fb1961362e20d8442982f030460b4d8987ee02d26b7c41b1add060e0c180129b0f339c03b472d8e5a0dea6c2c4750e261b8a29ac4fb0b2617cc1b245318a6a061c2984d838be619126c0c6dd0cfd35fe2e384f10b1d35f62c9845b06c935ee01c822900fd0b461c1804d00cd02be31082d0815702ac05780289af3306404546a98d521a740454d778ee235d6314857a9ae7007c0334d718a2a0dd26b7c497088535b627083609ad70d7c6b4c5f70a05359e27083e306c9359631485769ac719fc36e83689ac300ec0404d5f808230da6aeccbf070200541b1436d8b6e124428283ed06d9356e2bb8d59873611126abc4ed0a0217926aac0bf0e75354e01b804d070601a26a8c6a5083a354406840d38d4a10740698d51801e19e26a7c50706d5353639986e49a97010402b48c18c5212ac4604d49805a01da6a3c3f10e71351628a85b29a3b01040454ce38436334a607c0410119238e03c80010119224e30e8327059d1d361268c208e9704ac64f87438012022a3a0c55d049a168239fc4bf19c51cf628a83788e7707ac0fe82a48e73011c1b4473180821a2c60c808c83c300b40f04721814a1c82396c3d5181d1c561d383c08e1f086468e46e980e2238a36dc41311250db61aa836c86d70d541b5436986aa0da236bc6db0dad1b6639f86e88d9f1cfc36740938e7e024a157c6d9055d1ae636c86b88d431b6435046d18e861b4235bc7430d6d1c0638a874c8de31cc43a546ef8e7a1c02370c73d0dc119e63a0867880271d0400946ed8e821cb2375c7410e1d175e39d85d68dd31ce42eb439d8dde0e7236ac6ed07391b46375839c8d471bc41ce46798dd20e72157c6d5055d0a5e368829681271a8c04940138cf2004a6a1c073027d350607f808098430ecc6104cb3806e0d82634c3dd1965192e039864a81c701cc07140df80e6037a072c07301c9039e03980e681c301cc070408580e2021203fc07100fd020603880808a93152463447138e621c4a69fc03d07d214041b24d1f884a347a69ec5ff10d934ee1f8839d06d21bac3a186de8e671c543994d3989ce13d42f24d3787260d8269ac64f0b41027e02383550d021a6436f805700b2022c0468369013e0c5c0db81e09a671a0434c8057011602dc08f81709a5f01246974d31867e095c1424d2f80960a9266ac07119a90786664805705560782696c421097e1232675c071021a33aa695c40500ad1a2636c868898c301c463046958d2a1b6437f83c09a5308845b7406f840201b6036801500dd349e2f886429a4b18c42224d23808633220aec0bb095a0572690c043145d) (ReplayFast.packedGroup 6 0x49c1db849d08363d227d0c5cb07a5392e0238e4a9f3f0f541fc4e09883638226d4c5c3071a0f3a1a6c16106990bf617e8da89b8b0ebc6e24f9d81520312516c65d0d9a0c841884a2980e601c42f3ca2914590a262f382889f370af46164f9983e606b27cbc5e90c093e1e0398f869f2b0cac32e4f93804a005c6dd8c51035d16861dc85a09f230a8c12f4e03805a010470180589dab16f476a42b7856617e40cf829282a7051c6a18152851f0adc2f7828e9b970ecc6e54f8f8cb616c27c6c5c31d3d3e2e36786bf04a53e262fd8a8a9f0f0c8c1664f858c7e16427c1c7610051017615d816700b93e062f688de9eff011c7bec74f1a9d3dee15083fa9ef3210c7bbc8e118a201b27a4cf4908e91c5e3508716860b0c141a74f7581f201ea79dc0331e750a9e13582a704d93dce0888f649ee3041c03f4217842e03f403d4dd5806237527b7c3ad008207747a04f6d80f21a3437b8e8c8c7b18f42f24f6b884212f42474f2584223c927b4cd5f049a3d9a773c3b71dcd3d9e362826a9ecb00e47b24233807208cc6224f65846601fa7a1c0431e853d8e26083cc9e873d0c38a4f61856a0a322d0c5a101193d7e02680689ebb011c6a74f5b9a0e1112091c0450246022a6bccd7900ad3d66020802d07821bdc37a86f90d1a30643418d490116015c0748f57823e02dc0b94719802a1c622d0c69f0e6616827aac02106a60de27a9c3b106d53d461c38f4f809a0de27a6c3c910c13d2e26a851c9e931c5c350808a9e8f17fc4214f45875a01041e08f439c8e01627a0c3c11c8e3322691c7151c8e348a6c0c033188930be0218c2f1b02353a665c34519950346085822d00fd02260838ddc801304840ad86b10d5e1a9c60c808f01120e5400480d09e7f025409980e09e7b0acc1464f3b821601fa79cc4fd09d61792760c4991d813cde1a285d286c700dc1b14315862a1b4a79ac2b5018d14360dc84d10a193cce09388fe9e630eac1e1473987661ce2797c4b7017639ca796c5c5079d3cae2b18e911a260e92794c4f3046e363a6e5c04718321b746e5808c9e4f08e40424f25866609ba712cd47008e38943734f2380860fc46c283689e43107407780d09a4b03ec24e841b1a493c7e1c78cb29d7b0dfc1ae47398dba3064023873901160fb475e4f1d873e15fc231436b80860daa78dc1d300b13c6610d80789e2f0e5c11085749e2b12f41e64f1381761ed2788c0b107f53c3e27985949e1b0dfc1af42bf86ee02a415f4d87888a361c3864f0b81320f82784c5f307d53c0625b80bb1e020f1a1a0c34103e20a1a783c02d1ce5375e0288dd69bef013c6fb43c5896a0f12782c03b06c92416487841112093c0e1df820f1c713c06723805a869b0aec1a64eff81520ff23e7c7d50f9a100c3e74e7380820eb473980569dfb00546ff4ca7808200b46534efb8faa10343e84ef986d639141e04ef7896e0efa77ac027035d129e25383be9de737fc032454d8a9a081a778c2db10313bbe01b83649ddb0fb4775c3b30e713ba61d683be9dcf04ac68e407d843a01f2772c529107d3b8e08680849dc311542f986409dbf044403f4edd87f61b6a76dcd571dad3b6640e882f05b2209a76bc03d06c923de11188f69dab08ac74b48ff808235e402c48fd893e0efa47dc2170c1e2e6a47cc10f062123de10e8b7891eb23d447f88f905b223f247ac8f511f60b8c47b48f585ba0bac47a40a7843208545b740a3814e028c0144ed3875a0232768c3ad0f2301043c8808c91e307544784ecf8dea0f023a5c6a518320edc3a54ecd8082011c4ca4ecb808e3a6a764c0ad00513b1e2968842929314641be488f8bf60a4a400c8031002101c402488b911625244468407111d2526205840912a1222e4a4888b08262532762c04707660242761c49f1d830ea41e24a418436085410c8a4092d700bc4b3c04100b12596027837892c3010474d48959832308236dc8950db62584204840512cd25864b2840f12d51b6e20886db0816258275fc55d075619e2729ce5307853af608f848c9d771d0c0684eb98dee0ef275bc41b07521b4275ac04706d53ace0f08cd29d531a3460c8ea900ed16be01985ae9d63193c23b4eaf80320202141c34505053ab6081864a9d5710b409b848c9b3f305c6cf41e1805a0104607808b1992015c18b809d04c606dc0f04ea98002022a753c04306d13a9621680e28c27184c30a83a49d47005401081b08e7b0e24026873c9d4315244c383629c7b00c42718e3c9d3f130c1e84e9d8b4e1962185c30b19613a6e1d68e998782395c0464e978ac6164274ac6110cb53a4e2e283ca9d2310841d24d37807a34da747c031044201e2746c3ab0781392e1aa8e4a9d17010c744ce871a9d14ce299867b0dc93a1e72287149c8703e47218e4c877b12bc1de46e980721ba265accb509160cb432c4e858ac616326f4cde901c13a0e1cf858e9d03040c213845e9cff091c6104e7d9cae0efa737c5c7007608c42788e6e9cf739e46508e4c9cf300b473bc0f900ed39960168e649ceb0e9c25b8d211ce7391c1df4e71821a3762737c07f06ca116c2ca4d799af219fa1cec39d1cdb1c242204dcf8b2a163c3098dce9cd7323c0d54e678206399a734c4f11b1d399e09b81749ccb01e472fc68d1cbe1bdc1df4e638ace15941f48e6187ce179272fc0430d161a3c36e868300ae))) (q (ReplayFast.packedGroup 6 0x141c0ed84e30a663d4a6a7cd4f193215d2869c631089143466e890a28d731ae42ba50cf89ae15b42ec85028a6317fc2984d519aa21c0a77bcef700f143162f08642815302a41ff4ef78d1a3bda63fccd71bdd29ee1d583a914f529ae7b0806c947729ac0768a3a96ef43145bb4a9198fe03c407e8a90a02f03e480b459d8e661672866c0e701c2040416750cb8a0e2ada31ec6370c7943265d7822116e134a655180eb151923de69488f692ab32b40b748d992b2255429688d891ef23dc5d14e558c9a3952052c0a5018d431e55680f715e13c860f881e5054933b609a82c719d91d0e09087431e41431610e8ba0a1870e1c7be50c1809a0e1c1bb4f0f84563c3a85fc0f915d542f656680f9153942ee563821d1561407e4ea821d138d3c3e2e381f509e6407c78750b984fe42ce14d90b2a16f02ec55650b5a11e351a762c11f1d89418e25e906282af055c7cd8178a1670a6412f4a01895e129450050b1845e165431d8dcea15f12f461f4e5f874e397a856c84308221ed2292cc330a4a2c7a77bc6f71ded42ae51c8076a15318b422450a7876e35e268ac4bd1a29429637c8cd882ab05340aa8d78a14718fc2c950a19c56303a758c3b9083e04ac758500b8b8e402a78ec63f1e39427e07b8af2a13b049c713509b85860312192c3210b69050e07280e1064a050a63acc7515d1425e12a90969fc31a347f04f5f870e3d7a84cc3911081425e12b82a4a12b408403b509381f226b2654c0bb1af1054603c868d0dee1a2c60c83ad195234740a88ee8a123089c0848db90c95423e36e868aa11b0eb437b86f50df21a3460c86831a9234740a48d4aa117193441686650cce2182844c4330749421e3278bfea10b18ac81a5005844e4012841c22116f542061c285cb079d33161a28cc4989714546b889650b621e54625507f8c5240d283ec5f919610dee026837a865f04d4197507b8a0e2ea2762c2471d8941e66fb83f706f941de2618460992b32545854d79808235e283ac41b088141ce2ae8572a0e30e14420506f84462b1a836c2471d9541ae1cd8440a0d3172c74f506799a62682832c6291601418e2108738a0c307347a24287868a0a1a82fc36f0db541761d68e38814b05e40528174a0b71bd437c8c190d06078282ccdaf01cd415e34d86e11a8d41560818178850f089c14345f58aba168227bc4f70bea06aa829c29b018d414607c8ce98c5233a2695c0431a55381625e8e0482b310040ac50218d1a1bdc66c4ced8206408217cc31b05f233b2623cc471e313f6e1d58fdaa09f0ac4152504d84422db2825c23f0ff9307e01a8c1ea093084c5bc4ee3897e1084677423d847a3b8a816c4a9205a40361d58e488407080c80650478c6203d422250458bf20a42801cd8d052217d423240c1806a0304801504399ae15ea820c31d069540fe36e8dc4a07b15741d88678a0770c8432e50398a360df281bc17d09bd40d62ae8576a067086431880fb1ab540c63298622a05f19342db502d883a3afa04ac095005140ae088823ca0530a8c14d80c483ef07dc0f382a4a04f02941524d0f8432343a812c027035133d60768cf49a23086468841e9883a03bc22141b383d206ca811c09501cd408621380e282b703dc0ad4c7581ee2a92638cc7118ea2a4280fc1ab191e0a1a6dcc0191b711e7e07b879ea03b10740798444a0370d141895019873e164278ec5951e3a164a80bc0f715d5405655380fd1541404e0788a86a023107420d89bca01f0eac1d48c02a01b305c036500b8c7e165271cce39078140261178f849b1703e46c54b55894a2d52787c5c71e1d401e0218d4ea00b07c47fd500383ee01926d7c4311b5d40061cf85929fff1bdc7604ffd994601da7fdc28b03553fe631f810f195534d61da8d349fef13140ba4e4b8762392a354c0ef0d5128b66498a2c91c70eb44714f23875e3c8a712c3b31c493cce1db8f329feb0e9c7264e3d844238f27f9c3ab077930a61c88c289f2731347c94d478766351a47dc2d711f5183e10d860e9a53088c6944d89809e36221a6c31f06993ad61d98eb48a1b14ac286488f80760d7a43bc2b5111d0c2e2fa830a906b21d441a866b10ed3fc61a282869fdf0a440d54fed884e0e927f5c04d070e308a7f4c4c1187d3f9e1c383ce9fcb109c08184609fc718942314f798bfe3de27f0c6f719bd3f7e31f8fca9fbb07ec0364475883611d27edc55d0b3d1e563ca85b09f3300d47cc4fd9870e33c27ebc4d50a76302a7eac421097e117a7e9c4f9196d3f461c18cb29f9f0e346594fcd884a385a1b5c3a706d53f2e213810908c5355608082c7026a037a39dc73b00ce3554034473b8096012460b873b00d93f2611c8c449f8f12f41e84f7d8b920f3a61cc04707663df461c4c23806a308a292c6090bb617ac29285529f8b0b0c3044fc3806e0e3c6144fc18dee33827dfc23d18a534ae69583689a670104699444d889a0e92253c3a9094d3ef60208df49f7708dc2c94fb986fe0f3a7dbc5ed0c093ed6382877108860e6c2ba4fb39b9619fa7d8c3e7089633ea7d7c38b1f5939961d38e649c57091c7154fad89f2345a7d5c507107d33960168ce51a323c626e2c0431b893ea61c58e929f4f0e2c27883609d730eb40798d490d1a3ae27d2c03707060d7a728c1db005e3d1206ec3ad1ca23932057c0dd015d3e8e0e98f449e93) (q (ReplayFast.packedGroup 6 0x413a8dfc52b196217e443451bd9ec2067c13d852b10cd46ee5488a0f01ea287a464c2b5018e305c0bd8f989153210c29787ea8a573d842708d8d1dad10fe464852b115110f621f843d109546e618d82ce90a70ad418d82910bb20b3a21cc43b0fa210e43e6443b8fae214c21d8862a36f0dbc1fe4e458e2a3914775494b86ce141c1f885230152252a846c02d211946d61bf8f0d08ae0f3251cc02d147146ce31488629b0b049c24e841b1b0946c62558629203946be24185b09eff04ac7bf51ada07a2bb2853c127214d46ae0238e88a353418c33f51a78f2a3a526d9c047076636ca8d2c605189a17a42c651a38ac6041c21382310b7a021c6f38590a3430eb409090ef811630648774edb824e388a30cc6190cad10561f884a1082939062dd83ca9867355c76d85e50bf606c20c7c38b1865062e2588e411c9900160c78005031523ee8d08b8111f6273a8d0d1a117b6074c50151a183aa076c4f34c658bb231924a0c4d902fd24a649482d91281467e2f185df086542265b084489ab31c143b88d588dab0ebc36a44dd82fe178c2ef84dd21112d1e0938121168d467609588fe8e870eb43a1519b89623d6c65c500d8b6a16c40e485209eff127c72c4ebf9d7e403267cc31f069531fe7bf912c96db1384528cc7f1e61248667c8e90916b1ce41cf8dca916712f41e548b18a26448a173c36f0a460a8c3b742e585ca0b7c17882ef11690b9617288b105ea2482172c2e705ca22ca48ec2f105ce2472444c88916d90b6e16d82ed05d2248247bc8f714a137d602384a79bea395c2534c31805e30c28ccc03707060134035518d83a623ee0ee8abe8c1f23ec30749458c9a25128abc66522ad2e461098b90a09b086c826512980e63fb21a0c22706811d061dc874089d713ac8c64ee3857a44a2703c13b1dc502b60568e06813f0ecc04f461d873e187284cc619074939e67a88033213214fc7af4a39947239e28cbc25b122946561f1870ca32717dc1f548fd8dea23f2724c3a71c921d328c8c02d1cbf397c6a45151912612426d9c5b50b62091c2828db2a07b0eb48a84fc186aa40f25d1c68d1f81183e3078ba29e3700bc78d4f0183ba3c028c7c03b21f946360be918b8a32448a8c4c6ab026125ae0e9896aa30f093474d51858782391c6a55183805e3cba8c0ccbf002a43f28bfc1d31e8545f66ee8d811f9e17dc1c6803700d2019c0ce816922f20f4c1f585470a07178c281517b842a06328bbc62922ed45e61e9858718ad45de2558862a2eb0e4461951738f2a09628b8c5b10f2a344a8b7c03b1f4d43d6659803709c20d7c2bc83e321e931261268c48a2db178c2ed83eaa23f08842ae911ea2d717fc43949578bfe141c4ab5169871616fa68dc6971a35459e1bf8cf09c470ee47115165871a0f328b1c457111d45861fd82a1059d02c605880e6a2bf0dd4635c96518d544d60b8913502e935ce00c8d72a093086c824515d8bfe2562546c0f3151935367ae8d4d0a0e15741d8859e865716ac1958658a2b7008400d8068a2b3084c10d8b8e93130c741948176928f20d44a2c945128e19944c449478cbe251a4c4c66b1311455e32f866312813d9e7b3808c8e1b362c07c8e150e1a00046738e76a2ab3f441c1804d1c6644da8a9c1071ac1454624f83bf1c8a351a8a7c4e11e094536782858d07c6372226bc03719660d7c2fb84d70a05452e2ea85b2a2930f541bb514780e60e92004c24d096e00228a2c2391dbd450e73183a4a28301341bc8fd700d144fe1c68f62a27b00540288c4f06c144ee1c68f149a2315746884ead826e3ab289cc5c31f714146038888f1a07340c74850338962393437b87050ee240ca7bac21b1eea1a4c34887290e1235941cd9050a26f3f446b48fa4a26b0aec06351338b760f42898c0f31a9144be0828f6489b7071426d8520a25b0484713512b80f61a4c34887290e1235666ac85789b0b0edc1f88d851dd538762f68e1ca253150c303453d8a7a181430685db0536147a466c5431899232e27f8fce917b2334465866311792e4610e8b90a24f32f442a88610806212a419c65f106544968458864a247159426f50538546414a890ce171fa1447e3148cc0a23b30dc72b83c6a2372aac58580f9144537fe01a8dff00d5446627f803d0359445e0798076a22b0e9c73d511387ba02b404d51118bda1822887c03120b93a1e743836aa21b0eb4607510b845607d427981aaa21307747a2510782163c9a882c5631d21440e412881b05c6218a880c0ff1bb943fe2c387eea1fb13c41c08360a1f712bc22450f98dee1bd43468c1911c50e561ca8e4ca1ef13c42c648199032208417188328d8b1b1468750f58736111a879c02d1c713aa637b8ea90de905460168150a1e308b408b47438e8643be37a8cb89c933064724474398321a943a150ed805a3cba875c38121bd43a611c807e9b9f373c31c8594a1a703ec86950e787023eb2872c6190bc9438e0188e3a86a708347a5835303591bee1108f6c8b3b167437246f18cee1bc437d4fff9d6e3ffa801d003156139262588e48a00700bc51748918c9e22420c2c2b52005004e0c280129f9b108c7e650e19cbe01e286fc4f106b9402e11784f1201543761d883f11b8a436e32790d98dc61c4c23950d5805e435286bcdc514ad43560ed8c2e8dab0d5420d86d51b893d4e31490728a67) (ReplayFast.packedGroup 6 0x229e7138e570e2903260648a34914b032c782488987e60df2435c4290749199e33388b91176198c45b466790d6233c33388be90d7199433788c290d307747b44859922a3e544ae451b80a2146c1bc48578b7616d2429c5f310a30f5c1f546978082259c34b8c368937106c6ba8629093639b439340c589523292051c0a30189213e1c78fac88a7115c229845b1a09213674781e09093158c2de9008908b314c8788d60905315746a748258442334a411c3e91f6120567e784d5226d202e1c58360900b31b41be4803857a181a3ffc2bd22211f8e1908d128fc30ca481347df8bda3f122f7c5ef1b6902ce0598ec8837f06fc0c845918c32324c2c8477b8c6240d23afcddb09fe13bc731845b1f751cc61f1914e8de7314c8158d608407044479341ef83de012c024820283df019c03481ef182d19f625090dc8c1315741dc86f28a8b3064707449d8e62334a235c49d08e911a640588130cc62052232c24d101109b613686610e81103611f87f4880309341dc8f6687bb0dfc62b43899bba45941c69162869b042c6b04301903e0b6441442b799ae0f0a0d3ccbf002a0e046b8856b06be0d841ea8d38830b0c5c04e867c819f120c689406190c2218c32f886480bf3cd41a68061030a0c0418182b51c620cf463982b7034e033c1c4805f07b90e2623281a7056e0d6c03440cf80c20ad47188c73034e0adc0c280cf08d20d6c0ccc04b00d1033e0c280610c120d3471882b518e606640d3875f056e0cf40b0830105ee0c0c1c483dd019e1dea1eecd2f00d1033e02f84010fbe213c428884b1046033c2a28029080e11ac1ee8848880310044308f83104a217c3f184030a8a033c42a83dd08d51006200840d10ae00a488983dd87ba3a940ff475f856e008c00e806906b61d7a3e2c5470a8a456a139c7c504e61f0a3c0ca8701d62a7232ccc71190901860308f3485ff18a45334061830a0bfc0308877056a19642b8c0350f0105ee4448215147903265ac8221169d01861a68609030a0bfc3f0818506020c0c1c4860900c20614181883b108a03242b8880310d103260bd80c9161918262f782b50c11018615a80610bde182221dc3ad23090186030834d0ffe05ec5cb82b50875200e206884c8fff061418083030711018615a80c7030a38c419e82ff00c601843ff8b3b209d1ffe0c282ff1c623cec0b6817b01920c0418187e107121f968ac8a75042a291a3f0c803100a10343ff43a3874600a21d0c3a100511f462138423013505ee1a6817a8f9b4124444417b9e6a0614180830308ca21dc17f803502f61e060f38b3a82f706142348e3081930ad40c2817b019219660628469867a305a064c17b030a032419e904e82f70ad40bd843b830a0d140624439932629940ed8a3e871310ec21c417b9e6a1f340c282ff071221dc0bd803503590e260c2830305fe0e242b185928713061418182ff056a0a7c18087e1071231ec0628f1d053e16540b08f370b260f341d1839f0ace0e1c74e848f08d202a43e7843b17fe2f645f58c3918050e260c28301056a0c0c17f8595053e1f843e685c50b720d440b087d1167621dc78e8f351a5e01a41c48781052617742ec8eff0cb2449c800848e8fa30ad43e88035018d1f460c2830305fe0ad414f859506a205842dc85c506021f843e6887705263c742ee85d90bde196406380610aaa145c77f8491224d1f3615a87d10f9a21da3e8c18505fe0c040e08f1d0fa23cd40f7806318f62ee44218ee510791f460c282ff06020ad41818595053e09ec3f087d108711f860b683508fa3061418182ff0b2a09ec14f82b506a20614181816d08751f360f380c68ebf3e0c3b3840d0ebd11a623380a908d11dee3bd87d0887f1f3421f88c68f9b1f344528529114d1f36296852f11891dee3bd87cc8f271f5c3ec865f0fa909ce13187c083c70ab40db81e2830b06141398d8d069e05b40b387cd1b763bea3bdc40d0fa917e60b6834e830b0ad465b818488e311c407680f1146911c651580f7163910f624f8b64830b3634647843b01d20614566443b81d210f421d446b8bfe2d12234c47108d61f9423487e088db2bb42528ae888d711ac2368858869b0ad465b428f80a240e2139c2b5018e0a3c15a82910bba026c2fc85ef14520d347b082731b1a018c030805f018a0cfc4648c1704e206540e591b700521dec3bf84030ef90d36147816702261ba47b0428f856a031415a82910bf217bc2ec8f6104e6214c0b6833f02c2059c7908ea50cb632c413c88bc84e709cc42982b501d228ec147879310d63d84148834d1f32446c2fc833f1e4232c2435c0e914651e4e0748a33051e09cc3c9816d01d20614591428f947603a4514885310d60a3c2a2834d146632c45918f99856a061465bc16d018932c606f8db91ec12cee0bd81ac851f21ac15a9045051d21ae0fa8f60851f28ec15a886b0aa217bc7f7828e90d728ec4354b23952246ec50c4a3b9b1a3d840d28ed6946735ec7b04a299ec2363465885f9196d21ae8e0828088e3219442a84710fc51e4e3c98a3b14651e4e3c98b3b01ee2c8a3c9c0f101d62d8a139c52718f609ca295ca290ef109ce15a904504e5117e2328793084a117a139c2b5018e0ad413982791ec23e640bd904f067e0312139c2731ec246f4140852b034a219a139d1bf237a09cc8e087ef0a5a21aa8e0c31d0392)))) (q (q (ReplayFast.packedGroup 6 0x156c6f5500789c2011c25883a70786085425386f70ee215d42ad8deb159d2ca63a18845165212c410a83948aaf35840388deb014630342ab4e138c6200ec447836116c30f8c2708b6121a534960828d6099b742747098d248d8b2a7436289a28adb15b41d24c318c62336a362c8c915610efe3a6824d0d89062e1df818b1ba616bc52c418b877e40540c590071539062e54e8c3104620e9c54e85c7007613c404283650b2a03a41f1818aa02b0efc80a85af14a9405654e89ad11922aea259c61318790efe54e83bf0966401c6e98a58a00f284c4648990896712cc6e98ad09feb374c58c44b3953a12cc618cabf1192277a259ca9d096630c446489a498632a747fa89a289672a7401d84f106ca0f8c1d38e4d0dee1c1425881e9096643a40828a8489672ad407d84b2877f0efc6e98bb8877f2dcc5cb84b7074e0efc37c86831862276a288c511224530f661e83a4831718940c54ff59fea391c6184fdd9bda2cd27e2c5bd1f893f3601b81f30a7510de21b85728a7708ac27784ff07ce398c2c986330a753f1611786351d2d3cf61d380c49d07127c65248b5874e01e4652868b092a22d2718c4af1ff90db608f824706d9307e60f8fdd03f613e40248e311df9307e1c78c1e890f121c6894ca19942445a6f3ce831bcd29ae79e8a6a9ceb39d438a4de989c620a2666c2471d351ae608380991bd10e6638a84e32085063666683c2802300441cc86b903193eee60c86f519c13ec61f18d09895234223a5c74b0de93e6631684af1eb63ba249cc4e303aa24e276fc62105a53a9e8d38db48da31aac7cc4599845a3b7a1b5c02f074e0d5437b86f518321b746108e2706d63a9c7a1824f0b32094405081d70da238247d84eb7877a1aae0178043074e0d5437b86f50df2306436e86831842389c1b58ea700b206ec18b80a103ae1b3c36986ab0e3a142c26986d11d6e10740984fb18d9e10748c44fad86423a527ccc3a707793e0e21183e71e153be627f85949ad70ea48ce4d0b9c8e3b02683c041075a00bc7a2843b07823a6c0e781d70dea333e60c808b183702747c149398af60014175826e926b338419a8cce8207040c231453b835a06ac0be85fb0bc90ace2fd82b28383070429d8c78926735ac659482782560edc0798c1a903b17dc6854397a1823d447e78cff1fae31b48cc436387c60d8a1cac629100e0f8c1ca8577072e0e6c1e18d0708810e5639387290e121bf41ca8440900f3c14270904319bd1aa649c8935080e24ca189c6610cca21ca179c45708aa0c4a001c04707661aa40018df085df0bcc177880685c3209c3e982e11039344e68990990cb5219e1d38ef88a5f219c297886c9a770d5420d8d3a9b3703ac6cd4e359f9e38d467f4d9b9b3644b2092c3b30246389c61081251f153e561bf8377227a0dd27c1c3171f153d9e8c68bdf03ba076c5c148bb843e22ea767c3a70e723b3a771c0f91dc53d860de85b29eaf04148744f3b861a1e8210cc21915593cde1198ad6886f10dc3684f35849a2e52793c29d0546082a65ac39f19692476026837685db0bb448e4f218bd2200a67fc38d19fd12161ed848484bb0c8412e4f1d80e21f32788c29d20f13bfe8bc8c528df700c437d42f786360ac417b834a8a97152c7db4efb8d5a1b0a159c2b305250c9618e83249dcb0cb412e409f805a334c346809e9dc7049c60d45f5849a17d2764c63d1f953a761078cd28f2300b43c84e759b961bd2736c1dd0d2d068e0858080832b06540d18028993b0a7464e4e3d80e6109c6204d9f8bba431242bc56310ad361e3a68e571d1904ce0999022943310746c348839106286407b80fb143d35c60e48c790b6120de8568836988f2f641b04a69843610041268001188d24261c08d708db31dc438284af0c5241ac6b244d189a21b62441d0151421103e441840f0826242251bc29905360a746cf4a19946e42fc50c8a68946f405451b409580e6012404a4e35a2da35a2631c45b18c517ae2f58ee29c531a5403d4ce59616287c4d68add19ca2bda365d0991d390a26365828888f711ec3f14315813a0c520e4c5b1039216d26efc4ff0b1d286607d8a18839700c410e8078838b0a9479081cb038a06a26dac5630b7216c2259c4b32151353e0938e348f9b34d43e68a5a91570b8c4554d358f9a05ea67fc03706bd0ade25782b71ae9339e11a90d099bb12a41a4497792ea25dc335893c85930b2418748c7871e231a651cca31ba9335e7d283e707d23f440268383084a38cc2f24cb7843638e2658cc4d1f6e0d92230c037071e3c7c1af84e709ea0f9c68f863d08c1321603c868d0dee3b0a4a6c3f1129931ce60c855d0cf2003461b44158bfe10522cec5070b3a401a638cfcd200125fe1098e3889bf108c2128d3906ba0fa41cf8d1f0a26137c010837892fb3d5c045494392fa25fc3358942980716f474b4bff9a3e33fa5ecce2918812d9615882b9035d2d161cd8572963b106c3148dde9477074c0178696946b041411680849467184c66e4a2b853e0a641054485890a3c42514c38107ce0d722d1c64f1a6a168c1cd850508e60fb41bd49158ac616ec8d248cf875a43ba464c02f1ce9231e2e082011a6207ba462c5cb07160f3a461c55d1c791cae10d8def0e461cac60c8ce7186e000478c48bd806e450245dc21515ad22e610a81d31ed122de1ed84830865) (q (ReplayFast.packedGroup 6 0x51c3688a3f1d6e2982368c399000a1b4453a8a73148e158c2dc8fb312d51b461b38009028e165c3688abf06ce00240a38597000a1c5437a86ab168a292a403cba31d1d1ae61d3821b1c5105466698151194a1a346998a9c87330e6435c8807139222d6110910e908b22d44f448078436443c4e346b9800a26421ccc3a706ce0e640a386b91cf605440168cb704422e021ccc597074e0e640168cb720462b721ccc005142e39bc5094005900e00140838398900f00141cc8427114e047c75780e08e97115487b43399d5a12fc09b8ea5015a4542144c047158a461c56a40a7a07a2b3a002cacd000a201c0534005814e0ce43a587150dee1c1454e8771051200123a5d10107310ce619c87150dee1c1454e87710512029c002ce1f00090ce60538339000a03fc042820f0e2a1bd436e86f70ee22b1c31885771346156c6f58dc5159d0e5620d84991eb63b02053c0a700ea0d9c3a586b9072a211446388c9161e435449c48c986ce1d2c03a86b9072a231c56e8c39161d231e1ca8399118e23246f68b089193029c1ca8b0c918f1d2c6fa8a9c908b2aec1cac0a700ea0d9c3a586b9153a011c1cc83a7119e39342538e890dea1b747758395119221144638e151635231e1b38a9d00ea1ae408f83ed072a23241dd88c70b5e37b44d748c79bf62c4a422c36700ea1ae40238e8915aa0d9c54e80750d721bf41ca86c9108a2b8c45dcded15bd211601d81d51e4a2b1c7ab8ad2872b011c7448ac3158237b455e40a78e962a740538acd073228d438a86f70ee21c141448ac6814f01d41b3874b0d72029c03a83670e961ae402387150dee1dc454e84a707322dcc1ca821515b90e56609855b1bd62eda053c7150dee1dc43828047153a129c1cc8289072a041456b8aed1bd62dbc053855b18250e5654e84b1010a083c1ca474b87321d2607f8d60855307741544399874e0f0437a8c1907322a1c8968a9c8da743fc629439998c20e62269c26102510e665668005800a211400284d3150e1b4c5698355205a314c10786e90076034456a8ac7156218c41cc88c715a11b4e3748ad30da62ac46f189a28da70d5481686e9028e2ac436889a289a7365c002433982163d92146c29905190016002808300720e9c56983c10dee314c1078d66855307544d04129869a3efa002d0070252001456241bb8e963b02002c339008e1c547228ecb10ce1bd40dd824b1832389c05082a91562085400243399346394455841298252338415486f70e0a1dc419c8ab315c235841a6838f117603a456b863121e90ce637b82a900662ac410a8d6685532b4c8838ddd01d22b1c1548a868253051c0238355202a268c094902d1d3609345444129828e011c1d38355204639bc38a8a850dee1bf437a8e9b1d0e38dc3808c190496092426985611c4e3b9c28581290e3a1c6c3698749067219445b65023874e3adc5595015a02a0e9c81183c10dea30646af836b1565408e1d383bd0d562ac280ac047136226944ce89b3083a13c42548ce1223a1bdc4da87050ac616e48a65007953a3eee3a18a869e6f045c0404939961a16bc4d642a9883a3e62002c3a707821bf433d86c90dee1adc3b8893900090a262588598800b138c1cc81d504de001429b82a905113ca651d89de9a1303d46844b6d895e2db26b3c7711aea359c36c4f0f88560e92699c4951a65395e1a78d591055392605d89a29bf710b46fd4b458ac616e46e546b980122d1450a86e9159a2a7435c8ac5008e46841d39033150e387e8978ac68d731ae47948ad2986310ac2b583a4968b00245a28a15153a30c470f45998b321cc48694e1f97722c647248e138dd22b82618c3a7153a13e476b83e3008e2b3425891a11c9a1bdc38290d31862392479b8d7b01d2387a618ca991a4a2bca5b6c6290ce52d16004880714b2296c54e8f0f168a29747248a4e968b29dc72b8a60900f020c56946b981062f0a2ccc631168a30c20c5ce251441002650a818b153a00242cc86b91c4a337c46486f5183244b44d7808915251ae67128abc8b3301c454e84210d722ac401d8b6d0b32337c37a873910462b1c10f862b100d1ae603891050d72384c7dd8b1696db01c488286f28d732a745b680711d2215ac8828421074e0eec029802f00761bcc2cc80bb1a4235e433f81210e72208c8288365072634e435c8a969f770e3c8284e1380e244144d94b6d80e2119c5bc910516e900260c58a9d0012384c55888c9096e337c37a8c19225a268c0448c53165e083c5b68f1e9c272a7456188c9136a384c0448a989c27384c66f4e6f805e45fa004cad303162a747dd9007001216bc73789b08013011c0048dd3096e44745cc4009807645140408e2101d227544e989b70666002272bc74d1cae337a803ca9d200e460c7378abea00f2ac47faca3b15893eee7dd8ff513693eee0298a9d0776030c25b80bb0f6a1edc1c984f11ac2115c7824e158b5e26d2709ce572259356619d833715ad33a6330887099b73eec6104557873633a20c5c18b0aae28520c3c629030e41ca594c21f0c6203ec6ac46c5815a039a2abcad1153a1b145668ad31562155c5944c2ba1362c7a2abcf1f200e155c51a8ac48aaf3c7c1c7888f200e0f8c2708047096200cc66d82011f8630ac6b08c5300da0124074820f1c2a294456a85c10aae2b3a66dc4b111762b5c7098cdb15be) (ReplayFast.packedGroup 6 0x1c1402388670a0a3b2c1238e4507da229c090811f0dea129c8d5809f001207cc56a8acf150e028421687390132193424a80cd159905360f98ccd1989027e562809f0247213c004409f8e2a0014285809f04361bdc37a90f90ee2306436e82471c4e047c7758eb507da14140918acd1a5a029a091c50b043615bc1dd82892296156c6b2409f8a16001410d809f01d2002401a805303020e9c54e80f919be1bdc37e86f50df21dc43648c190dba1bbc87c8e270246092c124814d029605241378acd1a7e3ad40c1841707c60d9427084ed0af6347c7f141838a5a0ab435d81e2813f2b1400286b90a1500165698dd315a246ac3568ad300120eec1b38dd303060014074800903e608ac27f87190ae236e46f280350a161b0c54e8dc7146e01946628345182e0c8c3f08d55062205d438a8625092a1bdc587809f153100160048dd307760d9c0c18009045607cc88c817d006a37941b38dd306a6380427785fb09fe36e400281d91539001663d850b000a0e9c0a38b19087e047408a82fb0e2a416408f8ea88d5b2b4c56a80091ba613bc27f80350a16158c367874719621ab456b86bf01e22a2481e88ba8d7f142c1d386bf08b6115457085ff096a22fa356c563008e142c3f286ad153a20ac078878d150d20ae38a86f518321b747138eeb023e0fb469691ac8fcb002402384ff0a160e9c35f86330012142428288668e8f1b3c00484ef000a032c3a38b230f1b37b405347478ac6002427784ff0a160e9c6c186be8d9f158c00484ff006a08d42b985930a6a1c5437a8c191c4e047c004862509de0f8c28583eb07ae0f6436780e901c22a1c0798acc8d9f1c5437b870521f62b32361c0f9161d1afe2c9820f1c511ab60a384a701ee0cec1a78aed0eb64412355d0d7131519ce404826710550266213803d044e0424848864b01c613b40138099059630ca300c42100e637f46818f0a8ae708d48514567885a3102284cd3f007a0d9481b8e6087df126483a43e5883a411a157c3e709dd07660048dc703e641b466241839f9a34da098c0191de904962b38f0e819b18a433886730a52052c2ab85728013002428540a189260e7c2db40938d562c92004c0091561004e1298efb0261002600483a70ca200c41aa8013153a011c8d58df107ca337c37b86f50dfe1a3460c86dd00ee308471381231d6a3bac18b8149029614241f78253024a1afc0ec8601055e024c0c14013828e0e9c328803106aa1c5471c86f70dfa1bd4346867b18321b7403b804723563b2c7228e271d6a40f418b80a10a12094c35f86c30d9e1ab40ec8601026214dc06680128d57393c54e4651806225fa2bacc7108c50026004850a8ac3131442f4187830e41fa1b5c0fd16e50026558800915a10a0e1178282801315d401880090db200c4876878d07c900260048a9d0d561584328836b19c119461078221043a268c6e9820115e20d14328827c8d572a74018800921c6083c110821d0e8e276c3f285c7173e0d1435547e584422eea3c6c22113b61d1e6e98bba8db33f8473b46ab874e0f047a186f5039a306473f827e86d70dac355457595a20024018857520161b64732821d158d1b666e9900b0db115d62ba90e28db30e9c80f8e388aeb0884569455f80961f7c58f450b800a2852004c00915890f961d38ef68337142c0cd855f0ae9002600483e5156115860188f3c82a3374c56040098012361c0028a26813f1c1480e4009813e002455f83e515c1027e04f815100110f9601882131c7505466e9838f02a22b8c002904920950546562838f1ba6001410d904a8013054481e800882f73c7411f878c80130d9c004817b084212fc767417b800a295a04fc17b07ca158404f80310db243844f685b9207a211236cc20f1cd22e6a04fc9c9170a027c368c20f1cd115862b08031044238ea2b0c9c9209a027a1f2c17b02a20f9400286d11b4a15844f046d1800a22542b089d087cb225410d90e3138d05ee002817b13260f9451f45618ac616e473490f70c7e08ea1f2c5971a0d05ee002817b1cde26420bdc005147905461f28bb907ca05ec0a88dd30ac22f7445a8b808ac300146e987e521c62dca1f2c17b074e0f942b08abf006240f45ef84a919c2329437b82210d1a2f8488b8fdc8ac30f940bd81511ba62b8c4038ab287cb05ec1f284d1157d0f960bd81511ba60f942b04651848e336a2b0cac109a3084c0188cdc87cb0e9c10d838f056d0e6611f890282f705440238005074e0d9c004839914ca29846e98037071e299c81e8a6319c21bdc37a877118321b740468eb5048e141417f817b0b6e19540f7417b8ab605ec2bb4399800a29540a88005073229640028dd314b50db60238c190dba02341b68e26856f12bc1e186f7056e1b641b1c4e106c50e661d383c10dea1b7475a8eeb0dfa1c0437b8771008e3a6c1258597000a12a46a383ef147a085431486d9056e35941f284030ac2134433887470ca105461cc81510da223244f389c913d627b47348031041e3372464c15113b61b440a88ce10dee231e3468dd5138d1b460a88399000a266c00289990ac616e473a41518da200b40a880e91cbd0546368802d0732165c1d388c7112a2f745ed8e69041e0542463cce1222a0e9c37b86f50df21aac3468c190d063aca44ac02d074e348c38a8e390dea098c44a46d18b2e00141d383670012))) (q (ReplayFast.packedGroup 6 0x329437a86f9211a083c10e8c190d0644344b38247039a351413f8b67068a2f920c1ca15012e159c0c186bb075a194436789e88307159c50a80970b7a1b6424c83ad0ac600c47608ca50dee083c34691170306267236cc9dd0d9f12a40188ee90dee1a3488b8ded1339060e0c1858e8acf39440628567075212643678d45048e39f460746cf8ace285436786d9008236c45cc46d989320ea401885bd1d86329437a86f9041e3064341910d12ce091c0e6827f068a2dda367c56709320ea450a86cf0062329473d821316bd1b3e24c83a90062158c3678041104e2a0c0c18f031b25159e2548a150db2051c2cb83ad0062159c38c46d9818a460438a86d902322d7a36cca1500621b6238ac4a9142a1c540a382610b2e1c6601883ad008239cc77486f70dea1be43468c190d06445c045808d12ce027418b81cf00251c560628a1523022d5c8468ee88d770ea432889d2891312241be46b99da6306447e46b1873611ca2bdc0971315159e1098ca489bb010c57d40c5812e010c06284dd1baa1a3c34184d112d627ca26eca6d132a04661d683bd1c8e25aa062c0431752025c0218a1b018a04642b384dd1d722cca26eceb90ac6137459f45678ac6278c4fb84dd9afe08bc2bd40c5823200c4062804303b62a3470140c5808603144dd41498df2338208cc1190086159c26e80310292337226ecded1ca227d208cc04302321372353c0411dc5137601889f31ca2052464241198086046424c83a9006232940a4c20f1cd22eb2076c04101d904660218ec10df21a0c4eb80f18082310a076cd0b1885025e0788149006604648a28ae9012e38f459680ed01e2046471e8097029201c45968c41083200cc8a28071220a16bc5748bb102420edc26e84a319ea2e52199c121024e2a4a0a4c6bb01e2046404b814914390c8e39e832282330814199811888d71a4438486b30d161bac07c8127076e11ac6c544dd8d621abc3538c191d7503c60788205066701c401983330706311a199c56300e20e942d7873d009a3e941c183d70d720dda04bc0971539052671e8097220a0ccc3cf84dc81e3081408c80f1220a0e0c3ae40f1812e081408c8e3d027e03c41998715009a3e941c18cd707ce0ddc62081ff0f0605243b947159c7a335c620838302261de2078c09715361c5408c8e3d012e2a0c38c80f106662a8238cc03121291c5604b8a108d9f0ea4721411982320cce102873d009a3e947e8838309d20ddc28d881d1f8a0b446138d528233081435d80970ac63f441c1833302322f6235dc205009a3e941c1837718da0b42199c1831fa1056e199815a8acf01cc2b38bea8d2b07546a746238c462dc2235c15908d5188e35d8a52812f025c67586ad04090a26144843307b60a3a12ac1391b1103f607e8ffc840b010c56440979ba6025c12a8383009a3e946638cd706ee146c71e83e718821cb41028ff9224218cc2b1823b1d2e16a43118caf059a1cfc7bd42558086095434a8ba68d8300c4109905c8d2b286c55b83ad0d290d2610983488d2b00c434a8e3884ab025c0218af50b7a286c12a8765220909562de80371ba632c412a86bf9a7a2afa12ac5bd0ac6402412a46bb843a2e7204bc6ad012d1ae628d820598da4664102829d07f51ab67e88fa5070601341bb84e90c03032c40e4097812e010c57a40978086025c5d440c59942338204bc0970c02010c5b883ad00620314021869584262e4a300c04314a50c8e1c182d11aa6146c6134097812e010c3968af4812f0c8c04b457b94a60eb45ce857b16e10c8e6f685bd0ac600dc0db801d146e15c41178fc5050614d41918d928ae3046c5918750836f158c1d28bd9036d025e021872d0ae2025c2628cbd0ec115ee018821d018906ee07a81ba8ae3286c55b825595ce072c34686f71d862be204bc5bd045e3f141418ff11b2609540fe8941012d0fbe37b870507dd0fd66568176812f095c01b8096864713a412a82570ac60c8c011801d212e385c60b813907ea02d204bd0971c2e34bc04b8028836f10a40db83648a5708d47fd450b8c2631f220bc429082d13760898750887f00c455c4417986213946c743ff84723e121efc12719110e9e0788a8e8623011c18843679f261e621a9c0b307fd0ce609d8cee864730c461e4311a0ae368a17dc10b1bb105362b18535029a164a156ccbd098a20ea0e1c1c307410a2621984dd07be00a204fc09f1b0613ba08cc1190a55094e308864483c745cc2d941d9885e060c78281b79e1216320c1c0731c320e920c0cf0510a616320a6c6130c89033606689d882473d3443640cda31a2f5c0ed8b7e814f463421c4043800a2b2a004c29f18f21e52002c3a7000a010c00483c4813f158c11a8dde80af03cc4ce4043874e1a52004c50b19a600b4021800903020e9c37a86f918321a0c6108e271992015c13181b7013a0c5c0f082ab052e3a2c3608252800b00144d14099a322142a002c12306ce142c0028099013e029c54e8c9501d22bbc81e80f116220ce454a40a781ee2bba04fc04701320014004850b114e46ac722811f07da027c54e850b158e029c07e8d2d1599027e07b90170f3e129c84f8d3f0c022bb204cc009013e011c04c814d153902860f98cc4800b001402380a10012053404f40a181420016002850b074e41bc71440a1953a026656880050e2a1bf438086f70ee2) (q (ReplayFast.packedGroup 6 0xd941f484531046114468f81cb0b1a14648918021129207fc24283fb11ca05cc14e90410b6d02ae06280710ac60144894802f220a02ac0e98b2f1ad62efa055cae1013701c462091050ac616f41188c031b5614648b840518086014455b80c5015608e40388c410136062402c409b80a2025c4d08051157e0314055809b1f9200ac0e1409b80e2310420c823905f6300c04d81b70c4a005487480e903762aea0a6c63b0b2502ae028804301562ada07ac621059d02ae06281c71bda05fc0558051012e271c0288abb00a203140e3817f01ea01c462084291862053207ac071188237b420c820f01ea463449a8b6e81eb2b5c07a8b26829b01c401d8e170299071e0e3809700a226820e3c0c500e2310402c80c518a601445b980c50462025c1038051156646340e3820f00e231040ec8e190b123c147db8cbd098a3344476866b11d5071e67086f518322dd47738b248387442455941bba3362a6a0dbc56300e20e9411c85bd180618ec2598519235e25220c4c56300e2105c1d2414998861a0c0a44051818a014411c8c52813701c462082390ac616f47e28c0322e218ec28c8daf0bca00ec1eb828906e6223a028c0510136010c04b89a8813701440218ba9018a026c0bf856300e20e9420c8ded005e01440218b9d1f4603d4599417f8ac601c41d28c310b7a08c4287409b80a2010c04d8ba90b720314021856309e243dc782862507c62eac1f78ec08137026c5d440ed9cb62cf204dcbad01da2eaa028c0c50136014426e80971bda02ac0388c4108322f644ed8071007605341078f0507c627544d2817f1a1226fa0bfc1d51269026e04b84dd018a026c055820700a227540bf89df03aa280426287ec82ff279c4dc81bb13d102ae0388c410ac635142dc81c68137014406280711882106404b81d918a6161c78283e314020f1c37b870513aa276c316844080b3158c2dc851522e101460628071188213740c480510ac600ec8c78bd9188e3cdc78281b722da070c147817f0a220a3c0388c41085200bc2b1831d03c6096402c84910b6e02ac1b9809b074101662d4837d007e016434190a483870dc41b784832226070c2db431d805e125431183c683c704ec32a849083970d3c3f987e90cda1fb207ac0f51f31014604b84dd018a463c288818900e231041038051009e13148c781e308660fec2ec80cb0395078e2ee83db07ae072e30288988303072c46a4051818a062401d805100e231042b3828880a3031426e81890076158c0388c41030213ec8c7831d00a2078c1b98851111d0c76144861b0c2607242da825905320c743058946838f145429a81c703c5159e452858718a514d628a8db506fa186c45b450f8b1e320c80c4189812e137428785b9040e03140388c41085e10b462985871e0a32f426283eb0bf60622288d18d03b62b82287c0c503b3158c03881d91881062640d87ed0312216a26ec0c500e2158c2de8231188240643098c830b1d0f861968e9484af36bc62041d78fee1fe416c87fa818b031456541cb91da198447741b58a221a3a062c043036a2adc0da8a13018a072c28a8db50b72158c12b41cb836a025c4d081b5157e031471e85630396060c10781d70ace441400b85350bfe18143b341d7957e0ea41e086f518323dbc7738b268397158c2de8183041e300c6c986390c66072c2748e1703ae347c1f38023002e0d7c1f0836f0f2a3e3a18ac335094a33420ebc563188236b427d8d1e839721242de8563220a108430185b3004613ec2748f8703ad06d60da81cb0af5095e3ca87651e55072e0da80970396443c10989d2839700c406281b5012e072a0ebc4e50c6640c20e5c849203e41720dac1b50086072c50d41b5839603142b184dd0a4e35142dc85151b6a1e54795801d190e0df439b8257048e00bc02185630b2e078c3b187530eb206d40de850f0eaa1c740eb83151da1095e28a8db50b72158c3ca8f2b003a00946a2824704ae295c1d480410d71137626e81cb005e288c0ed8ec30c471be4288c68312cd13760e580c5012e144410380a70eaa1372288c5bd14b2076c1d68041005e259c33f8c19011a091c2d98a2089bb441451041cb89ba072c1d4802f093e1b4465241cb808603140e584dd0b72158c57c9105002e009487b84f10c7218cc1b285111cc113760e580c5008613743118e510ca1188e1d4802f1092188c74144dd8396031404b804309ba081c32881db0eaa44147b78bcc8ca31c545e744dd839600bc06280431092188c669868f0d06194426e41cb818a025c0e586bb2302081c72886cf0db2310238ac0411b611b3e21184250ac61b3c1d4802f1d051aee8c080c50396025c2b182070d76076c3aa83a5084a108c36781828d771aec36cc75503a62e6235dd1050d751b3e1078b911c2e428a35dc6c117bd072e0e59181109239441d4802f16ee3a0a0e5c1cb220a007401282571092394435d45b38c06441401185631c5e16cc329851909f6139223fc47f06ed180e88280250046158c2c686390c66462c272c4210bca0fcc1f383e084af16f46a2851504ae36d4788837d0ca607b484b83f309ca154428886028d772ddc0c141cb9092072c576465183b6259a0e5d0210395159e7b78b82818b03145584183805a4172062c0970306276c50a8183018a39440208db10ace46045ed4567896a16f41d680311dd2) (ReplayFast.packedGroup 6 0x46c591805d018201941a583210f25019601084fd009a0174060829109d606dc08d85850b0e158c032809f062a05bc09d84c480bb008427584fd036e046c2c28587069e017483e8065013f018c04f8f4e80cb008401a81a9004a036a02ec34f009a00d4032819f099e035c02e40e591be01342a4806480bb050402e82de81b7017418940978042013c27e805909d602bc2c38585036e046c59180970bd6316c545828918823b7c0768ad704e61f5c3ea85ab0601025e02780af0b0a008427e80970bde0a4483e829d05320a2406d817902de310423e8144812f2c8c02780af0b0a161c02c828918823b7c04b8ad70f921f0c13482fb0a921f0206dc5e705f502be0578021009e13f427581ba81b320bc674886e81af035c177881f05ea1fda06bc7c70f860bc43eb40cf80324092057c021009e13f427581b70751027e2d4831280bb01342d488e506f9013e0108d9d00ba0164144809f0c2631f462085890c4a013c62d8563015e03a408d80d91bd6075c1b840af813e01640278a2b0512017462085890042184c63e8ea3019e314462d80af16461f243ea86650fb102be02c804f18b6017404f85890512184c63e8a2b1882008475180cf0c8a177462885631bd602bc06b816f18ba07fc14740d79106132c33340af815e075c57484c503c5027e027856300b228ac0e1829b013e017206ac05f105d027e01082591c5e184404f405f90da1994438405d80ba046c02c804f18a228ac62d828900bd00a66fb802880bf158c6f5805e80bb01640278c5118b60a24189889300ba2c8c17d405d98a228ac62d805d1d4a017e689831280bb00842b185931456316c62080db090e06fc160831280a321bc436866b105d013e02c82890042071c08e804f11c20844028805d02c217e468682a106420c6c02f81770262037a028c04f11c2035408d81c70ac637ac02c8021009e04740b480511b1a13ba028cefd05b601442d4880481ab013c0108059038e047406a9001035636e42f782fb16460384072816311260b6a06ac04f01aa2c8c47082fa81ab071c0108059023a158c6f58ff7038e01cc62080590042013c08e8135015e036c24380d5056a37dc0ca40d5804201640e3811d009e058c47082ba809f071c01080d5009e1624735404f81aa008402c81c7023a05c408d815f01ae013c40185ed09dd035e80081ab1b720bdc073404f80b2008406a8171023601cc64d8563188237ac06c842f0fc6072c06b8f89009e3b720b8c0d5004201640e3811d056205c415e8571188211ec62c8176857b0fbc21684c48563008402c81c7023a0c7c0b2834b05620af40d58efd0482310405780cf057705dc09b81cb839632f488141cb88da01820bbcb230f2503560108059038e04740e580d502ee046c2b183de81ab046c039856301a90a2603985708397008402c81c7023a05e40b781cb164604dc26241cb8ea2310423e84c4823b0d3c441811d0f921f043a88d59039608443eb82eb0f8e17bc33587d48423162428581aa83972b5c4e181dd16c5071e02c8289038e084402e816102da0aec0e58d0c8423071c2b1821101d2046c0398e850c4a0c2c6f58c4101b23b641b84211838e2384108836f0fa5071e0e3811b07423a120e3c1c700423164742821106de1d441ca43ef81c2038c17b8130838f0164144856307de046c74281c702ee0f7e6f584c4838f158c0e381371d2a0f7a1f7c0590512158c0bc816f1d0a30441efc1c9192e16d21d4cb230fa50a26441811d0fa5035606a83a483af0a240eb43a1804201cc1cac613013d0dc65748aed072a2e7a1b7cc9514450cb600b80250359035e0398563032a035c1d2405180e613ac2b185fd00a109be8898028831b2ba456b8aed04de0ea40c6431d98b61daa189c835062620cc418431582e233e40bc43018cbe1f6217dc7d50fae19ac3e4413b8f1e04ec09c82e9054a17941f9828e85db0fcc214837d0b52124a16fcae9096a0b7a174c42b20610b96454883c819f16a4067837c85c716a424442df9286455c4bd8661127d0b6e845883485130a2416f8ef08513205c174882084af095c494893084af095c17582e31255095e48f82dd1245084629787ee8407072412c85b483c72bb4252912483b3206418082dd05d6205a0e1cf270386082a0e5d041064238ba0e3c32d065216d20e1c1a11ec106ee08d81b780e6095a0c4c4ff004105fe6d780e081db0b9445788ab115903164bc89750cca24f2055c77f0efa102c3b64097812e23d4176892505be24b204dcde70b29025e19882db11e901666f2802080a336bc1d240219596010c0108b71012e008402189a900a2031402c8021008602ac04d8071220a0eb45d580ed03a600bc47f812b165503b67bf8b3281570144062856300e23fb204dc5630b720ffc03891051ce2468c54e84bb01da0f7c72c40598086008455b80c500a2080c0108097008626a404b8043018a01440108059040e2eb40ed86d31c59016603891051ce2468c54e84bb13ae00bc57d81db1e6603b2010c0c500e201448828c4100b203140288203012e02ac4e380c500a2025c04d80ab040e2acc8c68020815703140288203018a014404b80ab136201c4882809b134a07544d38211062a2772055c0c500a2080c04b80c500a2026c10380ab03b6008606280711882158c028809b08461094882803b1c2e))))) (q (q (q (ReplayFast.packedGroup 6 0xdc1af83e71966139c2308d390c7a05b416481ee85db138c6ba42e98bfe08d2171c1e3157212ac171838f160607542ff82e885c70b8c50e42e989c614dc38f8d74846b075411a8c4d11e5080e01b820285c718a40188dd519821a4c348839b0e521c2422083631ae90b863238af1000a33dc43742a7875a12d415340e594f6292452684a5049a03941e142df896a17fc3788cd8859b093457f42c7849a2ef2160c03f186d0afe1a1833d054901160228bee84df0ddc7aa826e836718c41aa841d1c6e19e436f87030365080e1018ea0857b0ecc1b642bb9e9614748b68364857309348cb42b5800a2df2159c00515b107de36487331832011202cc03503ee0162158cceb143906360c6874c851f0a3c639429d876e0a72153cca316f10a7601686a6851f1d042378e22823304645bd428b83aa138c8bd4289800a294a139c005159106ee39e81bb1585099e0d38c4a84b300dc447916d126509065f483f1113625b42088962826b177428140d9826a0b1c06c41c19f4a3f446298d530382051211ac4e311e1084605d8ca683830674191419998f207040cc420b8e2e11d2101c04d071e15041bc41ff90ee0acc03541f9847e24420f1c215043629120e5cd6d0e55071e01b804d07060afc16841bd870214546358908837729a40e6824d04361cac27085530a0a3f6c39787350d1a1a8447141b9849a3f6a022c21b0aba09341dc872b14d230dc3a0874d1c460a9c2cf81b90a1a011418c8d94836f096c48b41b387ca3844223418d8d4218220b8c22b1df1055e7e881451f4904ce27f84ef1f1206aa080c4fb0b1903f64bc903b192606f44bb40f78772383a073c6190cae186c1d240e58dfa1bd439986eb02e1038e22c859481b703dc6a440c580620d22048c4af01f901961dc812b1d621c5c04840518106014202fc40f00c90146028805f0042324c277845b08aa055c0db405f80a2036c11a820f01c613cc0628021192603940db805f01aa12540b58165191e0be43e98043039a0b840c640e584b6324c2f486450c2e18547cd80e502660cbc0d981c701cd036e071805109e6008464984c501b606da071c0c500420144071823504b6324c0dd80d50bd2320432281c70c2e039e0738ad681c700840288c930376324c04b80d481b3040407140c580a2008406c910b018a323c11584f30c7e07d427b81ca818b014406c910b191e036411584f30042014464980db0189036606c81d7845613fc27783e71b9d072e13f90b31fdd070e49b89590cca25720ddc4c51e4206da06cc05101b200847908c93038503660288021192608ac0628c81217231da062ccbd098a0312028c02100a213cc0e5858d0c320e7c06c81bb10de21c432f87ff10d9071e0e387ee839732f42b041c7905e099c408405180a213fc27783e71a7e37442c641bb88ba05ac23140518042014481d81bb038713140db40f581ea451c1664051837601420dfc24d102106f632e86570532176430341bb9f6e13ba0dbc85f10da198c43841a1843a0daa0cac3b10b39025e62680968207109c0814189922a0082098c13119fd05de21486d682e30ed42d141698b2e252a0b0c56f1a69057e0108dc0829b0e0426f414586b622f209dc8151ea104c6675917c823b05a403640e78bde3b62072cb2302361f4a06dcdbb185a07e40d5409f8bb6177c322404f859a0762021c131009d008602180211591013e06f8b2280470fe436d40218042008c02785151b6a18442dc85630f2a13cc275809f1e2206cc2a88dbb0bd23bf444485e4813f16e42b185151d4d013e01185b90ac60084279858c804700846ce80db009e027c882813b004a005c011802109d6158c08e80e518de0ba427284fd16ca0d3c703834a81b7013c0108d3f0276039c027809f220a008408e8025004638f4275856309ca0ba41668a2b01b6446208ec04f013e4414011802109d618e408e413b809e027c8828023004213ac6c88ed509fa047631984e481cf013c01080e58ac613fc2b9409f81ca00840c4809f009e158c6c880e70c66162462f80ed864a080a073c04f004234fc0c48563009e16340108d910ae6039462d809f09d6347c5458241188103960108189013e013c69f80db8042013c2758d1f0c0a31043b3875b0cd61d942c48768813f008402785630ae636442758593012e36ac00b8025035a28ac74a831c809f00846ce804e80cb24144424059809a146c60b806a809f0084027823509d6158c032805901b6062404b85930c7618d4073809f01c9039e2f283f308520a3c1d2820b065903962b18021046a164c31a863b0b1e13ac14585e51d4610a417683a509021daa06dc0650042013c11a84eb0ac606242c785930c7618d42f283f3085212341d2848b003a0b8a04fc2b90a55025e63d8c510355019604f80970042013c11a85630312164c31a830318be06ac15c806481af19a43b4409f812e008402784eb0b7a364476a834509fa0c240db8ddb0cb21f4a04bc4c5012e0084027823509d6158c0398c41085e10c46d78f390299025e02c8021009e08d42b181890b2618ec31a8097013e310421983d709dd02be416908b224a19bc43a409f802e00943a281ad14563a5204bcc7b112e06aa032ca2b1e4e082c0d081bd0b6d017643688710cbe21ba027c021010600842758059009e13f404b8035009a03940578585036e) (q (ReplayFast.packedGroup 6 0x3fca04cc099142a00b416b83ab00822b441e090f31ca23d1421d86f5044a07440ef8c190d7a303c0c2808a825b2ac47288ad081932f0c7288b78813309cc56985c7070243ac87e84f1002a452485840138c26318c6338f04800f001c0648099144e004c096412fa0b63292096c02d00820eb42548ce1194a3c1c37a86f9017202f460c8683181e022c664831703c2073c7c54099877600840dc8099025a04bc06e81490082338437c868318862b020a4c3bb00422f0a097c02d000a0eb425490c9194904b604c81b90776008400280c9002604b486481b6825b03744038abe81bb052406e4013805a01041d681470025026606481b9028e04b4568809904e504b60168041075a004e66c896100261bd47a28c1903a2077c045812f025a3e2a009c02d00820eb466c89610dee1bd421d8f450d1a30640e8913101160c5c04e8012838312643cd8ffe8373001c50a41498b820e04484851507ee0fcc0d385b10f2a194c0f68d390aa503762e0838104cd032600380c90372037487683bb00422892064c00701922abc06ed0ed144d032600380c9153a43b414440c9800e037401690ed029207042b780c919b907065ab80998b820e0404c414b875a10d485e8e30829300b402083ad19b225847a086f50876077c0e88cce81bb284406e84b1086a0eec267885f0b82288a06ece5112c203741238a130292052c31482de829332e437f86b50df21a0c25884350776057405d833100b60734142827d044e133c3d091b28133145427c81f50aa5001e0038d9718a608a46b080e90382010404c8afd16362b040df8149162d070601d80d10e922a1c2548ce10dee1c141f28ac680ff18b419b82de800f001c72e8a9c800f001c03f8a990776008454b407f80fe06e655783bb00422ab203fc1c1146a00ec65c86ff0d6a2c6c118807f15e603a40dc41c1946a0eec0108af101f632e437f86b503730cdc0ae4007837200145958007166206fc59740079506394465c86f7150a1c146bd800701d2155a0dcc1b9153906fe1c08c5709ce223c0388909037a30c440e41b9837228d456341b9896232e437b87050ee21662003c041075a35ec0748229150612c40388435077632e44b080dd094e1be437f8247023e1a0c35a8f2f01760574003805b0662394c0e6827f08322a6454985a71671034e2ae841d07563cc475f86f70dea0d641ab870501a61114162862f0c4e175a0dbcba319a5016602c8204828b1cf48aa4059870632cc7d2814500b21cf405f40e58eea3442022cbed1e321a2c60c86930e661b240228bec80f3086c0318078818b093452e40c18e1e183c52d40bf8baa00842e940638d2607dc345405980b200840ab806305662b6c031c0590042018c002825b059a2042031c0590042096c0df8b0680b3018c5718063006e03041c180bf00b203148738cb122ba2c5a062c1c122aa1cf41538a81049a12d406284bf036d031639e8a81070629e4327885880b302fc06081c100c60e0c06280e503c601648ae8a7c80b3018c0608383017e070406280e503c6079c02c81b883cf457460241e38706080a02cc1c1096a0eb41e186f70d1a0e0c062821715e2016415c8bc680b30e0c072804d06ee0fdc28d8059057e0a6432a860d01a906e606083830591031625a8a5b018a2b02060c063006e02fc0dc80c119d602fc03181e314e22e2c25a885f194612fc67941e3800a02fa060c0c1017e018c01b81b983f206ec43680050bfe2fca060c0bf00c603041a682e0818302fc031800514e22e2c2688bec817f2c14031c1e300c606e4026838305a2354c7e88fa5018202fc0f3814506ee31b470382a4837306e401b8063109e32c411a41b980c6213c01b8cb10371078e031803703c607e40fd86250c5206ec15a804d070612d4136885e856b00145d4420391c2080a136c4c508fe0172101c203233107ee13681fb10dd09b601b806303f206ec0f18235800a21b42ff8bac83f73e942f980cb0c8107e61c780e483c7419443781e3071e3e5c0dc41e380c603947bb81b9837221b20ddc8e11b7631446268ef2837317fc5d940e583f613e47e985591b761f7c6ff40638252018c52780e500c606e45598fd109c23a3c349868d0e521bdc78b83c48373039403182b5116a039656d806380c606ec0dc81e30706335c7e88fa50bee0f9c0fc821514823c74087915519f6118425f80e483f33f4427091550e7a12d45288a5c83c706ec1448062837306ec03181e3148e18a40fc8383075a0ef437e8733046a1cf452681b90a0a3d3a11acabf0bfe25647cb895a83f3001452141e38376018c0fc821503c60eb425a83c30dee1bf43b886c90e6619ec11a8a730e7a29dc120c24d04da40d211ac1d50bfe138c29b41e38706078a0fcc2150376018c0fc838f042a00145368a6f19c2138c6bb86f683f306ec031800503c629b20ddc0630d8207e41c181bb22a907e60028ab683c70eb415b406385de0e3c01b8cb10d7e0bbc1c781e300c60ba458141e385de0e3c01b82e3070608d465881e305e2043c12082f7157e17fc0fc424199620d9409a8fd507f209042ff88a112d210144b6424184822fea17bc38f006e32c41ad8b0305eb17fc271898085e3078c57482450c56221c4888913082610444868455120d08d65c68bf90bfe08d42a7886c85df078c1cc42c9997a13144a741ef821e) (ReplayFast.packedGroup 6 0x5261dd800704c200840a490e70296174c0b94177901a204c294880e82e70eec00382610042058e12d8811018b0eb40208f410189052e130825b0776052c0a6c5d31021052e1318183018905261dd800704c200840a4810d8ba604320a4c2610776008412d838121fa00541bc83770a2e0fdc420853f02920afc33987ea82931fac130823b1012098c3fe413381762aba097cf7122250436130918d040e1fba064c07108420e942b28125021a12fc0648cb4825b15743888eb08207141c4eb40f784be0a84063898881c31be47618bc081b7079459d40c987e61872049c03b21fa439c3794051997e069c0a6801d0749001e0038ac4803f043c7ea4007934609cc02880db000e00ec07b80c91c4231841d680410126007c1e086f51832393c543401f9af634fc1d68c6100e22a0c1e086f518323474070811f1d221084490845307e605dc249801f0b5a0df2049c041075a0f0437a8c1901250326630802f019103de06e8c5304522aec7288bb881b7014400380da81eb00bc56040e19dce2aa206dc03b159a036c07082291ee203d41d68cdf0dea151454c40f5807608a47b880db1d1a1bd460c80f7150d03860708f2f005e2b0a070ce8d0df21a0c020900281b700ec66a8a9c80a301440038a1504e6036c8768a9c81b7036c1dd802115a5036e56680db01c200b42cb83ad12c2336421d8f450dea0aac0e88c1918363472070c0dd01ea0eb40168bbf01c2127c09740f59d1e037434686f701c33b0c5df40db897e00b41d6905d1eb2088c1a28ac681a717fc48c40cf845e18fc0878574816331a405883fa80a309cc0038051019e2854566842101a604b406d8149007a00b4830853a81b7036c56940d381ea2b4a067ca15005a2b3406990e7019e04cc020856f005a0eec7b68f451d36083c0e682470b9a0a02067c3ad097e033c0c1822302062e92067c4bf1a7e00f402083ad005a3db47ac8f451d3610ec1078345067e0d1c54581cd048e02dc6fb81c5019e0952069c0d301c200b4099cf2f155d03860168f2f0309034e06983ad01c1034e25f83ad01a6040e1a28f5881eb43f487580172285036e25f803d045613bc27f853b03ae398c6be827b03ca07c40ba872102f10146028827281933cbc54e4051800e014450a83ad01b6032487380e1805a420c71c40db8192149c0168e8d1c721bec82d40c98ade0eec2e680c881a700b471c86fb04462ad2064c041005a38e47a08e9b0117083c715405180a203240458a25036e00b485b8e728193022c5dd8a2501b603d41c0810f068a0eb406481a1041e040c31b83ad07861bd460c81a1084e034c0998ee106be0d7400c854301c2058c41b4133875a052a081c10f084e3cfc67681ed07020d1480d88f91f9636ec16583e907ce34e42f285130aa9036e1dd85cd01ea034e1d6802d1c72083c0c3408b8116402c31f822f025a0abc69f84ff01a5026e7ef82cb07d20f9c70b90d08117295411783ad07760f0437b86f50d1a30646a480e90116131c21e8a2d10ca2c2432786c316d1022e1dd8cbd068a05fa028cad3142a026c0458051075a0eec06d846d07821bdc34684711a91036e01683ad0f023ff2045c051075a0eec045846d07821bdc34680db16a9022e2138073075a0eec1e186f70d1a334c10790bb055e34fc27f84cd01a6073c42f4051875a0eec028808b08da0f0437b868d20263522045c02d1ffa0f0c07486f70dea1be43468c190d06334c10790bb055e34fc27784ff0082022c6a5896701a6047c05b81cd08aa04cc0b940518372109c03983ad07760f0c37b868d19a6083c85d84ff00a2040c0e7c57f0749040e08181c187d20f9c069409b942a026c1d683c10dee1a345488d4881a737442c9409b877632f401683ad1ffa0f0c06980e90dee171c3468e9d013506e624a8e81084e01cc8a141b7893e12dc5b541a187861bd460c8a971dce2c4a0c3c3c30dea306401680411da638ac7a2417f875a0eec262814b808225f478340d3805a403c7fe83c3194a03a437a820f1832034c277916d09de13fc01680411e8a022c0e6811f1c0236e42fd817e81a7068406940f5893e2c4a069cb891ca22f92064c3c70dee1a346698a24813b02ec54f4007800e2b12014cc190dd602342398247205d001e4d18029000d026e87e84f10032026a048c2cf0c3e03d2014c273012200a404e834d045a349404280e90192397454340c981922a0a04ec2730122027401440c980823a3474d86f704a21c1425483e501a50276629820f1d1a1bdc3b8877b158d00a603880290702463c62b888f09ea139c2cb8099886a01fe06583eb07ae15b2014c07f045a021407480291a4a02747dd8099150613bc20e8fb0813b2ab43a18a9680ff01fc8c790e700522de4017809c80ff00a454e8ac700fe2b4204cca9b1ca22aaa014c03b00e210d43a4834d18a6365c1148af101920e0462b888f09ea139c14a80cb103a0fac32482d31bae0f640ec8941067e0d1c0144091942a026401683ab01222b1a04cc099142a00b40a541858df62d3a0a4c02d013b3cbc5ac40998132052450a802d028e0eac020818515a233644b08f4108761bdc37a824f04a2077c3468c192262022c04e8c54830b15742b7859708ce10d41dd85cd098a07020a4c099029209cc8738ff30dee1dc451e802f030e3d120a4c5270df600b41d58cdd20b6))) (q (ReplayFast.packedGroup 6 0x69422d819d032e01a403680490146303414c804e810f021c2cb8119019a02cc15f82b5056e30e451d89d6856f0ad415b8ad8819b081c2cb80cd04b609443f342bf957e0afc7948abe857f27ac5e780bb005e358c6a591a917bd0ade86a89d2856b2acc0c2cc39156d0466379818503ee051c2cb82b5009a0e0c7e88e3302310ad60bf8231987207b2083c1c51bb9021e15a85af028e08c40618597010e42bc2e480850b2230fc22c8595189a268c05d87bf0f7a197c3dd4087877216bc11881bf02be00bc15b8107010e192c08f8ca8856b0ad40a380c318a62ac456889a3057302ec0ed87b904ee1eaa15bc1f9017600bc0908d78856b165c10181d1806631146ee913b071a33fc7e7827308b631941e98279119a0742159c03d1f2a0dfc78683f32326345a158c38d1ef90ab61bc915f002a3c32155c4e110150a9e08f8f6a852b0dfc68b803d1f2a3c3427683d507f60a8c28f89648513049c144429387163cb211fc0c3047e1f343d6428f957e290c61c8a3e85170e2c86f4289824228c2140c3270d89002e0ea821500160004200400b83aa093410a800a84ff2c7c161852484df357c05d8d1a846f011c4144219947626b20b0d0710a720dd2097c09d1599038e2e58ddd0722080408e83d2813b04bc0b08a1104fe05dc1c28e79050201c42cb828b01ce02741378f730432171474982371bb613cc071426f849a165c03880e715360a242e28a3b0b2e2714327826e813b030c4e0809d11222d72145c4bd1d262a7c1448f7304332ab4126828b1abe1a643b88aa104324212145c9c304320cd4392908485132a6c4cf88b915590a06840817684ff09fc0bb838b1e2a0a02142c2731f3e0f4c466888a85032a7c5518263155109fe508817704fb172c1c583d304e7223c22b8d6084d3172c019820104d230a2137c25b123509b62e58fe684d70e2c10085cb1f8609a6036804b009230aa0b0cc6102c1099e2e28e9e82c304bc0b08172830f061c2464263a0ae1d3212ec55d049a011c3a685a10d3619343708eed091505860b0906904c6262c12e8a1b142e1aac3a78d5e84c7262c12e8fc70b8a04e43268041142e17d4512425d870a33c212cc4c320ee3b9412e8174800b00141d340cd800a033212ac005087d09460028f34849f001463a4235800a2ba2114c00517f9089600289fe843f00145824217800a2f4a106c00517ed081600289fc8407001456541fb800a2f520fcc005165907de0028bb283eb00145da41f1800a2f9a0f6c00515e9079e0028be883cb00145e441e3800a27ea0f0c00513c9077e0028b7e838f00144e641bf800a2ae20b0c161072233c20b0c005056104be0e38aa7038e04bc0df8a1f1616165c0db816115ee075e61c8adc82c31ba46cb8af702c22c320dfc1c7161604bc0eb81c70b2e06fc83d81d99f9e0e347a5883e83af287c0e3c1c71539074632b82da816701c41ee803b1f2a0dfc7868f5507ce02cc1fd8e91116615f42e741cf954630e454f41c599fe115c0e2410d9ea23f447eb84d5021a46620e3cc611429071667f913b071a3e7c41d88390812101c3da8f811085064e7a5820d0a7a0b92097c183038a05da049c04d006601c47e88383012613b40ce8193181604bc1bd41c598c205ca0afc0051355002e200826b0016057c363412d8772128409641c1a27e0e5a0dfc071006601341c3910104dd06e60198d811fce09dc7af41b787ba3e5401d8f0d034345b43004191807646d46b041879dca122a0c2cddd19fe0e3422b8efe83070014580417f800a2b6a0bbc005154905ce0028a1c82c70e3412c416193b614cc5b94139897a10847b5848b02721dbc1fe801f1b3e3812096c41f0259057e35b828a829b0a847c8414b897e399a003c21f11ed001613980070776001402c81c68293016454e4005800e09cc00283bb00421cf4067c04d0706308c8aa40939fa24664276810c800b001404940bf83823bba04dc22f0c7e0d1447c809b019e0fa405f4119821a46647eb8cc6821b0e0c48e8f9d0536147c66340bf868a043c80d8cab10ee255414940939592055c003401b98320a3a003c9a301260eec0038261003602fc00381dd0fde006c6288d3c81272b4400dc27321ce024c003826104e6006c1c0856f02c2412a049c273021a001c1308092821b09cc0df8273003615bc01d838106c213d4273835f00e201fa070c20f04d20214074815c80c7018c671401b803609ca064c5810fe9006e00d89a2818b084c4e3401b95a6001c13083bb0042096c086801b231e020c8c682070fce05241268f0116f62d6c4b580c90d06038200dc10d000e09841dd802104b6006c873814b03ba031408c414b80820eb40a48e988233439c6db84ef09fe001c13083bb0eae1f9c79389871cc605dc0af8373074a1f440c8401b8776001c130810d0042006c8c682070fde001c13083bb0ba5006e87e84f121d6005c00d8a2907d222c46e1410d821a020c086918f000e0984103918d0776008412d87e7058e093408c4149849a2f12086c10d21ce001c1dd802102960314873800704c20eec010825b029904361dd8021000e0984086838102920eec15641498776001c1308021029205cc873814b0ba609840b14173800e05cc8c683bb04c2008412d8207018a1f9a0b9c38121fa0054061837721d60e0470e83bb099e1ed442184131075) (q (ReplayFast.packedGroup 6 0x266c2ae82151aca1c8c60c86ed18e6388c3a084191ca9018e2608fa9227e28540318031056e07aa005c203227e03f410382a70016052c0e58a3b098206045cc81db056a2e4a0e5d13f039631244ef41cba27e274a0a5d13f138e00b40a58ab2830343545cc41259392050c04e89d100560dfc0e5400ba27e081c260800b051e049451d913f040e002c260828f024a10e453290d5056a297a092d13f0982264c4cc824d03aa0afc4ca837f079612ac2ff88eb0f12234c7cb8c59024a0cac0c042bf98722662147c207147e263c8c6828f056b0dfc25588d68017284c0058a3b227e284c0058041040e13041dc843914ca299c299855d09c6297c1bf88d70f0e310c3408771086d002e89f89931336002c4cc42a7800a285415382b5056f28ec5cb42b593ce312450142a79702273c13fc02d0295099e47d8063006207ac13382131ed1099e5ed88c317b907ae4f380791409018e5c78b8100c6273a0e1c62905ea138c7cb898281fb2854101800501f903564fc81eb13e901763b280e701aa323402e4193808e0ee45058193140d03f646280fc8327157469d40fd84ce070c56881930b923ee413f80fd21aa2b2207ec5c91fd23ee44d480fd135e1254327841b04a109fe55f8ab71eba1b7c373868d0d42419c10789a1077200b48508c2e8327165c0c98fb906fe3e547b1889d055a14f47a388470c9e2c420c9c193164209fc55f8ac1054717fc314886d1f2e21ba140c49d1361064e151819304ff09fc57d89b1046e2c4213fc281054d064e13f8ab7157e165c2838193107d09fe1e4827e854713047b1827f05462bec153c8c315f90a8e56882819eba141c36f86e50dce1dc433d868901e214c483f89b284ff165c55f90cb157e17fc255821d0a7a217210ec9710a3a148c2f1916d0546414c8db86da8387165c10e913f071a33fc01b85c91eee032c39d833f0b2e195c0e14267918a099c13f85c91f722aec1408b0b21aa2ea2140c26713b509fe2cb827f1f720dfc7ca8f63113a0ab429e8847108617fc843427f95762c2c13f88c321aa2fb213fc9f3056a2812133c597043a44fc1c68dd319fe00dc2e48f7701961cec32b833f038509461dc8f5d07e24362122c5ff048907ae0f58f52848b239c7a94237883619f2114ceab0502123a10ec1c1071a33fc01b8e3500de30a42e582010abd07ae6618b1c8023157401783b909c6076c2bc80110d45074e02c815e834b278c03c89f8813b2afc4e48c391395026e0168d7880373c64349868b0e66006a002c203034a026c0028435013a07ac7fa81d283df371456c41d3805a2a6c13381d283d726844cf89a50062130c03c8fa91365006e60c83b90e82006c711864d054e26ba0d2c0050406172c1c58a9d0293130c1e9409b800a10d404e81a50292026c54e41d3956601e4560409b8722130c1e985c51ec6026c7e78cff09c2151c2a18f9f00da21dc0e981eb042620040f7824483d7026c56c8adf15c607bc1f884a10442091448541d395661cac56041a5800a165c10180d984020e442e5826d00da0f4c13f84c32051001600280d9034a2afc7948ae0834b03640028435013a0694016814b158906964d08c491349052e8c686968287272403c89d0825b09443c840d9825a080c06c8a9c81fb165c4d7864f094203f2096c005156210d404e812d155607dc4d88b17104a1a2c8b386dd15f637148318b10825b10d404e812d11862ab2096c12d02864354461916715f9050e09689b322ce08842718237135104b6461821e81b3130c61f4005800a2a740cb805881373f6402c4005800a04b404d8a9d006e109c2cb80d903a632c42e683450296165c21380d90cba0352096c005034a10d404e812d043a2aac10e859702ee025601b842700e60e347e78cff021a44ec2e48f4b07a63edc22b88d903fa07ac4a08095014635cc0a1421d832e080a096c12d155604b48aa8aa1155a2a8c10e8228825b45540cb827303ed00160d28435013a0014096809b81360ac40bb412da2aa04b45558aa3155a0ad602382211bd104b68aa82b5162e07dc57d8a9522760d540968b10856b45540cb8272850b0a1457e816916250a164148ac884e709cc110821e800b069421a809d000a05dc2cb838d1f9e33fc086913b1e963e7c5558aa319762aa2002c197046a165c0ab81f7000a07b410e80311b423d72139c21f03da08a62718236834b069454d41d3806e0e3439d41a5837e065e26191648323423c7ae40cd9bba04441c88f151cf2051c78f8cff04e63e7c1e985431ab20d3c3544089825e2854043808901990156017804103a6015208cc0bb02bd03360a3820301860332083c0bb134103361c5888f0076202c0c88f15050902260448086812704843ee4089828e165c1c78f1f111e080c73c8ddd1b0244ec134827302223e7c1e985431ab20c143544087810e01262cb8049011207dc37480b31c2609340498d5f0d3e1b240668f7317c61d7c6878bf2819b3dcc3af8b17077e2bba049cf7313e227dc3af83bf141502260248597009e09841268089016630e413789d68113020c034c25b0ba22042027c6e9158901260a385970dd2024c0248e13049a013c044913b168e04fc12d87da809f3dcc11a81e70ebe0efc11440498b2e051c04980490462024c08340499ee61ba456b8147007201c40bf8ddd1b0202241c68cff1f9e) (ReplayFast.packedGroup 6 0x3460a38075025e10d43239176815f01040a38075025e02bc27181db048902be2ae8749028e01d409783b9156a2dc40d98b24802301bc1a6806f00221ba40bf4011846a02bc10f806f028e01d40978c530e92083c0fb8631037e004420e81f8815f01bc02780af0dd2274a057c06f009e051c03a812f02be2c8421a8c531ac23cec4f0806f1ec613040a38075025e10d40278597036e277c4e384e30c5212ac0578c4d12dd01be0a3800e809f013c130913f00b1013e0a3800f009e44fc0a3800f0066016406882350b5e01d40978ceb1ac244040818201071e0474037888f14d6059c0658c6305a612ac12b4103828e01d409780590b5e00cc06882350b2e055c629820f03ee087c2ae86310aee1c8c36e8f5d03d900a61db8028802701c400940f7870a058206dd0b7136500d601a81ba81af0dfc15640c184c2030206ac39f22e1034e42b8020816f30ec01040b59c820082054d1330041029660e8020814316ec010409b87d22ffa04bc3af1a7501e61aa818d08320972012c4ab01a5003e0028a150406003c012405d966e445c5ee40259f5e165c012829500f2232c562805d1622098c57d40798b2e096c03c8061158901e61c68465158901862cb8faf052a0174030802d00f22c5a030c05d1352098c503405d987226a40168e6c804b3ebc2cb913f004a10d40a8804b005a0184562404b9352274c022cc39136100967d78043008a2b347d784ef1b6e13fc260803d0b2e34fc21082af1ff237441d2802502d2012c2c480d680971634319818705ce1422022cfaf0086165c26085cf07960dfc89f804b005a011409c864d00ba018634b81dd15a1017621085970b9e2e642ff87a3074a156c0ca8b928097276c21089d3135230e412e8a0a808b00b42cb8027008a075c585402797b6075c5e5400f840628540078004803f184c320400f803e10d47d7803d0772165c04b82950136009c27f822b09de17240b88ddf01b60f8c06586251e12360c2ad8c3f07b20d141438341050612540e6814d04be031c1948d5502de03a4701844920221c0c1ce86a506aa003c4fa8c9f1375009e7d78597003e025c021809b007a10d414a82bb004e345c1af84e107c6032c7cf865700960292021cfb7189a3b5a013cfaf003e025c2cb8295086a009c1ad804307920172021c4ab10962184201841110aa02a43db40279f5e007c04b8597052a026c01e843505763b5c0658f9f0cae010c06d80611dc20f244a38345067e0d1c0b2816d1f1205a41528ea3004e02d2030c4ab0b2e028442e88650b3611a2021c597086a032c32b822700c2191c1e4894702ca05ac7c482752372010c3e94061886a089c32384ab00c1026e21a8597071a3f3c67f88cb18461404276801d00fd025e21a8faf0b2e130489f8fe9164205440a5809b012e12ac43085ff15a102be2cb85ff0206087204dc4350772089c13c87a102362a440ba8179023e02dc04d88c113c1012e1dc804a814b03547d58192809720fc4218839108e102c2cd8790803f007c0258acd09fe165c7d78295007a130c65880f7014a02bc1a2810f0db6059c22f8e9e821f0fe41ed8d9f08b903de1ad8cf081cf011c02089a8814b324c32b861b08b9028685980f68097012c566810f1dae345c2618d3f07ce029474f84c3004a165c2e4854b01ce28cc7f280a1028206ac13d80ae828309e4057410f9dae00f42618d3f07ce02940b48e9f04ee09e40d78d8d20aa0282052c345200a1e940528cca814336341488f8907e9007e7f48f6306fe02841ad8acd1c0a04e400f86111a4d02867b1837f16423fa4260803d0b2e3b5c2a58acd1a7e04e421080a104b2043c22d814102d306b46cc81b0828309dc13c81af05220a640a086ca814305f40128d3f02720f9c21090e50749012e7d7803d0b2e070489f838d1f9e232c611804b007e13840f9806d22b606040d4907d0142091c0c28b1302d22c5a0c2cad11a9a2b220c0c20f050a2b420b4c16915f905467d782b2829704dc216822881fb13241e64005800a2a72006c5cf1f71002e5ef8f5d1799001610180050772002c50a814b01fa09340a88ab1042606040c2841b092e375424e868b0d2230646398709186e0034704855b13660a2c2e283e31b9243da0c2c15104310606109824d077212744ee41518b2e07047e78dd309c21cac0a88dd50d1630643a68afc81fb03f4562414b840628541dc814b049a06040c2821318920a020c2c27f138d027613f809c8303165c0e081811baa31243458c190e9a2bea0c0c185157d052e002820301fa002c5cb814b040e06041bf8ab313a62e640ed87ea830306045c9849707720fc40e58f5d1b8a27aa0e5c41b21b506064f48bcd170643545ef414b972e165c0e0838d1f9e33fc01b81990bee1814255814b0c9e2e4c20d82511731052e5e6895717bd018e103918d0fd5002e10180fd000a130489f800b1f52018c0a581810062069451d911f17350696018838b0772072c1268dd50d261a2c3998c19186e1d3401f81a506f214142cf855d1365072e018911f13d906062608fa9227e0ee40a18181049a412424e4181a27e13047d48143005a2e142ae86290f9a33020a1c9c90286274401582ab0e55052e03184c11f5244fc51e814b030222e452d418189823ea41c5806305fe12ac1e5879712a6184c3d386410be60d720a5c3b91326)))) (q (q (ReplayFast.packedGroup 6 0xe2c6f9407d801e05dc00183b9017604b203bc25b0f5d01b6007806d1539001603a8005005a000c0078faf16ae39b4562406d80060ee405d8a390f2209345cb402f899212e441d4003805e000c4d1402f806602ec017802d0006003c6f086810d1a030c101802d077201dc0aa80ae80cf431c7068b128007014c001859704063fac0f98faf1f9e0e34280806d11be039456840038406019c03e89a301c6003c01780330b2e33fc1c6809502ae0f8c5d6870d00062efc597842d00e60ac426b83a481c7003c2cb8bb9012b08046a9826a80fb165c101807d01b2268a03ecad100cf01f403380952186268a05fc37f06ba0d84731844b002e0e9204ac07d00ce00bc01980950562424c4e3803100ee06444eb409580fa019c4d18527005e003c2cb809501dd028e2ff88d080fb019c03e859702ae057a03ec5270066003c03e80c302320e4c3da407d805e095403e81ed005e00cc7ae86df0d1a39dc0c1407d805e09542938597037e028c6598f4b03da00bc00785071eba1b7c372868d0cf601f411785311201028e0df802f04aa028c0f6802f001e3d7436f868d00fa08bc31f8fdf06b602fa03ec235049e01f2051c1ed006631fc0fc40678a4e00bc019800f01c6019c09d837f018603dc29385ff01f61eea033c0e3005e003c2cb8067138e230c4f040678a4e00dc7e78cff071a38d489d90cf1ad23e7c26c80671f0203940fe875d014503961c685270fd63b1c0ec4067871a33fc01b852700ce01b400e8ea11116112c1d240e38a4e00bc071915501ca00ba07fc37f1e1a06841b040fb989a3edc1ae40f7820e230c06d40ef871a149c2cb81d9038a141c69487ca81cb09cc0df40e3844a230c0e3402f942a365c0174033801e2a72017ca150066014c0078203018600bc85b80e301de10d43748597036e2b0458b90d515f9038e0448bba805f00cc07180e5118a003c02980c318a608b4374802f156a0ae45d0402f805e2ac2072c03301c602ec007805301861ba404480e501df0e2c3da40e58b2e06dc5dc8b730a662ea2071cc53045a00cc007812f15421574629820f1ac203a401d86e90c62038c2e5838b1016223c1e984e107c6125484440e3886a003c2cb81b701c62aac2998b5281c7003c5a7402f8c6203ec256802f1bc21a043828b290e621122068cd571a2d02be3dc87b507921eda03cc0ef024235440f4406f8c620e3c78f8b6106bd00ce03c803280cb3ebc0a88294806700cc1018065134500960dc802480cb10d4007859700222852019c00f142a02240c189ad0b2e0042012c39104d100460dc85af04d6058a007c147004a0044041800e8023165c03280250406051c002825b00de014c0198435002245bc01d81b7040e35040578adf0836125c5448ad902563c8a057c24d023501be01280af010601ba057c0af1345032e0b58946815f00940a380050406004401984350b2e36046ee8dd31f9e33fc1c685870b06162c0658eff234a05ac32b894680f31ba450a4065828e0194374800e80cb00940a38d970009013e29687ea8067051c0978075001d0096019814700de01d4097843504060094008803b009e01941c5880b111e13d41f583d501ee26cc5898ae31abe1a6c3708dc515f90196629820f136603fc571404f806601bc101834d15e200ec6a08d61028e01d409784350dd2013c1c5880b111e3e846e680cb02d6191c169862d124e24bc16c893a809f01bc1018033028e01d40978435004a00442cb81b713662ebc11b8b128067051c0378075025e080c008803b069a358462980e9041e00cc1c5880b111e13841f1855d009d00ce101806f18a6083c6b080e9007635041a6814700ea04bc2ae8435004a00442cb81b70066019403c86d5015e21a45d640af82062b5a03ccaed020603946af4065a022043c4f18e4b13d500ce2cb820300de051c03a812f086a06dc629820f1ac203a401d8d41069a157401280110dd200cc03286d5015e2eb2032caed095641fc393870907ca2a4a019c9df2022392c4d4402580de00cc012820301c644040a38075025e04c401f8079092e2b8c1268065152d01e60088b128067080c0378d81041e377407480330346051c03a812f002215747e78cff09c20f8c027c04f1ade01e4385404f95da18c42bc87270e1212ac224402580de080c6c08ddd19d6009410185971f9e0e3471a819d023a173c1e940258dd2058a008c1470b2e013c0378075025e004410184c11ec62c847f480830a9a1714068824d04b6009408dd18d0fcd00962e285970076314c2c3825b13be0d947db802481a3013c037801104063d8c7f48b210b8a274c0418ab315c20dfc86a8ad880f31ca483f401180de013c00880d11ec601e41c58c53041e278407fc869162d01e60a3806f00ea04bc7b1804f01fe13041c5834d18a60dfc107810f10d201e457d410f849a043c4f88d4d13dd043e68887230dba043c20e89bb1eba26fa087cfc113510346008806f009e034411a810b010a083c0af8d5f0d321a7c3b886c90e66090410f40d180de051c03a812f01a2357c34c87711a22087a068c04f02bd0046008820307163d8a008c06f002213041a680d0820701041dc855d0c6215dc39186dd15b206cc7ae8b3481ff130409b842d01fe3cfc89a40d1828e01d409784350c8e165c01d81b7057603445788baf095618b44b985071785) (q (ReplayFast.packedGroup 6 0x4d2017c02f0315006e264916480232b14019801b00a6060c00180111b5229da029c01b0066000c029821f002236a45404053803600cc029820280b700cc0b9405380a600463748da90021014e0018da9012a3f3c1c68a7f079e233431485ff12be1e6430987a68037006c5dd801b043e006c02980db01861ba4629822d13662bc46b080e901ea1ed46a5838b0d0a004c35987bd02ba0b7417587b30f620a340484053803600cc512401b840600cc00d85c300a6030c4d680bb0f71014e019801b0b86014c374803b01860204622818f045a004c02d8061136101964d48d85135d018631485ff114626140838c4d0385016e05d86290f79014e019898b018602ec25680ae8037014c02580710dd200ec0408c45045a045c61a801b1e0a223c1c590ce80a7000c025803b010203a458a8e0d1369012e0018a26806700cc57180330406012c029805b1b52000c5fa913b1c4a301a02dc26d019d014e019805b00a626ca02dc04b00b6080c01980610b8601944fc8e251f8e2822032c02d1bc219fc0328067a0c62eba032c02d1bc219fc36e80bb214e2fc45a48dcb1dd601cc2b483ed01363e0c764806680c3000c5068bf5017600b48538de12352301a02dc04b040600cc1bf80c301b644e40018a0d005a12e4853888d097a301a025c0330406016c0258da9000630241c68f7880b7080c0258da90129012e0198b0d006628e44d94049809238946008a39141101265f689f9053a2fc2019c20300620124019804b00a6268a025c99d0f02012a02aca391379014e075804b805a42aa022c3910b7d00ce1018033008a01266d48ac4808b00cc03982031f9e33fc2fb804509da0264024404584060114024c00315ca2c3c06c810d22762bfc7128b14808b080c7e784e1000610d425680f91c6a02545c382210c5244aa019c0311346080c51c802d01762b348538ca704462b1c0178ace8063000c56a402f80e604246818d14804f28e44d7401ba2da386a007c133136900361c1804d06ee3e941ea8cfa8017000c0fa4005904a346407840038066002c1018003000a36047e7838d0b0e0f3a002c00b00763e9c00280488007080c00585970062009c0058003019a2b3400580710076006c7e78cff071a36041078ddd01d2000c0668ad3095a17dc1f583d907c613840078841005e3ed43e2886b0d320b041d14005800a000c2cb89b1187200344d44031800a268a00dc00b0b2e012400d8027810e33fc7e785f700e245b403f401b809233fc1f1800b1b02083c6ee8003019a002c01d800307722b8c56e855d095a009c03c8ad7020a2a22006c0b3036d002e50a800d00160a4c034805b15920034005800f0006006c14980050b2e2b14126810d06fe36dc1498f9500a63ee41e68479074a096c06280c8803700340058003001e165c14980450062006c03a403185260e5c0618030808b165c005800d0526011446583970096015402dcc3915a1015612683b9156e2bec57c82130d29012e0058597008a0e5c001806e808b165c00780030016003414980c30062011402d84a3024e3b6c02a86990d3a01b434686b302b6375404e84ff1a7e0abc6738e2515cd0116002800313d238944f1403186fe3ee41e680d7099202fc27d84e90afa313c68f83a505360a7c6a1814f06a21d6a00dca5318722962006ca15001601a40068fcf09c21cac569400d80160014001801b001a2854018804b0b2e0dfc78a806504cd00c67d7838b02863c5401881ea801b01a4005800513160014001859700c2011400689a880c300140018faf034a050a00dc003001e01a4005800500fa01dc50a8061024a099c018801a80ef001403b898a80fb000c0078069001600147d7807d142a050c01881eb0037006c06d823e80fb002c1c5800f086a03f203bc00500aa26ba037cadf1c4a2b62034c0031589012600280031349002e001800f0b2e002c126804900ee01a40ab806e80d3165c03440778b2e374c034c0c3023201da024c0030016165c126804900d101be11881f68093000c002800b02be09340078597071e307c024406d800a27cc61c8a0280b700145038c3913e9015607c84ad024e3b6c38680550d3a1acc0ac40558772049c1058eda80a7096c3ab404984b61f3420640278aba01ba002c005004e04bc21a82030006003c2cb8089007601240298fa71476015454d4053800a009c09784350406000c007859700a63ebc02ac065039e2aaa029c049004e003c54d8055117242da024c00f00062d44013c203004e016c8b78049004e016c04180030406009c02d916f000a165c036805317b62e0486a81b71795016e0138203000a01f41378d5f0d361a0c6f0802b1f4e288a013c2030112016c7d78027009309bc56840279f5e0124001859700a6019401340538176014c00780e280b7022401d80bb0406001403680e504de357c02a86990d361a7455f87710d061acc405805b09c22dcc0708def16f1039605d80530006003c5cb80e3895a030c0574089800a285203ec00500eb000c527406d886a0222005c00302fd001603e800500fa01b401680bb1bc2429c33f83b90f2209340298003001e038c03a800b06fe36dc072400b8dba000c00590631725039602982071e2a3d9c3f54075801e000c07186dd00ea039478a906306fe2e4a072c0030b2e0a54005407580ea000c007823e81c7) (ReplayFast.packedGroup 6 0x125c01e8d171e1a13841f1849b08821c2c38187011832023413286770bfe296201dc43514ca0bfc2ff801f040e012c46e8f9711b5007e0218d1706ce257c280801e805f0854176400b82e6063c51081730056002c52a81730002130c000802714a60c44507400b800200bc01d837f008a002c026cfb7189a3af2022c00109860dfc0228207014e128446b404b83ba10e2022c37f007a345c2768f0d013612843cb403b8002265c2618027131a00ec18889948077130c4c9899906fe052425085ff006e263c10384e303aa23ac46688e8806f0dfc01e8d17008613b4786879d013500be1c68cff1eee33c453985ff001a29b47cf894c805700ac10185c31b5244e456789a3005e2b22015c1730b8600ac0c782a314b100ce1048d308057000401582030b8636a47c69139135a2bdc584802f8082371436f86e70d1a1a243508cd31992022c6de40239b8a1b7c373868d0d121a84011402b800205cc7c68a1e804f01cc0268e8080472134669401d90c63e5c430401b8b862c8200ac1d30001003e0168ce303ba06d2006c03701fe4302000c0011539001e0508563016e0c342c64001806200340038563004202840008071074a00ec8b780151ac2003c08b801104723c1478680491d2d00562b18071074a0284210801117b23c12008c3d70021003e2b18071074a113c0544001800e003400a81150cb2006c000800f0186062400e802301510076050856300220f54055886a801f00842b1800f071a1de4435401b831e0082000c00d027e005432c8115000e158c00e80c300361ddc43c83a5017600ac20c89ad000226ba00ec0210142158c356800f1b5200dc7e7838d119633fc2f08d7100120f5c62f8e95074a3a5c11d82d5003a07fc18740238ea2158c1d284790f9d006e0908127051201545a14015800e00840508fc7000e009c006801b018600840508563027e00cc0898023069e02a47dc8c91074a113421280150b19009e01080a10ac60a2c3a58fa8804702842b18189008a18cc0118017004e012405b8365005e11540a940499ae2002474a402780420dfc78684550169008e2b183a5089a009c2118451004501162b180a10b1a13a427d8d1f08c60d6c0524033801a04fc00380210142158c31f82930b1a3ee46b8800906661d4c795402f8142317c1388e2e804f02842b183a5089a0354228905f0169006e003856300420284006838d19fe02d44598457089604fc00d4015802a35c200dc3a50ef2322c3c140158cb6035414f8c78801b003401840119e1204041f54001824e12b4386846b002239dc357800102b23d22008c3b701423064375808f08ee091c3268e2e801f3f3c67f84fb07d50036003856300e60e942138ded000e13240544007800e00c2005cf4714e5001e0038203001a003c005804b0186268c05d80af095a2b32005c071084212f4005400f8022080c006800f002a006c5678fbd0d361b84012cdc51591006e03289ac802b0044101800d001e030c01d807106fe0f7478685f707d60f5c1ea83a506ea16941e58495134602ec05740118406003400780c322a604fc0088025017612e40574011807601c4028837f07ba3c3462684b91e2626bc4d88823024e028a007c389003500365698007001a28547ba8acc801b080c0068007001e285410d82111345003e1308fcf19fe0e341f38d03005e33fc25e838d1166340c00a8fcf0bee181466385a9027a1d12006c203001e2894589800d00922c348ca8cfe801b003c5898203000e00347128afc801b0dfc00680c301b61ed2007c203000e0984008800f031e0114672803303163614013403381ce286c57c89a901f202ec6fc400f9f9e33fc2fb83eb07aa430400740118406001c0298011001d009601289ae80230dfc0199129027e024c50780111339014e1018007001a014c564818b0436366c543405399fe01cc026c4271a0100361c68cff07ce3f3c2fb803704c20514860804d19ae0fec636806b001a32740cf819d02a60bcc060833b0f15012e1309175071a38d41198e56809301140248a24808b0dfc07e400b9a0641446828f05071617c40388e910ad230c4210800b0c8500ce7dc85a501ad00be01786531aae05ea017c4bd084233f47b540259c4a26a200ac4bd0089004610d8210801f2b3c7128ac8800f001c562400b82223dcc7058462800f00440018007002a009400584bd001e030c25c87b6804b000c89d81f4802b00540038011000600940619153027e000c6b080e9006638340178121169500ce00189b4804b1ba40fa802503a1005600380330095001e1018da900220054003402f81761ea200ac0c30b860f447e386e904fa00ec6b091391962388422b813f1e0a04d41fc83331c92220443e840310fd001e0038da900b5001e0198a25006605cc019802b018600442e18007002a0dfc459813f051221ea00ac0330186004400a8a1a805702ec4c540158b86014c0c584bd20c619fc4c580bb1a4200ac5118cb1097217fc44f40078b8600bc0038a1b01ba017c0398427074a15ac2e1837f0796208c7868ebd002a00f409a837722c202c202fc37f1165001e03984270b86014c0c58047074a15ac25e8d0320c6341433f86431a4e3e5c69f8365048600ac02f8a2f000e263a029c18b071622ca017c02f143603740398427074a15a41bf809b1f963c341ae863d007a))) (q (ReplayFast.packedGroup 6 0x2e2b180a10042130c26083a506fe0e2c02480b7002a004400540158fc60c1c007400b8026008426080a106fe158c1c58049016e002c1c684c306ca001400c80d3039240348cf8c9701bd004e01080a109820dfc2b1838b009202dc1c684c31bca00cc1178e95001f027c8064009800602a4004800301421d92004c0030ac6008405080010982163487b8fb91ae20024689400d9f5a03b2005c2fd0d9a034a002ce9507c20a8414c800a80072b4c001800104060014006801b025100360068003000a0004101834d18c235840c780131c6a003c7828c57114a04a413085c307a200047db80e9092a05ac1e480150386251c57080330cb500567db83e3157e2ad431884490e161c044a28dbe801f3584630834d031e004c71a8071189a04a42e1803307a2344c065400d800a000400184d30002000c1018005001a2b347c6823c801b00040858085045a2b12005c0c702dd00161018003000200e41198cd50c8e063c0218005158e18c48b58ad0800b191c5758bb90bfe00a2001c0010006080c260800b22d20014007800d002a00b400e802317e62d3460283b301e6107400f91168047008c00e800d002a00b40208203000600042609169000a003c00581dd19921a04343867f0d1a1c0460c80250e7230841cf85ff057a19345dd84ab1b4e099433a40259682445c5f64023803a003400a802d0406000c00084c122d20014007800b00362f4459b8bdd00ba0ecc079841d003f1a2c34786910dba1a0c38484ab1a56110a00ec015001a080c0018001098245a4002800f00362c5c0208ae303ba3324033867e802b080c0018001098245a40028a24801f000c101800106fe3d8a006c0030406000489f84c122d226cc002c0010006080c005801b001a007c00a802d001e0094002400f8006080c000800d003e005400d84c1001e17fc00e8b96802b080c001800d000244fc00a84c10036002c00f8023004e276a014c62b10e5009e10d80570c5212ac03d86930d221ca43848d5a804727ac4dc89e313ce17fc8d8841d06aa0ecc31484ab0e161c0c33c870118321b742ad86711dd63ad432683ed0a0a124476285b6803f296400182030002130400685ff14aa007631484ab0039005600680010006080c005801b09820dfc0268015003e008c007802599c61a443848b0b23622cba011c02d0046001659a800517b5008e2ff878512a1007e00a80030002080c006801b227e2694000913f00160dfc26083cb009a007c2ff89b0803f086c4d686290956015c4bd88bf1e76243a00ac0030406003400084c106fe013451185ff12a212ac50f400d8002000c101801b098210840068a15002a2b14671800f0d161ce457d4015800244fc4d1400d8406459c000400b898201cc09b842d1d5630c419c90cd001a006407f80ac800b03cc31484ab1431000e569802b0016001400f8527002a008c02080031f5e2b7c671868f0d063c6c5ba4003800607c40fd83b30436338c653849d0d261a2c05e80b90496092439486dd052e3ad438d819a804700040c78026802b007c002800b005600540118ce30d161b7401240238a4e008c7d78ab3104a1a2c36e81ee80470edc01181e4802b007c0c7802b0029007e005802b003e2b7c01d802b003e000401389dd001600ac002801f15be086c000803f008600dc5df402780b2081200fc0050016007c0138ce3001e1a2c36e8dc51759009e568802b0016001400f8027076e0004014802f007e275c02383f106d2231c36f402f843600bc4eb83f1008e00f424b841b076e351c04b86df0dc61b9c2ad868d0e261a8403d8473011a015c326824700e636cc2db83a509b610bc218835301a20f2442a402f843600d401b40298056002c002801f004e0004017803f0052273c4f990b51ba900a6000800d005200fe0cb8e34805f007c015800b000a009c10d8043005e276c01bc03d1f9e0e340cc87fd108620fc0ce804e805f00040cb800d0053275c18889b6804f000402c815f19c6003c345903f03cd007e0158ac4801b130c0134005801600ac000800d000a007c02881bd1aba138401481fb040a083410d8ce30d261ca46ba4029837a357427089090702069c7e98cbf007e0fb428a8051003e000400683b7005e086c0148ce3093a1a2c12386eb0b6e193471f8cbd0d6100a60f181c70836125c0148dd4805f078410b81df0836125c412802980521a2a002c02b001600bc0008005006e00ee0078b10806f00344d74005800200344f48bdf03f600141bf8b8300863d1a017c00100560034005803b006e0114017800f15a100be10d804b134237544d88c15005d012e1bf803d1a2e3c3427083e30935011601d804d06fe00ac022403780760004015800b009600dc671868b18323b9c0078bb90986009c597403780960134000800d13be1284000800d0bfe00dc103805311f61fc2029c4c3055223aa01bc00113b6130c01b404b809a0dfc022cf4715c100ee015800b000200340bf815f001e07da006c0591fb20032005c173031e002a00fc51501ad002e52b8a590056002c01d8045142e3b3400f804b142600bc6128f1a809726544c78d47193200ba00fc00b092e10d40b980430c5217fc091801e808b00ec005817319fe0f8c58e87070dde33fc1f18a59082a294a01dc00b086a05cc015837f001a262c020803b00c618a420d83b706fe) (q (ReplayFast.packedGroup 2 0x2a400180a50006008400080090016005c7d384c1098602842b1837f00920d942f9800d000e0012006c253001d001600080030ac6028401080090986130400580171f4e0dfc1c68013001a01241b2800522da4032005c0a5004202842608563074a0354261837f071601240058007013e4034290829f1d29) (ReplayFast.packedGroup 0 0x310006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22842 : (runProg 6 (evenMask 217) (s22842,get4 s22842 0) p22842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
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
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h56 h71 h72 h74 h85 h98 h102 h103 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have u7 := (R (R (R (R (R Z7040 u10 10) u21 21) u71 71) u74 74) u85 85)
  have u64 := (R (R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85) u128 128)
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s22842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4805 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1034,Z6869,Z1034,Z1034⟩,⟨(R u44 Z2224 44),Z7834,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u44 Z3072 44)⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4934,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1250 u72 72),Z7034,(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2418,Z3352⟩,⟨⟨Z700,(R Z5468 u36 36),Z700,Z700⟩,⟨Z1538,(R (R Z7266 u10 10) u74 74),Z1538,Z1538⟩,(R u98 Z2587 98),Z3727⟩,⟨⟨Z883,(R Z5857 u56 56),Z883,Z883⟩,⟨(R u98 Z1847 98),Z7506,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2783,Z4210⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4838 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,(R (R Z6912 u10 10) u74 74),Z1114,Z1114⟩,(R u101 Z2304 101),(R u121 Z3150 121)⟩,⟨⟨(R u27 Z531 27),(R Z5051 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1388 91),(R (R Z7191 u10 10) u74 74),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u64 (R u44 Z2441 44) 64),Z3390⟩,⟨⟨(R u7 Z726 7),Z5596,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u91 Z1586 91),Z7301,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2644 u123 123),Z3799⟩,⟨⟨Z925,(R (R Z6750 u10 10) u74 74),Z925,Z925⟩,⟨(R u101 Z1902 101),(R (R Z7584 u21 21) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R Z2830 u56 56),Z4670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1145 u85 85),Z6948,(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R Z2350 u38 38),(R Z3205 u128 128)⟩,⟨⟨Z608,Z5176,Z608,Z608⟩,⟨(R u91 Z1429 91),(R (R Z7212 u10 10) u74 74),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2470,Z3540⟩,⟨⟨(R Z774 u71 71),Z5736,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1643,Z7367,Z1643,Z1643⟩,Z2682,Z3866⟩,⟨⟨(R u91 Z971 91),Z6781,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7625 u21 21) u85 85),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,Z2892,(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,(R (R Z4886 u8 8) u72 72),Z182,Z182⟩,⟨Z1201,Z6976,Z1201,Z1201⟩,(R Z2379 u102 102),(R u64 Z3268 64)⟩,⟨⟨Z666,Z5383,Z666,Z666⟩,⟨Z1506,(R (R Z7234 u10 10) u74 74),Z1506,Z1506⟩,Z2541,Z3645⟩,⟨⟨Z809,Z5789,Z809,Z809⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z7438,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R u37 Z2708 37),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z1011,(R (R Z6815 u21 21) u85 85),Z1011,Z1011⟩,⟨(R Z2112 u97 97),Z7682,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2940 121),(R (R Z4776 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1039,Z6875,Z1039,Z1039⟩,⟨(R u44 Z2230 44),Z7849,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z4963,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z7176 u10 10) u74 74),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,Z2427,Z3359⟩,⟨⟨Z707,Z5478,Z707,Z707⟩,⟨Z1542,(R (R Z7278 u10 10) u74 74),Z1542,Z1542⟩,Z2604,Z3746⟩,⟨⟨Z898,(R Z5871 u56 56),Z898,Z898⟩,⟨Z1854,Z7516,Z1854,Z1854⟩,Z2794,Z4286⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4847 u8 8) u72 72),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1133,Z6917,Z1133,Z1133⟩,(R u101 Z2313 101),(R u64 Z3172 64)⟩,⟨⟨(R u91 Z548 91),Z5085,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1401 27),(R (R Z7197 u10 10) u74 74),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u44 Z2446 44),Z3446⟩,⟨⟨(R u7 Z735 7),Z5636,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u91 Z1596 91),(R (R Z7320 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2649,Z3816⟩,⟨⟨Z930,(R (R Z6755 u10 10) u74 74),Z930,Z930⟩,⟨(R u37 Z1960 37),(R (R Z7599 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2837,(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4868 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u7 Z1154 7),Z6954,(R u7 Z1154 7),(R u7 Z1154 7)⟩,(R Z2355 u38 38),Z3209⟩,⟨⟨(R Z616 u108 108),Z5184,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1477,(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),Z1477,Z1477⟩,(R (R Z2484 u108 108) u128 128),Z3550⟩,⟨⟨Z778,(R Z5761 u36 36),Z778,Z778⟩,⟨Z1653,Z7389,Z1653,Z1653⟩,Z2688,Z3884⟩,⟨⟨(R u91 Z980 91),Z6794,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2054,Z7652,Z2054,Z2054⟩,Z2901,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4891 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1212,Z6986,Z1212,Z1212⟩,Z2388,(R u64 Z3276 64)⟩,⟨⟨Z671,Z5397,Z671,Z671⟩,⟨Z1511,(R (R Z7240 u10 10) u74 74),Z1511,Z1511⟩,(R u98 Z2573 98),Z3661⟩,⟨⟨Z816,(R Z5811 u56 56),Z816,Z816⟩,⟨(R Z1787 u36 36),Z7477,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u101 Z2738 101),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z1019,Z6824,Z1019,Z1019⟩,⟨(R u98 Z2160 98),Z7772,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2973 121),(R (R Z4788 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1106,(R (R Z6902 u10 10) u74 74),Z1106,Z1106⟩,(R u44 Z2239 44),(R u121 Z3132 121)⟩,⟨⟨(R u7 (R Z326 u5 5) 7),(R Z5020 u36 36),(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z7182 u10 10) u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R Z2433 u103 103),Z3376⟩,⟨⟨Z717,(R Z5503 u56 56),Z717,Z717⟩,⟨Z1550,(R (R Z7283 u10 10) u74 74),Z1550,Z1550⟩,Z2621,Z3752⟩,⟨⟨Z910,(R (R Z6718 u21 21) u85 85),Z910,Z910⟩,⟨Z1863,(R (R Z7567 u21 21) u85 85),Z1863,Z1863⟩,(R Z2803 u102 102),Z4542⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4856 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1137,Z6927,Z1137,Z1137⟩,(R u101 Z2322 101),Z3178⟩,⟨⟨(R u91 Z557 91),Z5115,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2450,Z3470⟩,⟨⟨Z747,Z5691,Z747,Z747⟩,⟨Z1606,(R (R Z7330 u21 21) u85 85),Z1606,Z1606⟩,(R (R Z2668 u36 36) u56 56),Z3823⟩,⟨⟨Z934,(R (R Z6760 u10 10) u74 74),Z934,Z934⟩,⟨(R u37 Z1970 37),(R (R Z7607 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2853 u103 103),(R (R Z4738 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4873 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u7 Z1168 7),(R (R Z6960 u21 21) u85 85),(R u7 Z1168 7),(R u7 Z1168 7)⟩,Z2361,(R Z3237 u59 59)⟩,⟨⟨(R Z640 u5 5),Z5295,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1496 u89 89),(R (R (R (R Z7223 u10 10) u21 21) u74 74) u85 85),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u57 Z2490 57),Z3577⟩,⟨⟨Z784,(R Z5771 u36 36),Z784,Z784⟩,⟨(R Z1657 u128 128),(R (R Z7411 u21 21) u85 85),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2695,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z999,Z6803,Z999,Z999⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z7657,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,Z2908,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1229,Z7006,Z1229,Z1229⟩,Z2401,(R u64 (R Z3285 u56 56) 64)⟩,⟨⟨Z679,(R Z5404 u56 56),Z679,Z679⟩,⟨Z1518,(R (R Z7245 u10 10) u74 74),Z1518,Z1518⟩,(R u98 Z2579 98),Z3668⟩,⟨⟨(R Z825 u72 72),Z5844,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1800,(R (R Z7492 u21 21) u85 85),Z1800,Z1800⟩,Z2771,Z4078⟩,⟨⟨Z1026,Z6835,Z1026,Z1026⟩,⟨(R u44 Z2175 44),Z7788,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2977 121),(R (R Z4796 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4827 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,(R (R Z6906 u10 10) u74 74),Z1110,Z1110⟩,Z2276,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z450 65),Z5029,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1379 91),(R (R Z7186 u10 10) u74 74),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2437,Z3384⟩,⟨⟨Z721,Z5569,Z721,Z721⟩,⟨(R u27 Z1572 27),(R (R Z7288 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2632,Z3763⟩,⟨⟨Z918,Z6727,Z918,Z918⟩,⟨(R u37 Z1883 37),(R (R Z7574 u21 21) u85 85),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2819,(R Z4578 u36 36)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,Z6940,Z1141,Z1141⟩,Z2341,Z3201⟩,⟨⟨(R u44 Z574 44),Z5145,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1425 91),(R (R Z7207 u10 10) u74 74),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u64 (R u44 Z2454 44) 64),Z3496⟩,⟨⟨Z757,(R Z5714 u36 36),Z757,Z757⟩,⟨(R u64 Z1624 64),Z7347,(R u64 Z1624 64),(R u64 Z1624 64)⟩,Z2674,Z3837⟩,⟨⟨(R u27 Z945 27),Z6767,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u7 Z1974 7) 37),(R (R Z7619 u21 21) u85 85),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,Z2886,(R (R (R Z4747 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4882 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1195 u71 71) u85 85),(R (R Z6967 u21 21) u85 85),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,Z2371,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z654,(R (R Z5378 u36 36) u56 56),Z654,Z654⟩,⟨Z1501,(R (R Z7229 u10 10) u74 74),Z1501,Z1501⟩,(R u121 Z2523 121),Z3613⟩,⟨⟨(R Z799 u8 8),(R (R Z5783 u36 36) u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7420 u21 21) u85 85),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2699,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z1004,(R (R Z6810 u21 21) u85 85),Z1004,Z1004⟩,⟨(R u121 Z2100 121),Z7673,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2931 121),(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4904,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1242,Z7028,Z1242,Z1242⟩,Z2409,Z3317⟩,⟨⟨Z686,Z5441,Z686,Z686⟩,⟨Z1530,(R (R Z7260 u10 10) u74 74),Z1530,Z1530⟩,(R u98 Z2583 98),Z3691⟩,⟨⟨(R Z829 u72 72),(R Z5849 u56 56),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7498 u21 21) u85 85),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R Z2778 u38 38),(R Z4150 u36 36)⟩,⟨⟨Z1030,Z6853,Z1030,Z1030⟩,⟨(R (R Z2217 u108 108) u123 123),Z7804,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2981 121),(R (R Z4801 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4806 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1035,Z6870,Z1035,Z1035⟩,⟨(R u44 Z2226 44),Z7835,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3093⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4957,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1251 u72 72),(R (R Z7173 u10 10) u74 74),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2420,Z3353⟩,⟨⟨Z701,(R (R Z5469 u36 36) u56 56),Z701,Z701⟩,⟨Z1539,(R (R Z7268 u10 10) u74 74),Z1539,Z1539⟩,Z2589,Z3742⟩,⟨⟨Z888,(R Z5858 u56 56),Z888,Z888⟩,⟨(R u98 Z1848 98),Z7507,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2786,(R Z4214 u36 36)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4840 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1115,(R (R Z6913 u10 10) u74 74),Z1115,Z1115⟩,(R u101 Z2307 101),Z3155⟩,⟨⟨(R u91 Z541 91),(R Z5052 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1390 91),(R (R Z7193 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u44 Z2442 44),Z3405⟩,⟨⟨(R u7 Z729 7),Z5601,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R u91 Z1590 91),Z7303,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2645 u123 123),Z3810⟩,⟨⟨Z926,(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),Z926,Z926⟩,⟨(R u101 Z1903 101),(R (R Z7585 u21 21) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R Z2831 u56 56),(R Z4710 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1146 u85 85),Z6950,(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R Z2351 u38 38),(R Z3206 u128 128)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5177,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1430 91),(R (R Z7213 u10 10) u74 74),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2476,Z3542⟩,⟨⟨(R Z775 u71 71),Z5737,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1644,Z7383,Z1644,Z1644⟩,Z2684,Z3868⟩,⟨⟨(R u91 Z973 91),Z6782,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7627 u21 21) u85 85),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z2895,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R (R Z4887 u8 8) u72 72),Z187,Z187⟩,⟨Z1202,Z6977,Z1202,Z1202⟩,(R Z2380 u102 102),(R u64 Z3270 64)⟩,⟨⟨Z668,Z5387,Z668,Z668⟩,⟨Z1507,(R (R Z7235 u10 10) u74 74),Z1507,Z1507⟩,Z2554,Z3647⟩,⟨⟨Z810,(R Z5792 u56 56),Z810,Z810⟩,⟨(R u98 (R Z1762 u97 97) 98),Z7440,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u101 Z2729 101),(R (R Z4030 u8 8) u72 72)⟩,⟨⟨Z1013,Z6820,Z1013,Z1013⟩,⟨Z2117,Z7701,Z2117,Z2117⟩,(R u121 Z2942 121),(R (R Z4777 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4819 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1040,Z6878,Z1040,Z1040⟩,(R u44 Z2233 44),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R Z5013 u36 36),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨Z1344,(R (R Z7177 u10 10) u74 74),Z1344,Z1344⟩,(R Z2429 u103 103),Z3372⟩,⟨⟨Z711,Z5481,Z711,Z711⟩,⟨Z1545,(R (R Z7279 u10 10) u74 74),Z1545,Z1545⟩,(R Z2616 u59 59),Z3747⟩,⟨⟨Z905,(R (R Z6714 u10 10) u74 74),Z905,Z905⟩,⟨(R u98 Z1856 98),Z7536,(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2797,Z4326⟩⟩,⟨⟨⟨Z35,(R (R (R Z4849 u8 8) u36 36) u72 72),Z35,Z35⟩,⟨Z1134,(R (R Z6919 u21 21) u85 85),Z1134,Z1134⟩,(R u101 Z2316 101),(R u64 Z3173 64)⟩,⟨⟨(R u91 Z550 91),Z5089,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1402 27),(R (R Z7198 u10 10) u74 74),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u64 (R u44 Z2447 44) 64),Z3463⟩,⟨⟨(R u7 Z739 7),Z5656,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u91 Z1597 91),(R (R Z7323 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2651,Z3817⟩,⟨⟨Z931,(R (R Z6756 u10 10) u74 74),Z931,Z931⟩,⟨(R u37 Z1961 37),(R (R Z7600 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2841,(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4869 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u7 Z1156 7),Z6956,(R u7 Z1156 7),(R u7 Z1156 7)⟩,Z2356,(R Z3210 u128 128)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z5187 u56 56),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1483,(R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85),Z1483,Z1483⟩,(R Z2485 u128 128),Z3563⟩,⟨⟨Z780,(R Z5763 u36 36),Z780,Z780⟩,⟨(R Z1654 u128 128),Z7390,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2690,Z3890⟩,⟨⟨Z985,Z6797,Z985,Z985⟩,⟨(R (R Z2058 u102 102) u103 103),Z7654,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,Z2904,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z191,(R (R (R Z4894 u8 8) u56 56) u72 72),Z191,Z191⟩,⟨(R (R Z1224 u8 8) u56 56),Z6988,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2389,(R u64 Z3277 64)⟩,⟨⟨Z673,Z5400,Z673,Z673⟩,⟨Z1513,(R (R Z7242 u10 10) u74 74),Z1513,Z1513⟩,Z2574,Z3663⟩,⟨⟨Z819,Z5820,Z819,Z819⟩,⟨(R Z1788 u36 36),Z7480,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u101 Z2740 101),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z1021,Z6825,Z1021,Z1021⟩,⟨(R (R Z2166 u74 74) u108 108),Z7782,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2974 121),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4823 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1107,(R (R Z6903 u10 10) u74 74),Z1107,Z1107⟩,(R u44 Z2242 44),(R u121 Z3136 121)⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z5021,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z7183 u10 10) u74 74),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R Z2434 u103 103),Z3378⟩,⟨⟨(R Z718 u74 74),(R Z5504 u56 56),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1552,(R (R Z7284 u10 10) u74 74),Z1552,Z1552⟩,Z2623,Z3754⟩,⟨⟨Z913,Z6719,Z913,Z913⟩,⟨(R Z1869 u108 108),(R (R Z7569 u21 21) u85 85),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z2804 u102 102),Z4546⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4857 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1138,Z6928,Z1138,Z1138⟩,Z2325,Z3192⟩,⟨⟨(R u91 Z558 91),Z5125,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1422 91),(R (R Z7203 u10 10) u74 74),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u64 Z2451 64),Z3472⟩,⟨⟨Z751,(R Z5709 u36 36),Z751,Z751⟩,⟨Z1620,Z7334,Z1620,Z1620⟩,(R (R Z2670 u36 36) u56 56),Z3824⟩,⟨⟨Z935,(R (R Z6761 u10 10) u74 74),Z935,Z935⟩,⟨(R u37 (R u7 Z1971 7) 37),(R (R Z7608 u21 21) u85 85),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,(R Z2855 u103 103),(R (R Z4739 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4874 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1170 u21 21),(R (R Z6962 u21 21) u85 85),(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2362,Z3251⟩,⟨⟨(R Z643 u5 5),Z5333,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u57 Z2499 57),Z3579⟩,⟨⟨Z787,(R Z5772 u36 36),Z787,Z787⟩,⟨(R Z1658 u128 128),(R (R Z7414 u21 21) u85 85),(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2696,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z1001,(R (R Z6806 u21 21) u85 85),Z1001,Z1001⟩,⟨(R (R Z2062 u72 72) u103 103),Z7661,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,(R Z2910 u128 128),(R (R (R Z4764 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4901 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1236,Z7023,Z1236,Z1236⟩,Z2403,(R u64 (R Z3288 u56 56) 64)⟩,⟨⟨Z680,(R Z5412 u56 56),Z680,Z680⟩,⟨Z1519,(R (R Z7246 u10 10) u74 74),Z1519,Z1519⟩,Z2580,Z3670⟩,⟨⟨Z826,Z5845,Z826,Z826⟩,⟨Z1801,(R (R Z7495 u21 21) u85 85),Z1801,Z1801⟩,(R (R Z2774 u38 38) u56 56),(R Z4082 u36 36)⟩,⟨⟨Z1027,Z6850,Z1027,Z1027⟩,⟨Z2207,Z7791,Z2207,Z2207⟩,(R u121 Z2978 121),(R (R Z4797 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4831 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1111,(R (R Z6908 u10 10) u74 74),Z1111,Z1111⟩,(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z5032 u56 56),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u91 Z1380 91),(R (R Z7188 u10 10) u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u64 Z2438 64),Z3385⟩,⟨⟨(R Z722 u74 74),(R Z5583 u56 56),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1580 91),(R (R Z7290 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2639,Z3789⟩,⟨⟨Z921,Z6728,Z921,Z921⟩,⟨(R u37 Z1885 37),(R (R Z7575 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2824,(R Z4659 u56 56)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1142 u85 85),Z6942,(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2342,Z3202⟩,⟨⟨(R u44 Z583 44),Z5147,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1426 91),(R (R Z7209 u10 10) u74 74),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u64 Z2455 64),Z3508⟩,⟨⟨Z760,(R Z5715 u36 36),Z760,Z760⟩,⟨(R u64 Z1626 64),Z7349,(R u64 Z1626 64),(R u64 Z1626 64)⟩,Z2677,Z3841⟩,⟨⟨(R u27 Z954 27),Z6770,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2011,(R (R Z7620 u21 21) u85 85),Z2011,Z2011⟩,Z2888,(R (R Z4748 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4883 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1197 u71 71) u85 85),(R (R Z6968 u21 21) u85 85),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,Z2374,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z657,(R Z5379 u36 36),Z657,Z657⟩,⟨Z1502,(R (R Z7230 u10 10) u74 74),Z1502,Z1502⟩,(R u121 Z2529 121),Z3620⟩,⟨⟨(R Z801 u8 8),(R (R Z5784 u36 36) u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u98 Z1752 98),(R (R Z7421 u21 21) u85 85),(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2700,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z1005,(R (R Z6812 u21 21) u85 85),Z1005,Z1005⟩,⟨(R u121 Z2102 121),Z7674,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2932 121),(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4927 u36 36),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1245,Z7029,Z1245,Z1245⟩,Z2411,Z3326⟩,⟨⟨Z687,Z5443,Z687,Z687⟩,⟨Z1532,(R (R Z7261 u10 10) u74 74),Z1532,Z1532⟩,(R u98 Z2584 98),Z3692⟩,⟨⟨(R u65 Z859 65),Z5850,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1815 u97 97),(R (R Z7499 u21 21) u85 85),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R (R Z2779 u38 38) u56 56),Z4154⟩,⟨⟨Z1031,Z6857,Z1031,Z1031⟩,⟨(R (R Z2219 u108 108) u123 123),Z7808,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z2982 121),(R (R Z4802 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4810 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1037,Z6871,Z1037,Z1037⟩,⟨(R u44 Z2227 44),Z7837,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4959,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1252 u72 72),(R (R Z7174 u10 10) u74 74),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2421,Z3355⟩,⟨⟨Z705,Z5474,Z705,Z705⟩,⟨Z1540,(R (R Z7269 u10 10) u74 74),Z1540,Z1540⟩,Z2594,Z3743⟩,⟨⟨Z890,(R Z5869 u56 56),Z890,Z890⟩,⟨Z1850,Z7509,Z1850,Z1850⟩,Z2790,Z4226⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4842 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1117 u21 21),(R (R Z6914 u10 10) u74 74),(R Z1117 u21 21),(R Z1117 u21 21)⟩,(R u101 Z2310 101),Z3158⟩,⟨⟨(R u91 Z544 91),Z5082,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7194 u10 10) u74 74),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u64 Z2443 64),Z3441⟩,⟨⟨(R u7 Z732 7),Z5606,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨(R u91 Z1591 91),(R (R Z7307 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2646 u123 123),Z3811⟩,⟨⟨Z927,(R (R Z6752 u10 10) u74 74),Z927,Z927⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R Z7586 u21 21) u85 85),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,Z2833,Z4722⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1147,Z6951,Z1147,Z1147⟩,(R Z2353 u38 38),(R Z3207 u128 128)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5178,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R (R Z2482 u108 108) u128 128),Z3545⟩,⟨⟨(R Z776 u71 71),(R Z5747 u56 56),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1646,Z7384,Z1646,Z1646⟩,Z2685,Z3881⟩,⟨⟨(R u91 Z977 91),Z6788,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z7628 u21 21) u85 85),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,Z2897,(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4888 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1203,Z6978,Z1203,Z1203⟩,(R Z2381 u102 102),(R u64 Z3271 64)⟩,⟨⟨Z669,Z5390,Z669,Z669⟩,⟨Z1508,(R (R Z7236 u10 10) u74 74),Z1508,Z1508⟩,Z2568,Z3649⟩,⟨⟨Z813,Z5793,Z813,Z813⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z7474,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R u101 Z2732 101),(R (R (R Z4034 u8 8) u56 56) u72 72)⟩,⟨⟨Z1016,Z6821,Z1016,Z1016⟩,⟨(R u44 Z2129 44),Z7719,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4783 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4820 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1041,Z6881,Z1041,Z1041⟩,(R u44 Z2235 44),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R Z5014 u36 36),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z7179 u10 10) u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R Z2430 u103 103),Z3373⟩,⟨⟨Z712,(R Z5490 u56 56),Z712,Z712⟩,⟨Z1546,(R (R Z7280 u10 10) u74 74),Z1546,Z1546⟩,(R Z2618 u59 59),Z3749⟩,⟨⟨Z906,Z6715,Z906,Z906⟩,⟨(R u98 Z1857 98),Z7540,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R Z2800 u102 102),(R Z4330 u36 36)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4852 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1135,Z6921,Z1135,Z1135⟩,(R u101 Z2317 101),(R u64 Z3174 64)⟩,⟨⟨(R u91 Z554 91),Z5090,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1403 27),(R (R Z7199 u10 10) u74 74),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u44 Z2448 44),Z3465⟩,⟨⟨(R u7 Z742 7),Z5661,(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R u91 Z1598 91),(R (R Z7324 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2656,Z3818⟩,⟨⟨Z932,(R (R Z6758 u10 10) u74 74),Z932,Z932⟩,⟨(R u37 (R u7 Z1962 7) 37),(R (R Z7601 u21 21) u85 85),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,Z2843,(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4870 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u7 Z1158 7),Z6957,(R u7 Z1158 7),(R u7 Z1158 7)⟩,Z2358,Z3211⟩,⟨⟨Z619,(R Z5189 u56 56),Z619,Z619⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R (R Z2486 u108 108) u128 128),Z3572⟩,⟨⟨Z781,(R Z5765 u36 36),Z781,Z781⟩,⟨(R Z1655 u128 128),Z7392,(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2692,Z3891⟩,⟨⟨Z989,Z6798,Z989,Z989⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z7655,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R Z2906 u128 128),(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z4898 u8 8) u56 56) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1225 u8 8) u56 56),Z7003,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2392,(R u64 Z3280 64)⟩,⟨⟨Z674,Z5401,Z674,Z674⟩,⟨Z1515,(R (R Z7243 u10 10) u74 74),Z1515,Z1515⟩,(R u98 Z2577 98),Z3665⟩,⟨⟨Z822,(R Z5832 u56 56),Z822,Z822⟩,⟨Z1791,(R (R Z7489 u21 21) u85 85),Z1791,Z1791⟩,(R Z2748 u85 85),Z4050⟩,⟨⟨Z1022,Z6826,Z1022,Z1022⟩,⟨Z2170,Z7784,Z2170,Z2170⟩,(R u121 Z2975 121),(R (R Z4792 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4825 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),Z1108,Z1108⟩,(R u44 (R Z2244 u36 36) 44),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z443 65),Z5022,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z7184 u10 10) u74 74),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,Z2435,Z3380⟩,⟨⟨(R Z719 u74 74),(R (R Z5547 u36 36) u56 56),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1565 27),(R (R Z7285 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2626,Z3756⟩,⟨⟨Z914,Z6722,Z914,Z914⟩,⟨(R u37 Z1879 37),(R (R Z7570 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2805 u102 102),Z4550⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4858 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1139,(R (R Z6933 u21 21) u85 85),Z1139,Z1139⟩,Z2329,Z3193⟩,⟨⟨Z560,Z5136,Z560,Z560⟩,⟨(R u91 Z1423 91),(R (R Z7204 u10 10) u74 74),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u64 (R u44 Z2452 44) 64),Z3475⟩,⟨⟨Z753,(R Z5710 u36 36),Z753,Z753⟩,⟨(R u64 Z1621 64),Z7339,(R u64 Z1621 64),(R u64 Z1621 64)⟩,(R (R Z2672 u36 36) u56 56),Z3825⟩,⟨⟨Z936,(R (R Z6762 u10 10) u74 74),Z936,Z936⟩,⟨(R u37 Z1972 37),(R (R Z7610 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2856 u103 103),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4876 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1181,(R (R Z6965 u21 21) u85 85),Z1181,Z1181⟩,Z2367,Z3257⟩,⟨⟨Z648,Z5366,Z648,Z648⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u121 Z2516 121),Z3587⟩,⟨⟨Z790,(R (R Z5779 u36 36) u56 56),Z790,Z790⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7418 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2697,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z1002,(R (R Z6807 u21 21) u85 85),Z1002,Z1002⟩,⟨(R u121 Z2093 121),Z7662,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z2911 u128 128),(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,(R (R Z4902 u8 8) u72 72),Z247,Z247⟩,⟨Z1238,Z7024,Z1238,Z1238⟩,Z2404,(R u64 (R Z3289 u56 56) 64)⟩,⟨⟨Z681,Z5431,Z681,Z681⟩,⟨Z1520,(R (R Z7257 u10 10) u74 74),Z1520,Z1520⟩,(R u98 Z2581 98),Z3689⟩,⟨⟨(R Z827 u72 72),(R Z5847 u56 56),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7496 u21 21) u85 85),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R (R Z2776 u38 38) u56 56),Z4094⟩,⟨⟨Z1028,Z6851,Z1028,Z1028⟩,⟨Z2209,Z7794,Z2209,Z2209⟩,(R u121 Z2979 121),(R (R Z4799 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1112,(R (R Z6909 u10 10) u74 74),Z1112,Z1112⟩,(R u37 Z2285 37),(R u121 Z3144 121)⟩,⟨⟨(R u27 Z518 27),Z5033,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1381 91),(R (R (R (R Z7189 u10 10) u21 21) u74 74) u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2439,Z3386⟩,⟨⟨(R Z723 u74 74),Z5587,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1584 91),(R (R Z7294 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2641 u123 123),Z3792⟩,⟨⟨Z922,(R (R Z6748 u10 10) u74 74),Z922,Z922⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7579 u21 21) u85 85),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R Z2827 u56 56),Z4662⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1143 u85 85),(R (R Z6946 u21 21) u85 85),(R Z1143 u85 85),(R Z1143 u85 85)⟩,Z2345,Z3203⟩,⟨⟨(R u44 Z585 44),(R Z5174 u56 56),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1427 91),(R (R Z7210 u10 10) u74 74),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2463,Z3527⟩,⟨⟨(R Z771 u71 71),(R Z5734 u56 56),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1635,Z7365,Z1635,Z1635⟩,Z2678,Z3854⟩,⟨⟨(R u91 Z967 91),Z6774,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z7621 u21 21) u85 85),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,Z2889,(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4884 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1198 u71 71) u85 85),(R (R Z6969 u21 21) u85 85),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,(R Z2376 u102 102),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z660,(R Z5380 u36 36),Z660,Z660⟩,⟨Z1504,(R (R Z7232 u10 10) u74 74),Z1504,Z1504⟩,(R u121 Z2532 121),Z3642⟩,⟨⟨(R Z803 u8 8),(R (R Z5785 u36 36) u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z7429,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R u37 Z2703 37),(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨Z1008,(R (R Z6813 u21 21) u85 85),Z1008,Z1008⟩,⟨(R u121 Z2106 121),Z7675,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2933 121),(R (R (R Z4774 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4928,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1248 u72 72),Z7031,(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2412,Z3341⟩,⟨⟨Z691,Z5452,Z691,Z691⟩,⟨Z1535,(R (R Z7262 u10 10) u74 74),Z1535,Z1535⟩,Z2585,Z3694⟩,⟨⟨(R u65 Z866 65),Z5851,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7503,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2780,Z4158⟩,⟨⟨Z1032,Z6858,Z1032,Z1032⟩,⟨(R (R Z2220 u108 108) u123 123),Z7812,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z2998,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4811 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1038,Z6874,Z1038,Z1038⟩,⟨(R u44 Z2229 44),Z7846,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R Z298 u102 102),(R Z4962 u56 56),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1253 u72 72),(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2424,Z3357⟩,⟨⟨Z706,(R Z5477 u56 56),Z706,Z706⟩,⟨Z1541,(R (R Z7270 u10 10) u74 74),Z1541,Z1541⟩,Z2600,Z3745⟩,⟨⟨Z896,(R Z5870 u56 56),Z896,Z896⟩,⟨Z1851,Z7510,Z1851,Z1851⟩,Z2792,(R Z4275 u36 36)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1132,(R (R Z6915 u10 10) u74 74),Z1132,Z1132⟩,(R u101 Z2311 101),Z3166⟩,⟨⟨(R u91 Z546 91),Z5083,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1399 27),(R (R Z7196 u10 10) u74 74),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2444,Z3443⟩,⟨⟨(R u7 Z733 7),(R Z5615 u36 36),(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u91 Z1592 91),Z7308,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2647,Z3814⟩,⟨⟨Z929,(R (R Z6753 u10 10) u74 74),Z929,Z929⟩,⟨(R u37 Z1959 37),(R (R Z7597 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2834,Z4726⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1148,Z6953,Z1148,Z1148⟩,(R Z2354 u38 38),(R Z3208 u128 128)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5180,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1476,(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),Z1476,Z1476⟩,(R Z2483 u108 108),Z3546⟩,⟨⟨Z777,(R Z5748 u56 56),Z777,Z777⟩,⟨Z1649,Z7388,Z1649,Z1649⟩,Z2686,Z3883⟩,⟨⟨(R u91 Z979 91),(R (R Z6793 u21 21) u85 85),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7630 u21 21) u85 85),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,Z2898,(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z4890 u8 8) u56 56) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1206,Z6979,Z1206,Z1206⟩,Z2382,(R u64 Z3274 64)⟩,⟨⟨Z670,Z5394,Z670,Z670⟩,⟨Z1509,(R (R Z7239 u10 10) u74 74),Z1509,Z1509⟩,(R u98 Z2570 98),Z3651⟩,⟨⟨Z815,Z5799,Z815,Z815⟩,⟨Z1765,Z7475,Z1765,Z1765⟩,(R u101 Z2734 101),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z1018,Z6823,Z1018,Z1018⟩,⟨(R u98 Z2148 98),Z7771,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 Z2953 57),(R (R Z4785 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4821 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1095,(R (R Z6901 u10 10) u74 74),Z1095,Z1095⟩,(R u44 Z2236 44),(R u57 Z3112 57)⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R Z5018 u36 36),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R Z1355 u89 89),(R (R Z7180 u10 10) u74 74),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R Z2432 u103 103),Z3375⟩,⟨⟨Z713,Z5491,Z713,Z713⟩,⟨Z1549,(R (R Z7281 u10 10) u74 74),Z1549,Z1549⟩,(R Z2619 u59 59),Z3750⟩,⟨⟨Z909,Z6717,Z909,Z909⟩,⟨(R u98 Z1860 98),Z7554,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R Z2802 u102 102),Z4526⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1136,Z6926,Z1136,Z1136⟩,(R u101 Z2320 101),Z3175⟩,⟨⟨(R u91 Z555 91),Z5100,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1420,(R (R Z7200 u10 10) u74 74),Z1420,Z1420⟩,(R u64 Z2449 64),Z3469⟩,⟨⟨(R u7 Z744 7),(R Z5670 u36 36),(R u7 Z744 7),(R u7 Z744 7)⟩,⟨Z1603,(R (R Z7328 u21 21) u85 85),Z1603,Z1603⟩,Z2662,Z3820⟩,⟨⟨Z933,(R (R Z6759 u10 10) u74 74),Z933,Z933⟩,⟨(R u37 Z1969 37),(R (R Z7602 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2845,(R (R Z4737 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u7 Z1167 7),(R (R Z6959 u21 21) u85 85),(R u7 Z1167 7),(R u7 Z1167 7)⟩,Z2359,(R u64 Z3219 64)⟩,⟨⟨Z621,Z5191,Z621,Z621⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R (R Z2487 u108 108) u128 128),Z3575⟩,⟨⟨Z783,(R (R Z5770 u36 36) u56 56),Z783,Z783⟩,⟨(R Z1656 u128 128),(R (R Z7398 u21 21) u85 85),(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2693,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z992,Z6800,Z992,Z992⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z7656,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,(R Z2907 u128 128),(R (R Z4760 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z4899 u8 8) u56 56) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1227 u8 8) u56 56),Z7005,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2398,(R u64 Z3283 64)⟩,⟨⟨Z675,Z5402,Z675,Z675⟩,⟨Z1517,(R (R Z7244 u10 10) u74 74),Z1517,Z1517⟩,Z2578,Z3666⟩,⟨⟨(R Z824 u72 72),Z5841,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1799,(R (R Z7490 u21 21) u85 85),Z1799,Z1799⟩,Z2753,Z4054⟩,⟨⟨Z1025,Z6830,Z1025,Z1025⟩,⟨(R u44 Z2172 44),Z7785,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2976 121),(R (R (R Z4795 u8 8) u56 56) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4826 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1109,(R (R Z6905 u10 10) u74 74),Z1109,Z1109⟩,(R u44 (R Z2249 u36 36) 44),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z447 65),Z5026,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7185 u10 10) u74 74),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u44 Z2436 44),Z3382⟩,⟨⟨(R Z720 u74 74),(R Z5568 u56 56),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1570 27),(R (R Z7287 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2630,Z3757⟩,⟨⟨Z916,Z6725,Z916,Z916⟩,⟨(R u37 Z1880 37),(R (R Z7572 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2806,(R Z4562 u36 36)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1140,Z6935,Z1140,Z1140⟩,Z2332,Z3194⟩,⟨⟨Z565,Z5141,Z565,Z565⟩,⟨(R u91 Z1424 91),(R (R Z7206 u10 10) u74 74),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u44 Z2453 44),Z3489⟩,⟨⟨Z754,(R (R Z5713 u36 36) u56 56),Z754,Z754⟩,⟨(R u64 Z1622 64),Z7340,(R u64 Z1622 64),(R u64 Z1622 64)⟩,(R (R Z2673 u36 36) u56 56),Z3830⟩,⟨⟨(R u27 Z941 27),(R (R Z6766 u21 21) u85 85),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R (R Z7618 u21 21) u85 85),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,(R Z2858 u103 103),(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4880 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1183,(R (R Z6966 u21 21) u85 85),Z1183,Z1183⟩,Z2368,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z651,(R Z5375 u36 36),Z651,Z651⟩,⟨Z1500,(R (R Z7227 u10 10) u74 74),Z1500,Z1500⟩,(R u121 Z2519 121),Z3596⟩,⟨⟨Z796,(R Z5780 u36 36),Z796,Z796⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7419 u21 21) u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2698,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z1003,(R (R Z6809 u21 21) u85 85),Z1003,Z1003⟩,⟨(R u121 Z2096 121),Z7663,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4903 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1240,Z7025,Z1240,Z1240⟩,Z2406,(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨Z685,Z5432,Z685,Z685⟩,⟨Z1527,(R (R Z7259 u10 10) u74 74),Z1527,Z1527⟩,Z2582,Z3690⟩,⟨⟨(R Z828 u72 72),(R Z5848 u56 56),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7497 u21 21) u85 85),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R (R Z2777 u38 38) u56 56),Z4122⟩,⟨⟨Z1029,Z6852,Z1029,Z1029⟩,⟨Z2214,Z7803,Z2214,Z2214⟩,(R u121 Z2980 121),(R (R Z4800 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4836 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1113,(R (R Z6911 u10 10) u74 74),Z1113,Z1113⟩,(R u37 Z2291 37),(R u121 Z3149 121)⟩,⟨⟨(R u27 Z522 27),Z5039,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),(R (R Z7190 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u44 Z2440 44),Z3388⟩,⟨⟨Z724,Z5591,Z724,Z724⟩,⟨(R u91 Z1585 91),Z7296,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2642 u123 123),Z3794⟩,⟨⟨Z924,(R (R Z6749 u10 10) u74 74),Z924,Z924⟩,⟨(R u101 Z1901 101),(R (R Z7582 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2829 u56 56),Z4666⟩⟩,⟨⟨⟨Z88,(R (R (R Z4863 u8 8) u36 36) u72 72),Z88,Z88⟩,⟨(R Z1144 u85 85),Z6947,(R Z1144 u85 85),(R Z1144 u85 85)⟩,Z2348,Z3204⟩,⟨⟨Z596,Z5175,Z596,Z596⟩,⟨(R u91 Z1428 91),(R (R Z7211 u10 10) u74 74),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2465,Z3539⟩,⟨⟨(R Z772 u71 71),Z5735,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1640,Z7366,Z1640,Z1640⟩,Z2680,Z3861⟩,⟨⟨(R u91 Z970 91),Z6775,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7623 u21 21) u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2891,(R (R Z4750 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R (R (R Z4885 u8 8) u56 56) u72 72),Z176,Z176⟩,⟨(R (R Z1200 u71 71) u85 85),Z6973,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,(R Z2377 u102 102),(R u64 Z3265 64)⟩,⟨⟨Z665,Z5382,Z665,Z665⟩,⟨Z1505,(R (R Z7233 u10 10) u74 74),Z1505,Z1505⟩,(R Z2537 u97 97),Z3644⟩,⟨⟨Z806,(R Z5786 u36 36),Z806,Z806⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z7430,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R u37 Z2706 37),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨Z1009,(R (R Z6814 u21 21) u85 85),Z1009,Z1009⟩,⟨(R u121 Z2109 121),Z7678,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2939 121),(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4929,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1249,Z7032,Z1249,Z1249⟩,Z2414,Z3351⟩,⟨⟨Z699,Z5462,Z699,Z699⟩,⟨Z1537,(R (R Z7263 u10 10) u74 74),Z1537,Z1537⟩,(R u98 Z2586 98),Z3696⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5852,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u98 Z1845 98),Z7504,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2781,Z4178⟩,⟨⟨Z1033,Z6860,Z1033,Z1033⟩,⟨(R (R Z2221 u108 108) u123 123),Z7833,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u64 (R u44 Z3069 44) 64),(R (R Z4804 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22842 ok22842)
