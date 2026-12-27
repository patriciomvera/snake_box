import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s40067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 57349) (lf 57349)) (node (lf 15704998060) (lf 1134993977180651550) (lf 15704998060) (lf 15704998060)) (node (lf 130856783569094) (lf 9298276011418640646208) (lf 130856783569094) (lf 130856783569094)) (node (lf 1639378441399517284) (lf 8191147079233580695564) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 97317584773261) (lf 3441023) (lf 97317584773261) (lf 97317584773261)) (node (lf 1482931) (lf 6346382606463792283672) (lf 1482931) (lf 1482931)) (node (lf 14967070931) (lf 1112477078286237708) (lf 14967070931) (lf 14967070931)) (node (lf 2023635) (lf 120959433146436) (lf 2023635) (lf 2023635))) (node (node (lf 120409073901723) (lf 131954482855966) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389140509) (lf 8412553052910864777244) (lf 8389140509) (lf 8389140509)) (node (lf 6510338081) (lf 98418102501424) (lf 6510338081) (lf 6510338081)) (node (lf 8658067565) (lf 7231916398394055458848) (lf 8658067565) (lf 8658067565))) (node (node (lf 106113677910161) (lf 16107765955) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412670172896167502018) (lf 9297969755648862617644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407277777123) (lf 8191047997842755108872) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224686273) (lf 990899676335702084) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1105927) (lf 3260753) (lf 1105927) (lf 1105927)) (node (lf 15906218125) (lf 864790094165835828) (lf 15906218125) (lf 15906218125)) (node (lf 5704933445) (lf 1117018065336205412) (lf 5704933445) (lf 5704933445)) (node (lf 9298240007368016167084) (lf 8781541968785162420236) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14295441555) (lf 13422952459) (lf 14295441555) (lf 14295441555)) (node (lf 1564839) (lf 8265006119719660945432) (lf 1564839) (lf 1564839)) (node (lf 12839492372788973043740) (lf 1153019920293822476) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 7852564565) (lf 15838576720) (lf 7852564565) (lf 7852564565))) (node (node (lf 6241361933) (lf 954870334929666092) (lf 6241361933) (lf 6241361933)) (node (lf 8523341855) (lf 8412670146501176623132) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490593) (lf 1112519962998456388) (lf 141302345490593) (lf 141302345490593)) (node (lf 2089087) (lf 8117459193125526880288) (lf 2089087) (lf 2089087))) (node (node (lf 8265006124671624741008) (lf 1035951072684589152) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8486430125394151096454) (lf 1080987067414741036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738601) (lf 8560181037701221892104) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178761) (lf 1044943972181082182) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188972293469052932) (lf 3457381) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 35737416622121) (lf 1116998270368809024) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976631447) (lf 1117024663345496150) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507191861423) (lf 87971265249306) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10268893331) (lf 878287699444989976) (lf 10268893331) (lf 10268893331)) (node (lf 8120639513) (lf 7895918118056491204636) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811278492) (lf 1466448) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2040055) (lf 140753327095916) (lf 2040055) (lf 2040055))) (node (node (lf 10551960982613844549654) (lf 878307492533633076) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 4362477601) (lf 1144046257217454108) (lf 4362477601) (lf 4362477601)) (node (lf 64328745951333) (lf 1071977669606621276) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445881521099733975230) (lf 8707908125872637149216) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15503532199) (lf 136355549569144) (lf 15503532199) (lf 15503532199)) (node (lf 647179) (lf 1008916279774150708) (lf 647179) (lf 647179)) (node (lf 136904835899593) (lf 108861046964236) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326241) (lf 999920069864292432) (lf 3326241) (lf 3326241)))) (node (node (node (lf 106507) (lf 3482023) (lf 106507) (lf 106507)) (node (lf 132503030833321) (lf 131955757809750) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120868889) (lf 630578722608611336) (lf 8120868889) (lf 8120868889)) (node (lf 141303419347121) (lf 122056528871456) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3825410057) (lf 109964250284060) (lf 3825410057) (lf 3825410057)) (node (lf 1126004372998078618) (lf 7084324429206577840156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699612375) (lf 17181892736) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523849851) (lf 8560172040397571784730) (lf 8523849851) (lf 8523849851))) (node (node (lf 53328528793625) (lf 954870336271843392) (lf 53328528793625) (lf 53328528793625)) (node (lf 9445602264933327044768) (lf 9150449844055423057960) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906709733) (lf 8559919828922833928200) (lf 15906709733) (lf 15906709733)) (node (lf 14167680482238152835136) (lf 8781541988576371720240) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 128104447402121) (lf 810733704497758236) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906480325) (lf 1117024661466447930) (lf 15906480325) (lf 15906480325)) (node (lf 7449960547) (lf 8707556834106585333772) (lf 7449960547) (lf 7449960547)) (node (lf 3408183) (lf 8781713149551467921500) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 90119) (lf 3342661) (lf 90119) (lf 90119)) (node (lf 7315267629) (lf 131952670801960) (lf 7315267629) (lf 7315267629)) (node (lf 184724396580942) (lf 131955624050772) (lf 184724396580942) (lf 184724396580942)) (node (lf 1639378441399468076) (lf 882782498147827724) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 96767761850508) (lf 3277185) (lf 96767761850508) (lf 96767761850508)) (node (lf 1387172460663054386) (lf 8264843990133075312664) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 16846119067) (lf 1112497969007476748) (lf 16846119067) (lf 16846119067)) (node (lf 1859795) (lf 130855037943876) (lf 1859795) (lf 1859795))) (node (node (lf 981886983818403986) (lf 963877533915988008) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8388976669) (lf 900825489059872796) (lf 8388976669) (lf 8388976669)) (node (lf 6510321745) (lf 1112518862144634928) (lf 6510321745) (lf 6510321745)) (node (lf 141304224768221) (lf 8191147090228696973344) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 106113677893785) (lf 963886881576763476) (lf 106113677893785) (lf 106113677893785)) (node (lf 1026937276964839618) (lf 8265006130714777223212) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108608413863) (lf 8191075019440519381000) (lf 128108608413863) (lf 128108608413863)) (node (lf 141303956119745) (lf 1071964470836330564) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4764917767) (lf 3277145) (lf 4764917767) (lf 4764917767)) (node (lf 1360147564766552102) (lf 864793392700719162) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 121510330785989) (lf 139654084493438) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298240007367613317292) (lf 1071933684510752780) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12147990681) (lf 117660831580246) (lf 12147990681) (lf 12147990681)) (node (lf 2023591) (lf 1144024266716463128) (lf 2023591) (lf 2023591)) (node (lf 139103053766813) (lf 16577151002) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712114405) (lf 127558113624156) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537361549) (lf 1035935128222482476) (lf 10537361549) (lf 10537361549)) (node (lf 17114341567) (lf 9150593952646429409308) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564941984) (lf 135802974240838) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138711704186097745982) (lf 9445624766435030515744) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 15369412777) (lf 1117015865977405536) (lf 15369412777) (lf 15369412777)) (node (lf 110514274869385) (lf 9372062976718496792620) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404901) (lf 1071931485487497224) (lf 132506789404901) (lf 132506789404901)) (node (lf 3326217) (lf 8191345269503022563398) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92919001325703) (lf 3457383) (lf 92919001325703) (lf 92919001325703)) (node (lf 1369129474381430828) (lf 117661167124566) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1108007568553951382) (lf 1144046261780856928) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8855513644349823500462) (lf 10335420442) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671546515) (lf 878307490654584856) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 9150296715071022415900) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 16577691740) (lf 69825498701911) (lf 69825498701911)) (node (lf 2039929) (lf 8117288053041151606810) (lf 2039929) (lf 2039929))) (node (node (lf 122606352326807) (lf 131954483036212) (lf 122606352326807) (lf 122606352326807)) (node (lf 96718788228421268019740704) (lf 1080958479172468766) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13134568226422340206660) (lf 1112518865902731368) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 70927023841401) (lf 7305793455477668479024) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1035923583082487942) (lf 1144050657881211000) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1695949) (lf 9298167918430513791028) (lf 1695949) (lf 1695949)) (node (lf 136905372803241) (lf 127552744914956) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457321) (lf 1044957166320730192) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1206988890263601156) (lf 3473779) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 106114751733905) (lf 131956428898400) (lf 106114751733905) (lf 106114751733905)) (node (lf 1549304248956272664) (lf 882803942382665736) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1153054011731804336) (lf 140748226822176) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10805780617) (lf 1008892084880957468) (lf 10805780617) (lf 10805780617)) (node (lf 8389140539) (lf 8486276978811053899804) (lf 8389140539) (lf 8389140539)) (node (lf 8265145767599913156766) (lf 98416626106394) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114833147) (lf 891797393983979546) (lf 17114833147) (lf 17114833147))) (node (node (lf 53330676293657) (lf 1035935129564659776) (lf 53330676293657) (lf 53330676293657)) (node (lf 581699) (lf 131954818482216) (lf 581699) (lf 581699)) (node (lf 134706081079493) (lf 87970057289736) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304359002337) (lf 1062946276331094064) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12416524425) (lf 954848892573876252) (lf 12416524425) (lf 12416524425)) (node (lf 15906480269) (lf 131954818678848) (lf 15906480269) (lf 15906480269)) (node (lf 16846266603) (lf 7231844329804901122060) (lf 16846266603) (lf 16846266603)) (lf 3359035)))) (node (node (node (node (lf 548883) (lf 3260743) (lf 548883) (lf 548883)) (node (lf 11879686285) (lf 864785696119324716) (lf 11879686285) (lf 11879686285)) (node (lf 14430150867) (lf 131955758268502) (lf 14430150867) (lf 14430150867)) (node (lf 132507057823949) (lf 8707745985290935238668) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237139) (lf 107212853870620) (lf 1237139) (lf 1237139)) (node (lf 1515699) (lf 1080958478769815576) (lf 1515699) (lf 1515699)) (node (lf 68725718605853) (lf 1112510063635562508) (lf 68725718605853) (lf 68725718605853)) (node (lf 2007157) (lf 122059079008326) (lf 2007157) (lf 2007157))) (node (node (lf 2214830107) (lf 131954482937896) (lf 2214830107) (lf 2214830107)) (node (lf 11658900736126092673052) (lf 963880281889751068) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 53332555735073) (lf 107764152664132) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224653533) (lf 882793493264105504) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 106113677861009) (lf 1117009268907638868) (lf 106113677861009) (lf 106113677861009)) (node (lf 12027736546106338197510) (lf 9371810775139363586092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266394278) (lf 8117360100739585015816) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9482770506747171569856) (lf 8707863109667572662340) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13355786375) (lf 3342685) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221927) (lf 131953878761530) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832804037) (lf 9150548947436481200212) (lf 14832804037) (lf 14832804037)) (node (lf 13503584176538450182222) (lf 8781641047976964751372) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 98966516727954) (lf 125357412974692) (lf 98966516727954) (lf 98966516727954)) (node (lf 3825639465) (lf 8265105198911463276568) (lf 3825639465) (lf 3825639465)) (node (lf 123709890863261) (lf 16577331248) (lf 123709890863261) (lf 123709890863261)) (node (lf 16980549845) (lf 127558247841886) (lf 16980549845) (lf 16980549845))) (node (node (lf 14832378013) (lf 1144021519279570988) (lf 14832378013) (lf 14832378013)) (node (lf 12819226783) (lf 9150611967044938924060) (lf 12819226783) (lf 12819226783)) (node (lf 7181475939) (lf 1153057307581481030) (lf 7181475939) (lf 7181475939)) (node (lf 141304358887647) (lf 1153009474127659040) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15302295720) (lf 131956697751652) (lf 15302295720) (lf 15302295720)) (node (lf 110514207752328) (lf 7084387492795500675124) (lf 110514207752328) (lf 110514207752328)) (node (lf 132506789404873) (lf 8781641045777941495816) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260685) (lf 9445723866517553774662) (lf 3260685) (lf 3260685)))) (node (node (node (lf 110511187435657) (lf 3178861) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751783081) (lf 16107765904) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510272597) (lf 1080990369707769956) (lf 6510272597) (lf 6510272597)) (node (lf 132507192107241) (lf 129752707727386) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429642887) (lf 1008913529116033048) (lf 14429642887) (lf 14429642887)) (node (lf 12416524441) (lf 900812294920142876) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 16577790056) (lf 69825364418591) (lf 69825364418591)) (node (lf 113643749955258445950943288) (lf 7305703371390492999706) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 999887088878043286) (lf 878307492936286266) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 106115288670369) (lf 8265105202209998159902) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307766132963) (lf 76974940848136) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023808577) (lf 8560172052492199690288) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 57727649128457) (lf 109961364504600) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695939) (lf 1080969476167958586) (lf 1695939) (lf 1695939)) (node (lf 9150666052579048063144) (lf 5903651734897633214476) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522863) (lf 1153049056546455632) (lf 3522863) (lf 3522863)))) (node (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (node (lf 7084346957107568115856) (lf 131956697333860) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6241869851) (lf 999897532694511624) (lf 6241869851) (lf 6241869851)) (node (lf 111830139851395718072385586) (lf 120958090969136) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 828750302635278472) (lf 1116978477548462108) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959791645) (lf 6862999529118679597084) (lf 3959791645) (lf 3959791645)) (node (lf 9371950412022486253726) (lf 882803943993278496) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17114816747) (lf 1044919782925271066) (lf 17114816747) (lf 17114816747))) (node (node (lf 10625756967207516225564) (lf 1144021520621748288) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1728707) (lf 1080989266169593896) (lf 1728707) (lf 1728707)) (node (lf 9003074085041039229124) (lf 9127460872) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304358969537) (lf 8781650074967428808752) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 128105521160329) (lf 131951865495580) (lf 128105521160329) (lf 128105521160329)) (node (lf 6376005711) (lf 1080981571198697536) (lf 6376005711) (lf 6376005711)) (node (lf 1958123) (lf 8560009903114404757516) (lf 1958123) (lf 1958123)) (lf 3277117)))) (node (node (node (node (lf 13020315782) (lf 3342667) (lf 13020315782) (lf 13020315782)) (node (lf 15906218125) (lf 1135001673762045996) (lf 15906218125) (lf 15906218125)) (node (lf 14698569875) (lf 1135030264822464608) (lf 14698569875) (lf 14698569875)) (node (lf 139104127590605) (lf 8117459182130410602508) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161207443) (lf 107214061830190) (lf 14161207443) (lf 14161207443)) (node (lf 2023609) (lf 9297969744653746339864) (lf 2023609) (lf 2023609)) (node (lf 68725718556701) (lf 1062926485860220940) (lf 68725718556701) (lf 68725718556701)) (node (lf 8121131061) (lf 140750776959046) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241361947) (lf 878300894926897196) (lf 6241361947) (lf 6241361947)) (node (lf 8523358271) (lf 131954818383900) (lf 8523358271) (lf 8523358271)) (node (lf 8657838113) (lf 1044942877702815812) (lf 8657838113) (lf 8657838113)) (node (lf 1153060609606975708) (lf 8707745996286051516448) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 7084274890716363292816) (lf 131955758227542) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 127007083520135) (lf 1080980470344876076) (lf 127007083520135) (lf 127007083520135)) (node (lf 1908841) (lf 9445615746041636225032) (lf 1908841) (lf 1908841)) (node (lf 3252619) (lf 9445777908613570691140) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 1071961176731410598) (lf 954868683783176256) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1761367) (lf 1117024663211278420) (lf 1761367) (lf 1761367)) (node (lf 140203907735783) (lf 8707908114877520871436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 116560313417880) (lf 16107724944) (lf 116560313417880) (lf 116560313417880)) (node (lf 4362543129) (lf 9150593950447406153752) (lf 4362543129) (lf 4362543129)) (node (lf 139103053652125) (lf 16577495108) (lf 139103053652125) (lf 139103053652125)) (node (lf 16443416757) (lf 129757942218856) (lf 16443416757) (lf 16443416757))) (node (node (lf 1302559) (lf 131954482987054) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 9150620974244193681436) (lf 1581121) (lf 1581121)) (node (lf 1053968771944571074) (lf 140749501890640) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 140204578824383) (lf 8781641058972081029152) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 6912548903) (lf 131956831969382) (lf 6912548903) (lf 6912548903)) (node (lf 127556839309448) (lf 9297996781644673400884) (lf 127556839309448) (lf 127556839309448)) (node (lf 128108608430249) (lf 84671790792716) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195163) (lf 9445732873716808532038) (lf 3195163) (lf 3195163)))) (node (node (node (lf 900803498022609030) (lf 3309933) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 132504104607919) (lf 131955623592020) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510272537) (lf 1144050660901109880) (lf 6510272537) (lf 6510272537)) (node (lf 132507192074417) (lf 107762877497376) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1677910025) (lf 1135014318682636312) (lf 1677910025) (lf 1677910025)) (node (lf 4228341787) (lf 9150341751067296202780) (lf 4228341787) (lf 4228341787)) (node (lf 123710025162959) (lf 16577822828) (lf 123710025162959) (lf 123710025162959)) (node (lf 9445854497302812360888) (lf 8781442897289941483546) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 999903581552459926) (lf 1116999922454822970) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 869299194036617376) (lf 8264925063722461151272) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15906676963) (lf 7305541231908302716936) (lf 15906676963) (lf 15906676963)) (node (lf 70926889394241) (lf 8117459201921619902512) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10920940896786848227336) (lf 1134990678645768216) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1925315) (lf 8486511182484352008250) (lf 1925315) (lf 1925315)) (node (lf 9150666052578913616040) (lf 693631313797922828) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375413) (lf 8781650099156684619868) (lf 3375413) (lf 3375413)))) (node (node (node (lf 918828892453732493) (lf 3219847) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8855301943827363070096) (lf 139654084034686) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14967087323) (lf 9396215820) (lf 14967087323) (lf 14967087323)) (node (lf 2007251) (lf 130853695766576) (lf 2007251) (lf 2007251))) (node (node (lf 85231410240267290920763402) (lf 878307491057238046) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362510365) (lf 9150395794262824747036) (lf 4362510365) (lf 4362510365)) (node (lf 70925010329693) (lf 882803945067020336) (lf 70925010329693) (lf 70925010329693)) (node (lf 9372081034554964132026) (lf 8191345245313766752282) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 106113677910173) (lf 125357748936804) (lf 106113677910173) (lf 106113677910173)) (node (lf 1459212463387459588) (lf 9372080988917983051816) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 61029808136231) (lf 129751499767816) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304224751857) (lf 8560181070686570725444) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15772115119) (lf 963857191340261406) (lf 15772115119) (lf 15772115119)) (node (lf 7449862223) (lf 9371954901322555981888) (lf 7449862223) (lf 7449862223)) (node (lf 68726792478821) (lf 7231916387398939181068) (lf 68726792478821) (lf 68726792478821)) (lf 3440961))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 90117) (lf 90117)) (node (lf 15704998062) (lf 1144001176435408926) (lf 15704998062) (lf 15704998062)) (node (lf 184724396580942) (lf 9372062987713613070400) (lf 184724396580942) (lf 184724396580942)) (node (lf 1639370194860933164) (lf 8707655913298387664908) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 97317584773257) (lf 3473791) (lf 97317584773257) (lf 97317584773257)) (node (lf 1532083) (lf 6862891440528599253016) (lf 1532083) (lf 1532083)) (node (lf 16846151899) (lf 806241099718197260) (lf 16846151899) (lf 16846151899)) (node (lf 2056419) (lf 122058944790596) (lf 2056419) (lf 2056419))) (node (node (lf 837756402579759250) (lf 878296496611885096) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3557138461) (lf 8486340029205837201436) (lf 3557138461) (lf 3557138461)) (node (lf 70925010329681) (lf 135801497845808) (lf 70925010329681) (lf 70925010329681)) (node (lf 8658067549) (lf 7305703374689027883040) (lf 8658067549) (lf 8658067549))) (node (node (lf 123705863954577) (lf 136352865214584) (lf 123705863954577) (lf 123705863954577)) (node (lf 954875284611965122) (lf 7084387488397454164012) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 128108608643271) (lf 6493974564656153624584) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224555201) (lf 999906875724660804) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1543577607) (lf 3293521) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 109963243552820) (lf 1433647) (lf 1433647)) (node (lf 6241820741) (lf 131956832010342) (lf 6241820741) (lf 6241820741)) (node (lf 8855504637150434525356) (lf 9445624755439914237964) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12147990675) (lf 13422952515) (lf 12147990675) (lf 12147990675)) (node (lf 1564823) (lf 963880281621315608) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441811996) (lf 1153057303689166860) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 7852564533) (lf 15972810832) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805813403) (lf 963877534184423468) (lf 10805813403) (lf 10805813403)) (node (lf 12953575611) (lf 8265105201110486532124) (lf 12953575611) (lf 12953575611)) (node (lf 141302345474209) (lf 1153029268759904324) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023726687) (lf 8560181050895361425440) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8265006124671490523280) (lf 131956428505099) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8486466154191170060422) (lf 9298167914032467279916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621361843598311524) (lf 8781541966586139164680) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3211529) (lf 1062958370958999622) (lf 3211529) (lf 3211529)))) (node (node (node (lf 84122371432583) (lf 3539301) (lf 84122371432583) (lf 84122371432583)) (node (lf 35737416605737) (lf 1135012668878323776) (lf 35737416605737) (lf 35737416605737)) (node (lf 118211661586583) (lf 1135039061855010902) (lf 118211661586583) (lf 118211661586583)) (node (lf 140203773452463) (lf 96767358402586) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671562903) (lf 878288798956634136) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 8264852999531353325596) (lf 12953526453) (lf 12953526453)) (node (lf 9298154428528259072156) (lf 974928) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2089207) (lf 140753461313646) (lf 2089207) (lf 2089207))) (node (node (lf 88521357615255) (lf 109964250480692) (lf 88521357615255) (lf 88521357615255)) (node (lf 8657575985) (lf 9298275991627431346204) (lf 8657575985) (lf 8657575985)) (node (lf 59930430971973) (lf 1153057309057876060) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445881518900173848766) (lf 8781695102167609573408) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11745419399) (lf 138554572824700) (lf 11745419399) (lf 11745419399)) (node (lf 745539) (lf 1144024268595511348) (lf 745539) (lf 745539)) (node (lf 136904835899561) (lf 9395896332) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375401) (lf 1044956066809086032) (lf 3375401) (lf 3375401)))) (node (node (node (lf 221195) (lf 3359091) (lf 221195) (lf 221195)) (node (lf 106114751766673) (lf 1144031962760986710) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120967193) (lf 12013600776) (lf 8120967193) (lf 8120967193)) (node (lf 141303419314353) (lf 127554087092256) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10805780631) (lf 954848888547205148) (lf 10805780631) (lf 10805780631)) (node (lf 4362559541) (lf 900814493943431196) (lf 4362559541) (lf 4362559541)) (node (lf 140202699579599) (lf 1112496870435356698) (lf 140202699579599) (lf 140202699579599)) (node (lf 8389615723) (lf 8707745992987516633114) (lf 8389615723) (lf 8389615723))) (node (node (lf 53330676293663) (lf 963877535526600768) (lf 53330676293663) (lf 53330676293663)) (node (lf 1153027619828400288) (lf 9371810772940340330536) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 134705812644037) (lf 8707493781512778776584) (lf 134705812644037) (lf 134705812644037)) (node (lf 14167680481138641207360) (lf 990888681219424304) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 12416589993) (lf 837755302262030364) (lf 12416589993) (lf 12416589993)) (node (lf 13758931085) (lf 1135039059975962682) (lf 13758931085) (lf 13758931085)) (node (lf 13355992209000642732130) (lf 8781343810401557757964) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3424567) (lf 9445777922907221852254) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 155655) (lf 155655)) (node (lf 59926672416781) (lf 1134999474738790440) (lf 59926672416781) (lf 59926672416781)) (node (lf 184724396580942) (lf 1117009269243183188) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104396091627) (lf 8117450174931155845132) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 96767761850504) (lf 3309953) (lf 96767761850504) (lf 96767761850504)) (node (lf 1515701) (lf 1080949682676662296) (lf 1515701) (lf 1515701)) (node (lf 9224371956933029675162) (lf 98415686582284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1859763) (lf 140750642741316) (lf 1859763) (lf 1859763))) (node (node (lf 981886983952621714) (lf 1008913530189774888) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11658630516849915559964) (lf 7822284264148849655836) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 8657838173) (lf 1071955129416925232) (lf 8657838173) (lf 8657838173)) (node (lf 139105067180253) (lf 8707655924293503942688) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 106113677893777) (lf 1008922877850550356) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 1080969475228434476) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 8781370829800298774536) (lf 131407143526599) (lf 131407143526599)) (node (lf 141303419248833) (lf 1153029265336959044) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4765048839) (lf 3195229) (lf 4765048839) (lf 4765048839)) (node (lf 11879702695) (lf 109963646206010) (lf 11879702695) (lf 11879702695)) (node (lf 14832804051) (lf 1144050658216755320) (lf 14832804051) (lf 14832804051)) (node (lf 1957999) (lf 1152998479011381260) (lf 1957999) (lf 1957999))) (node (node (lf 14295474329) (lf 123154966773771) (lf 14295474329) (lf 14295474329)) (node (lf 2023575) (lf 7896161310237346398232) (lf 2023575) (lf 2023575)) (node (lf 139103322218709) (lf 12013797408) (lf 139103322218709) (lf 139103322218709)) (node (lf 16712114389) (lf 129757136912476) (lf 16712114389) (lf 16712114389))) (node (node (lf 14832345243) (lf 131954482970668) (lf 14832345243) (lf 14832345243)) (node (lf 12819325103) (lf 9298167905236374257692) (lf 12819325103) (lf 12819325103)) (node (lf 140752589668512) (lf 1112510067527876678) (lf 140752589668512) (lf 140752589668512)) (node (lf 115457138711701987074490430) (lf 990879885126402080) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15369412781) (lf 1135030264486920288) (lf 15369412781) (lf 15369412781)) (node (lf 128106595147913) (lf 9372080991117006307372) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608659657) (lf 1152996279988125704) (lf 128108608659657) (lf 128108608659657)) (node (lf 3178765) (lf 8560280150977884684358) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110511187370119) (lf 3539303) (lf 110511187370119) (lf 110511187370119)) (node (lf 1369129474381414440) (lf 123158725263456) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1108003719927611542) (lf 9298276029010826690656) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372026984762365821102) (lf 120956614574106) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429642899) (lf 109964250251288) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 9371657643955939688476) (lf 12953526441) (lf 12953526441)) (node (lf 53332690001951) (lf 14899634270) (lf 53332690001951) (lf 53332690001951)) (node (lf 8121131113) (lf 8560009910810986151962) (lf 8121131113) (lf 8121131113))) (node (node (lf 122608365609119) (lf 1116999922052169780) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115691323553) (lf 9371720695450234617886) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134604255219359170628) (lf 1153049059969204328) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 70927023841377) (lf 882802289357127728) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1384489) (lf 1144052856904466556) (lf 1384489) (lf 1384489)) (node (lf 1679555) (lf 9150620987438333214772) (lf 1679555) (lf 1679555)) (node (lf 132506789159081) (lf 129751768203276) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522857) (lf 1071978764487606352) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1206988891270258698) (lf 3252619) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 132504104607913) (lf 1117015862554853472) (lf 132504104607913) (lf 132504104607913)) (node (lf 1549304248956256280) (lf 98415418146824) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1153054011597586608) (lf 107763951239216) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12416458905) (lf 1008913529384468508) (lf 12416458905) (lf 12416458905)) (node (lf 3959857197) (lf 9150359765465805717532) (lf 3959857197) (lf 3959857197)) (node (lf 9371954918371161194654) (lf 1112510064575086618) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980599019) (lf 8117459189826991996954) (lf 16980599019) (lf 16980599019))) (node (node (lf 10625612834976808796184) (lf 131954483134528) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 811075) (lf 1117002670025932840) (lf 811075) (lf 811075)) (node (lf 16443613413) (lf 96766150443016) (lf 16443613413) (lf 16443613413)) (node (lf 141304359002305) (lf 1071953475720052784) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15637881001) (lf 963856091828633628) (lf 15637881001) (lf 15637881001)) (node (lf 1062970472097415308) (lf 1117002671636545600) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1941739) (lf 720652911562194956) (lf 1941739) (lf 1941739)) (lf 3178813)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 15906250925) (lf 109962706681900) (lf 15906250925) (lf 15906250925)) (node (lf 14295916691) (lf 1117010368754810966) (lf 14295916691) (lf 14295916691)) (node (lf 132507057823917) (lf 8781532961585907662860) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269907) (lf 86871082819614) (lf 1269907) (lf 1269907)) (node (lf 1564857) (lf 6862999526919656341528) (lf 1564857) (lf 1564857)) (node (lf 68725987057749) (lf 1112511163147206668) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389599349) (lf 127556637229126) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129505521691) (lf 1116999921246863400) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564735) (lf 1008916278163537948) (lf 1564735) (lf 1564735)) (node (lf 70925010313249) (lf 135802840023108) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104664527069) (lf 8117450185926272122912) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123705863905425) (lf 1135023667417153620) (lf 123705863905425) (lf 123705863905425)) (node (lf 12027736550504384708614) (lf 1008916279237279788) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076843046387410583718) (lf 8707655911099364409352) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9482770506746634698944) (lf 8781650085962545086532) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13355901063) (lf 3162463) (lf 13355901063) (lf 13355901063)) (node (lf 131404458762415) (lf 1116994971833925690) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443482325) (lf 1080987070099095636) (lf 16443482325) (lf 16443482325)) (node (lf 13503516619794991923246) (lf 9445723834631716569100) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 116558702772370) (lf 126456924602470) (lf 116558702772370) (lf 116558702772370)) (node (lf 3825639449) (lf 1080981568514342936) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218653) (lf 13153894451) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549813) (lf 129757271130206) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506840682637) (lf 878307492130979886) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114325167) (lf 9298185919634883772444) (lf 17114325167) (lf 17114325167)) (node (lf 106993846205060452603936802) (lf 127555362160720) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 141304358887615) (lf 8191345248612301635616) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15302295724) (lf 1117018065000661092) (lf 15302295724) (lf 15302295724)) (node (lf 1044945627757707400) (lf 8264979113515059462196) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404841) (lf 9445732839631948070920) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293453) (lf 8560289158177139441734) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110512261177481) (lf 3195245) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524493969) (lf 136352864796792) (lf 97318524493969) (lf 97318524493969)) (node (lf 8120885333) (lf 1117024664285020260) (lf 8120885333) (lf 8120885333)) (node (lf 141303419363565) (lf 130852219371546) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7895918115861830975622) (lf 1035935126880305176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 8412471988117571960860) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664186958) (lf 15838576691) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141303956283625) (lf 792718202181648410) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8191210140627843104918) (lf 109964250529850) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695665) (lf 1080987066475216926) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108474425541) (lf 5682227753418909384712) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023611969) (lf 8707746005082144538672) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10920940896786848227366) (lf 1008889889079164952) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1794255) (lf 9298023806540972556346) (lf 1794255) (lf 1794255)) (node (lf 8855486620552901755048) (lf 6493947545257412608012) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211569) (lf 1153051255569743952) (lf 3211569) (lf 3211569)))) (node (node (node (lf 94568470151309) (lf 3473785) (lf 94568470151309) (lf 94568470151309)) (node (lf 8855301943827497320616) (lf 131956831551590) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6376087579) (lf 1112511162878771208) (lf 6376087579) (lf 6376087579)) (node (lf 2023669) (lf 122057602613296) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 1116999920441557020) (lf 1269787) (lf 1269787)) (node (lf 8389091373) (lf 7084360458003596869660) (lf 8389091373) (lf 8389091373)) (node (lf 1843297) (lf 1112510064977739808) (lf 1843297) (lf 1843297)) (node (lf 17114816731) (lf 1062934181703188506) (lf 17114816731) (lf 17114816731))) (node (node (lf 10625756967207516225560) (lf 116561655914580) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1859779) (lf 1080990365681238056) (lf 1859779) (lf 1859779)) (node (lf 1892455) (lf 120955406614536) (lf 1892455) (lf 1892455)) (node (lf 141304358904033) (lf 891820483728162884) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8560118009301034123400) (lf 1116978479159509020) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7449747535) (lf 1080987068756918336) (lf 7449747535) (lf 7449747535)) (node (lf 1925347) (lf 8707583855704349605900) (lf 1925347) (lf 1925347)) (lf 3309885)))) (node (node (node (node (lf 872488965) (lf 3178833) (lf 872488965) (lf 872488965)) (node (lf 11879686285) (lf 109962840899630) (lf 11879686285) (lf 11879686285)) (node (lf 8043744303020015894674) (lf 1144037464077221984) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104127590573) (lf 8191246158425383026700) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161240211) (lf 107214464483380) (lf 14161240211) (lf 14161240211)) (node (lf 1564851) (lf 8264979098121896673304) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441861204) (lf 1112518859728715788) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389566565) (lf 14764703824) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214830093) (lf 878304193461829676) (lf 2214830093) (lf 2214830093)) (node (lf 4228341791) (lf 1117002669220626460) (lf 4228341791) (lf 4228341791)) (node (lf 70925010214945) (lf 1112516664463523908) (lf 70925010214945) (lf 70925010214945)) (node (lf 1153060609606910172) (lf 8781532972581023940640) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8264866511433774596240) (lf 1117010368419266646) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 127008023044231) (lf 8265105209906579554348) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500755045) (lf 891787498379329544) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 9445795923012080205892) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188963496369373188) (lf 3195235) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1450033) (lf 963875883037933632) (lf 1450033) (lf 1450033)) (node (lf 5839151175) (lf 8412724221582542372950) (lf 5839151175) (lf 5839151175)) (node (lf 132507192058031) (lf 8781695091172493295628) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 136352529252472) (lf 1237015) (lf 1237015)) (node (lf 8120705081) (lf 9298167903037351002136) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811344076) (lf 13289021510) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 991351) (lf 130857453863016) (lf 991351) (lf 991351))) (node (node (lf 52229017165851) (lf 1116999921649516590) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592305) (lf 9298194926834138529820) (lf 4362592305) (lf 4362592305)) (node (lf 1876069) (lf 140754065293392) (lf 1876069) (lf 1876069)) (node (lf 140203773386943) (lf 9445723845626832846880) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6912598055) (lf 1117019164512288870) (lf 6912598055) (lf 6912598055)) (node (lf 647235) (lf 8265006135112823734324) (lf 647235) (lf 647235)) (node (lf 136905372803301) (lf 87970325725196) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440927) (lf 9445777909713082318918) (lf 3440927) (lf 3440927)))) (node (node (node (lf 900812294115631238) (lf 3342701) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 132503030849681) (lf 1135023663994601556) (lf 132503030849681) (lf 132503030849681)) (node (lf 8120885273) (lf 1144052859924365436) (lf 8120885273) (lf 8120885273)) (node (lf 141303419363505) (lf 108862389141536) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 31338296188937) (lf 878300893853155356) (lf 31338296188937) (lf 31338296188937)) (node (lf 11585104751532957909018) (lf 9297915703657241051164) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862871) (lf 15973376110) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153058410315284664) (lf 7305793443383040573466) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1318945) (lf 1135014320964337722) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119024) (lf 8486313014205142695976) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789637) (lf 630578719991365640) (lf 15369789637) (lf 15369789637)) (node (lf 70926620958785) (lf 8191246178216592326704) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11879653543) (lf 711654512695427100) (lf 11879653543) (lf 11879653543)) (node (lf 1925339) (lf 1080987068354265146) (lf 1925339) (lf 1925339)) (node (lf 1925227) (lf 8117261023746805940236) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 9445732885811436437596) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112161730035853) (lf 3416479) (lf 112161730035853) (lf 112161730035853)) (node (lf 434227) (lf 1135043455203901560) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 16577036300) (lf 14832853203) (lf 14832853203)) (node (lf 2007219) (lf 140749300564016) (lf 2007219) (lf 2007219))) (node (node (lf 85232590831888008332066826) (lf 109964250300446) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8389140533) (lf 7084387479601361141788) (lf 8389140533) (lf 8389140533)) (node (lf 53332690051105) (lf 1112496871911751728) (lf 53332690051105) (lf 53332690051105)) (node (lf 2072701) (lf 8560280126788628873242) (lf 2072701) (lf 2072701))) (node (node (lf 88521357598865) (lf 126457260564582) (lf 88521357598865) (lf 88521357598865)) (node (lf 1459221259480481796) (lf 6862999537914772619308) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 108203214782563847118798918) (lf 130851011411976) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 141304224751841) (lf 8707755023276515573828) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 12483674284) (lf 1008893187614048286) (lf 12483674284) (lf 12483674284)) (node (lf 14966972615) (lf 1117024661869101120) (lf 14966972615) (lf 14966972615)) (node (lf 59930565189677) (lf 7305703363693911605260) (lf 59930565189677) (lf 59930565189677)) (lf 3522881))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 109962438246440) (lf 1417261) (lf 1417261)) (node (lf 184724396580942) (lf 9372081002112122585152) (lf 184724396580942) (lf 184724396580942)) (node (lf 1639378441399517228) (lf 8781442889593360089100) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 87970662154376) (lf 3539327) (lf 87970662154376) (lf 87970662154376)) (node (lf 1466515) (lf 7084252369413516525592) (lf 1466515) (lf 1466515)) (node (lf 14967070875) (lf 1112485874379390988) (lf 14967070875) (lf 14967070875)) (node (lf 2056403) (lf 127556503011396) (lf 2056403) (lf 2056403))) (node (node (lf 981871590655615122) (lf 878307491728326696) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8389042221) (lf 1080966175619760156) (lf 8389042221) (lf 8389042221)) (node (lf 53332689952801) (lf 1112510066051481648) (lf 53332689952801) (lf 53332689952801)) (node (lf 8389501021) (lf 792721500716531744) (lf 8389501021) (lf 8389501021))) (node (node (lf 123708011454623) (lf 138551888470140) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026932878649893058) (lf 9297996777246626889772) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407277777095) (lf 720650712538939400) (lf 131407277777095) (lf 131407277777095)) (node (lf 141303956250849) (lf 1044942872669454404) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 2617319431) (lf 3342673) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060967) (lf 131953476108340) (lf 61026184060967) (lf 61026184060967)) (node (lf 7852499029) (lf 1117019164847833190) (lf 7852499029) (lf 7852499029)) (node (lf 9298240007368015970476) (lf 990868890010124300) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295474323) (lf 13423370384) (lf 14295474323) (lf 14295474323)) (node (lf 2023615) (lf 1008916277895102488) (lf 2023615) (lf 2023615)) (node (lf 139103322218715) (lf 10335182874) (lf 139103322218715) (lf 139103322218715)) (node (lf 7852433461) (lf 17180917840) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521223397517) (lf 1008913530458210348) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575599) (lf 9371909845535072895004) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668572) (lf 1153057307447263300) (lf 140752589668572) (lf 140752589668572)) (node (lf 115457138711704186634747966) (lf 8707755003485306273824) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12148121769) (lf 131956428505155) (lf 12148121769) (lf 12148121769)) (node (lf 8486466157489704943750) (lf 9371954890327439704108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621353597059760168) (lf 9445624753240890982408) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3227913) (lf 1071965570347958342) (lf 3227913) (lf 3227913)))) (node (node (node (lf 92918464454791) (lf 3359079) (lf 92918464454791) (lf 92918464454791)) (node (lf 11215908654132681343016) (lf 1144019868133081152) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122609976533143) (lf 1117024664016584800) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372026984762366017742) (lf 107762474844186) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268893319) (lf 878294296514854936) (lf 10268893319) (lf 10268893319)) (node (lf 12416622761) (lf 8412426952121298173980) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976408625308) (lf 2023504) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2023655) (lf 7231844337501482516506) (lf 2023655) (lf 2023655))) (node (node (lf 105014166282395) (lf 1008913530995081268) (lf 105014166282395) (lf 105014166282395)) (node (lf 8657575969) (lf 7895981169550786134046) (lf 8657575969) (lf 8657575969)) (node (lf 64328745918533) (lf 1112516666208354398) (lf 64328745918533) (lf 64328745918533)) (node (lf 9408965512754617893054) (lf 8781713116566119088160) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15503581351) (lf 139654084452478) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 1080981570393391156) (lf 876635) (lf 876635)) (node (lf 128108474212521) (lf 120955675049996) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408169) (lf 1062970465587003472) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 1026943870007279712) (lf 132504104607917) (lf 132504104607917)) (node (lf 1549304248956272724) (lf 16577003528) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1085498367919587504) (lf 129753110380576) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10268893321) (lf 954870333855924252) (lf 10268893321) (lf 10268893321)) (node (lf 4362559533) (lf 7822194192156302082076) (lf 4362559533) (lf 4362559533)) (node (lf 140202699579551) (lf 891811142845382682) (lf 140202699579551) (lf 140202699579551)) (node (lf 8389615675) (lf 8781532969282489057306) (lf 8389615675) (lf 8389615675))) (node (node (lf 35736342732825) (lf 1008913531800387648) (lf 35736342732825) (lf 35736342732825)) (node (lf 1597507) (lf 1026930677478359080) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 9445363544462503018504) (lf 16443580645) (lf 16443580645)) (node (lf 141304359002361) (lf 999895880608383024) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11879653513) (lf 864776900026302492) (lf 11879653513) (lf 11879653513)) (node (lf 15906611405) (lf 9298276008120105762874) (lf 15906611405) (lf 15906611405)) (node (lf 16040960235) (lf 9445426597056309575692) (lf 16040960235) (lf 16040960235)) (node (lf 3473719) (lf 8781713150650979549278) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286727) (lf 3211591) (lf 286727) (lf 286727)) (node (lf 7315234829) (lf 810742500590780460) (lf 7315234829) (lf 7315234829)) (node (lf 22549364817) (lf 1144030867007455316) (lf 22549364817) (lf 22549364817)) (node (lf 139104127639725) (lf 8191237151226128269324) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 792721505079361672) (lf 16107724811) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 2007221) (lf 9150287705672744402968) (lf 2007221) (lf 2007221)) (node (lf 1810525) (lf 135799081926668) (lf 1810525) (lf 1810525)) (node (lf 1728691) (lf 13288210502) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 1026927928699289640) (lf 1286173) (lf 1286173)) (node (lf 11658900736126495391788) (lf 7896071240443822080028) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 6510321697) (lf 891820490371940420) (lf 6510321697) (lf 6510321697)) (node (lf 141304224719085) (lf 8781442900588476366880) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123705863938193) (lf 1035944475614822484) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736550504854511682) (lf 9150449846254446313516) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131407143297191) (lf 9445453616455050592264) (lf 131407143297191) (lf 131407143297191)) (node (lf 9482770506747171700960) (lf 8560280149878373056580) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 10134560903) (lf 3277149) (lf 10134560903) (lf 10134560903)) (node (lf 12819243183) (lf 954865385248292922) (lf 12819243183) (lf 12819243183)) (node (lf 14295916741) (lf 8265105231896812109908) (lf 14295916741) (lf 14295916741)) (node (lf 69826438324327) (lf 8191345237617185357836) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14295670937) (lf 123154966773827) (lf 14295670937) (lf 14295670937)) (node (lf 9076653869361316282518) (lf 8265096191712208519192) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890928797) (lf 16577200160) (lf 123709890928797) (lf 123709890928797)) (node (lf 16712114357) (lf 130856648556636) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506572230797) (lf 1116999921515298860) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325087) (lf 9371954881531346681884) (lf 12819325087) (lf 12819325087)) (node (lf 140752589652128) (lf 1112511167039520838) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358985967) (lf 999887084515360800) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12081004712) (lf 1144037463741677664) (lf 12081004712) (lf 12081004712)) (node (lf 128106595131529) (lf 8486313017503677579310) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608659625) (lf 8191345235418162102280) (lf 128108608659625) (lf 128108608659625)) (node (lf 3195149) (lf 8707854103567829532742) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110512261111943) (lf 3309929) (lf 110512261111943) (lf 110512261111943)) (node (lf 106114751783085) (lf 125357748519012) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568553853078) (lf 9372063005305799114848) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372026984762097385646) (lf 122056126218266) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671546503) (lf 954870333587488792) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 6346436651858344083484) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701855) (lf 16577708126) (lf 69825498701855) (lf 69825498701855)) (node (lf 8658034793) (lf 8707583863400931000346) (lf 8658034793) (lf 8658034793))) (node (node (lf 122606218076311) (lf 1135014320561684532) (lf 122606218076311) (lf 122606218076311)) (node (lf 141300197744817) (lf 8486313008707584557086) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134604257418382426180) (lf 1153052358504087662) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 70927023841345) (lf 8117450194722365145136) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 26940786663433) (lf 702645114417414168) (lf 26940786663433) (lf 26940786663433)) (node (lf 1794253) (lf 1135039059573309492) (lf 1794253) (lf 1794253)) (node (lf 136904835670185) (lf 130851279847436) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408175) (lf 1153043558988234832) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9887652997285959254020) (lf 3375481) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 132503030800529) (lf 1135030261064368224) (lf 132503030800529) (lf 132503030800529)) (node (lf 1794139) (lf 135798813491208) (lf 1794139) (lf 1794139)) (node (lf 958563) (lf 108863462883376) (lf 958563) (lf 958563))) (node (node (lf 12416393353) (lf 1035935127148740636) (lf 12416393353) (lf 12416393353)) (node (lf 3959857181) (lf 9297933718055750565916) (lf 3959857181) (lf 3959857181)) (node (lf 9371954918371161129118) (lf 999897533902471194) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16980599003) (lf 8191246166121964421146) (lf 16980599003) (lf 16980599003))) (node (node (lf 10625756950164884652056) (lf 1116999922857476160) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1614019) (lf 1080987067146305576) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 107761266884616) (lf 15906676933) (lf 15906676933)) (node (lf 141304358969585) (lf 8191345257408394657840) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 15637749897) (lf 1008892088102420508) (lf 15637749897) (lf 15637749897)) (node (lf 1695823) (lf 1135017070146060352) (lf 1695823) (lf 1695823)) (node (lf 16040943843) (lf 8117288045344570212364) (lf 16040943843) (lf 16040943843)) (lf 3195197)))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 1597575) (lf 1597575)) (node (lf 1417357) (lf 1008900884195442732) (lf 1417357) (lf 1417357)) (node (lf 14698602707) (lf 131956429357152) (lf 14698602707) (lf 14698602707)) (node (lf 139104396091565) (lf 9445615748240659480588) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1728659) (lf 107213659177000) (lf 1728659) (lf 1728659)) (node (lf 1515687) (lf 8264952076524132401176) (lf 1515687) (lf 1515687)) (node (lf 53332555767837) (lf 1112516660705427468) (lf 53332555767837) (lf 53332555767837)) (node (lf 8121131109) (lf 129755660517446) (lf 8121131109) (lf 8121131109))) (node (node (lf 1946378253) (lf 1135014319756378152) (lf 1946378253) (lf 1946378253)) (node (lf 4362592315) (lf 1026930676673052700) (lf 4362592315) (lf 4362592315)) (node (lf 8657838161) (lf 1112510067393658948) (lf 8657838161) (lf 8657838161)) (node (lf 9445872513900345131228) (lf 8191237162221244547104) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 123708011454617) (lf 1008923977362178134) (lf 123708011454617) (lf 123708011454617)) (node (lf 127008023060679) (lf 131954818514988) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266164902) (lf 8117450172732132589576) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9482770504547611443392) (lf 8707908145663846449220) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 13356032135) (lf 3211615) (lf 13356032135) (lf 13356032135)) (node (lf 16040452263) (lf 1135009370343440442) (lf 16040452263) (lf 16040452263)) (node (lf 16443416773) (lf 9150593983432754987092) (lf 16443416773) (lf 16443416773)) (node (lf 13503584176538449985582) (lf 8707863078881247084556) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 116560313385106) (lf 16107307019) (lf 116560313385106) (lf 116560313385106)) (node (lf 8120639541) (lf 9150548914451132366872) (lf 8120639541) (lf 8120639541)) (node (lf 139103053717709) (lf 13154803780) (lf 139103053717709) (lf 139103053717709)) (node (lf 16443547861) (lf 130856782774366) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832345229) (lf 109964250431534) (lf 14832345229) (lf 14832345229)) (node (lf 17114325151) (lf 9371972895929856196636) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 135805256138832) (lf 15504023779) (lf 15504023779)) (node (lf 141304358756543) (lf 8560280130087163756576) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 125356406571176) (lf 1135032463510175844) (lf 125356406571176) (lf 125356406571176)) (node (lf 1044945627757707400) (lf 1080966177230372916) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835915977) (lf 9445795890026731372552) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326221) (lf 8707863110767084290118) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110512261243017) (lf 3244397) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030849705) (lf 138551888052348) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839167513) (lf 1117024664419237990) (lf 5839167513) (lf 5839167513)) (node (lf 132507192107185) (lf 140747824168986) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1253401) (lf 131954482806808) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 8486258964412544385052) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 15839158380) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141303956185273) (lf 8117360110635189665818) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 999903581619609754) (lf 1035935129162006586) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 141300197695649) (lf 1144046257351671838) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638241507) (lf 5903588682303826657288) (lf 15638241507) (lf 15638241507)) (node (lf 70926889590881) (lf 8781532981377116962864) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10920940896786378440712) (lf 131951597060120) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1925327) (lf 1008916280176803898) (lf 1925327) (lf 1925327)) (node (lf 9150634525732254580904) (lf 7231817308207136849932) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309873) (lf 1153052355081388112) (lf 3309873) (lf 3309873)))) (node (node (node (lf 112160656195725) (lf 3539321) (lf 112160656195725) (lf 112160656195725)) (node (lf 8855234388183685070992) (lf 136355549151352) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107586587) (lf 9395658764) (lf 6107586587) (lf 6107586587)) (node (lf 2056437) (lf 127555160834096) (lf 2056437) (lf 2056437))) (node (node (lf 32437673631771) (lf 1135014318951071772) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389091357) (lf 900818891990007836) (lf 8389091357) (lf 8389091357)) (node (lf 6510338141) (lf 1112511164489383968) (lf 6510338141) (lf 6510338141)) (node (lf 17114816699) (lf 1071941381092147226) (lf 17114816699) (lf 17114816699))) (node (node (lf 10625756967207516209176) (lf 117661167542358) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1613893) (lf 1117024660258488360) (lf 1613893) (lf 1613893)) (node (lf 57731273482311) (lf 122054918258696) (lf 57731273482311) (lf 57731273482311)) (node (lf 141304358904001) (lf 8117459212916736180292) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 12550791341) (lf 1134992877669023772) (lf 12550791341) (lf 12550791341)) (node (lf 6375989319) (lf 9150593972437638709312) (lf 6375989319) (lf 6375989319)) (node (lf 2056427) (lf 8781370831999322030092) (lf 2056427) (lf 2056427)) (lf 3326269)))) (node (node (node (node (lf 4630585349) (lf 3211601) (lf 4630585349) (lf 4630585349)) (node (lf 15906250925) (lf 131953073455150) (lf 15906250925) (lf 15906250925)) (node (lf 1744981) (lf 1035953272043389028) (lf 1744981) (lf 1744981)) (node (lf 130307497500845) (lf 8560181039900245147660) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10537345171) (lf 107214867136570) (lf 10537345171) (lf 10537345171)) (node (lf 1466535) (lf 8486340027006813945880) (lf 1466535) (lf 1466535)) (node (lf 12839366271999406669852) (lf 1071955127001006092) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389566549) (lf 14898937936) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129505521677) (lf 878307491996762156) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228243487) (lf 1135017067730141212) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490653) (lf 1112518863486812228) (lf 141302345490653) (lf 141302345490653)) (node (lf 1139548161054703836) (lf 9445615759235775758368) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8265006124671624773784) (lf 1135024766928781398) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8486466157489772093634) (lf 1080981569856520236) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731273498665) (lf 8117459179931387346952) (lf 57731273498665) (lf 57731273498665)) (node (lf 3547567) (lf 990900775847329862) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972292462395396) (lf 3375461) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 26941189365801) (lf 1008911879311720512) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376054855) (lf 1080987070233313366) (lf 6376054855) (lf 6376054855)) (node (lf 140203907735759) (lf 9445777877827245113356) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080579607) (lf 138551552508028) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 1117024659184746520) (lf 3825541145) (lf 3825541145)) (node (lf 8265136760400524181660) (lf 16577511494) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1040503) (lf 140753058660456) (lf 1040503) (lf 1040503))) (node (node (lf 52228882915351) (lf 1135014320159031342) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362543153) (lf 1117024659453181980) (lf 4362543153) (lf 4362543153)) (node (lf 59930430972003) (lf 1112511168515915868) (lf 59930430972003) (lf 59930430972003)) (node (lf 9445881521099734106334) (lf 8781650066171335786528) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11745435815) (lf 1135033563021803622) (lf 11745435815) (lf 11745435815)) (node (lf 745551) (lf 1080969475765305396) (lf 745551) (lf 745551)) (node (lf 132506789388489) (lf 96766418878476) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211553) (lf 8781713137456840015942) (lf 3211553) (lf 3211553)))) (node (node (node (lf 900812294652502150) (lf 3285391) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 106114751766697) (lf 1144030863249358932) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120967253) (lf 630578718045208584) (lf 8120967253) (lf 8120967253)) (node (lf 141303419347177) (lf 10738073632) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2214797321) (lf 878304192388087836) (lf 2214797321) (lf 2214797321)) (node (lf 12819325083) (lf 6641602571436743295004) (lf 12819325083) (lf 12819325083)) (node (lf 123710025162911) (lf 16577839214) (lf 123710025162911) (lf 123710025162911)) (node (lf 1121531563521933496) (lf 882790194729222170) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18144022470681) (lf 1144021520219095098) (lf 18144022470681) (lf 18144022470681)) (node (lf 1153027620231119008) (lf 9297996775047603634216) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 134706081112293) (lf 8117197971152999383048) (lf 134706081112293) (lf 134706081112293)) (node (lf 14167680482238421467232) (lf 8560181059691454447664) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 11342766217) (lf 756690508969213980) (lf 11342766217) (lf 11342766217)) (node (lf 1053962173398220994) (lf 9298167921729048674362) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 7449976939) (lf 8191048000041778364428) (lf 7449976939) (lf 7449976939)) (node (lf 3473717) (lf 8707908158857985982556) (lf 3473717) (lf 3473717)))) (node (node (node (lf 88520417976457) (lf 3359103) (lf 88520417976457) (lf 88520417976457)) (node (lf 483379) (lf 1144050654458658936) (lf 483379) (lf 483379)) (node (lf 16846135515) (lf 806229005090111500) (lf 16846135515) (lf 16846135515)) (node (lf 2056439) (lf 108864805060676) (lf 2056439) (lf 2056439))) (node (node (lf 85232590957989897477251082) (lf 963877533244899358) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362444829) (lf 900822190524940316) (lf 4362444829) (lf 4362444829)) (node (lf 6510338129) (lf 891811144321777712) (lf 6510338129) (lf 6510338129)) (node (lf 8389615725) (lf 8707854079378573721626) (lf 8389615725) (lf 8389615725))) (node (node (lf 106113677910169) (lf 16107765771) (lf 106113677910169) (lf 106113677910169)) (node (lf 125907840344261) (lf 7084360466799689891884) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 140746616209416) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224751809) (lf 8781541999571487998020) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15704899756) (lf 131951999713310) (lf 15704899756) (lf 15704899756)) (node (lf 16040714439) (lf 1135039060378615872) (lf 16040714439) (lf 16040714439)) (node (lf 68726792478765) (lf 792710505600253964) (lf 68726792478765) (lf 68726792478765)) (lf 3547567))))) (node (node (node (node (node (lf 548869) (lf 3293509) (lf 548869) (lf 548869)) (node (lf 3288702989) (lf 1008898685172187176) (lf 3288702989) (lf 3288702989)) (node (lf 22549241934) (lf 1008922878186094676) (lf 22549241934) (lf 22549241934)) (node (lf 13429788191944845590572) (lf 7305793435686459179020) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 96766755176584) (lf 3211649) (lf 96766755176584) (lf 96766755176584)) (node (lf 1482805) (lf 7895909108658213191704) (lf 1482805) (lf 1482805)) (node (lf 14698569883) (lf 882803942651101196) (lf 14698569883) (lf 14698569883)) (node (lf 2056371) (lf 129755526299716) (lf 2056371) (lf 2056371))) (node (node (lf 981886983952629915) (lf 109964250382376) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389042205) (lf 9150422815860589019164) (lf 8389042205) (lf 8389042205)) (node (lf 70925010329633) (lf 1112516663121346608) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224768237) (lf 8117360113933724549152) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88521223381137) (lf 139651400097918) (lf 88521223381137) (lf 88521223381137)) (node (lf 1026937276696404162) (lf 900825490133614636) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 131407277777063) (lf 8117288043145546956808) (lf 131407277777063) (lf 131407277777063)) (node (lf 141303956250817) (lf 1062957271447371844) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 4764803079) (lf 3227993) (lf 4764803079) (lf 4764803079)) (node (lf 61027123601455) (lf 1135006071808557108) (lf 61027123601455) (lf 61027123601455)) (node (lf 64327672045637) (lf 136355549610104) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298226494919463764140) (lf 1044912086343876620) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295670931) (lf 116561319952468) (lf 14295670931) (lf 14295670931)) (node (lf 1368215) (lf 1117002668952191000) (lf 1368215) (lf 1368215)) (node (lf 139103053766869) (lf 12013748250) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980582645) (lf 122060555403356) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506840682651) (lf 1026927928967725100) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575583) (lf 1080987066340999196) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095008) (lf 108863664291910) (lf 123709958095008) (lf 123709958095008)) (node (lf 115457138711704186634616894) (lf 8781541979780278698016) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15369347241) (lf 131956429316192) (lf 15369347241) (lf 15369347241)) (node (lf 128106595147973) (lf 9298276000423524368428) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361843598295080) (lf 990866690986868744) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3293449) (lf 1153030364848586822) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110510650499207) (lf 3408231) (lf 110510650499207) (lf 110510650499207)) (node (lf 1369121227842879528) (lf 116561655496788) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1108007568553951430) (lf 1135039062526099552) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372026984762366017710) (lf 108861986488346) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14429659287) (lf 878296495538143256) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 1080950782456741916) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 14765416540) (lf 1826911) (lf 1826911)) (node (lf 2023639) (lf 720660608143589402) (lf 2023639) (lf 2023639))) (node (node (lf 122606352326811) (lf 1035935128759353396) (lf 122606352326811) (lf 122606352326811)) (node (lf 70922862469153) (lf 8264916051025648255006) (lf 70922862469153) (lf 70922862469153)) (node (lf 13134604257418583777378) (lf 1153057309192093790) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 2105473) (lf 9445795903220870905888) (lf 2105473) (lf 2105473))) (node (node (lf 15503515783) (lf 1135043458626453624) (lf 15503515783) (lf 15503515783)) (node (lf 12175328519692063621130) (lf 1080987067951611956) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 136905372803273) (lf 122055186694156) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424553) (lf 1153042459476590672) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1206980094170578948) (lf 3424627) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 132503030833297) (lf 1035951069262037088) (lf 132503030833297) (lf 132503030833297)) (node (lf 1549291054145634328) (lf 1112477078017802248) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1153054011731837104) (lf 130852622024736) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 88520954929289) (lf 963877533110681628) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362559517) (lf 7895981168451274506268) (lf 4362559517) (lf 4362559517)) (node (lf 9371954918371161194702) (lf 1112497969947000858) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8523833435) (lf 9445615755937240875034) (lf 8523833435) (lf 8523833435))) (node (node (lf 53330676293661) (lf 1026927930309902400) (lf 53330676293661) (lf 53330676293661)) (node (lf 565315) (lf 1035937876733116456) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 84671522357256) (lf 15638241477) (lf 15638241477)) (node (lf 141304359002353) (lf 1044931877553176624) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15637815465) (lf 109961632940060) (lf 15637815465) (lf 15637815465)) (node (lf 14832738445) (lf 1008916280579457088) (lf 14832738445) (lf 14832738445)) (node (lf 15906726115) (lf 6493974566855176880140) (lf 15906726115) (lf 15906726115)) (lf 3522871)))) (node (node (node (node (lf 548871) (lf 3227975) (lf 548871) (lf 548871)) (node (lf 1450157) (lf 837764098355052588) (lf 1450157) (lf 1450157)) (node (lf 5839167571) (lf 1008923977697722454) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091621) (lf 8560172032700990390284) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1204243) (lf 107212585435160) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123072213014) (lf 8264916047727113371672) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718605909) (lf 990890333708189708) (lf 68725718605909) (lf 68725718605909)) (node (lf 9224480056518695862450) (lf 120959567364166) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888236557) (lf 1035935127954047016) (lf 18143888236557) (lf 18143888236557)) (node (lf 11658900736126495326236) (lf 1080969474154692636) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 70925010313297) (lf 1112497972765573188) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224719069) (lf 7305793446681575456800) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 123708011454621) (lf 131955624009812) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027664488512300269574) (lf 9298023798844391161900) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266394310) (lf 7231916385199915925512) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 9482770506747171700928) (lf 8707854102468317904964) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 11208302727) (lf 3293533) (lf 11208302727) (lf 11208302727)) (node (lf 16040468655) (lf 1008908580776837178) (lf 16040468655) (lf 16040468655)) (node (lf 134705007206597) (lf 1080981572540874836) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826438291503) (lf 8560280119092047478796) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14295670941) (lf 123158389719136) (lf 14295670941) (lf 14295670941)) (node (lf 1515577) (lf 9150539907251877609496) (lf 1515577) (lf 1515577)) (node (lf 139103322218701) (lf 12013928496) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980549861) (lf 140752253354076) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805813389) (lf 1135014320024813612) (lf 10805813389) (lf 10805813389)) (node (lf 17114325179) (lf 8486529180390187106332) (lf 17114325179) (lf 17114325179)) (node (lf 6913040483) (lf 1153030368271532102) (lf 6913040483) (lf 6913040483)) (node (lf 141304358985951) (lf 1071944679627030560) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15302230184) (lf 1035953271707844708) (lf 15302230184) (lf 15302230184)) (node (lf 127556839325892) (lf 1080987067548958766) (lf 127556839325892) (lf 127556839325892)) (node (lf 136905372803303) (lf 8707854069482969071624) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244301) (lf 8781641079862801956934) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92919001391241) (lf 3441003) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318524526737) (lf 126457260146790) (lf 97318524526737) (lf 97318524526737)) (node (lf 9076798001593970114710) (lf 9372081019704308629600) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372022478413690945710) (lf 127553684439066) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429708439) (lf 963877532842246168) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 6862945485923151052828) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451415) (lf 15570722920) (lf 69825364451415) (lf 69825364451415)) (node (lf 8121032761) (lf 7231916395095520575514) (lf 8121032761) (lf 8121032761))) (node (node (lf 855771900802187414) (lf 1144021519816441908) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 141300197744801) (lf 131954818400286) (lf 141300197744801) (lf 141300197744801)) (node (lf 13134604257418583777348) (lf 1153057310265835630) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 70927023808609) (lf 8191237171017337569328) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 31339370061833) (lf 864774701003046936) (lf 31339370061833) (lf 31339370061833)) (node (lf 1925325) (lf 9298276004821570879540) (lf 1925325) (lf 1925325)) (node (lf 9150666052579048063176) (lf 140746884644876) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440943) (lf 1071984262045827152) (lf 3440943) (lf 3440943)))) (node (node (node (lf 95118293082253) (lf 3408249) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607889) (lf 1144037460319125600) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376104027) (lf 1112510063367127048) (lf 6376104027) (lf 6376104027)) (node (lf 1007715) (lf 11811815472) (lf 1007715) (lf 1007715))) (node (node (lf 101715631349897) (lf 131954482839580) (lf 101715631349897) (lf 101715631349897)) (node (lf 8389091381) (lf 1080959578549895196) (lf 8389091381) (lf 8389091381)) (node (lf 9371954918370892693662) (lf 1112516661644951578) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980598971) (lf 990876586591518746) (lf 16980598971) (lf 16980598971))) (node (node (lf 87046201075363972919820312) (lf 1135014321366990912) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1630403) (lf 9298167911833444024360) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 108860778528776) (lf 16443547845) (lf 16443547845)) (node (lf 141304358969569) (lf 8560280138883256778800) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 128104984289417) (lf 1026906486611935260) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465223) (lf 1144024269400817728) (lf 5436465223) (lf 5436465223)) (node (lf 16846282987) (lf 8191075021639542636556) (lf 16846282987) (lf 16846282987)) (lf 3244349)))) (node (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (node (lf 1941677) (lf 131952939237420) (lf 1941677) (lf 1941677)) (node (lf 14430134419) (lf 1117015866312949856) (lf 14430134419) (lf 14430134419)) (node (lf 132507057627309) (lf 891789697402585100) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10403111059) (lf 107213927612460) (lf 10403111059) (lf 10403111059)) (node (lf 1515671) (lf 8486313005409049673752) (lf 1515671) (lf 1515671)) (node (lf 68725987057693) (lf 1062926485121556492) (lf 68725987057693) (lf 68725987057693)) (node (lf 8121131093) (lf 130855172161606) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129237069837) (lf 1144021519011135528) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362592303) (lf 1035937875927810076) (lf 4362592303) (lf 4362592303)) (node (lf 6510223393) (lf 1112511166905303108) (lf 6510223393) (lf 6510223393)) (node (lf 1153060609606975724) (lf 8560172043696106668064) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 123708011454609) (lf 1035945575126450262) (lf 123708011454609) (lf 123708011454609)) (node (lf 118210990497927) (lf 1135017068803883052) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870067985174806694) (lf 8191237149027105013768) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9482761497348356702400) (lf 8781695121958818873412) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 891803995751907463) (lf 3277151) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 16040583343) (lf 109964048859200) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269653364932) (lf 1080990368634028116) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140203907735787) (lf 8781650055176219508748) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 116560313417874) (lf 16107307075) (lf 116560313417874) (lf 116560313417874)) (node (lf 4362543145) (lf 1080987066072563736) (lf 4362543145) (lf 4362543145)) (node (lf 139103053717661) (lf 13154312260) (lf 139103053717661) (lf 139103053717661)) (node (lf 16443547829) (lf 140752387571806) (lf 16443547829) (lf 16443547829))) (node (node (lf 990879889489084556) (lf 1035935128356700206) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9371810785588751483038) (lf 1080990364875931676) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15772459235) (lf 130853897093200) (lf 15772459235) (lf 15772459235)) (node (lf 140204578824415) (lf 8707854082677108604960) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 3154452519) (lf 1144039662764933220) (lf 3154452519) (lf 3154452519)) (node (lf 127556839325832) (lf 9150422829054728552500) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835915945) (lf 9445804897225986129928) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162395) (lf 8781650087062056714310) (lf 3162395) (lf 3162395)))) (node (node (node (lf 756688309946753158) (lf 3260781) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 106114751783057) (lf 139651399680126) (lf 106114751783057) (lf 106114751783057)) (node (lf 8120967255) (lf 1135043461646352504) (lf 8120967255) (lf 8120967255)) (node (lf 141303419363561) (lf 96767761055776) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2214797335) (lf 1116999920173121560) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 1080956280014962716) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 15838666860) (lf 140202833862875) (lf 140202833862875)) (node (lf 1153058410315284712) (lf 8191147086930162090010) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 999903581619609750) (lf 131954483085370) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 141300197630113) (lf 1080958479843557416) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307497681093) (lf 7231754255613330292744) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926889590849) (lf 891809488611885104) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 89464347826477860678582280) (lf 1116976280136253464) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1794243) (lf 131954818629690) (lf 1794243) (lf 1794243)) (node (lf 9150666052579047833768) (lf 7305604284502109274124) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3326257) (lf 8707863122861712195676) (lf 3326257) (lf 3326257)))) (node (node (node (lf 112161729937549) (lf 3187075) (lf 112161729937549) (lf 112161729937549)) (node (lf 8855301943827497287824) (lf 138554572406908) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8255135771) (lf 12013633548) (lf 8255135771) (lf 8255135771)) (node (lf 2007267) (lf 129754184122416) (lf 2007267) (lf 2007267))) (node (node (lf 50031738740763) (lf 1144021518205829148) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362510381) (lf 8486313007608072929308) (lf 4362510381) (lf 4362510381)) (node (lf 53332690051153) (lf 1112516662047604768) (lf 53332690051153) (lf 53332690051153)) (node (lf 16846119099) (lf 1153006175592775706) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521357631633) (lf 123158725681248) (lf 88521357631633) (lf 88521357631633)) (node (lf 1459221260487139394) (lf 9298275998224501112872) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 61029942616135) (lf 127552476479496) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358772929) (lf 8191246189211708604484) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15772115117) (lf 954849992085504030) (lf 15772115117) (lf 15772115117)) (node (lf 7449731143) (lf 9298167925027583557696) (lf 7449731143) (lf 7449731143)) (node (lf 1941613) (lf 9445453618654073847820) (lf 1941613) (lf 1941613)) (lf 3350935)))) (node (node (node (node (lf 4630618117) (lf 3244369) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 837768496401563700) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241820755) (lf 131956697792612) (lf 6241820755) (lf 6241820755)) (node (lf 9298240007368016167116) (lf 8707754992490189996044) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12147957907) (lf 107215269789760) (lf 12147957907) (lf 12147957907)) (node (lf 1466519) (lf 9297996766251510611992) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441861148) (lf 1112519959240359948) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389566517) (lf 15570108496) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241394717) (lf 109964250415148) (lf 6241394717) (lf 6241394717)) (node (lf 8523341871) (lf 1144024266984898588) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212065) (lf 1071964475467087940) (lf 123710025212065) (lf 123710025212065)) (node (lf 1153060609204256988) (lf 891800692518862880) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 8265006124671624773776) (lf 1026943873429831776) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7896134315035445444742) (lf 9371909854331165917228) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500754985) (lf 8191246156226359771144) (lf 66527500754985) (lf 66527500754985)) (node (lf 3383707) (lf 999907975236288582) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188972293469052934) (lf 3391845) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 35737416622125) (lf 131954281414720) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976631495) (lf 9150593984532266614870) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203907735727) (lf 9445795892225754628108) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838725143) (lf 139651064135806) (lf 5838725143) (lf 5838725143)) (node (lf 8120639529) (lf 1135039057694261272) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344028) (lf 655411) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 974951) (lf 130857722298476) (lf 974951) (lf 974951))) (node (node (lf 86441664369572614550798358) (lf 878304193998700596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362543137) (lf 1135039057962696732) (lf 4362543137) (lf 4362543137)) (node (lf 59930162520133) (lf 1112516666074136668) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445881521099734106302) (lf 9445732852826087604256) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11342766215) (lf 1144040762276560998) (lf 11342766215) (lf 11342766215)) (node (lf 876623) (lf 9298023803242437673012) (lf 876623) (lf 876623)) (node (lf 132506789388457) (lf 107761535320076) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277089) (lf 9445795924111591833670) (lf 3277089) (lf 3277089)))) (node (node (node (lf 900812294652559497) (lf 3309935) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 97318390276241) (lf 1008923973939626070) (lf 97318390276241) (lf 97318390276241)) (node (lf 6510256153) (lf 806221308240166920) (lf 6510256153) (lf 6510256153)) (node (lf 132507057856689) (lf 120957017227296) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3825475609) (lf 878307490923020316) (lf 3825475609) (lf 3825475609)) (node (lf 16845856923) (lf 6862963500321660567580) (lf 16845856923) (lf 16845856923)) (node (lf 140202833862815) (lf 17181335680) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153058410315186360) (lf 8117450182627737239578) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 35736342749209) (lf 109964250579008) (lf 35736342749209) (lf 35736342749209)) (node (lf 1153027620231053472) (lf 8265006128515753967656) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 130307766132933) (lf 8190984947447971807240) (lf 130307766132933) (lf 130307766132933)) (node (lf 14167680482238421270592) (lf 8707755012281399296048) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 15637749927) (lf 774704907478728732) (lf 15637749927) (lf 15637749927)) (node (lf 14832738501) (lf 9150620990736868098106) (lf 14832738501) (lf 14832738501)) (node (lf 8255283307) (lf 8559982881516640485388) (lf 8255283307) (lf 8255283307)) (node (lf 3359031) (lf 9445777921807710224476) (lf 3359031) (lf 3359031)))) (node (node (node (lf 97316510998665) (lf 3383707) (lf 97316510998665) (lf 97316510998665)) (node (lf 417811) (lf 1144052853481914492) (lf 417811) (lf 417811)) (node (lf 14832853147) (lf 1112473779751305228) (lf 14832853147) (lf 14832853147)) (node (lf 2023651) (lf 13153992772) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957988797898440714) (lf 1008913529518686238) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8389140525) (lf 8264979100320919928860) (lf 8389140525) (lf 8389140525)) (node (lf 8657838175) (lf 1112497971423395888) (lf 8657838175) (lf 8657838175)) (node (lf 70926889492573) (lf 9445723842328297963546) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123705863954585) (lf 16107765827) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377215173) (lf 8264952087519248678956) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214755541699262988326) (lf 8117261021547782684680) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304224686305) (lf 9445624786226239815748) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 128655344124076) (lf 1116979578671136798) (lf 128655344124076) (lf 128655344124076)) (node (lf 16040845519) (lf 1144046259633373248) (lf 16040845519) (lf 16040845519)) (node (lf 68726792429613) (lf 8117360102938608271372) (lf 68726792429613) (lf 68726792429613)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p40067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdb41f185670709448e049871ea2430efc74a860510a621e440e9118a23f006c881511d85ae446e2f88202a23314542065117823601aa88ac0932227121408251118f6a1fdc412840ca21f006c034510d881a092c885d0d91045440e1df90faa1fb1b1c36184f0a1cf0f341e490dd8d8e1b0c27350db83d20172426c84d06f51f4603387ab0f5a21dc43c87b70f4603ec005803c85b31f441ef82d906c51f4628a82d91d151ca614381b08dfb006c01e42d985b2442c28483df07de3a3a16cd0e7079a0f2427982d909ce1cc439442d98a2e442c87390db21ba0fcc16c86fc8e530fcc37ec50921f90b661ef84f3079a0f2439884ed0a121bf408a82d88dfb397c0a38e4a85b30ef41e083c9079a13cc39884ed0272428407983df07e20fcc1df85091d560834302806b0dfa1ecc3d5883910ee1f543db80fd05b21cc41ef80650e8e3aac106860505d21ca472f873107be39c488183570cb60e545f44729879e0f24124824b044606dc3278229072a1f443fe88850e522fbc58f8179026d442e87390db00ca43741f983c1077e0ef427983cf079a0f241f5848d21fa3a1c3988517041a13b472c8139028e391408a90a100d618143d987ab107221dc3ea87b701fa0b5c17482010406083c11182491cd5436e86d83df07ce36fa884c5171bd1436e88283e321b5441e39884eca20b14246e25103a1fe3aa41e783c90c9e1914111865b1ce2082c8128d73220300c41d483a0a1ff0f3c1e486570b0a191287ece8907be3ab2850c85110b221dc41c87b70f66428287dd0ed00d1439e87390e0a1f31c14106812121ef18147fc806aa1eb432c41750f3869e0d5415650f1879643be1428018a1db3fe430250eb8a12145c79950e787be439a874c5091c59439e1f890e58a123a9a812c01b03a24092871c585074e0e82870c3f11d05437e3cb863f0f2143761f283e121b7142474050d990721f5286bd0d521ae13f42848fdaa1af43547e384f51f99435627f85150a163f02869c3e900f543461ef8431070540561f29014a19f06e47f350cd8a221032865c83910b113be1f1807a85a30b4407844eb89de0f4c27550c98c7a18dc1ee50c7819611223fcc6c3065e1fe23a0c6c30e8143163778716a187024c00c50c1852e0a4c0ac50bf8a3e130240cc819078d42f61b3801f080a0de485dc801103942e600f90b780d242d620290b38f6a1fdc41250b1859202c2857c32906b540c636090308f4b21ac3d246df8d820b3c2e386dea15b1b0436f50ab90f2214a804c6c1201142a616a9008a14f0ca43ba836090ff0a5c149814e90fb21fc43e50a583160d7a851d09500d14286033800501f5200643c8800a13f3fec3d5509d86ce425e00f909700cd40c62e69030a137033c84cc4110895425e1bc90958f6a1fdc40447e990fe1fa2849c5b3212307042c9508f8aa21a3a839c6c105a641ca846c6c10b861b62160c6c120e504fe13e831b01ea1aec16080bd027d422e19986488fb71abc3ed503785960ca4135835a827f04fc14790370f75422636186e90e791f2643087c8a10f0b0c0d850858d5e1c62841c5bd0cd54206374871690df1f2443088728fb7183c38b41558fb621ba0a8c1510546055283fc2670cd541f63d6907b90f21ef283cc6b30e311fee35986e90e311e763ce87faa0ef14d42b8484990c22122431c6c10d5a0b2436c479f8f3e218c33850758a6a164a3edc87b0fb51fe637a87408fbf1e7c3ef828e8f8f1fe443887c6908b21fc4224595838a18ec2ca50738d4e1b62838c687055941be374868ea0db08c4156506b85061b0c37a868ea0d3211443f87c2a0cf1ba439f50658bd607f238fc47f02091c6e38f86750e35418e36380c708221122830c6c10d522aba5b1c6c120c12d86358871c95631b04558436386c63abc2848ea486c714542858e9a86bf0d8c149835e96bf2d8c5af874f16c1418616986ab0db9417e5fd8c570e9a316282ec13120b710c425e5059828e415e0498104a0ab04cc03a50538d6a15c2828c77706521d02827c2d103e541360978074a0970b340be80f086a70d4c1a682aca093407c2a1884d900e16943cdc79b1099411e11083e900ed411680e901f20872154820c86b100540fe16581f3207b0a841ad503b87ce04d403a5039859e1b7a3e7c7cf206f21c43f143a186de0e8281ac6c1206140ce1f18076a0630b4c36f44e18d8e18dc1ee841509c21bcc22482a30e8140be33a8685086d40b610d80769573031c0784ab583821652557c2d30db92ab65568aaf156a114455c502b85aa1b7a558c2d50db92ab65558ab108a62ab2555c45708ba2aaa814c1c50a6a1642813c6a90dad4096034824720471eb443c87d2a04308bc324501f86ce150c00e837a8f3301a43d7879910060dea80ec5430c05406e161835ca0331ec480bc85d105940562f583dca0270864311501181d202c2807c4810d1d403624283dc80d30184034500b804e00f2804c6a70db5401e1668360a00b21ec432500390ee202a3ecc28f0fb221fc3ef500183ca016a7ffc1ed00b53fde19a86e91fed3ff607382ac9ff721dc3db4ff990b220e43d94ff78d86137c3b48740813b027400c4ff58d8a07041564ff3865e1bd41704ff187c60e127f7c2cd032203c27f6c6c30c8631560e2859696eb31542ce8b749fd707042c84fe9818e11227f3c52f0af9) (ReplayFast.packedGroup 6 0x445c295880307de05bc75041738862159c1c4416f900621648dc911704760d7c8dd834108f213cc1fb83ef07da0efc1048ea31d4a1c04302885310ae21e442e87bd110e1fc43b191bf027213740b7810d02223924049810905ae05ca0b7d1bf027213cc0b791bd08b62c328dfd1bf021a04448918e48a37f0f9c8de88df227946f61f384b312de44f28ddc3ef1cb9445e40188590a3a445a8dcc3ef0476445c28e835f1b863a8472e80891d4a046c1a089e50e0212cc52151b78222376288bc3f507de3a7242cc80307ea0fbc11d885906be445c1f38e9d1cba11e41a09183021a044426084bd1c921ac404987170dde04228c1c3f507de3a7423c83f71d460f9c1f685f1026a237c1ee511787de0efc6e18ea11cba3a94105870121da445a8a8c85310f245428adc36d075a434242cc80307de216475047cf851e1f3c114485990060fdc1fa83ef07da21646628e9d1d4611e4398913509ce033c8a550a19dda1a3a42cc3bf04124284302885910721ecc40183ef1b86445c72e50a190060fdc1fa83ef07da1bec85083e722b5428637d880307ee0fd41f783ed2142456e6628e9d1d4611e48c150a18df608241fb83f507de0fb41e083cf07be3a746e18ea31cba39fc398811b00d642843d98e9f1072195c3ea915aa36b007c2a18798a367143424e51b181ba00fa8d7c13b0a0203740b651ad877a108c20691ab893a46a68a7881ca34f214c43c881ca34b1ed43fb88252199456e3c9915b0c95468e11182488083007c8888068807f0104000803ea343108c24e519f884642728cac7ad0682046c8ca519d85460d628cdc42f085246328ccc431232f0db41c4504b8186412a8cac8790f7a45a28c9c7b10f7e05d2850c3c1077e007c80e8ff900d9426e363909a9f471b1c067844a9ddb0dcc2f983dc9007200c77690a123023e8a8c3c12d22a946061f39180a143200c8c390a0a17f11e485f518787e2461c7485191904a1f063fb87c0a30f3bb41f383f310061bec1f68479230e3a528c7d18d07b942663639098a31b17bc2f6868e9f473e8c3828f9c9ddb200c77690a19d2a1c147475087868205c2776c803210e42848c78e8d0df60f041dd83f11c363ed43808fb90a46463423f8eed0262131420e8431212e3dda8c6c6fb2319463e37d84790a3e463609884c0a143421c1e683df21423a3489988030df60fc470d8fb51eee1c0400f80691f721ed43fb88090a460eec1bc841d026212fa850d0871d1a3a548c683f307be0f34899880307da0f041df83bd0e02370474b8e991cfa441c09c81471c8e0454850901d1d26195c09889f0a31b3a541f9851f21ce0f3440186fb07da1c0474b8e99220e1cc40bb814909ce426425f5087a10e4624746518b85860d62843ce8d1d2a0fcc23c908710061bec1f691878e0232f474b8e990a3a460e89a87310976426c2735087a30e0f7c1e79133100608ec1f683bf23063e948c48fa31c2e3c7c7b98701222e0d047d387b3107221643ea8603203a0924125853b210e3e828c4c3f11d21421e32b82230396192c51f8733210e0d628c1ce8d2312460c74a51899cb6046c6e0518390061c041f983df079e44cc1f683c1077e396c6e08e7d1d2e3a641a0806b0e621ecc41c88590faa40741248e930446460a8c3c23b01113e968c28fa507f23e7a8c2c3f307e23eda8c1c6570c95460609a9154a2ff074401e505587ce4152883c521220d45f639d84eca2f719dc341871ca2f31bbc10151778e62192a8bac6a70e3945ce28f905d87be41728b8c3730d1d45be23c913c9007200c746516d8be245ae10a81fca2d3140406e8174a2bf04948af80748fdb21e43f65167859a0d628b2c4f9093d458e165835aa2c30f041de885110b221dc41c87b70f6603ec002806ca2bf0f34082515d81d20162776ce1b022a3bb28adc22322b30ce41245149842a07ea8a0c85d0fe144ce10482071c3d44863fb87b490070efc89991211d2a181442c88390f66215c42e882d10aa21ac401885310f21e8c42888770f6e0fc474883bb2282396c0a38e47229237048ac810d02323a3c28f847907ce40ec82e84bd00fa39f420e8d6f003a0de28acc3f11d22051c72383f31d2e04e41f683c1077a03ec0478005001617c4097915b1d1e12848ac841d1ade03a4059515b825e052465e847907ce40ec8a583dd03023a641a188dea2b30ef42509157883a02cc06a803aa2930f0408a806aa283216441c87b310ae217441687f110a621e43de8cbd07e23a441f98e9702720fb41a091411d1e11e488b8dc1229204340888e47029a024c8a581091d320b5c28d8173861a05cc14380d5016145261a0885310f21ef409c9148a22f0f0488b514b8e6211e41f381350a3a12f48a584e6a2ab085403d51538cae1cb432547bf90ba1efa8a8c7d30491453e43c882aa29b17c4325514b8856112a8a4c51702e144861f9913307e20fb41df83bd22423a5c74a8e911d3244d439886051d1e215c42e882d2282396c29084ed090a391c8a3c1190a12127a8a0c3bd2281451640e91438a2e10328a0c511224d44fe42b9017093d44f62f883dca2770ab41459139842a06b289ac4790e6244d289bc479226b1474276513384123a52898c5f103f944be287840ca257147c895512d8a361032895c3e7026611e427684bd09821cdc894c6b10e2d449e08f849ea24b)) (q (ReplayFast.packedGroup 6 0x3e207fc06301fd0e361b4838c87270da41c9439186d20e4242ec59b184d03ee03180fa851309ec144438f86d20e3a033c06100cd01ae030806a80db0184036484f9f4a21061f791848ffb0ff487147f787fe44d23e5c7fd0f9519c643886708fc721c43f147f58fee1fd2299c8790a65204e43c8812907f218442047bd90f61ef241dc87b107d20e641c888a8fe720e43f9483390ba2222414c85d1051209e4358826901f21ac40747e590ee1f9240bc877106519c64338670902b21a433845e3909e178a299c83b0a650f1e40b83c6902720541e347e590260f1a147c7e5051d1f8e3f1828e8fc31f8414750a98d8242a236fc7870dbd42463629090a1271b14849508d882e431a833c6c320cd0b4e169908c8b2b1b142ca50758d8a41d281bc775206d41463619050a0571b0481550278d82409a81cc6c120712abe3608aaea0531b148144ab58d8a2ad21d2c36f07490e761b7839c8e7b1b0c39e47458d861d1239fc6c30e7d106e1b8841a8dbb1b0436e46d98d821b6236bc6c10dad0e0e1b683828e871b0c3a146db8d821b6a2c9c6c50b2531563628c548b2f1b142cb458f8d8a163a7f5c6c51fd51646362859087470dbc1d1439f86de0e7a29cc3730a710e061b68380870f0db41c34fe98d8e3fa2223c6c7088d113e363844e88931b1c224444d8d8e11321c4c36d0711419610b9064a0c3170c8304ff186da3fc290fc41d097920de42e8836a43b083c0fe521b855a03ac90cc28b0161485e40087a2a42b083c0d7521383ce06ba1c4c3df085e15bc1c4521187fa0f727e5c47d1f9547e60e591f8a41f020c018920d81d2482e0f28056a4130b7c347520787920f4c25e485f9072217a2b1c5530ac61a3a902c3df070b0db41db838482e70f7c1b6838b02e643461b690d0a40704c407481a2a3df03a48f7520186a247da8ffc6ef040147de01691f6a1a30edc8684277869608cc13b51fd8a7647ee0f281aea3f314ec0d751ed80c247b282ac07d20a947de01782aca3df47bc05951f5810241528f9c5770b4547c61ff84790a3e13a28f7c01300ad41a683481d2a3d3007c8f451ed803647a28f5c36d21a11ea63fb87a8a3d3019c3dac7b50fee209420351e7824e1c7a8f2c1ef00bd478e3578716a3c317c411781fca3bf1c1424f51dd804e1bf28edc02706c540161478671200a1f828ecc1eb05593f2e23d868e8f33007c3cc4fa59f4a0fd41fb8fcaa3af463432251b7826e277a0f8c1f105593b1e763811b236d3b1e6f581151d8d1f9e14787fd0fcd45d63c991750f291ee643c87b8a3ab17cc101507b82ea20ae83d882aa3a707b40d851d183a200fa8e7c7a30f5b21e43d651cd868e1bfc52151cb868e28f28e3c37107b9460e1b6838490b3006c42c516184063fce1418ff2a29725944b8874f12d920b6416885d100944ae22f84a0a22b1c0488f4ef99df238b408c8ddc9df304540908ef89d931bcc3a04b798e0a18125bbc01b03a201a4811824a8fa3006c3e84b6f96ee2dbc3a78b789bb714ec0d842e185060cb41704153864e0d6414b81529ba3374408d8111023e376a6e8cec9024204646e84ec99bda04547644865877e0ef43828864a1ef0d0451f48538d0617bc2c9864e9007291451e874f14811fc614182e08fab1c043828eae88971b1c22547b78d1e46341b983dc87830d04124436381ba00ea0b7c5f50d1d03f60b7880307ee0fd41f783ed198a3a747518ea106c6051c0a48e4901fa043408a81191b863a6c8a583e70a3e11e425e84c10d6210ac38b844b0e6e139a07ec3ef07ea3a740a38e49027208241fb8ea307820efc1de87d50fe23a6c382860510a221dc3db80fd05ae202e2f891be8fe30fbc1fa8e9d07ee3a8c3ea8149198a0fb48a5903b1d4a06041a191828fab051c724813904120efc6e191610c0a0f041de806b0f661eac41c88770faa1edc07e82d705d209241ddc22322350d8e40183f707de3a8c1fa8e9d02de0fb41b1810d0776370c8958e9b0232445472443bb821a04540908e4922463a6a1b1c80307de3a8410483f71d460fd474e816f07da0efc1de90f71b8644ac74d87050c0a2144429885710ee21e442e880b0fa61fc4416849f09e6471c1dd83ef07da0fd474e83f71d460d8c88383cd2099472610a9032a38f04942428107220e0b5c75291c586860c3a1ddc3ef07ee3a8c1dd8ea523870d0c12491c1844645b21ddc3ef00fa35c401383f71d460fd474e83ed07761cc488384eb07b6120c21c91c10c9e15cc1c951c1998208dc17091bf842a0802895d135225543de10483c1077e43dc87c8e9aa1ef0fb41e083bf226a43dc75247d78fee1f5a8dec19f033646ee166835aa3470a2c0d650f78e0243da89fc4110d1d445e29d85a690cb44fc302485983a2402a3dec8650ce105be40183f507de3a7440183ef1d421ef40b7880307de0efc1de820910b20d0488b8e9b0e0a047c302885110ae21dc42e87b70fe220b4188830f09420a1c20e91a3237304a404980b6a3470b5c1fb83ef1d4604e41e083bd1c9203ec04785f1016a080c0618331029d445e1a0820907ee0fbc1f683bf077a445c74d8ea30e0a1814429885710f221743e987f1105a0c3c24f82d709e6144c752873109da0f6c8d18202a22f0434088811f222a3bba42cd1bb10051ef60b7880307de0f041df8dc31d3643e4750416f90b2) (q (ReplayFast.packedGroup 6 0x1a3a9e2c0270f561ebc80187a5071e116401d53c386ae09e29e0c08120994efe2888404878f48b42ee83c6a77b206c20153bb8f5220929d2d3a507214ee638884baa67315b499c52058ada48129dbc80f103d4ed68598066a767100c9d8d1a909454ebe4118406a75b006c3018ff900d14eae00d93a9911642cc03453a788e2204a9d2c59d20154e8e1b7853500320e8c1d083fb2119436e07690daa31f0dbc8c753a187f60e829cfc51d06bd4e76009805ca73712140ab539980fe49629cbc1ab0171492600e9248a72b20041bc53938bca192a9c8c42908914e3e01c938da3d646642b383b6a71702441565389874e44929c3c1e900ad4e1600c80a303654e0e00e8423236620b41bc53818f5200f29b7c48326dd4dfe241848126e10f1e40783c6a2af00748ab51b9a37206ac27752dd875a4b729b4c12926d14df609a9368a31f0ff48c7537b856a1b429bcc4c1097a1ac4375868e865f1bd4197873ea6ef0cb4084537580fe4dce10f8076a6e3155c2b4868ea6df17d41ee536d88a20e3a9b5c56703614da61f19367842201ea9b2c3e326c701fc816536188e246ce21191b2a6bf0ea48f5535d87ca188a9adc051016507c6067844c83c307840f853598cc218929abc47920294d561fc87e4a6a74bdc036535188564bd29a7c5eb269b085c971534b882e112a9a4c1a901714d1e095934581260422930d1db004e0fd49305343812a10fc20d53418ace466299fc13b08e603ea98fc3e1263d4cf61e68489090e4cee91e9196a45b0fdc9165339843a06d299bd2f507b94cd60dc906910d14c0e1b49302a66703b48fb41d78fbe1f0c0eb500da31a4032998c64b0b52193a8e7d1cf23b54b561b792d4a65f083c13951538256454a996c05900ba0794044532b81ca0ab2994c03505594c9e2f582130cbe188a992c37325894c8e2ee8602a6431794806531f8ada4a5298ec3a9086202cc05b80c326370b1c0785319803e150c98bd2f700cd4c562f8900ca62707f410081bd26230cac11c509d87fa4272987c4f909354c3603e8074a6170fa410c807aa5b31ab496c51e581064792984c7ad00d208140d752c983de15849645307887a4bf2982c22b03f94c0e2118fe6a60302c435c80b285c31bbc17052ff8a46130297ec3f70aee0e3297dc09310994be603492f7a12a0dea97ac5e925e7179c34752e387ca4b8a978c7110c494bbe2b6821d23f520668908818a5db02c405992eb851a10da974cfcb0d1e17a41ee52e78abe4662972c36d07c20f72971c6230c4e1c4433452e1a0ea19228abd15706f14b7e1098622a5bb0f842af9182a55b0f8495652238bca0ff43289222a5b7160c29c52d985921b6a96bc09508354b3e967803ca5ab179490852bfa57e4772969c217035d4b4623e847f0fe14b3e0e581aea59b17ac10981fca587158496152cb890e1a3a964c21d035d4b1e423883b0a8d4b161f2861f238f1c4c3858fcb238e1a3a961c21d24254b0695f8858a52b179410e9294a57f473c88752bd8f4a00ea95dc5eb04264a0a95cc2170c454ade2b69198a56b0fa403e821900ed178e33885e2a5671c3434752b187ca1c4430f52af87c20ea4956c56d23054aae07492529ffb08747fe52a981024a9e10f9032a54b15b48cb52a38f2e1e543748744a5430cbc37a8744a11f1574847529f8a6a164241fc547102b20fc40a529d8eca1c6294dc3c907aa188a94cc41108914a5e2f292958caa188a949c5e50ca2188a910c47101fd3ff632a808303ca09d413b827904624884077c0ef1ff94a4622280d2a4db11bc936528fa242019a946c65f25171584311528986561fc2943c83710214a163588718a5070f8432f855f0c454a068209248a4ff1cc487f527d83da015a929c3a900620162438c65710e21cc492944e78e62139a93dc6f705c1033615680c98192033400c527987c6455293bc6ff0c1149d60098058a4e701f4826527184224782937c585073940361ff900ca4db13d424e526b8dfe1812934d063073d499e0999154a4cb04cc931c3e722a9498621e87a120060e3a92fc08124a949768fb8056a4b708540395259842201ca92bc3e300e949561089032a4a70f6c3225251822e01aa927c7bd108d49360919056a4971a14225524988460de2923c42d0d1d49162c58538a48718141e2849ea483048c8a9523fa3ee006291ec55b0ade1a3a91dc48510e148e63988792a46f13d424f52358a7648ce0f29214a46300c41d4805aa45f0e6400c522d8aee0e42900c34b240148ae00d8066a45303a402b519987be4662913c01f06f148961d391eaa44716143245221a402015a8dac20b221d46b607180eb0559467e1fe839ea30b15548bec5810a71454e04980b2a26b10c41ef905d0712465c88fc47b08fa156c3475107855a438e2c381c8a19f10f41c750c783da017284ec5850741425e1ef9182909b00c41b780188c7b0d9c42644e18c7a1382429c67d10a53f9e03090969f4b14248d64aab87de47b2445c3ef080d2226030919e90f70d9c8da415d8416447a09fc15d027d21e6030909c90ef17bc8a9487187fe441a435c3ff22f921a635f90ce90cf118c55548618d7e3f9a2bfc6bf0afd15ee35f857a8afb1afc2be437986ce0de21bbc36706ed0dee1b3837a85b709f416d46d18d761b42393c6bd0e4d1cae35e872a8e4b1af439240f980c6) (ReplayFast.packedGroup 6 0x11fc1ed83d3045e196c86fd11b1fe6192a69acaad09520f348aa4c2d81860562556c5870f4e0cb423e847f28d22ab41a78c2d0ca62f5ca42911a985b0cb42c3847f08fa51a4556834f0f4e446c11a8c2d17ae46b2616c6570b0e11fc23e946928ce446c616832d155a06441a7833928fe03143d380e9223608d482783b921be0f4c23c906307720e7488d8235044646b4a288d34818b10c4a3f83cd09524554a4040c1818a030400c5485846a46b2a40c7a70952520423d847d08fe11e41e6919727e248f415582a517ae1e040438159033d520e5eb8fcaa90303a4196547f8b0e0cb423e847f097e51a40c48aac8f4f0a1414087a728f304c421880b68f4f1e9c29d847928f2330465a8ccb003a0fc427e837b21761012a3ec01d007551e6a3c832ca8f7007c03447a7865a51cc3d3947981d2318a3d3c1cb08f20a7c23f829b0506446c0ac83db040208141178223065a035401c91bf010e00fc3d3813121b2067c19c8245195d51ce14081b0987f009c65d4587865a11ec23c83d707a60b54a39813101d2038c36e8fe90cae30fc25f80a1015a00642c3803724de1734a3bc5c10361161e1ed83d30b0e08d43244c3f8cae1b041ed83d30eca192c322823528ea161461f5475846a08dc156517d8aa645f2a39c70f0d5651c609884bea8df08d411b80ee865b04c4196546d87ae0062a35c7b500d151a67f98c210f21519e1ab865b0f2d519652c846114e9518e2a1837aa8c3194ca02545f8a764c5a90bc5511f95402e80f921720154c5e00f9316a1bf293c502859f14a52ab686f911a865b2ab423f847907ae0cb4556847f08f20f5c5a7945e865b0cb4a2fc0c902b1304e198832d22352a9e35586dc95472a8c6098aa508ae2a9a609c45b08b2305a551cc0f1546118c6094b4f8662446a556caad097e10cc5a7545d89fa516e1f8840aa6f742ec203530da1760dda851c05303612d3e55683cd169e194c10b940499cf1a649bd4b378b3e2cda672c01f21460de25ebc3db07a62d9636286c30c892d3e0ce847f08fa30841ab8339033611ec23c83db079a0f5c1e98b4f17ae339432b87750c9e088c11a945b261a08041028ce7003221340588045005a011c14081ab21e62d9469a4ce786ae0ce40098285012243cc22483a5196209243e987ad28ba339ca2c8c88a8bb092486c88231116331269acd35186a341aa2dc357079a45540435459822a01aaa28c3db040a08029d7c033074133960ce8b4f17ae2ab423f847d18420f6c1e9878d0c921b0c11a820119ca14e47e58285050202c2672c19d17ae0d541a7878d0d8606ac67282ad012202c2676ce751b7a21ec7354ce5850a02c261fc3d7053e00dc8774c35849203f486c93ae98630344065801897af0f6c1e987710f0e19125a7caad033a11fc23e8c2106aa11ec23c911b185a2d3c22385850db92d3e0ce8355155a11fc23e8c210d8a446c6168c310c7611e45eb8fcb0dba16145a78ced19d2339421e84fd181d30c62da86dc97af446c61685810db92d3e5eb8b1901ea2d3a616c6430c761e32556c19d07b60f4c253870f0efa1dac3c0864528a2219e5568867185a116422a8c34985b30c422f8c3e90cf1184433845b1859515e05c80b305024e2aa2ad1f700b9514e5b48c1f0b42309aa28c6c508f611e4224829f1f96162c223544f8bba0fcc3f2544d90421022a25c20b0c094a0694087aea8471eb4a115449a0321272a23c471093d511623783f11025510e0009426a8831034a1fd0b3284150f63d787ad208220741bc8405083a13cc25f44c589fa101225fc4bf079a1312a1dc509080950e6087820b00d550de16e82df0e7d50d608680b0a7a3007c9e85433a02e128a876d0ed00d950c62f58200a85f20b425047f58fea20c2a16c379105a1272a15c3e900e950a6013838ea84f14242118405284b42ec1bc5423822e508600f8066a83f46a4204537587d24dd2a0ec1b90b3a0752a0dc1ad035e16ec43154198e861cf414986298cea1b6a2e6c5cd155d188631083cf0c51505e0e28590a82b1ba426d90508f8f1f1c1a454138dd61bb41ee5411863e1c92a07c59b10c142761d58031213950361b683df07b9502e1f3813309792d8e8308b63070d50263ca87930d4e2aba3ccc3670f31419e2f8921c8e2b1ba43b4871498430c8c3f84c1d8ece0ccc31f906696d71bbc3f8832b20c92d9e31c874296cb30745b58b670b362d9260ecc210b42167c60e4c21984a16746105407a03e411482083bf103e101aa02c5e50c49500e3748740a2cb11bc8b247a38f5e1eb482087a306f5500623c83ff07b94ffe2b39212a7fb101c9fdc3bf0c054fe61f98406878f0da41e353f7804e4fd691693f3a76e222a9f8c20f07b611fc23e81fd040208b43f853ef8a1e100a99ac7e510a218123d1c0270f46203401d803d07220af499a53258bca4c941ee47dd8f921f729bbd37720ad4fa60e993e90a8d4fb61ed8622a7d7049c23f84bca7d320ec3e253e787b612f29f2c51d09cd4f8e09a807aa7c317a42f393df886a491a9eec48527b704a482b53d98ace079c8cb821b036a02bc03d53d7a7a64f5685993bea7a7006c9e8c11d00cd4f3e3d291daa79b4eec20244e787fe139a82cc12320b14f2e36085d0a5e718a431186eb25e54f26388852309820f6c30f53c58f5a4f1440e8404a78f17a42f3842f0852)))) (q (q (ReplayFast.packedGroup 6 0x532e2bb94caab931224965528984024a240fe55c796d6189aae2c379217742ec20655c387b6189a7d2d3d1023a1eb440e8fa5277d570640e945aab7f0514a9b921aab7b0fccab755bb87920f5431355b98d8e033c15653cb8d8a4f2aadbc01f2b4a222aacac37b2176516aa68c0cb2b2952d609194d0a7470834a5a531d8cfe4e8a84fd31d23d51e9e08b909e8b0f1e9c2c355b587de4efa9e4c3e5279146e68dc95b290e30ffc43854a7803a0d8a87cc06121f11cd62908734a8b3006ca5353d9841a5162062c52301894a461f193d8a51b00cc9484533843a4a321b5c36b0a651936193864caa430c64a90517d8be645f29ffc20f27fd48ee0a3923a90d3167443454af8bd652baad9c3e3232d56c62f98538ab5f031c84c51858bda4612846c6c721190b4e35482d2ab5b0f5431255ab80624572522ca7d148a1d5c53f55a9ab4a101aabdc2172af5569e23f9210ab4b42ec1bd55a3a5b21742ad0c3fb06de4d5aacfc325047156761bd90bb27f1566e2f58624ab3307b402f5597883a5642acac0c708864bb2ac9c6b70ae15646074924084ff09fc13e9220a117422c3224059a3ee0162ac7c5350b5a3faaac6c4792b17147c25e55898ada06baac3c567070d487e913921f284156160959122ab070ea48c155818ef642a2a3ec02728f955fe1f7949eaafb140421e83f509a955ee0f68561035d55e616a86daaaef082cabad3bf21665412ab9c57714e555c690c835aaadf007ca13556d87f60f72ab5c66714d155a6211926caacf0f9425e5565813e0062252c4a507b94d762f5935caac71074672553f87e254faab0c20b10f5557e1ee917186e245c2a75c1d129d61eba9c0c1d12702407aaaec01d284d556e094809322ad55661108626aaaf274c22d8a5eaaab1aac36b5553a382091aaa8c53b2645553e2f886592041553640e888aaa9715dc5275549815e06d282cc48520b1551e1f09196aa8b009c8675543804e1eac80190ceaa8312741f8941ea54b0f84952527b87520e0a080c10124f554fe2828404a7034e04404553d8822111a9aac46f26a954ee29d91988c9b05f4a3746478c9a0f5432355398126040aa9bc36f006a0062867c3f5219d54d60409046a0cf08bc83355338d2a1684a98c2bf0da154be0678158aa5b1aac2e6552b8b9240d2a94c77d059e4022a93c4b30a59549635386d6aa470ccc3a155218e9a1c9e3708726a97b1aa4558509f88e252f484f806a89531954254551d8d5a5472a8fc32706b91f1e15b87c703a5547616486dcaa3745043d8551986de0dc4a345517915e0062a8ac0d1072e4262a89c765201154461678771215d408e125902300d5543e3558ab08e6b1cd40a584ecaa1b0a8c224550b94a640ac81a805eaa13453c24f5507a91201aaa82c11d00d54f8e1f393e2aa0716f40d75501840e3842a7fc12d00f553f6103812100d5535ea6b8466a9f701642e58056a9f3006ca7bc06929eb1eb440e93f8a9e73fcc27554f1825201d28b7c36f22dd53be1ec864ea9870d0ca6154ed903e450aa75c7a523614eee01393bb111553a63c081a2a9cf08140fe54e58062016aa71c2dd03f553861f9850f0e064fbca6fd1a9093d53760409258a9b70f6400c54d9887a297aa6bc827103d5356381871b14a9534e8158a52a9a3024c92684870e3e4bb2a67c863204e06c2a66c75317d5532e1fb949ea99300c41d054c78a6a163a9ddd3bb0079531620393bb0df9477644593bb23b9530e381830ea983025c0a18104a97f07740d654bd822e03eaa5dd01900d552e60f2808304f152de2b585590d1d516e27b945a85b3101c16c840c9f270fcc1f88f92a7db0f349f654b58e0a177487647e784fa0c6c3f353a5803a207440d881f1002400c3d293a506f552ce1f98408a963411c0c6930aa95f085c100537ba6f6518aa56c56107d2088494954ab8682092aa54c11f09f611bc8ef54a7823601b2a52c01d06f1528e1d69182a49f14bc2a185df249e2182a50c3e507b6182c261549f804e0e42a4ec6fb0c01526e1058068a90b0d1ca42521f821a487aa4cc20b2205525e1bc882d093552562b08620a927127c947d28f1061514628b80dd28a152461d385672305523e8208376a77311e428e93b8a8935124035548d874e460a994c0332651522e1f18382a91342cc445440b8a2a102aa43c26922c5521628c81748fbb1f74144544d8f7e5132a20c51b2881520e12b81fca90342d4033521186de4842a3fc10f284149be1fe926ea8df0b341ae5469818e112aa33c2a3052603c2a28c03f0f4a207c20649eb93e627a422989eaa7434f3401d415599ce05541444d3593e611744f64c2d87224edc2034b8584c60d7a5c1c3ef16f7145c2024b4f8d661abc0d84a2185ca2882570c3df232d2b7e22593a108910286050801895bb01542e583b6955b11244334a47944a28fc1718a308f4f0bf418182f11761129e253858715ba0b8c5704587894e0b9c1768b7c89530874a0244a795be2dec17c8b82865b0cb45c78b8105c62e12196c32d17060bbc5be432d85d20bec5bd40c587b61e9c556870f018a195c8c29482818b2ab438784a7018a1e9c2c3832d07b60f4c254819106aa1dac3c08bd70c8a192c7e5858b28de51d41d980c7148e294c2298a4889530cb45568b4f28a234d4254819f01d2021a5a7c47f08f249ec5a78c2ca8a3) (q (ReplayFast.packedGroup 6 0x448403681150242392c7479059219e3a9a6edc1ef0072007c1bd8ddb0a760a049e592012dad03ae10680eaa0db5c042ec40eba20603ac997801f1ae23a94b7f96f72c061964751906d1d1a1c04b7c86051c92214482c90032a8a3a72b01d6ff265e3a940f3801f0e0259ec29d96032e034b640d856ff8bba419c75156fd88fe530413b55bf8f3214ecad1d5a3036103ae881837507624cbc00f8ea52dee03ac32c8ea320db17746628cc101c64e8cb7c8e9b1c9209de098827681d74cbc752801f0e02331466080e301d63a8c2ee93a321da3a6c08681151c9209de23f924d012656fa075c0e301d6079c13b858520da46b499481c8adf71c0430256f98e02045487656f7a65e3a94380801f20ce3a8c2ee860521da215408a90411c920de4b79c41d2481440e9978ce52de6107421191032deb14540205103803e3abcaee94710df6440ab79c4f300814be629d92f8ade316242e856ef8d821b0c3ca56ed80620eba836c27720d94cbe106932eadcf1bec3cb532f90f64cba822c5dd20894cbeb73932f1d3d5baea9b82acadd30bec50656e7a65e5b8e833820d2dc55b969fc8ebaadc721ec00f94f71d755b860908d72adbf020cad5c3ab2b555b761f7956e821757240855425a84a101ab6dc7992db314ec90a54e587565392b6bd6d32dad4e8e09093a2adaf35cc10794b8adab159435981b4ada7108c67256d1a6aa3a729cac41d27294cbe106932eac0714ec0f385d88f47007c3d1532f83ce198c1ab932f03ce1e6429d9603049e06baaa7c3fd0b0a553ab01c66306ae580a90fc7ad1002487ab01c1e72c055b3e0e18018ac07083c13c51d5821e04ecb015095803e12ec260841d021a42520b7c20323aa05ba6edc01f1bb60deab12d62521715b3600f93a8ad971becb6356c9883a5b1e28f9470ad8b1404afe56c383da0eac426809f00b95b0637d9470ad7f49fc25d56bd87e213f485c5145803e01a43d69144ad77177480e5463803e518a083c127020d5ae61fa95d0ad6f0dcc00c533f821e4cfab52c3f32d495ad61f995dcad67007c9bd47a387de1e8a2fac5f503f95ac616182acad5f0fc47f25309803e56dc445853b26122072b56c283223550be211942f24915aae1fc95d0ad53025421b486b8a3e11e443556a78c7e190c2e856a58bba18cab51d0f50c115a8681787f0ad3f04bc92d569da1e6068ab4dc28b01715a66284962f277b0fcc9de5697a8ba4edc8675695a34e100ab49c6c70d8613aab48c2092cf95a3e104901cad1b15dc4dc568b8aee1692b44c7050232127ab1fc4230a120d9ca2e881d100258fc1bc800328895a1e40f945cad0b13f45345683a11a0e92b40d1a70c1159fe192835aacfb1c14304567b86f6410c303567986863cc2415c705105559de09c9584a0f713eca54811f20f559d63dc933e8fcb17741fb87e4ace71e2c1af567184121c1499a566f947e29e4b36c3290e851316820881f098941a600e937a81b721a40dc80db20d150cea198804acd716341d2566988461424ae25667911658c61f7881d1036207c40090030f4a58c4a525659803a0dec29d9658acc7598cb32c5090819598e40e966190024922b2fc1350979597629d96429573423405b80b3058e2ae2b2dc3cf22d552ae10494aaa2af009c8ab5659ac864eeab2bc1cb236159562b983a0aca707349635651822205d2b27c81f27f158be031962eac9b13dc6c4564b8e461d7ab24c2090e0a591e2ee8604ac8b14ecb2056438396590610a81aea4870824382811f248558fe1e28801229e58f61bb85f9093521de43b868eac770f9c09a84c2ac731674963534582524d12963c52f258e15f2b1bd5332c6b21244395633a7f2207440094a5103e1e9440d900307e658c6a14845528f9574e03195d2a79f0ee45285219803a222c9e7881e82d70d04088960908be05aa076c0ed243158be238944eac5b10f44cc562b88b62662b14c0970031589e368886f90de0752b12c3ef07e23d6ab11c285050202d2b10c5111ed9442e203910b048d587e1d78a50ac3b039404880b2ac3707a40ee82acac330d0c380830cabfb10f4afe43c184120f02ae6d3012b99585e801922cac2b039404880d2ac2704ecb0456118be6564ab07c41d06ed53b6a31904129d958362938c14a34707a48d1560b94c2014455956098222421a5bcc20916f158162389604905705d441584a2a66b177499a47d38fa61822b03c3e7230d5816089849c8e3f030c04b871ea9ff0f9ca7f5603868e141c0b8560180c611c49df95ffa89e206a8ecc1df23b157f609d847309a91f4e12590ab0fa557ee04981290165041e23f8106aba3018cae855f9864e0d62afbc1292a7157d608f84fb295220ac84355a787ce569aaf9c11b02e14d1e23f9346abe30d140b855ef850206caaf6c1e3051606d2967c021259d57ae00f81172bd2406680c806cabd311c408b849eabcf0dbc1d988a4abcb0f341ed8624a9430f9431094a10c4d578e0908f38abc3104421b440b87e6102a84ac06d212a0de2aefc47108de3602aeec01f28d536366c6850f1b0d4b7e2f592deabb70fcc1f78f269e7f13dc2878f3eabb31b141d255d7875e016a974c3e525d156b61e495acabab009c9d255a5ab4a54faae9c3f12ba311cc3f255cf850a0a0c0844fdb8a0a146c7ed55cda2e20062ae5c53b2b51546e036951b0615) (ReplayFast.packedGroup 6 0x1bec87d4fcd9f8e13ec7e6577d8ace425abbdd62f1035583e29d960e96f7046c5bd806aa42f157490b54f5a9ea01aabbccab5298e06ba868d2bb21a15dde1e984c290671d8c4198820aeeb079c2b08c54a88b5114ae05773a6465be686596f8aee31bec390878caedb1984bb6576f876e4ab2a4ec53b2939203e4079544aedb1c44310576b8abe0e029b9c3e926e50f1e01383f7078d5da637f95beaecf0afc0e957658e0a128abb1c12924ad5d86410945caebf0db4877575d8f5a2074a9f575b8002433ab43c82128b54c1e983880f901e5a1abacc00127e95d5e3428716aeab031c22657538a56312263fd1a72645123e247837698fb31fc63e82acaea3144427b8deeae9f0fcc1f88e36a94304446f8460d8e161c4c306955ea167007c3d6880100ce0dec1bc810d29413f6e85995b49f8314447ed45138a263f02838c67d20e15d36090811b1cbd5d2e215809501655cc66138c230b3e2da290dc5eb2436487277ec11502423bf2766c11502363b32b91c41d2b150c36b6d830d003e3a84b918068adfb04c4b7e572da7360422b0bd61706f5595e0f181db0559538e11694e2a72b046c0908f36861b5b6c18696e51d550c360f7859906ea14dcb6d830d1cca007c6bc811b262e019c29d87af242a1e94b2b430d83de16641ba97312db6007c75090671d7e4fe440e93952db6007c18680672e471eb4833881d2e450c36b6d8cd919aa081408a8e51268e56148a982dd209605ec18691acae530dec1bc94a18a761074a50571b8032070c15656e582422222a2fc3e50c425794a2f84c0a9cb47fc944536d868a05d4230876295eb0bec57a4c558cbe1884311929704f209d42f3952918aa1742992c273032e09d2961c6a70e313f9e1098620898b024c091810883df3f9c26292c303de4c94b698ea8a64b13141f28fe7258607bc00f8e9f264a398c08d8069262e1eb429d881d2dca4b7a992c3752e6142e6109862483df5ca467284231d3607bc72f971b264a0fbc756909d1d1d07be6728423003e01a43d5900303de020c07494e500ae3a3c01083ef26da42e2992c3f32e354b0e00f8fe7258635dc74f80690f5e41041bd853b0f5a2074672841d19a2333c26292492d7a4f147548eb11d260f9423c83fb2b16398c28b971b2e5a0fcc9928ebaab1711e4098958aa033007c090901922cb1c0c8b25749a8b635d2ba3c13b1c915d1665d8cbd0d1d4f161f793c4ae870f6c2615729803e01a43d790412e520deaba0c3f31d6957fe07495feadaf020cb6b4fe7840a3f9c0f293d12586131400f8cd120ca48cc11691a30a7647dc1bd82771012398c890973f8236019a7f3d2c31aee3a7c96190671d761314832820507e63f9c731811b27ae4c5c754853b24370f940d7825525bd3f9e96184c520ca08b411594af19a2333c1028367235a486c7f39317083a14ec92081af16d60954310521b99a2333c08681150242393c754809308fe530490d52c3a5861316b6d84c51d715cf691a9316898b5cf408d84c4ae7b079cb6c9316898b5b6c00f81151d42399472881e7242a419c82c853b1d7e3acc1bd83f30989517e086945eae77047444457398126048c05857378a764b7ab9ac53b2b495cce1d5839e96f71eb440e8b7aae63020c0f296ed81d2017cb768056ae5f039492e572d8caa100c1f98ebaa17742ec1bd572b8e0e1a3ab94c53b2e4f197cb92c3e525bd5b9632a96e48d031a0421b5723a7f23afa91fc65f253519fe2f58b6b040114de10781e527a248cc0d691a30d6e15c433f83730d0614dc94481fd012608b491f5617ac2e1ffa999c05b2666017a205d6fb234e102ab90c20f045a09d2b8fc3290c955c7636286c10bad5c6e28b90b8a7a30a040d650218be24082859d0b327a15c6680486db0d56130ab58c2812d615c5e117911aadb75b6cb71c20d10f55b6eb7196db1d3d5b8eb6d96e2a29b1cc4117914cae2b14ecadb571399ca117c85c5711a03606b2b6dc1e7041a5b6ab87c72110061d443a98a6aae1b0ebc02f5703ad56206a951c28304053bbe09081151ddd1d169519409155e19d43a256ff82465c0ab7dc7012c8d5be641193f8a65f218c0d8520d80620e8a800c0832001160e2c195b09d7b4ca422283a4861b076c115827084ef020c90640eb841a4cbc00f80eb0a860dec40390cb2d76419c1868ec281d70834075932f1d7a09dc8338eba84ef1c046688ccf003e1774b2393a32df2214442a90ed1d52393c8019041021a11fc82c94c106f23ac413b841d1d265644aa28d76abff480490555bf8bba1802881c46f09351e8eaff93f881d7083411d8599003e03ac0f396fb29ee4cbc041970d00d21e8c3d6881d2232440c74c86590b0a56fab7dd32f003e01a43d990cb1d4a5bfcb7d570d9ae25bd46be570bab0a3bd2b84c3c509355c1e8218604ae0b1c0453b57038126486ab7bc20f04015b5e09891eea5034a0403651e581d24792b3dd4030c95440ea7b8ec29bb70a2c994430d8e021822075c20d01d607bc07491e5061a16f490a430d81d607bc0748057005a00bc00994e5265e007c6ed8131016610741bc8807101241043f99121103e01b4074813101620a0408a91030e020c347248e470a2a580e1f78402861b03a409880b1050e4d1c16b820f061a0ce4a5c51038262338472a921b028a56126edc021003e376c3ff88092006))) (q (ReplayFast.packedGroup 6 0x15742a8972a98a31bdc94448358a0211cc09d83f52bfa4a1c41a800b2ce92dce1b783b586da0ed226ec4dd03e11a263448677086d2dc66288b710b362dca628c5a10b3e3142068d08d00320e6c068844ca70300749c0583388e21c14a17533786da4dfc99b52f3885a10d4979555fa15618228b7c3fb22dd1c4e385860b0e26557a43cc10d10f160c60a4814b2c3560bec0d97e0b05b17c4be957ff822646babfec3e124f5513e07490c78062431a9ded44f2779498600d9260a7431c6c536505f8a5a292a5d8cc7f29652e9601393a0970304a492d4b7d97022df41848303177d2df65c08b8f060e2df25c0c2fd06020be45c04b9f836e08f40e94b9b837a5ff25a5c30505e62ec25a3c2df02dd2d165a28b9b168e13445d24b45973e2d142648b4a973f132c2668b9e97730b9417f82f71771316ebff905f18b62ffac15c0310752494c02d90632b1e4832c14c1330115609e1d4803100b9302e2288c0aafff1c84bff468d8ea21a3297fc3e525fd5ae61b496b8b04b08d4871582383be438a79fc5111e7d46e609491b8b03b147cc0e45e78ab2179aae6c2cf2b995ede03e97b6a6ef024c9bb4ccfa08e333a144c6a505114d0e240934290d7052c4355615805a58529a5c0cb269530d62fb8c34a49f151492747d180c61f429bcc3db26f151262869448b0430f8c0979154b03f11fc218958520ba05fe0bf9240b03b11e4a0550c78756431ac07c081301d49d602f9275034a02c28e5c35f23951f961b487e4b0371eb440e9664893b507c24e51ab881210748d55819842617ac1f292f0a4d30ea401881ed0ace0174ac18387079249a2c0bc12900e560560188ffead3f01f4b4f5125875a4492c09c22127c520b61bd882d093d179e2c585e6b023198438895e525fd603e0979258b01b006c9e2580b83a251429d0c3ef2741512e08684a2a75f1774a255299a75e4a62c04c01d07de509a247c5430bba0d9c85588011026123cadf5807a5b202c2c02c6cd184d600e10396d28c6715dc2ee83f70c654a0600f9280b00318fc199873e9817115c60557ffa0be5ffc62dc75118b55ffe3a48bfc98b71d5c62d57fd866256e2bfdc74b17e91a363a4874f17ed112614f868d08915fe612882cb2cfd55f623f812b09794a1e86792872af9427e049909ea5ff1c4497f554189ee11bcaa05687a02e5a1abfbc53b2b654f36ad984ef0c36130a1b1c517279a0d8abfac4352b655fce1ff864f0c921cc433557f18f5a2074a1d509b8bd20f54018927b213610441cf556d890a0dbcab6517388f245cabf7c12f26155fb61fd97eb80620e84ac7805aa3cf051c8f3514d87fe453291cc52124715fa61b7836d075e22928cdd19b2fa55f9e28893bf2fcb20748a790ab24855f8e1af8a3c907f144488893d28a6314c42fc86e3107d5f8608b922aafbf0fcca1d57dd8a02584a9dcc3e527715b5e21896d6afb704bcbecc07d24ad57363c385bb0db12bee16786a915e71e2436d42b3832a51bc1af832528ce014413a428985660a22340c09301da1a04578902f23ee2bcc05680e52c3606c400c86b522e12bce049868115e240bcae646818ce61a02578c68d0cf610da2c3ca8915360bb454a44a7894e161c57d8af105ca2bca57dc2f705d62beabebc74914855f56b878a6e8bcf179c29c53a5804e0fbc9d28406a1374dc4ac144e788f2139c84d87f6afa70db41ef9400afa306bc162961b23ee58a2be7c3e50e225182be6d03309de04bc04557cb822e019abe4c115040e01b2be3c6ab0db55f166538d10a7e74fccabf57c3879e0f3419483230df143be66a971719b65e6463190ef29f15f0614197bf841e07eabded03b025e353633d868d05020a1421b80b699ab5ec466a4d4b824e5e32697cd4b1a5e42746a657bb8bca0f94a0057b9840a5e92bdbc3e3024a01d2b56c06b021a4042a46c3e12919573e1f1904ca91b157ca46539b84465ab2665c23b053a0a441408205036606b42b381f2994f573c63b97b1199632ac66a820b2f6e20743d6806b287204349cd8ca6af6f450c655543d803e4c5c034810d28795ed62119604af670f842af861eaf630a0ca5757af877a50b2bd6c283286147a61f791e8af5725241718956af530d0448e57a780ee0f3c8df57a5853a0a6c14181fb040217c411c55cf999608ec8a4c29b053a0a0cae785f104724522bcfc23b2391573e14191bea393022c8e44bb585f60ba45da54c5878a1282667c68b0cf60a0410d92552f2615c40d94ccb995e32acae7979919aa531463b8ccb199e5e4e10d979e9997531463b8c6305360a7cbd28cb5003a407c2a190412b4a567440f8ccb19b644b48668cdf198e1fdcbc9814eaf4b5314bd1cc7705060a041f1821103f601dc12981aca98b5e8c1f994c4af47318c87797a1803651aaa62d71719b543beb6d8cb506da0a041029717035a336c87781cb07e60084a62579b87ce4d8ab8bc2832e2d573ebcd8caea7370a6c14f8283050a040c9cd95ceaf2f0874bcb579f83ce4f42bcec21127c55e6e141821328615e661079796a6d70a049b5579783ca4f42bb5c3e1074e5daabcac3e525a95e4e096978caf230dbc877578f86de00c4877578d88fe573abc5c06f01115e2605982c7016d3fe67fc9322af0f0834a7c40098012003ca2757858d9a1d8abc1c50d2ec95e0629d841d070d5d9608f9764aeff) (q (ReplayFast.packedGroup 6 0x383a629c6c10d861e32605c7030e023e3a588cc0b16212ce66298ecb02323cd2588cb1128de0c940808b392e412c46a37832502022c42605c2c7181607940784c0b8932302cb8e8cd098170a041a681012636302c9994c8184ae07ea629c11f02223bea081d259020512662cc951d0931040e0818dd098470db42b84afd963a2bf41798ae28933040424c8c0b84ae2ce613181fa966f16342f283fd164a192a58bcb3d166e2b5a589c327167112660808499162609940fd4ad195a2167c58b4b7580962cb25b8c4c30a592d7620d86f90d1d2c9636183292d612c4e24c8b2504ea2c4c0d58a7094e7027cb5b956506de164a24cc499164a09645a28a090b3e29ca5a2c3250d8a0714b5844998932096453a4b398206053a1ccc53503ee0e642c94499820212640fd437d8c220df41f54b2d832a03c224ccb25162606ac13289b328a612640fb95651657012c1cc8036964b06a4134826b14e22c4e08096d904a22c4612e81fa95db21746114adb80a23fba3f5c7eb13812b3e6f081111be52b365768acf15b60bcc5664aed89d63be45a2830905e22d72561cad10b422c6a560c0e9077129fe59c859d15b1280656d85a11685040eb9681028fd71684488449996e22dd46294487858e0a041b793292ac907e624c8497131507de0e3956482030b1c19181f706b2083c0809071045617d2080c32303ee02a42438157064607dca378a0102021e2c16380ad06b202a410787eb035214740789399045e07e490e825713d71b0436389ea8fdf34fc64a87ef1a9107e61ec81f92aca010c13a4a01858e0c8c14680a9090e0a048b8956523ee412a080c32303ee0b1c1ac80a9090e04049b390e702ad0406056832303ee0b1c1ac80a9090e040450086c30d820aa436387eb184251bc1178a7f0cc217ac3c681570c324374ab683d12aca00dc0258b1318162c4253fc0ad064607dc16383590152121c0808a010d861b04146946f0e3a1e3412c921d02ae0f5486e4a01a40e43740ab47eb86b2083c0d7923305a1121e3f582c7064607dc1ac820f045617d42438c208fd70b1c19181f706b251bcb589071184202a4ac29057041e0f341ed848503fa4d9c12c822f0fd61e0caf28c7b199233643f7c20d0e0a2bb23f5d367045e1b0c3638ac1199908be1178c81023e3242117c121023633ca0fbc323032a06440be8189013e0a343f587ef158607dc1178ac114025ac492d8c92940302b40ca817d30a206240c8848718421bbc92d8e2d14026134c244a0191d62cacab287050386419471a47ef86465a4c3f795372d6108be3f580ad032a05f4c28828d013e06240c882c706462b0c0fb8a012d6241c4610905722be0f4c1ed8c91192613d4117985320ca612c64d422f864607d45a28309045e46f4642823904122d943298c9a845f0d5c1178ca30e32327c3918c4e94032b0c3f580ad032a05f4c2880e9013e06240c89537090e3084377925b14fe17d40de81c3035e55941b68b2514021584af34b259c322cb47164a7fa4b6085c6e28a018232612c6f0448785520a34140905707ae1bdc2438d3d2aca1a3c0d581c72b611fae056819502fa614404f8189032201945008a7f2a6e1fbc3f58121022a3be482b83d71a7a2c94ab247efa0b236049258c208fd7027c0568195032205f40c480e930a2280453f953705ae0ce406a828722621fac1858fa91b5a1fbc013801b2579360682c94f28fd702b40ca819102fa06240749851140229fc15482d706720a1c14091310616546c3f58005003e006c7fd8d972442360499e9056a26302b40ca819102fa0624c288a0114fe081469e9057184217d40e188912ac934f61eb83db2aca070c0fe4a7f86465ac436386c12d2634f409089ea940302b40ca817d30a20a340c481910646131c56181f7158204845008cc92d612806560811502420a3404f95372262070cc298b25168a0c245368a01099a29fa592c28d050206ac5925131aaca0f5c82b8eeb165b10f44544b258552071c59286f720ae392a592cc2120ae56c496541f786460a0436187f91fe61bd43ba91312d6245c40fa81f7308e5592561c18902fa0c8c36398412d612b065608ac3164613445964ac3899a132c5924ac195862b042648acab0a71bbc832871cb0a35614a3886ef1841613e22888a8b09b124c4f4584b8e0a61264fa8a5b092a29b2c23c013038e04141e984850c924a82aebc5dd21f1438e0e490e30b1a575ac22c5b10cc9610e52c8a6108a629d2a80c2092a01610604f9537089e1a1420a9057184144c616182810d864a84a3a9130837f0b1c14082ad037e5592c15c1bf003147e610291f8afdb5fb4c1554d78846535ca1d55e98a220474bd7512b88e244acaf457cd842a5f32b1dc5db0c4d4f3623e923ca3c711e41b683e7026a466421893cd097a58ec28e941323c519feac8867eacbf10c4b2f583f8bd6085ca5786230c4a15ac2ac94e50dde45c4347848707b94bde00e92f7221d60f636b90270d4e187a8c9d3d3023a464ac1dc1c700315e9e10a97a6b0731bc439e58378252390abd7c4232f5e509a43cc3e508f21c449dc84c1083a21e22a8c65d0aa160d60de8238ae5708547f885f5247959d691e933b0d1e1ae40d955fd8a461c4425f53b18a224ec49df4ff99ff201aa9f3c3cf27cd4a1e2f581fe8aa3154497a870d0aba18822a8c6230c4a) (ReplayFast.packedGroup 6 0x1df436d427d820604f416d8043015207fc11782a5050209f429c90f3011202b41a74539820604f416d827d015207fc056835f03220d3e4f6845d13d10b6e0ca878306bd09f60ff80a9165207fc05481010c9a04f40fd80ad02de06445c28781167905be16d89e8827b0404592864d045e04f404f80f1015a0a94531803102dd03c605480ad03fe08bc16380f11fde0d3c29c416f851a02b4152828104fa080c0b783db083509f619394692eaa10544fd84ec827b2b4405481ff045e0c9c3268b25020604040ca8ac306be1d1c3c48aef015a0c4c0d58b3f04fa2c045628b3516422cc43f4813d034a2b4a13ec313167e1a6c59e8b05158e2d0409e81a515ad04f6372827d02792b46326810103f527ce5838b4305e62baa3f4c6970d3a2d0a3efc2bf173d010e0ff8103015a010c1af81950322062429cc9e925b234d216dc45d13e5010e054804324b504f60db86bd057e54c443687e910fa1f7c16d813d0e4d010e56881010c9a027c021853895a30a0411782a521e64c6a4f7cad1163527764f789f30b422772376c0a90dd92bb627d84f71e092b0e0ca967293ff2b0c58a46ed820208bc193953883ff08bc1938101021a54e40ff435395da307a0ffc353020606541af8783021a193408080ad0dda07fc1e789ff00f507fe080864d03fe27fe0568101020619341a9819506be1e0c376822f16220b1c0d580ad0202040c5928353032a0d7c3c587830f1208bc15281a513fe2c4e5ba8a62962302b408683e70986519c1eb807500865592376c10d1ba2308c10144cb87925dda1a9c10d045e0c9c3268101015a132ca9c83530dda3742579c4fd21d50d4e08681010c9a08541a9807a94c70a3404f82812aca5adc1eb83d92a322d7252eca5d1e26044476f4a5d823e046476249ffa8a6176459c49f99afe04546ae49eb824204646e944cb82022c94326822f064e06441a789eb25b202b426584eb2a3227dc4fc89ff14ba41e4342941307f6112a52eca5b1407117453d49ff85ea28b422e8a3293f328bc4fd84ed090641e44fc49fb87aa080a4fbc3c9079a13b2265c10d2a72132c77c942b0e36435c4fd44cb89963fa433c86850e3227dc4fdca2f13f30bd453649f793ee133453e845d14b927de4fb845d13fd132e4fd84cb140613244fc49eb821a02b4376d3e70405132e26584cd14c508be3268103020202b416383592d6206540c8817d031254e4bd3820313d64f9c117464d8206040405682c7064a0d640ca819102fa062419296b12a7259fcbd389eb045e12fc9f392070f022d9411c45d7864a070cb584539a9b6080a24cc03507fa59aa243ce8b03de373a081c1030152193496c85390932121a29cc5d715b602a408180ad13d1126608180a90932175c22e85390932040c0548fef13d914e602889ec89330b1c056810301520a3424c85390bad193616380ad020602a414684990bae0d5c589449991ca5464473845308a223cc57988ea8913079c1d944878bae121c0c889f2890f0b1c078805113e507de6e481bf83de3a12081c489020607dc0868499037e01cc0c88b11167106fe08181f70bae126464d834b0322027c0748b73090e06fc6778115192906feb5881bf2d9e09d2243c1f7020233ca1a9c3cf03fd0ace08d81151d89040e080810304b207dc0fd422f890e048408a8cea8207079c08685d702020b1c1a986b70b8215842b38103054a19f4361822f05661c743c6864d28de54e40c89259090e1bb40758efc8ddb048468a448785520a94648811918f90ace16381e706a61adc081822f0cfa027c2b0810d0bae02b425f871706ae0acc376801885670f2c1eb84bc845f0a9408685d7015a0b1c0ca8b2d16ea51bc9cc95650f0608bc1e583d70985040e0f383530d6e15540fb810d0bae02b414081031f96121c13a83252d62070cab283cb22e212f4261870905652b3e7668ace8207079c1a985670206121e08081f71901040e04f81f7021a175c0808275064a121c08180e907610d4e0d781f7821a175c056826304ba09941a98195069606ac92c81f7097e466456080e92a524f2c1d896f12d6107de0d581010932175c1328353069605f41ab8c9f04ba03a496c8d3d03ee04646488d3f1c5d07de1638ddf03ee31f269fd6b103ef17440fb858906da0ec269ec12106a604040be8c9f022a392a64fc10d2a710d4e1a983cb0bae0b1c589d5650ddb012c078435384c604340568353091201d46e884c307ae0d4c08685d7015a0b1c25f853996ea5592244c10d0202027c5894353821a0404359821d013e0d4c9a3810909121c721a9c10d04c6496464f821d03561acc132825d093202b41408c9b1ba24f2c25e93e707ae1bb47e587170a7207dc1a94c9f8bae0b1c5ba87832aca1934a3783d107ae54641948c9e8baf04042eb826519e709640fd4b13aa7205f45894c23879e5d0a5a2c9df13c60bcc4fa4a35968a28d41788a18968b0c2417a8a0e962340ec13193e28fdf0f241d045d7851a0404a578b1103220d5c96c85d7020202a40be953924b20d2c04f8499168a1c6c679824d04a2308cb588d3f19de325408b87ee9847070c0d796b718460062679c1012f7d2d165888101015206540568cf28baf079c2ec85d703562d1413a49fb94de297c26889fa99e74f9cb7b4c9f89e214aa64dcc9b2942377a64dc11502363b2a649cee1022a))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec3178860965b06dc12081d29657087c8694b2983ca017c05481ac964b00c41d5805c964353943124b1b82524c2a58ac7710e7d2c0e0de8b0303e52c4e61896149623142ca4948798a3a21e2298c69b0a612c162f583e1295e15b4ae34b03852608e22c6cb95034e2da201ac0350b1a0e82580c50909392bbe22d911695db1c14924842328652bae29d92b095d319749784adf8a1242da56dc21f27c52b5e29d801f2c2d14ce2f583e90a650e5e1f0954726860e5a56ac70529252b4e8338f4495a30ffc3299176895f0874bba44a5895e1292566c76528052b1616786d894ff0b3c3c497c694e70ca476440cd86620332536c6ab2af1298ec15805c94b7030402147dd8d461f740ea4a3388222b7a517d83921121892516c41d2fed18b621e83c5077e13f4bb0883709a618b4a2e93b70719280e1f98dcc901732bc33d89e91a22202c8778c8693ff12b421b468b895610da33dccd50bee27fc4f48caf0d1619ec10d97930ae257ba4ffc9ff195e5b6c64549ff995e329c0758c77194e202e4058cae93f75e6465749f38e6245d24f7c18b17f927a665797a321de33023f4c3ad23c90eee14e829103e64f420fdc1fb2f720eea0fdc3bb040a0a0c0fd464dadf2591a1ddc9e913de0eec6458c6b0c9a0a0c140820f2f825bdc12a8cd50bb61fa40da41fba7a209540fd43bb87761934108864d050640cc12d81fa877727bc32697931a220eec6358d33208a33524f7c3bb19aa19344f7853b2ee527bea3982612bdd27a6bcc864c93bb14ec63f43bb877634dc32689dd21de32724eec3bb0c9a34dc653880b8102333a3f4c53b27591d065af8b6f0e9a1d5c3ac8c4c8c9b193466047278c2a1d244b7464d8c9a072c1dd8cd50bee19942df85cb03da0a7414d823918c61d0465a872723051d0600e874100425e4461f4741807a1e94b278cda8e4f0f3c951465986860922326ccc10cb20eec6538cd50bee19943268131194e0eec66a85f70cb219943268281050a51e489c83bb194e1b6c1408285016e10743938c5f19ca31a2393cc7719ca53e468f46db85020a14808464d994e1b6c3a08cd51a821c1464e812100d61ecc865864d0c111b6e66a8ca70e4e1d0464786db021a19347fc4741825e1b6a393ccd50ddb1774b7c8b788cb30eec6858cd50bba1964865882327f2340236dd36b1a991966326860287770eec141880a87770a141dd8c77198219644268cba8cb3329c1408285111620743d696ac877731dc66a865907761b6c699939b204a31aa36dc3bb0cb20a4414e823b03e6318c8da801b0f6651ac32690cb27f51966b8b8cae8c9b14eca394591ab9e5ef21ddc6590776195c8a48cc118ee32bc141911b0446318c88785910f66436412381cb26d632d22c8c01f00d21eb440e840d0a2a337a1ddccd50cae19642c881ed28e614ec9b5909d0b3218ac14186db0776193236dcc8319fa3404adb8cf88c9b33043268d2f19425b34691464d8e020d0c8a886088b230a040f6913887330e9c93783cf0bde0e0c8c184110ac50e5e2b4933686fb3c245768f0686a71be48b842db864a09641b0427d86521d020ffc6f3201d05be0ee81ae827b09649664103803e59a2080c3cb07b2189a024d5bb13ee570c2764043858e040c02180ad05020124359809f05420d64074817d06b61e043be876b0322065415488b900324ca408084eb13ee112cac586850e3a4a941d88a5082035d54c21404b88ba22ea024c049058e040c02182a106b206441ad810100961e1c09e82f5146104f6163810300860a84025835b0f0e0b1c081804305420d640c88a768097012c09e82c70206010c15083590322040451982c70206010c150835903220654080845d145d04f602482f5058e040c02182a106b206440ca8a6d0096040c163804305420d640c88a0280970b1c081804305420d640c880ad14b60124163810300860a841ac8101015a064402540f1899a0c84393404b85ea28b2024c0490206010c16382a106b206440c48195015a05bc4f64049858e040c02182a106b60d640c481910f0e27c2021c13d0b32547409e80a9013e07fc081804900960f2c00c81ff013e02a409e81030092010c0788b2b13fd010e16380ad020207fc04f8043015204f413e81030092012c32686b703562bf45ba84bf06fa0b6a024c599209e012402a834f91c20062025c13d008602a40ff8103009627fc4ee822f80a20e62078c0f114fe2cc2078c0f115a6166c56a40f18b3e1684597404b8dda010c054827d015a040c1a78ac3097e04f42cc809f03fe08bc19382a5164a04040d580f106a616440258037072e27cc566859f16062cec1798ae88b2302b4531453987a253ba1ccc19101190d4e83a836f245d03c635b81ab02060d3c561827d027a166405481ff015a0e0c4f79077253e51841af80e901e10d3e09e80a903fe1934056834f0d6e0b6a1a7c13d28a602b48cb827d027a166411782a5164a040c08080ad058e2c4c3c68ac106bd09f6056864d03fe02a409e86b3020609f416d834f0b32413c024805514e60d4a1a7c0ad0c9a07fc054813d0d6609f416d945315b627c216dc599164a06a458b90750a6a164459b907706de0ff43258a73079e0e641c1427d820604f42cc80a903fe1e041af827d0c1e19aa13ec0ad0b320b1c07481f313fe0ee4aa3866a827b0b1c09e86b304fa) (q (ReplayFast.packedGroup 6 0x40dc648835b052a18dc37986f10dd21a148528b85032206040098297032e165cb368a9f098e2a5c2718239027e1f9c17a82ed15311f9e5438457151104fe09f8463153902f605e87e6953b116c591413f953a04fc231845b16a12a760dc81bb08c62d6254bc4e907ba0dbc225407184de0ca43ba9037192242945c281910302004c03885978c7e446a038c26f06521dd46489511206e42945c28197032206041ad8013052a18dc34186f30de2165c03886e92cda131c11c8a9d169a2a5c5ad4af788c6234a2cbc63916ce165c1b783fb07ba2a7e30b8666953b0bb41778b3a8e7f0c1c54f463784de1dd41948c91206e42945c2819130021cfc0c080130c6e080a54bcbad17962bdc54b81b7027d01c654e8bdf08c62f62009c6f50ff23fcc39f9113090a004c00b90c900e2185c0d8866b010e16f402e4c9185860d6a643c0e30085320e2de83ae90ff21fcafc41c58c8a07143254c7d87c215b43114c69a6de42823dbd6b70b25075e18b81b7056e075a336c5e50ca21912306c42b08661eda2a7c3410236408a2a4c5490cda153a2a8c60d0aa1313e287969524ed3136859954c983f11ec9e64bf9988a311c3ab8bf296e74bfc32e8b7297570fcc7294ba989fa2e321e9c3df24f610a4217958300620ea41e9847d073a5e3c98e868e974f0fc42818b8c9723082ca354b8fa04e55545704b8da16a526a5b9d21727910e7636386c507390e061ef847b08fa158c1c0842f07b64b6c7e54b6fa18206725b4cc4d189e1d5c5fc4713852e0a4c0ab460d8c1a2e3c3a48b8c8c1b1d443a68ba68aa32eac5c88757175112262a88e6509120f641e5860d183e2da46dd948300ed18362a88e650796395c10487131b76085448f8077125618342a885bd19051c4e2a88e6504121c4a3ffc323064a446a306c7ff09122cd430683588fff154424483cb183e1ffc6dd81af04d240b259ac2c3059606c2306c48907b20c8c19282028aa30db472c85511b76007c1b78e5b1cba0fbc306853b166a0404102946a966b2cd429d8489195a32ac62f861506be09ac0d74b358a7612241ec83cb195a32ac311861f18be08741af460d86da39642a88dbb003e0dec820881f06de396c4458e5c8aa308641e5807709120db472c836f1cb60f646568cab0aa2317c1af937504de35a472e8623003a0fbcae5455187960dc46568cab16de04042a8853b18d2398a244c4890c1a08546dd836d1cb2007c59a47ff843a086c60f8dba8c1b12243068b731ad214ec1b68e5918fa36ec00f837b101244843ff900306de396c6438e5703de532c647d0671ccd2dce244853b06da39643068c7d1b76007c1bd9041103e202489083d907960dcc1b88cad1956323c0d68c870d6e395c72e868f183e2dcc312870b2e9a50825b9c36f1cb60fbc330860f080639a43ac8b72991f14ec1b68e59003e0dec4049121002e06a40f28e57040e247c03680552869321e103806898fb0f2c03b8c7d190639946438d6900fe395c104891f0b7a24aa643cc7d1cca0db472c83cb00f604349f181291cbe60cc7204c839cca0db472c836f1cb60dcc731857120a61adc0d681cb190635a400e900a9907005c02780b498fb0f2c03b853b0ac2398c6348e6918fa0dbc72d836d1cb201fc72e8d6907de31fe00e95a898d30db472c836f1cb60f2c6568cab18be51847338e5d124f5d64ace44898c1a31a46dd8489044231fa244c60d18d236ec6418e65042a0db472c8489079601dc49381af0a86398c0f6808a89130db41b7821b23f6247c24481ae990731a46dd83cb06da0dbc1028077035e31fc73282091cae079c8fd826d19030ecc4c04c7f835e31a46dd83cb00ee0f646568cab2ab2188c62f826d1cd231f61a18e5698d30dbc72d8713040a081c0d78e57039647ec6b491dd1cb9307e1b6830d1cb11c4e1b68e5906de396cb668e5c8c1b307c3068e650e262da4611c089113d307e10a871296d30db45b48e588e27183473283d907962474104820d1cae36ec03b916b04b625aa306c3d907ae0f2c1e88cad1956183448e8c1f1cae081c6dd8c2318be60fc100860f0e261bbc61fd0790365307e30683d90796307c9ac8b6e983f18341ec83cb06e60dc46568cab183e398c32f86230aba47fc3474c1f8c1a47842cc836f1cb60dcc63e8e668c1b0dbc72d83730c1a2dbc61f8e6718d2307a63ec58f16e931a632e896a8c1b0f5c1e5836d06e20f446568cab0c1a397c63489610d6210da634c36d0846396261fcc23187e36ea62fc7070e1a45c261fc36d1cb20f641e5896f16de194c30f853b03562504183931698472dbc1b78e5b07960dc46568cab04421544a308e632ef22dd47334c1f8b1e398c5bac57712d12dbe5ba8e6916de1c0410b8e6496eb39a45ba8e5706860d7c5b787031cbe247410393e31b752dd67348b6f0e0239941b78e5b07b20f2c1b982130c4a195432f8e670b1e398c2bb892905fe0c141798969128e2554191901a96df0db472c8b6f16ea2da41098e6496eb0f641e5892f16e639941068dbb00ee45ac12d89c296e70dbc72d83d907960dcc31286550cbe399c731858f0aee26f25b7ce691cae0d7c1a1896e96d35b6c1088dba96bf0f143004b5d88de1bfc9874b4387d204a4a788b2b01152d06a09912896730a8414981f2905b189431186fb0a7620b259bc3e700f52cd610292f8965f) (ReplayFast.packedGroup 6 0xb4c0d64d3f938226e469ec59f12210b061ec83cb05821b64354861e9a6f121c32a836d06de0ebc4c04cef99de26f269ac92d1252167c4814d2f86da07da680c74d12d933ce4828757122533be4dd875712d132ee4af89830eae2612243c65f067e0f641eb836d07a2121c14c82a50d821b0c5b28d21138a2704391874f0ea2345c4d3896b21fa06141ae4c9d84c622e264ac9c313821d5c4b54af995f2269a243c65f07b20f2c24390b8984722f40c689aa95f3270c3aa89c0890f0db411d87a9090d20264e2875113811ea640597c4890f121c1ec82130401121e32f83cb06e21bbc84792de876b27143a689c2867f0db419f83b51c2a32ec2438f1d06de046c57c8f8a876b32ec3d483b519de121c40443b5993a0ed465d8c23067e121c679865f1cf6023464a889699e70ed41ec8c2307964a2a64ec3b50f52308c19f83d907960dc46508ca31c7e327465d833f0f5238fc24383b51846197c04688a50b96540a1daccbb067e0ed46b28e3d19de4e9471543b5803e0ed42438cef15b234049d48f3090133f4c6da92191e8d0ed640483b5130120261da81ef06de32ec3d48cef06e6202432a858f12f615dc7ea93a51b6d20267e993a51b690ed61b78cbb07691ea63d48cef1976121c1b688091e3a366400d820d239e01a2404c7a92db633ca3d4ccf318460cfc1b68e150f5214ec2a192131c791ea61b6833f1c2a32ec6b2801d06f620243d4836d067e38546778cbb1aca007424391db1bed33ce6978e7b04120cfc2438cf31bed34be73d820b184632ec19f8487011a225a65dc36f19763a62680cad919e739ec61184871a5d32ee7528cf31976308c1f78d0115b2247c44b971300a2231a680ccbb090e33cc1b6836f03de16641d78d01130612241f7801f1706145c40e881b217a2004801845306f6166c1c64d2f86be5ea2691c9831a2b115c4ba4d0b9196118c4c14d01802a40ac81a805c99fb0dc41b788bb08c6115c4479469115133ce19f8dce82bf057c47f816911f133ae0f78f98984733ac611820f1cf5308e19f848704760d041af8c22867f0cfc7524cf1848626042e289108fab25042cac2ef12a10cfe1b68e8b0b2a39ec3ea821f26ea0dbc6758e991afa007419f9041103e56d49f18eae867f165473d87d526ea087c9b98ceb06de17dc1ec83cb06e60db41bd83790a761a8494b86230cbe09b4137858f0766257c483897b067e06e4297859d27d11f562ca8e7b07964d9c675836f19e23abc288810d1d823a643ea95b50252207472a914f288d33c62ca8e7b079604d49b3491992320b94174892e92332474179896e82c3058448e82eb1281058617282e31231057e0b0815f12c933ae2438e688b2b121c7348ceb0476121c6798cfd06be0d0444f822112be08ec24383d906da0dbc8b5808b00a655ec482941b1f321654678896c99fb08ec67e4cf3847633cc67ecceb0cd6199c315823b090e0d041af895f2106172c2d885c712ce24144b4896d19f358dc4344cf3a61633bc1f78ceb080e206c801848704760d7c1a0895f113e0f641e5806f123a33cc4b78627060a14ec2de89412b52218c054800112da232422d838e99e7227c03783d902525392678c59f12d133be1b78e9899d7121c244823b090e0d7c1a0896a993b188c31291ff211d121e64e848706de32ec74c8ea500fa35f466fc01d07de333e9dd965d2b51121e6e78ea500ca32741b6836f199e020c8338d7d090e3a649fb8ec2999f32ec1b78ad928f61eb440e888b1d3132ee1b68e8a993b3274655c36d06de327e1d888a4993b5fa400a80e924f9326e1b7836d075d325611d8ad8981b25bc4a682e312b52fbe4ba9519119526464c5899117cb0dc41b7846308ae2334a34898897bf1abc2b8404b8096545a5eec45308c2233a5ecc36d06e2005c07492ec979f237c4a882f512dd03e607982d71fe603e409c9136979701fcc0b4bc3806200b42254bb780625cca5d9c47f2f2910be23c836d085e10a46344bad8cf25d5a5b3c51f24052d6e25d80af09812d6605c96a901612d462b08dc8969b047c8b24b3b803a5652142c285013652da598c1c520ea1912591c6c50d825cc258fc77d15892c1e24194b695ff5eb47e54af99c2a36645558f7e95b3081c73d41bf837e39d2564d48b1fe2107429d96a309412aa61d3926e953f42ac8a7850f0dfe5c249354a9d8dd21a9c3b2871695330c9c0bc8358952f0b2c13590a68fbf16843ef4a938f020b0c546c2592cfd2a1e405867b13d233c2541c19122cd1c76377871c927724f43ab893a858f07a402f82c70359210e01696288fcf30c406940c3818e030c27847b582623d8a39fc045218518de615873f1786306c31b8c1b08ba02b4606473f9856306c5f782f9163e118c22e8aa901563032378c2cb04ba0d6a31bc4631551165e0c4916689c70b2c12e8358855f1aa4ae6413f8f6a01aa05ed329074901c60c89006802709bc194877519222e14a889037214a065c0c88181002618dc3748071017a04fc5d98aff060e2f7209fc13f08c62a0a09fc4630e7e2a4a05ecbb7160e0c1c5f2407180e218dc13783290eea324481b90a5170a06440c0801306b60abca88813f017a165cb3640bd8dd21cdc35f86670cd217dc309859909c62b645648b3115f22a340dc852f0d4602f4421854689c70bd41768bce827f01c413783290eea))) (q (ReplayFast.packedGroup 6 0x26c43548ac49a6f098c3354c3f820230fc137866a987f0f64a41810107960db4852892b00f654046fc820d1ea51fae4d885ff13851c9e3f589b0855f095c90e410186da0abc0808e84827b04f439389ad0e9226aa393c74f0eaa272a09ec9c713921d2c4d44101820204f41ec8727058630fa48ec36d06de0ec22e1c5c711490cce03d818b00ed04060808333042e24744b581cb067e0f64a0d81af040225b430782d71a6d0406157813d067e0db419c85c31f163d440ec81008a9317044c241d99f323c72080c36d06de04f47c58f490b860f641e58101040a3d2caac8df927560ccc0e581b106da3e2c09e85c307b20f2c30f82af1ea2194415b85f703b21f1496c883b1fd215244da4fe9867e1d5c1748d3d065e25627ccc5bd0b7632ea7c5c343067d3c7664a85c113013b2e3ac875b138d2a4e76589c70eb626aa498c0170169170e157813d067e0db42e188c586863d422e1c13d067e0db42e1872705021acc46291710dd21bbc49882e512b21d444ae4931926224b430a89c092631d447c58930918b0d0c67d47278666072c393480988a62652393c56103610cce39383330b871a9c36083d907960dcc1b6837107a2005c80492d921520a448e3843701690cce46287270b862a4c19f83d907960dcc1b6837106de202478e8c1d1fda0ccc31185d1280607d40d28f990eb6269c26d899908a61a2c4c74f9992b20b8c4a54f1d867e2a4c46288091e3a3e6448985cb13053e663a889170b96261a78ec3d90796188c7c589c090132314393833f0c1e2024393861b152615741ec837306e241ac10048c5918a2a4c482896b0b96257a345c6b10d151c9e4628a93067e1c9c78e8f47992a172c65d4d3d93921d344e34727918a2a4c19f8cf31222171c48345c3918a2a4c2e1890507b207f410187270c2a2442393c33f1a7a3fcc4888651286d170e54983d906e60f4495182030e4e1b042e485c31e3a4b1437792c28e4f0f6410181fd118a2a4c19f8f470e4e3fcca1b865112d51c9e4b689710e4e25aa7a3ca9307b207f419f8f471f1627244e0874d0c2a271a7c5c7570ea2272c30a89c49e8f0f6410183d11fe650dc32886490b72260278ec3d9079617242e1861e92170d0c1a28f00918b04f41ec88c5059630fa462c8c51222185430781ae9213015c1d848c5952604f419f89151222194478e89130e921d5448b890b06521d0c26d8909215e0b3422d88c49e3b04f41678d809dc30b4ca0d4ecd831a22ea765c7570eb226a2764c2cb1d8b0b0c0d64df78dde41e26dac45312c536061ec8c3facfe0b041ad4a93855e26de1b68e8490175fe483242c18646080a157c59910160b041578d810c2a183c4db837306de26ec84881ae936f0b046c0860f0c2a07ec4058599027a0f641e5837307a226dc2d08a930d861ba48e38c3e9b2f18e42c74a938c1e185419f8db50ea2365c6fb8a930a7219a2549ca93036537de1b9836f0b2636de14a903c9b6b0dcc1b789bf2122245a6cbc37306de25a48488904936f183c19f837306de26bc2c785930c720a5415089b706b61d444b34d81855e0b044058599027a0cfc1b9836d06de36040e58d970b1e164c31d86391b6a2dd41d98db70b4226d43a489b69b6f0a8414a833f06da00544e389c90e9a1d2c4b689a906c2065c8714db587b20dbc2cc837310160b041578d811b2e163c31d861303f9365e1b6836f137616844d78c8312f5360615782c11016166409e833f1b0226ec67789bd121e1d243aa82cb137e26848538197116536061b9836f0b1e0dcc1b790910c72244c48a8749122d0abe2cc837306de0abc2c98295215934f648a874d122d0abe2cc82c1055e18543079073035d0abe2cc880b067e26f415789bf0e9a40e44b442af901626f4160859907b20f2c69e8969055e189c00988b29a7b0cfc1b8836f0eb22684815955511a6263422a89971277136c22342c18b32202c1b9836f1372164c14a82c112752a1e69e89c09017202c2cc83d9079660f45434d1f8b3a2442543c80b12772704366833e9017166419f81fb12762a1c68f8101036641cc3598d811b2e202c2cd8751136e366636186e922e1365e4b6859b12cd360654385990ae604f46a486689a3f2a1c49d85730b3204f419f86151016166c4da87570cd235244b3480b950e24ec2cc8d1f1016343445d4d49aff240dc29c480b901625e268fd52b150f24ec2cc836d06de2a1a49dc599027a24ec3344d0180a202d249dc93b20c9124e24988ea927724ec30981ad2836183c09e833f0c7e3404161967e9a0333cc2cf89c71a02272249dc93b05a6183c19f8d1f1a9222fc45e8749117535262cc833f1a1a2dd268fc63f20c934361b6836f00a60eca5bac983130a1d244c3493b8b3204f4334493386da0dbc68785771a41121e49d8932827b121c5ba84871a1a183c309833f283604f448c8d1f1a6e24743ab892e9a6f0dcc1b88d4912b625bc17b8751129a34dc4e54d4986e60dc418282ff0e9225044a889711a6f1adc8354d1f9a3e24b2679ccf31229347e4e382ff12d93436243921516eb09549664a87950e0ebc4bc4a8786da0dbc2ce83af120d202e2cd8982890f08ec2438d371a920dbc1b9858f067e0db4148829b10162a1c6868d191a3e0d741a28b749a930f2c2438d371a920f44c1f4d4986de0dcc2c7836d1a1e346cb468d209a83) (q (ReplayFast.packedGroup 6 0x25aa07ac10901ea07640868017016e29b4058426193861d644d34109a5b203d2080c9ad229503d607a8109067e09844b78101120104260ec810d067e098454982b302123fcc0ec833f04c21adc3ab82c08d6f0b9c4ad410987ae005c0848b8502090ace69e87570ea2272a130c2610d6e040425b81d901ea0cfc38d82810d66366400b810d07ae042438a89710e9e259425580b312ca04341e5915506da237c1598de90222375246fc193113d1c5614086b31b321d44173895c8d6f076408680f5067e005c1b780b701621ac4ad786b709561c543ad89ad134e231636186e903f645c238ac96308ae259235bc1d9021a005c05b85ff8d6215261b68371086d09860ec810d01ea0cfc00b896d04c21c5425580b703b203d44b68101058212de35990c485830b9c4ac4261821a005c4d689a90d861ba464081fb22e21ac435980b683b303d419f83d907960db4160854911ee07642ff82610d6e12cc25b89ad0d861ba446289a9190207ec60e9171169e079c48548c5867e03d4160854911ee07642ff82610d6e12cc4d686e90d861d6c4d381fb22e22d3c2e589768d6f32547a38f99036109862ff81d911ee04041b9836d04c215c435786b712960bec4e346b782020db419f81d901ea09841b985710d5e325447b875711ce41fc45e42618bfe076447b8549058203d4080833f036206cc46f86b70eb60dcc1b7909106da12cc60589a7134209842cd88c491bf17fc0d981b103b223dc2a482c1067e0f641e5836d11be12cc25b89ad13521ba4640980104c2242e48593eb22c1237e2ff81b103b206cc07a8101067e1ade64a82610cd517fe080833f06da3a1c38085fe8d530dcc1b695928bff0cfc0ec80f502020b042a488f71a6e17fc5498c9506da1adc35488bc8bff04041b6833f03b20b042a488f71a6e3a1c0d481a511ce1d5c4d985ff12591aa60c682671215076608088df03b25c042ddc37306da1aa42dd857083b323dc2a482c102020cfc0ec84b3153a308a0ecc8df01ea040419f837306da365c0ec81b09b2f0cfc47b83b50a920b041ec837306da0dc4356906b02625bdc48548dfaa56237a0ecc6a903b215c269bc33f09661acc84089ac9a3f269c640c75b138126b664089ad0ea226a2640c75b0ea62722611c9c50ea6269a605c99f0eb626ca4bcc97912770db41b785c7075d246623088c891ef03d4080833f06da246447b896e923324642a482c101ea12cc25b896512c225ac07a893b08ba25b4839932e927703d449d845d12d924ee2e3895e9233152416080f502020cfc1b9836d123212cc357871712ca15c437489710e9e25ac2dd896c923303d4080833f12de24061b688f78e023a1a2a4c54901ea23dc38a896e91ef0cfc080836d181515261b6833f0202302c2a448dfa062260246ec37106de24ea2a4c7150a920b0407a833f192a239c46f88dd06da242a473c33f138e1d444e580f5192a0f6447346b7867e271c3a889cb01ea0dcc1b881af035a1adc835891912b5239e0fe83d930021bd410048df9d96308a46ec2671179152638a854891b71aac21b454982020dcc1b688db0d5215242b848dba5b223060d8903113091c56080871a85831c5446d82c125b223ca38ac017050e02c416088f3205655e435488ef0b9206c2160c2c101ea237c080833f0eae1d6c3a888f511d623dc38a86b111ca1184460852d11d6064c44842c181ea237c19f83d7002e0b0447388f30eb61d4447588f711de1b0c7fb86e903f604148b88ff30d66237417188da91cf03d446f82c102020cfc47388eb0ea62a7447b48e781ea237c1609581118212ac47283d707960dc41b79719052e112c22a88e685830cfc1eb83cb002e23d4261875711e629b4c0340f5990203d40c7801705820ca40ca9571190203d40c7801707ae061408282c11fe60f641018c8101ea063c00b83d7030a04141608ff307b2093410042c1990203d40ca82c102020dc41b789010e36147c2558447131e235422a89989203320407a82c102020cfc1b68901031e0f2c1eb84c314fe338e4e089c50e92270a07ac0f50582040419f836d0e36240660589c281eb320409882c1117232041608101067e0f641eb836d002e06040c8924d01624c0414082c31a3e269c4778957120203d47718ce322e21c044e186e925b227143a789c09a3f0c8c157835a993b0cfc00b80b1016e06545368af899030f6464081fd05820d7c12b88b899030d7c1608c9c8fb70f641e88539864a5c7a160c2c119260d7a160c2c102021f6c16785af19020994a88967f0a72199a640c3d919021f6c16783d92cfe07f23edc7db07b232043ed8d1f2ff23b14b3f4d1f8fb6327e1ec81fc86670f2c19947db82020b043ed8191042a09943338015010e1ffc0f6805d1922420c0d847db84ca040433382c11a3e327c19f8015002e1ffc45d951706b61d3c59a88bf0dd21f6a64fc26506da00541b78197158653ec64f4d1f84ca0b04080833f0cce347c09e8329206e18fc64883d906e60dc40d882030aca41aa68fc36d1d0e065c38088bc970b137c3fc42c185822e14649c26507b2320612c81fc987f0dcc1b78d96970b040433582c1917204041b6836f187e2e1469b82c100fa3202160c37306de30fc1318db70b2604041b68d3713724294477801707ae2e140c0810507b2324c68f97f90582521a68fcd1f150e) (ReplayFast.packedGroup 6 0x2292352ccfd2a2d1a661b8836f1f450986130801312dd010e0098043139518a63f5892a85630ac43ee45c985f60ba449f42d58db60b52166c29f059916ee03091e886a70ca41a945af88ba2f92117c26f045d07fe36181fe8b2b0fa4aac455585fe2d2a2a3c3f52d89139e66589e889bf007c1bd40f18e9603c226ec55525b5121e10b8b04876b19ec3d443618d4e2c7a01ac3fd0069004e37d801286470a04be8431d8bba493a16dc3cf21350b5604195fe859b0a5c75e42b3879e4de2147c3e5302109ee28e84e6849b085c90d41c99a965bf209ec0312d8502febcb8ffc817722f4009c0bb067e02fc09e8af9002609bc0e440138176004c1af41c9802a005c45d87552a2d04f612680bb002609ec16682db027a0dbc56e801506da0ebc2d881c907620144295837128d207ec02188bf0d860ca426f9615055909ee12680bb0026010c147827b06bd0a3e09e824d0176004c1af8a9706da00541b7826f121109ee13788be849b04f41b6836f0762093446a813d00a222e2126c24d0086271446e962a84bb116c46a424d817e27020c4c3d904c607f209ec981017e02ec009833f027a2a5c5ba413d8086261c0c480150176004c09e82cd00ba022c4524189992602ea05fc0bb0026010c16780bf1276261c09ed0a704de229205fc0bb059e004c021835d0652271205dc2b3067e0984009896d0eaa25942958261067e25b43aa89650176250415a827b008625c426d84df12c623e42ca80bf04c225b435d833f192a010c4b8837306e21bd4835832f300218ac31c848719de0c740dd828f1092503c22989670d6a258205dc37106e6010c1308971031241ac96c896d067e1d544b280bb02790626130801325b225b419f875512ca02ec1eb83cb0d722dc205dc261008625c4057896112da23746da401384c2004c05d818912ca25ac12682d512be171c856424d92d62324126845f12c1093635b895e831302ec13080131182010c4b888dd12c6237c4b08455119102ee009804301760a6c194832306a6257435682ef129d02ee05d8013059e0d6a05dc043192627141a58013059e02ec3148b1481770f648f0824d0406010c64989c500260f5c1b6801507a2005c1b78ff30ff20cbc0a3902123c20414131825d0312015c4c085b50765004e19f80bb0eaa010c130801312e225941b087f909b6258c22d88df11910d861308013067e02ec3aa8965027a063444f413d84c22f3a009c33f01761d540218015002e0d841da813d15f2545c009830912490ed619f875506c204341eb8017030a065c08288bf05ea3fcc44e436186c2063c0cb889086c3005400b88eb0316545a061c323192102ee021826112da272419480bb05860d6c130896d067e030c1da8af8817709844b680bb06c2030c1308c9d12d90d860c588ba817709844b6804313920ca405d91bb11ad02ee06a826112da005c45d818b0161010e130833f0e4202ec09e8ce300861d244b68361076b065c45d4361867e1d241af80c384de22ea021c33f01761c8409e826112de271c1da83611326010c23088d880870f5c1e881950086030c2954361817609844b7833f0e42338c1b0826f11790d86390833f0176338c0fd826112de0ed435c8353027a0b0c26e836086a70f641eb82a506460d4a26ec19711790ed605d833f0e42338c1da84dd0b962dd226ec33f01761c8426e43b581760cfc39083b509bb326c5ba43b5922a02ec4e3894d0d320ad4130896f067e1c84671836d06de16641da89b516ea16c44de83b10a5e00e4a0e87c30f8a211441d8b2f10d2151c49e862b0bee096433343b581760cfc3908ce30b7a2dd2190c19706c102ee19f82b301760c84460898f25b213744a686a520722bec2cc83b51309137619f80bb064223044c7869d056640e457d859913020ed62da833f13861af43708949136226e413d852f076a54644cc840f0f3e20f43808546876b1074498432193861d2c4d340bb85661b7c4c285bb12f20acc36f833f0e9602ec144c977118225ca05dc33f0e960acc16786bd06e20dbc4bb90390b3216bc2e4897b120e06e496c894304f60ac41da89750896546426e80bb119623ec14483210fb10ed615881b9067e1d2c4bb83b50f9611540e988cb04762b0a1dac84b165e2a3449a42b384c225ac49d895e84c30cfc13087210e9a0acc1da893b1309098619c833f04c2272c38a8c95138e23844da88e70b32166c61f8cee91cf09844e5833f0e2a0ce44e382bb11c226d465d8c9506da0dbc47b863f11ce121c42587cb075e172c5968cf291ef09844e5833f0e2a2a4c4e388dd133a0cbc4ad845b08a623644c980ad05c62532473cc950c5618fc31c848719de06ec43048e1867e0ce438a8cbb0e2a0cfc19c8c9506da0dbc641471584c21c544c285c119351c5613087151385230600b8a6d2f8e236c858471584c21c542e389848e2b098443188c08d6f171caaa426186021adc19f87590e2a0984a9588e711c2267c2ddc5bb1dc1239e19f82610b8e25da470c53b265d1c5618088e105fe1c52470c6b725b20bec4a4471586021adc49d88e106021adc49d8715123e0b0445245bb8c2616ea46dc36d06e212b446d471586021adc49d818d11491ade19f8757067223cc64a8a9305660ba44ac86f530021adc4968ecd058222ea35bc3d929cd0b06133978a83b311544ba41099846)))) (q (q (ReplayFast.packedGroup 6 0xa8c193cec506b10a8e025805109a20f5c1b883d106de0a8c19384ed089e1c52462c04b06da0dbc1d98663011519ee148867b04760d6245cc0f1002e22e444c88c50d8202c41a7870925b1231615b80f1113222fe3ed87c291770a64152835a917303c4025836d06de223c15b87db0d7522ce025836d06de0ecc33180869163014435d42b781e2005c44c868b0166012c2ff82b700de06340d281ab242a0222454c8a900950ade00b82b701e2226434580b29153172c68645b186e60db445442b78bfe03c444c80af056e1e0c3bd88b1056e1dec3bf85ff0d6612cc025818d021a0f642dc828101e2012c1ec83cb06da0dbc62f86230a764c5c2b081a9076616c467b8b51068201fc68345ff914a12cc0788899002e17fc05a48b192c224644b648af80960db41b783af0762014c2e8489f8d821a9c8b842b7856e012a0b0c16112a2227c49f48a784de4292452c0f1002e221644c80b08fb703c41b6836f110a1f6c14f829121322264a898af109561c5244cc04b112b0db41b7888e910b03c4025836d06de2214447c0510761221600b86c30dd20d3c05a46a98d5206b2425c78b0f891e7e49188c708aa24822e1c29b06a5134644c8795067d133626688ff099223f2266c4cd09a22652190c04b064209821a7c37306e2229a15bc18d2a4d07663578d9881e307644bb85c313021e7c425895f111e261c3a98319067e1de44c280f105fe0bec442891f12861e740d2834f120e0adc1a4488f83f622523cfc98103f6170c0ec879f111e22563b6889504c1223e0ec884b12ed1e7e4af8977130e1e7c425c9831a1625dc1b7845d12e656bc68a479f8ea60cfc3bc898505fe0bec174891f1286254c0d28907048207d449a40f1aa4203c426384c911f61e7c4ba434f802a005c0b38169069e02a446545c383b2012c2e18189111e0ca43b58071130207ec4258d98911f170c0ec8977130e26043c0833f0e9e54a44c141898096095c0c445c3930a004c2e18775130106260c4804a8b87261400981d912ee1ea4691878713011526129921c83b307644c0428986da0dc435a89fe83b30764144868b13090a2600a801700261e2c4af82fb128602bc180834e83b307644c1897308a611845f741d989e60dc41b787850512004c4c295812012232c14b844b03b1012e45c85c300961524452404b911e012a2a4c8b906da0dbc1d78015076253eca8c85489153183c2de85708fbb0dcc1b787dc914f0a04359868e913f0bdc48d471d8dd21a9c94e46bb8f5217fc37a45b98e3a080205dc1f512ad012e45c804b067e02ec3bc86ba8a9322ec45384531151012e02585b9113e152445748999a3e25aa2dcc0bb0d4e16e4457489784123992404c5af1322546422e880890971ac435385ae8d4b1a542cd86d08b73012c44f80bb0ea622e446288be8a931d6c45d404b8176012c45386b10b72005400b85490956545c352884b05263602352c017002a1a9405d484b8176012c45386b10b720cfc1ad8291059e366445d874f117d1f7e14c82a506b116e605d85b90f0222e22dcc23b017603d433d87df0d62366445f85b9109622ba44ac6a71b31223e05d868b86da0dc4345484b81760db41b8868b0fbf012c45347db8d6236622d8c37306e234fc39386c504d61abc837426b86e60dbc46f858e8097005400b804b04d6545c45c80bb0dd21b0c1b9837103f61a3c3538cfc84d702ec0259415115222e42e184531175012e45f88b901760dcc1b6804b0d5e183c2b885bd1149012e02585b9115e170c45d826b06da0dbc45888a50b421f6c44c87df165e16c445947df8fb622642e188bb04d622c442587cb0fbe118444b888f04ca2b0a3edc04b0b8622ec12c8325032a118444745c3927622922dcc33f01761d3c45d88b90b860d82025c0bb002a005c3c1877d009509ae44a85b904d622e2352c7830efa1a92135c0bb04d61e0445285cb0cd116e644a80bb06e60dbc2dc90930f0235222dcc89507b20f443ed88df0b7219123edc7db127a0b2c05d876b06b524f61ec837307a20dbc13582510c9242442dcc5b9114922f64e2862f13712246154829d18bd1ae64d9859f135d02ee45e80bb0d720054655805700b622e4a8c88910f0a1e1c2e3951d127a613c4a282fb12c924f635c80151956015c02d88b91122171ca8788a69123224445d492586da0dbc2d8c5b1075d226e1b6836f0cba0eba448c8910d7232ac00b80152a2e015ca8c84571151224605d88b90f16227c45e86b9002a32ac02b830105f62244054889a92170afcb1349099226166c486490186da0dc497548f9a15e010a47bc3d90796187c0d58624832b065480348eb83725d9a473c01f26a523864e1894905f625aa2e4c5c91819237e1ec801507a2005c1b781c50f6e19123eac92b060a25222e4c5c90fa9230636086c30f1d227612e8998907b27044dc859b13611ae635c88b88fbb07042dc85928fb30a5c15381f28b5f26442d7846108be26a22d7c8d10b5e235a37ac7d9119e1bd446647d98fb21bd422c898a8fb3265422f89888f8b1e1c3ba87c38f521c563e18715132a118c4cd47c391a2235c22b88ce8f530f5c1b883d106de111c22580cf09d91e7e1b8836f019e113a34fc69f0d26252a38ac45b08b226a237ac45508a2234235cc6b92fd11b7e19594ae8d7b18bca0846bb802a005c35246b98b96) (q (ReplayFast.packedGroup 6 0x3d4268889b0213166400980f507b20f2c1b98371150e189435781a90212237c3b5906b02c1042600980f511221664078804b1266317c141829102120582268c599040a03c4025836d0d52014c1dc4353842e189a190c01306da344c0fd83d9169e45c437791be8583046c157c20d00d5058e120896c82bf0dc41b7832128d2057c46188d102c62322151c01301ea0db4331865b1f2d09be00980f506da3d4432b8f5484c30d4c4b5425d917a24e20c4c70922e105a612e89c08027004c080c04b019e014c07840cf86da0dbc1d880f0802705a40098101054609841378793019e010c15786d311820dc41b78cd522e21cbc22386f506e60404009826100860abc3698371054609bc3c9906b07960f5c1b6843716b60622137c0cf008604040098261055e1b4c36483cb07b209bc151861f06da0dc41e8836f09e61dbc160841d086e147407885b50c8a213c7508405103e209c2328e95087a3aca160c16905462354151898f08aa0b0218ac72f08960a7c8b842c18202004c13080cf07960f6413782a30c3e0dc41b784230582111c28e8eaa85830a8c4cc40cf819e05a644c80f0819f0a8c08080430026098415786d31182012c1b6837107a20dbc0b4844708960a7c06791710e5e44dc21b80f1123a0b04b6d807f1b8a108c4c742c1809609bc15181010c520dc41b7804300260984157816908961b4c460829f22e2111c39783d10f2603c448e836d019e44dc21b8521011201bcb0e416985820c540b481b9055e010c15184d113710c56151801312d505a616081010026098402182af0da60a8c18a816885830a8c4884169854609bc46a81010086004c13082af0da6012c1b6837102d208ec4cc845908aa269c4c784370a4659040444169855e010c2cc82a30202004c13087470f8e26640b4816508aa269c16088db131d13462da80f0862b0dcc1b88319062a2714835895688af0fbcb0193b707210abe151810100260984157878e86a7090449c42c191de0a8e02182a30b8e03c2151c36d06de03c41d7804b01e20404009826107ae0f2c1b8836f0cc60a8c16083531132111c22b80890a4e130c037879f09a2138c4c982ff12c1138e5ee84551335115e080801304c2012c0c6852308ad134646688d708a6233a22bc36d01e20dbc5ec83b086a70a8c19f42c185460cfc1a9804b01e222a4137818d058206ba1a9c2a30202004c130804b01e2005c1a9935b11890d4e080801304c214841a983d706e20f441b784e928d206721a9c04b0d3205ec38a42a381e222a413782a3120206c2151c0f10096040400982610cc622a415187910a46022413796408547012c080801304c2198c1eb83cb0ee613040988135011109be021826f0b7a03c2137c04304de0a8c157c1010026098407887971382226446e889c84df010c080801304c20a8c3c74195922223ac4dc4189802604042e4404386da0dbc1d780f080270624137801301e2010c44c87c48313040402180f10312005c0ca888507b204040c483530d6a010c0ca826f00260abc3c683290096115ca41804b0316012c1b78a83092b134484c871488af012c0c584e303610d4e0808189008609bc00982af0f1a0ca4361804b07ae0f2c1b6837106de10dc260818b015619ec8b8872f088e1c52157c0430312040402583d907ae0f2c1b683710d560b3c2e184370982062c157835884df04041a989c713860404167804b04de1e1c47c43538202010c4d5837106de115c4ce946906a5115e021810108ae26aa1a9c46311b10c861b8836f09ca111a0cac3d70796055605784c11201010e0c4810106e20dbc53f80f1113205544808195138e236422d899d11ba111c28e8042832b062453f819513820624078837106de055448080130a3a111c0ca8899113905560ca89490202012c0ca832102aa098c3ea41558202062453f80f106da0dbc02583af0642004c3a3869f0b32065c183830506a60ad40aa4353809623ccbc5892c8643270c0cac04b032e09bcb39418982020d4c1948321031212543bb819511ba004c4ce89c708b6236224ac3210b5e06241a983291506012a190c3530202012c1ec82af0ee2004c4c982cf0652012c19080710d75124e0de864883f307e44c988f5092a26aa0fcc1f90926239235dc8d908be26aa356c04b07b20f2c13782630c490d4e1a980f10096065c0c488990d5a0c9435bc017231602d2356c10100860d4c025819703120224356878b193e01bc47746ad81e2226400b810d01650d4e078804b112a0d4c2d744d1852e46721a9c10100861e1c02580170166062c167804b002e588c05a86ad11ee22e41a9835904d2098c0d7444f86e60dbc41e90910e4d0cfe1b8836f101226442d789a908a251a44cd42b792d20b9c4aa42a38b8203c2084c05304d207ca080c04b06da005c1b780f10fb60adc151844f067e040408485c70d6e0ecc4318d00889f0adc3ed80f100962474028844f0e221aea227c0f10fb60adc22782a309a2012c48e80530d4e22e4a39889f0e1222c245cc37306da17042b848b385061bbc44f444f81e222e402583d9089e22cc462806f024a539235cc6b90b4216744dd45b18d5e16c2227c0f1056e012c0288779117d0a8e45c804b089e0a8c3c088a6889f22e4025818b01e2014c134808a854722e4025818b056e1f6c078818906be1df4044808b00de) (ReplayFast.packedGroup 6 0x1dd430f88f702120ca436186ad06e6005400b836f0b1e1edc396829d22e2057c45281630095055606783cb07b202ec00980f50eea187c47b810906521ddc36186ad00960f5c1b9836d06de34640aa858f0e5a45c40af84bb1f1a07e40b1c18b0b2e1ada0aac0bb002603d4067877511ee0ca435680ab00960dcc1b889bd128e0c1c1778a8311da25540c5906b02be1ada084c0bb015603c41b983710aba16ac83589bd128e0bbc4aa40cf81e2226405d801301ea033c47b865d0085033e05d801301ea0f641e580171262010c32e861f0f1a0a2405840bb81e202ec492801306da02ec02580ab019e24a41338e6b015604244de80bb01e2004c1b6804b01ea0f5c1e5836f02aa1e2c4d0816311da130424b8f751f024fcc6ca80510f89058e00980f50f16012c067892901e201bc11787c482ab02ac08489bd0176033c49480f11152243c4b48241126e07d41748954821302ec05580cf125226ec07888a9121e0afc00980f50e8e16c43b387810efe26bc4df89a12a6621d43ce810911da06c40548af6821325a418c801301ea1d1c0b38349056e09040fa8936819f03c445482050b8a06ba05dc0ab01e202ec3ee89b8817702ec05580f102aa033c0d740bb819e004c07a837306da0dbc33d86a90e4e02ec0848d1b035a18a42c7826b0e5a0d3a084c0ab1371033e078836d06de0ebc02580ab019e014c08481b102ab16ac4dc41098212004c1b68e7e821306ac078836d06de22bc1d886c500260db41b78e7d07de03c402580510156042427984051036400c0b4838c82130a041eb83cb067e06240aa40bb80260db42278f94815702ec0b180ab03a603c400980f50e8e0f641e5836d06de042410b892d125e076431281a90d2616f448183b303720afca98803910dd058e05582810ae6004c07a836d0176042462f8d1b0cba15840ec81a50ba102ae05d80ab0bfe22942b9801301ea012c1ec836d07a21c4438685af032a317c6cc8b651a425bbc0b1825c832b0db42e441638316095c3ef40ab914a04340e9801301ea012c1b6836f032a01bc05d8109015619747c28f792a0e383a055c8a5017603c400b816307960f6430f80ab0512012c00980f506de1e5c356818b0929065605d80f107b20f2c31288a9035902ee009836d01763a1a084c4d103a615cc07881091152184c69a410989a204240d38a8682bf0f641e586b10d6a187a05dc0f106da0dbc0af8c830ae6057c4e081d3125606ac0d38a87122206e44a4801301ea1d1c67388730f9221b443e8845056a14ec0ca81d5047600e412f86fb0c12216c3eb826f12d6098417180ba84df15cc00980f50e8e0ce43b58249138a22f435e866f0af9097e4a4804b1386238418388ef031601bc0464163913202d20afc5b906da03c41b783b10026097c1b68e6b01e2012c028801301ea058c2fb81d306da0dbc07e826f0bba0a8c0af833b0c6a1c843c8832112de19341a08f11066601f487c8e088677004c1b6885f10464fe473f43218e0a0dbc2fb80fd00260db4190834106020ccc09f8e59002603d4025836d00fa148c7054333802603d41b68f810a463c42190c01306da0dbc61a8e7e82bf03c44548163002603d431783330ee6057c3828915048225ba0afc223002603d41ec836d06e2005c1b787910e2a057c22384891d02080c8f38ff28547004c42580f484df09bc00980f50cae0db40098e8884df134400989b684bf03c402584d106da0dbc12f83b300fe34ba0b1c4d103a61bec0b1823b0b72138c32682a284bf074c2b9801301ea012c331892b04be17420b1c3210df613442fb81d30ae603c400980f50e8e0dbc32485b911521d9c3c0826f02c603f461a8407067a0cec40e8823215643643028609048e177c4348845109221b444186a50e4a2722324c01301ea0f641b683d11f0a344c7c486570c8a1cb4324892b0ed607d41a797ab12d50c8637d81d30b721934009836d01e2344c45481fb0bba03d45a791710e123e0487c83211c1116e62b985b88cf703c4686804a8313004c07a836d06e21ac40c484368b932bc419f42bb80260f641b683d116ca34820b1c4d10576058c48942bb802603d43a382bb12ce33e448242bb8376004c07a874704820aec48686a52c6a2182271c01301ea0db47c286631e950cce48b824112e1074e078820503a6076419985c309c61faa2e1c01306da3a1a2dcc8af01e10cce0e984d1040a07642b983330b8617442dc820500260f641b681b303ce33ec8ff834e8b73081400983d906da06cc359950127c616e22e1c1d3040a03c4271c8a9035d13462b980f1107a1ae4454890886670814078801306da0dbc7ca82091ea247ec1d941d9802603d41ec83cb06da17dc313862319aa194c32e8c5f1266346a0e9c20501e2004c07a83d90796074c0ec81d309c6072c10280f1002603d41b683710b621c1c54393d10ac2346ca5b41d9913618920e9c1d3040a17144e041d3840a138c0e581ad27a2171426881b9002603d43a382bf03a61f2c43a86d10d2e1a4c4e181d9131e02b434587c283a708140e586a90b8a004c1b681d3173e08ec6789501127225ac19983252315138e10284e30b86171607888a90b7a1aa22e1c0f1009624442e28d0c89c7138c10280f1002603d41ec83cb06da16bc31289110b8a346468d8c5e8b5f03c4009889b01e9138e10280f10026))) (q (ReplayFast.packedGroup 6 0xda472f8471067611c47a2811904120c1a19fc407103a1424a84433d867a3c0c7868f071e160da4bbd888a867b576c031833d1e4e3c3c7908f2506ce11c4b38433d80c60da472f84711cce0ceeb388e648667022c190cca704324c2c18cc01320ca52bc8d1832b0fe208e433e82a7297e028cb8d431598a20802183c705080e20748a790ab094228b43044303ac92432c411943a85eb11bc27b9687093d0bb6211850928590af6a9d932284cf1064a5b42658bd62c820fcc3e72cbd07560fc8e5b04ce07541328e6320ce009c9fa82ed1be909960fc90671cb6009c01c826504ce0bd49fa82bc85eb5dbc7a042bdaede3d120eac1f920ce396c0fc826704ca086c1f1807b03aa0af401382f527ea399a17ac88b10360da47a1813502523cd4b178e40857b009c7a093f51e89075613381d504c9099e13293ff03f109960fc8e5b004e0bd413382f5057a09940fc8e5b07de0c0c1868df326f637c2181c2bd04ca07e411d8e5b0bee0ada180c73116610bd672c8e5b2c660af417a81f915a65b6c8338df485eb0af413281f91cb60bd4009856103f2087432f93ed247e405217ac59907de07bca138dec857b07e472d8027057a337c133c2671e2d0af60f38e5907de08be00e822e856f0fbcad4942511164e949f993bb0a5e1a8440f81b90f4a4fa415e947c84cf4fd48338f1a83f3099c0fc8de7056e3c2c72d82ed803608349d441f983f200e415a42bb88f24f9215ac08b2075099e72d826703f20aec1f782b51116208c40d881f0f36400c3d29429268237c40e8803f15de4662161c45b0b4d0afe9f18431026a4e5c8cc42b59cb60ad415dc2bb19be396215bc1f91cb60adc15f92b71e010afec098de700360fbc9dd93a923f256a215bc2b703f2396c95b82bb84ca222c13796311bd10adec0981f8851356a4a1286a1258d07e672d81f905120adc6f382a31e0d0ade732888b103a1eb48da8dba8513396c14482b580724722144c2891116207440092491cb10a261f78f1304d7007466741f99cb607e413582891bce0a8e00d93c5053f048491542899cb607e41358289003636ea144c3ef1b76081c56f426f840e4ea2135cded1e0e099e10393aa84cb006c00e8de884c304848ef425f8e0a1814432969484bb5cdcad442418cf2122a117d6452b5107e601c81f58116411a0ecc4711c81075601c976e83a708741f0856d070a079c62a4195810a277a0c4c013218505a60e085ad20e9059e38883e528be081484a943d07b62baa0b2c20728f5058e35a913e82c3149c534415f9f3a13d47cf41558e9a1d4453d410988fe559a080c3070606286207aca3113e20bb451240f1956e03d408080f5151203c43848abb05ea0c240848a9a81e303d4342867d0d061a1c1598a8908fa03c455d84c107ca199c31f86f9061204260fa8a8e81e31bbc0788a9a8203096c4e940f58d0a19f43418687056645e4544847d097e130400983df15761a1c33e830706022a5455082c32f86029c00c91f726520ec455240f185ae1a1433e86830d0e0acc54482e705ea0bc42c38aa115762a3c1618709019e099455b40cfacfe080a05dc013307502aeb98902928a5015e2a4921480970fbc616404394e2168453a4017a8a641d4b98401587de072ca2e843d09fa206c40f9003104e433c1c680210b3e015c06a846880270054078801301ea0f641e5836d06e20dbc00b80430f0a0ebc2e0861f0156131c223804b2c5a3dea025c0ab002603d400a80430f0a0f643b783d101e20db41b783af0b6a19142798365009610f47be8f73111a271426793bc8157004c07a801500861e14078836d06de0ebc369878911320dc446a80ab11b610dc28e85231e2a25ac0b288ee815702ac00980f5002a010c3c280f11132235422a898e8157004c07a801500861e141ec80f106da0dbc1d783cb002e170430f85c30097004c07a801500861e141ec876f07a203c41b6836f075e16d432286d30b82005c36083d706e218a4025844b053e45c437c81f504ba3a22025c0150086004c07a87851331010e080801501e2004c07a80430b8e1b4c055804b1332269c22c845111aa02b44c740ab802a1b0400980f506e20dbc22383150f51012e00a947701e1005e00a80f1002603d43be86a7002e1734a39801501e2004c07a877b0eca1ea4360804b06da0dbc0c4888f0de9005e00a86a711661b04078801301ea22e4383861b069e058200ac0f107b20f2c1b6836f0176005c00a80ab0c3e16ac1d740ab802a02ec00980f506e60dbc329865d0b1d005600b8015017603c400980f50156226c3cb40ab817603c400980f5113602ac078889911a626ec00a8017002603d43c788dd08b6265a00bc0150156005c4b480cf05020a0c4a382e312a9033e0558017019e268405d801301ea1c341eb836d07a2317c6cc86c721ba26fc4cb84c91a2d033e0558017137602ec00980f50bee1a2c66a898d18be1b1c2298996802f02ec00980f50bee1b1466a8c5e802b02ec00980f5002a1e0c38880170d8a033a00bc01301ea00543b580bb0e221e0c3c0804b002e095c12e81950576317a00bc01301ea00543b580ab137e02ec3888783002e033e0ca8c5e802f004c02583d706da0f4436390dd0fbe345c0c084cc802b02ec00980f507b20f2c06787750c4a187c0aa8015034e34fa00ac0cf07960f6405d801301ea) (q (ReplayFast.packedGroup 6 0xfbc8e491250bfd1b461f793bf103a453c28897b48b0309ac07280db07de4efc40e914f0da509ae06d80e520ce39c4445882321b245b411183c083a73a041f7826b1ae5036e1f780e503a6036c3688eb90bca4c2c2b692a50b021652368c51107de52b42b395b3083a101440e914f2c0a1b4206dc0e5194e074c31587151d723344742822101b60ccc6bb47158a2218aca568e872b6a20748a780db1af21dbc73b821b0e291dbeada88250f8220748a78511084f047c8438139084646ccb02846d27b6394206dd5b5103e1e9440d9003103a2004288802701b60074a52957f06f600f4213965283a73aaca568ea880ef03940e980770ede37146e483ef2fce4ffc6de476f9b8a37346df8511296620748a790ab243235443928dbd0ba3144491a86b680ef039465385d100ee0fbc75487678a224efc39fc81d229e42ac359c6b7145a5d9203bc3ef06d23aec7548e852c0248646bb80770bff5f9c73a45d181ca17442b383e3232e10741f780e50bfe14449df862f903a453cbb245ffa24a159c3598d728ba3329c2e8862f0bfe07b439f407780fe086c2fb8bcb195201da39fc51129662074855914f2c8a1ada392c3ef2fcd17fe1f78511296620943e0881d229e0da4b0086d30e4a17fc722472587de1444a5988250f8220748a783692c02144490c8d670bff04a49b383cd27b604e408f97650bfe05b2369c51107de5f9cbb284231cd518be28883ef1d1256d440e914f0c5e35ecbf38e7927321b4c238867a8c5f56d440f87a51036400c40e88010a220fbcbf380da8ba33a04756862f03da174473886c980fe0c1a2e8d3f9103a42acb2085338a76082499141d38a661c946e48dcb01ca4b7404281d31b8a4a9420e851107de4efc40f88271036400c96e80850ace35446de957f01ba51442b9846b03961b242e8865d1b9e14b48e547258a66372c3928dc88e5f468c393d1f700311c9629980e50e4336fc37cd2190d7b55ec6a8453381ca14cc35e86f91d720fbc985856d254a043420e93b10df617ac2ca46f9a24a4ffc8e446d1a24a3944948808b2ec51af629980e51d52159c89286bd0d6636ba35ed125208e4aec04545338d7a1b442998eb9194e35dc9ba930b044204a418c453381ca14cc6bc8e8703da1be238acbcb2f6a394237cd5b5103a2004b20853b0deb108c1bb46d38252394a368cea91d5614ceabd85328d7b039401c92191d0e3a14299d0470a66022a35cd53d0d711aeebad942685130074ad241b9803a0fbc9dd81b905111ae629394d88d6f1c145af867a8d67590ca2846b187d20f8c7c746af85560a940a790fc8c1b0f7c35345479b8e151c6dc45ef87fe11e486e83e709c217bc09a860d27cd1ab62a38e508d530f9c353c4790ab91a961f3869f8be2138234cd1eb25ce0eda34bc341068a39ea349c455071d17161ff84cd0b891a2e9ce81048cf71c14893467987fe2f5c86e465b87fe45f42ae84cd0cb519be38d97048cb712042b1864dab665fd492346498682594206dc027003a2e94abf803d01b60dea2ffc0d50bfd1606086841d0b0118d65a18d668c5f48646b9462987fe138c2e245ff883a57ea2e4c3e90bd6404a2e2c3ff16ca403c1ee45818df64ec21b7c47123410db603193a6869f0eb4a5183870ba60f2421684350b0221da072c0e51cb507561ff84cc81cb0db40ea836f01ca0d3c0f28dbb20ce398c73393f500024ea42e1820d1cc9170e10e95888b730214528436d83aa4ffc1b741d59cae0db40ea836f040e4ea400085b907120f7c6538cad23325a5c2ad8e611f960ffc2ae45b9840e0fbcba6813e8b6b1b1436085d488d3062472041d586da0dbc07281d50112395c733826f1ad211a473140138026210a2d8c01318d116be0098b40894b004c25240c9802603222d6c01314c5033600980cc8b57004cb8d459f8026296a2cbc0131861030600980c08b1f004cab240d1802603422c3c01326410c8e00983228afb004c974457180264d5a2aec01322791526009931489c7004ca0944e180265002268c01327091336009936e8993004c80644978026405224ac0132191122600984e087bb004c1ee409d8026027200cc0130031028600980a084df4fd4000826e88d30eb42b381ed2b320e1c227c0ad03610f66398852687af0d0c50843d19e7e3cea1e5cc4d040a5b321b7c36f1cb10dc603587ad103a0fbca1d436f86da0dc41b7437380422b5c0d74371869e0794984436f803e09bc72b436d81ca36ea1b2c0132f750cee6e891b6860f4d8c1e7821126ea2f2c19d80778026496c10a97a700ee468c1e781fd25120cac33a868323ee4e1404e927d0ae10396183903b01c90c8632d914c81cb396c1a7830701ca397c1b493731cca323c9fc881b043658bc5e58e4081cb0c8472d8e5f069e0c1c0728b811c810c8672b8e5f069e0c1c1b2942b02520c821a7c1d51ad10c1e0ea830700fe35a2183d1811cae0c1c045834f1cbe004c72d8e6507de225c3828407103a42ac304853b0e7e59021b2d5db1cce0c0c732434f96360c1e1838e5f1cb63904072808a86931c1407fc5432d02101a072c01308e2329c6568119111620742f8916d237e08543dc8237046a468c16b80ff055a47dc066808f01ca1f9a19ec5e506660cee33e92888667004c83291a3046a51d40668b12860f3904199833d1cae576c72d8e4100c6) (ReplayFast.packedGroup 6 0x39ca43ac3550db921ce090954090df048409f486d861a3a1a12ec3e504b921a60ba8dc72d2e008491442d582620b545b348618192055a42dce81101e4f1474197cb109f4164722484b85f6288a316c3ef06d213f4316970308092126a138e70908b108c73848438a465a12225c2bb0fee04c4ba58149089520f6a138e309013509c6e247eb8e22148ca3847e7a84e3aaa3efc7070f1d1f7638294c521f11f6e6a892dd1b951f5e00d8b908fab04c497f47cba8ea47dc88347c9824e46f23e3c5e515a11f16204881d189e5e0454f47c3846a43ca3d4c3ef0f3f082c09f4787803200bc11c4785824a020492b46d183a252aa356c2152c8244e4b0881fc8d3b088cbf945e383aa27ca247c3ff0aba17c418a44278a220392207c3b3140909fe81d91eb00a20afa0bad18102e906e610c826482eb06e421381750da209fc207807f24aa3a02207c1b902ea109c368827f1ae64fdc8338eac84ff09fc03f925505874dd429b427f891e1ab41c583e3278203949b3810d02520fbc9df881d0f7209fc40d90032156453c2888369058635e466b8e5127ee50a4abf847106da58142ba849f0dc61a7420785e2891f35b49fb8319a0ce3a220bac31907c605d4247838b1ce21e14755888b10464364104879f2fb60394a5583410a2e072c10a9155227240cc0518019008e1e1a3cfc2091116208c86c8d7303a24fdc123879da3823ab23c2c1b90d5b0e2c326431982ea109c7404175884e06e41c586d1063219340ba83e3071639dc445881d229e42ac8aa812f01ca0b0e28886b282eb06e421386d10632222c40e90ab229e0e2c32682c32fb6039428886b30a22222c41287c11036205c801881d229e0f8c1f78369023e0d040ba821522aa04a472886ad06da581475985db08aa4a2497e81d51d7d0b0e1c5864d07c60e1429d82c302b64722161c88b103e1e9440d900310461e6c1f7838b01ca04bc3c282c31af119361f1864c863339ac18c879d07de0e2c743969f2fce03923cec3191d0e35b40e893f71d12222c3c5c82321b20824aa943198bee4c2c1108cd5025e04a418c81f48f0f2e545c38b930f16229a3c2c88b103a42ac27782052cf90b0e0e882c328511b4621381b900ca0e2c03b812f24f23a12326d30b208e08842b692ad254a0e140299548891f109c0dc8065071601dcc108f8c85870b0c01f442783720fbc24784270c9a3aac7548cc71992222c9bd881b0002400c9fa838f1d5a10e48b68215046e08d48d182ad019a5852213c48f06ea06e432685370da2123c1f7838b2d3e039428893bf103a453c85584270a861ada3bed3611ca1109e247864d07de0e2cb4f80e5277e20943e0881d229e14442138e768deb04bc074807d00e60ebc93a46d1891e01941c5969f00ed19362478635a61604a411085f719aa4dd418cc33d063109fe13f8ca48bff419c6bd448f80ca0e2c247807701ca17fc1f78635277e2074400864d0a861bd2326c3ef00ca0e2c03b80e50c6a4efcaea8d78891f123c31a81b91d52123e326812f06ea35342ff83ef274a04bc6bc8c65080e150c9bd881d0006200424783771af610748b68235046e46b435dd69b28ad19360dc98091aed17fe032838b2fde01dc2ff8635a74a35ca180c3ff060117fe032838b2fde01dc07283ef277e5754368863483a75fbc0fa41b980ca0e2c2cc8077037249cc1f497db03a63a1c032838b0b3201dc0dc927307d2074c1f783691d56175c75990591ca211c42848405103a206c8a7880106da400c66b8cd30b320fbc211942706ee126c000838f087614c22ebd45b1036400c1f786ba837301941c5859900ee175c0e981b90c5604bc985859901b635e22ebc3ef0bfe175ca1d8e808baf0fbca1d83e30bad17fe0e981b90bfe52b474345ff8372074c40d900319aa01941c5859900ee04bc1f1930b0ace461466c8d790c9a55140ea8eb283a701941c5859900ee04bc2ff81d28ee70f143b94771879a0f243b847758a12196a3b8c73b029613c20e9c1b924e2074a2c0d6f30cb5074e0e985810ee235ac1f7955d1cd51dc60e980650716166403b85810ee21dd46b6963f1ae91ddea6096fe8eeb0fbc203881d06d24164400914f1ada359c238836d0ee71424211963c8ee301941c5859900ee06e40e9980907de101c40d90030b0217c410a87712a8a3a0a3b8d059076253943828209172d074e2c081d28e4b11c438291468cb71c14b848b788baf06e46b98cc71992203c32d8ea68907120c1ee41b980ca0e2c2cc80772d3e1c942eb81b91af11c96032838b0b3201dc2eb8725025e17fc6bd472580ca0e2c2cc8077025e53742eb872500ca0e2c2cc8077025e1bb42ff8d6a8e4b175c032838b0b3201dc0978d730bff01f492d45d780ca0e2c2cc8077025e53742eb85810bfe222c40e88010e491dbeb2d91548e4b596474445ff8bfe4fe440e88010dda492473546d3903a42acb2445ffa7f258c474045d78372160474398091d551606032838b0b32608403b41b980ca0e2c2cc97ef00ed036e0dc93f280ef175c072858100ee036c6e485ff0da51c56bf38dbc8da755ec6e545d780ee036c6e480e50b0201dc06d85d70bff1c948338dbc8baf160403b80db07de03946a88dcb243217943288dbf2f664a9437d841d023e4ec22c0c0771b8a036e83380da84d700b42eb81ac81b7039413580db0b02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1de1c580db02b601dc0ba83ef1b8a4efc40e914f21560db46e693f71aa2115c6e597e70ba217a222bc17501b637141c5815b00ee0db46e693f500020fbca138dbf27ee3544977889886db036c1f7817506da372c83387151b890db606d838b02b601dc1f781751b8a4efc40e88010a2e16642648655263e08741d78dbf1012108c000837708ae14ec42e95ed154e0db2264c17501b60e2c0ad80771b8a0fbc9df881d229e145c63d8599194e022426783af254a0f8420e842d086a58146dc84c90d72371a267ca510ca6417a232c5e50ca619121b6cc071812194c2964323864606ca05fc21d0caa179405f808303ca19cc33e8b6527861c64ad6414b946206345ed40db81b6419c0a540f1842e4a4a06dc0db08ca13ac44540db81b617dc232836d02960e2c072817507de31ec63b8dbf1aa2222c40e881b1002400c09880e92e96133c6e3851f0896373c28a854d230a15d429d85652b520ddc34780010d2603c22bac1ed100221ac074813118ee31ec2ba838f087247c40a481b105161f2a2bac02100020de420e98250d7515361d7866b1829133e0ba888b103a200440d900318ea31e41f78369087a5a5c1c6800100560de4ad4841d0842564418e95d31b71036e232814b02ea1534267862b02ea166406d8dbe8a9b05d40a58cd50aea372a298c523226911961b6838b271e0db40ba8d5122b614c40ba8dc91116207c413881b200635442fb836d07be052c1c580e50be25f4c6e39697087a13f401080192696174c29180c5181e15341bf84648ba719ac5c78dcf0d9a31022a6cc3d14be12ec33580510ef2219a298c36d07164e3c0a5838b02ea1f6c6e585d30ed9119620e83ef0716131c21e84fd2a7a0e34232859b0d9a30ec2918dce86db05d42a6853106d20fbc1c580e51b8a14246df84092c7e20746e3914f10021dcc82c836d1b71169e2a18423261914c60ba854d1b96169c44d859902ea0e2c0728dc50bae55ec1f78509080a206c801881d1002453c0ba836918c231746ab8d5f0846509c1bb8001071e416421d8d5308e20db4298849a8baf05d42eb8dbe8b4f05d42a68dcb19aa133c0ba814b0aeb31ec1998d508a9b1af42a681750aea37141f7943b004e20748a79697071603940ba8dc720b221a22bac1751b8a3354013814b02ea0fbca1d96971036400ca4f85731b9646149528c7b1b8e0ffc9ef87370cd915360ba86bd1b8a05d46de81751b920e2c072837500720edc956854d07de222c40d90032852207c3d281d1007e2074855914f0a12115432d454d804e05d41f783691c72325c64c8e0303a2222c0258509101e2074411881b103e15d471a9059229e1e6c80187a51bc250a401f847106da10ec22d84550936169c371869b102a15323b6c3b7255a358a35ec1751b8a1af46de8175071603946e283ef080e20748a78d510a121db4434c7251b711db6855914f2b2e196a35ec1750296372c44591a90bca0f842b692a5083a1af437d861f0ca61c0c6e746bd87c218b4284849b08e236e42c38dc68c5b13dc88145d38ada085c832848718f606cc11b83228a6714ecb4844cf9b924e946df4333842e0cca226c4712d11052e0ba814b1b990e462cb844c82970e2c07284cf02960e440f38533010605d463d82d510d114ce9fc93ff0a6513ae0ba88b28723133c0a5838b01ca1af445881e709d6174c04183908bab48cc380853b2b7d0e460ba83691b8a21a4b4c83908ba74fe4299c175111d13ae26793ff02950e4682c8db88297133c35e838b01ca05d44489341117236f49a088b103da05d41f78407103a206c855900318f631dc6df80e902625d2c299862d00ba4e74010802f005a2f0c0d780ed07225a5c15682050ae6371c0a596fb0baa174c28f84eb0eda373a316c3ef080e05d440e880101d231dc63d90ab0c5a10741bc80012d2e371c0d881af014e081400c96fb005e00b40238dcf21e62d9a316c17507de101c40e90ab22a606bc6dc82050c5a591cb658dc6917305d41f78407111f223c459d6311b7d22c60ba8dca915f416470048a5ac923712267c6bd0716039444a88a502ea0fbc6e584cf27ea00046e3917326f636fa452c175112237249fa93f7004209dc447489182ea372c2f48dc50da6222a35ec6bd02ea373235ec8910ac21af41f29327114922a60ba8dbf003a0ada452c891113f158410b889da0ca52bc1959835035d1af644886bd0b9605d444dcdbf3012371235ec1750d7922461c580e502ea224444d93f71b91226e44a8175071615dc44d821d113a0ebc6a880832ef2293a44ec38b25de481244dc3e502ea0fbc44d8dbf260e4fd46e380012e46509244dd2a50ada17dc66a817518f64f1c9a64891871603940ba83ef1122223c1db93f7255a38bcaae8e0e912305d41c58891043a020c0f2977911360ebc0d7954b16a1226e97788919132224444a48998ada085c83294af02de4c4244bc6ef295d22560ba8dc8912305d41f78dbf1b8a510c9fa488f82ea35422f4c1751b79120e2f484828b974ab42b082170bd606bc2e58c7c8f6f109420f87bc8d9f02ec3db446b9b8e371415d8dce81bf1ef420e87e101be11aa365c6cf0d964012446d1f308a630da442cadd2062555c53548838a46031482e44cf9116206c801882310be0fbc2bb85dd27ea4bf431884cf00110b5604182d490fb081c09f4877a0b2) (ReplayFast.packedGroup 6 0x34014824f04c60fbc445881d0f5a2e44000826f27b2392a137d0592d2e3a9a131c175001a0e2c267424f899205d601487a9001902b638091c4805300341c5802904de02b40f2817504c6150427580e5010603a413b805f00420eb49fa824e84c705d405693ff06e5093e1378eb882eb0034137886d015b02b40ba915b03da098c1378e8682eb05d40569199071600a431594c70a7609bc21886651d724fe440d900310461e6c2bb888d25f905d61378e7704de093a056c26f00523354006817507960eb40f685670b6a528c1c383cd035e06c4102828b015a02bca2a93771dfa53d21e5c26f001a0dcc1e581211fb90f2e1b9826f005200349fa802103123bf21b9c26f0052151c75c417584de00340ba83ef06e63d4c2259501027d0dce1e5826f1d7209bc014800d0a8e39dc0f8844a84df09bc1b9838b2592079495b843b01ca003408d826f06e64b2495b8029001a151c0f785a286e755ec2ba826f005200341b985a30b824fd4010854c8b8304847c645a384de08740148cd50a8e346c832822d0456468c8fb82ad012200621b9c21d03ca00340f7854706e6153613b974c84df55ec2a6810d04de4adc1f280290c5600349fc881d104620043cd9065295e085c2f5832b25c614ec26f92d11d0a4fd4b458021039600640d68093014e5394261454daaf600a4137854d0a8e4adc742426f84de15d69568217090e5624026818884df55ec00685750b4609bc0908f4c84df00a4742826f0019168e006801f005218ac1f7946b2b6e15e6102853b113915d6014800d07de151c2a6887d1ea1159620084968a9b16ec0064547801a4fd49fc8001276915060f296d7099d13ae0ad9394889704847c740298052112c75f90670051112e0f285c303ca00341c5844b259210ec267c11b01c9112e833800d0b763a2221dc08301d25c3203bd507001900a601480771cee00a403b800d07de0e2c21d8207027e045408d80e5303e394221dc02900ee003421d81211d5510ee00682072a0d01de95b843b1cf24a9420e83e10ada00341f78e7100ee048428486fb276510ee00683ef0876081c09f81211d5910ee96e800d07de21f42b683e100ee1bec2f2800d07de112c21d8c7c89930484006444b801a194c4458823107204847548eaf06861b3428a876280ef179400683ef0c4e01dc21dc205111651ac40d80012006433c09081151d4e161c72540778c4e081409f402980ee00a41e5c1ed04c50dae074844a84c74c2400640779d0e55ec014c0291d0e00a466a80771d11012e1038b7a805300a402581f11ced012e02581f11ce9012e00683cb0e221bec00f83ef0716222caee94251046081456c88390096039420e867e80971a5c28d978480530e2c01480e500963a2400683ef01b639e2025ccd5009639dc127ce8703e3003406fc3ef01b7081caee404b809601de65c83328097003400f83ef2d9a509420e82052b220cf2014c00d00523aac7ed8e8680530e2c1d7802902b605d40448517099d00a6744800d1fb63ab2006c175009607c40068015a7fe3722006c175002a373412793f9103e209c40d900310461e6c42f881d01b6145c2ee8c7518f2012c03b83ef0aee18cc9fa92fd0c620c7c006802b0052002421d86e704c614ec29e854115c21b2c06f42638b460dac36541f1809601dc1c581f102ea00546e680db02b6022412785f7009601dc1c586651b9255cca639198849f01dc0258175256e372a06bc5cb076d012e00a80db02ea0da40258dcd1b8e54fc40d80d70bba5aac1278db881af098c11d8175002a37346df8dcb01ae22a49198d5084c705d400a8dcd1b7e372c06b80db00ee1be49a7424fad2e075e010818881af05d429d892716a1012e00a807701b605d41c5804b0b32132463c8c751b7e373428b8b83243220746a890ab03da13ac2ea8dcf0a3a198c5348c1516da01440238ab701ae075c91981ad00321704053934b10cd075e11d824f04c62ebc0eb8bf289d7012c0ba8dbf01b648646a881ed0a2e132400a8dcd0bee166403b815b1b7a022427587470a3a292c5348a07308a16f42e38a6714ca29ac2bc8545121513ae0ad80890cce373c1a3835f147d132602580db02ea1c846e5430b88664d42025c1751b92012c0ba801507de36fc6e6975926f5012e44a838b075e05d400a807701b6056c1f78dcb1b7e37349fc95d50aee4fd440d8d510042000480190db284a4bf420e84532772542c8568089184a0874bbc401580ee012c1c5801503e3456c9c6401582ea00546e4404ba0ce012c0ba8dbd07de101c40d8817002a01dc06d815b02ea0e2c0448dc91b8e0c2c32b8547087a56140f88a608617036c0ba8dc70a0a056c6e783470a565f8a025d06700960ffc00a80db02ea0fbc6de8407103a208c40f87ed100243643d28dc91b7e0d041e094ab0412088c0e584c91b7204442f8911b05ae3fcc18593310e51132600a81751b9231ec03b847901b6056c6539585012604ac9bb814d0992455c6a844c981da47dcc1182ac809713244584015a0ce132406d815b02ea012c6e58dbd0112371ca9f882321b252ac36880151aa1012e1ff807708f21574445882321b205d4264807707be372c1e7859901b60fbc6de8dbf26f6000402585730d3a0f02264c0db02b601dc0ba836508ae0fbc203881b102e151a22bc47f025656141b6d37710c1)) (q (ReplayFast.packedGroup 6 0x124c0f9464bacfe192a198c3350662192a436c217036515361fe85e516ca179c2a644939fea124a3d4c86d0f5238ca436c121022a3bfa2ddceef0b763892275c4eb1c4d2176560885c90d3572408248618c32138c842485d806a46b242dc18d18291fee6248c450ea22fca3d4c1191bc908ce32a823327261ccc3fd455587720e7a196c7a9065a15545df82eb17a520b66758e3c902b205417f8b0b161a1154542481595022b9c22a8ae4901f2c7457182ff16111fd699480188fdb1fb43fa8bc905ee2fda3fac30505fe2eea3f6cb7f17460bec5c447cb97822e4c1828c188f530ce45dc832c8f43376c00c43d19f820f423b9c5111b191db673d86cd1edd175e2eb945a8ed3087c373472f81161ca62938af31495090632982408e43145473d4715a06613bc092808a8df342ec27b850f1d6d1b9e09490d28dc71444b2646cb866a500a35ec7470a491ae6ae492d48d3b283450782e3142115361f0854d0c3d1a6e1a1850322191a667e597948d27446475b4681a0b2359a33fc11708e21f42122c33904890bb608b82ec8ce75b4c77d4671a89a5822331d72f055918ce389951e8c530484a404603823211c42118b008bd341d432345d7903a453c3164425a0b239220bad1f702e9107e212841f0ce1175682c85d388e239222e8c0e92b22048ca5a81450d010bb623882ec80f30fa410c81b9024a01e20dcc3e9037100a683380288b8f369c2379236876b141caf8417393d20ed2014c029295a604c0b9457d844253fc1f485e522d6099494486410d0a19d4341857c8b8717942e0c21729ca18822ddc1191bb103c68b287f5298500a60788028855f40d4a6740f1855e03c22d1c5e5042e419432086228acb3a7c3668ea481e300040788e6e8717045c89540f1800235c407885bb06ea0e2c1d885a30aca0f9403280010bca170404384e11f9210f41c88a488b83081c96045bb804e17dc3158599040e51ec95f92f719ca1eac3d781cd0d42400c3d292c728fa11541c940f18b4615941c586990b4615941f280010bca03c47c288590f42400caa285ba81e30f942b080f08b7713847c145a3891a05cc32880650716168c1ba83b10b6b021c52845a38b4612342e581728a9b15348cb45a3800239fa2bbd0591da515960008e9a8a9b138c9ef45479a060c8a2a0d2a9168513ae0f78f8482e7419c00081731cdd133e1f085e50ada4a94a5782170c46189c37786532509132609282648917190418a83dc823b107408e944882e717dc0b9800107163a6c66298031cfe4ab419183b6890f218c0d6444b8aa2090c60097fb18050f2e04a809309150e3e3fc94ae870b1ba43b4871886e7062409b43718ed2500a191c56d090e085ca5782dd064505ce0008ea106e24c7c1b8800102e50dc61b880288483138c120871886e35fbc0fa82af80023314660833282e708740b942a38d2e59e4782424d814e1aea0b9c6550bca370c9ba83e9301e434c74d8e7f198235c494a84a91cba2d0c086801d0ad615643148e491d3a11c427d882c805300046e1400d854241d48454001801a05cc00d83ef28d600341068371049a00a4000838b271a3aaa126c00d054605ce1268029000205ca126c2af000200341268d732bae35ea126d06704990abe12680011af2087401492a50ada4ab411d89e9055e079c32f928327964f82157c00107160eda126d48900520004006838b049a0abc9c696e0856f359c08b89f8849b00a4000800d07160adc1268371024204546d7981f1acd0dc61c5800100be00a2126c24d00d50ade0148001001a0e2c072824d023601aa126c05f040e364a02fc56d07c2172c1c2402980520034c06805e80530034014805f041a443a014c00d00be006c9e2802880ef15849ae402980ee017c006922b049a3a1c03b8029001a0e2c08d80e5022a391423f905920ce1592126c0771cd6017c0068207221d01deb33805f80ee017a0f8c2070cb1037e29d824c80ef003400083ef00ee0c3400f80df1af101de0148077001a00040f8801f07de0e2c2dd9425021a107408d811501ca359c23f81090a3e15920f8c00d07ca5c5494a4077800207c46b5402980523a040068077003600a41f7838b27ae216c07240778052017e0008d6c805300a411d800d003e5b6c15b805f000235ca014c001001a0fbc03b80291e9a3654131c2072f4100a60068121005201dc000800d1b1e3654103837080ef599c03b40df972235aa03bc00d00020fbcab780df1b21017eb6e800c80532aac00640018002017c9ff800d00520004b6d838b04c6039413b80e9041a01dc0868021010608ec4fd8cb924020484b4b81a31d02147c741426fa9c6024c39741758132006202fc373021a05d400081e5001a0e2c08d80e5010603a48f7805f06fe48ca127d3d5058105d601480010bee14da000c00102ea00341b9824f22b60484738424f86e605d4014800d0716133c0748e6b041a045467296f31c8500061b9826f07de0034014817502420454127820d111651ac40d800120060e3c7389173303e10f476b4373801a00a4106950684df0e2c072826380520034a4482c0849f39d4b598e6a82eb05d4086826301d20034014820b111620743d690ab049e09bc1ef91990862607c29d80b90c0618240d585db0df60c54261426f8052003410583ef17220004b6693d92d2e391482c8e82849f) (q (ReplayFast.packedGroup 6 0x2b343b596a70a9a07ac8ec844301791a66054863b8ca2170e10b94948a270f941a9429ba8f601ac08a8ee681530a6c10b80a885d3021c5158a3705d22952054c0a91766179428983e50bce0ff4311862703f6471a289c2a50a250a6e10b856b0152179c2e182a505361a622e1c56b01522ecc2f3851315fe5e5405445138cfa1fc4a5743d190c621b21ddc3d106660eec2898f2c8aab5d1c72e45519d06138e72c813b1c8912a61fe803110d200d4077805c89132fcc5d0824316d9112e2408b06882b218c81a81b487a30f447e68f3087b3200cb8797d50eb629f21ddc50709f23caa1bec8631a810dce52a8a4b0eb228da199c51b1e7e140c79942e58aa221f43a082e50896090c346875518090c1659c87d903e63fd40de864e85cb0b9427c850f1ec90b967b685031ec508f65048a17047a2872148c37d0a0a5882119c23314d1099e53a8a790e9229da120cc49188e1d345f9423394f21d2c53b40a98bce0ff405483e904424b5411980312f1e21a4120848103aa52dc347828d036509060548233208e01f4bc7803107d24b54110930b07fa17943738c5102a20904133940528c21224453829100a60cc400c429187fa00c443494c9006a436c31d83372656048a133c3fd09c6099a120c22107d217942ca82410c4508ce2f280a904420fa496a930b0466049462891be846702a4823808b052215ac05483e90bce0ff42f2823b0caa12a40b98b6509c61a3c842809505ca0a2c00c823326510b962b583e907fa12a4271823b02e6179c2f2865516ca1a3c96a84150ada15541fe85e50caa2d941109047006606b4b2b82530e664e4a148c0a907d208841fe85e50b2a188c2718653050341e4436426787fa00c4434978f0032099c96a412387fa00c4434805d233e165cb0d40a981520a0409183fd006221a4148906707760ff401888690bca14e41729229034e5e9419942e586b2459c9c3428181520a041fe80a9006221a41dd812307fa0a442b5856d20ce179429c8a8316b2062c0444123824602a4140c03107fa21a4140412387fa02a40188869077602a401882e50bca0a44091837325f6539409180a900620b94148837307fa0c121b9c1a724520dca091c3fd015200c443483bb05ca0f6409182170522170c30c82648b8702a410b83fd00620c16434830487b3419c04442e587fa02a4018886905ca0eee0fd833285cb0a4405483fd006221a4172821710c20c16a0290f106650b9605482910ad615b42f38b59156203a4182861b05c90c163cb83d90f1d0b9630c826507fa00c4434978f0d7102a6054865320ce0c1445d82e4873728d45a24305852202a43078653111e0b9436086c302aa3382172c2910152184430981fb0ad6179c2f286b9062a4b52054c2e5042e17941fe906701520eec24983050663028c0d64305842e419c1dd80a90bca0ff429c8b650f42419c2f283fd0152085c1dd88b085ef13f452540a9911e085c17283fd0bca2d94148906707760bdc45480af014602a414583fd0bca2d94148856b0bce5014af280192652422c1988783073604dc3b892d7034252dca8e87390f1e149217bc21720ce0eec1fe85e516ca0a444548217111e170c44d8a3e82030bdc0808a270612283217bc9e113be0c144fa42e5842e0ff42f28b6520ce0eec17b828b05ca14e4994801920ca0244a3a42e58522085c83383bb0fbe223c4598b6b05ca22e417e82f1145122e650782e714210b964f189df05ca2792459c29105ee0a2c10b906707761f7c44783fd0bca2d942b688b31fe641940e2832b28ea033499480910182534406948b3946a278c4f282e913e90bde10b906707760ff42f282f7116306b4249cb390596124a17bc291042e419c1dd83fd0bca2d9417b88a98c3260fa17bc217111e2df42e189e505ee27823efc3fd0bca2d942b585e72b921f7c04993772a6e1ddc83280c928ea0a2c05882d10359122601883fd0c7212241d2469d8d3a28fa44dc2f714491a7653a875114f1170e50896e914310bbe53b8a750eae28fa175c2eb0d390b8e2e18bd1177a0bbc5fe414b82962fcc1718bc6913328045994895818652ba448c2170c41223e8338086911b2c7457a8b08837706ec9634155948a0554beb8a40901f203c3d4855106120bf45f6488b94a61d2452b47f5812654dcb7f4291852207ec3fa83fd006221a4199487d96d21a34625874d17e921a636395d88feb21b4145906725a607cc0de90648fbf024c434464b8fbe4acc3c7438586862fca148c29107fa17945b2886d05030a0419942eb870a0bac5104385943e0bdc5144291870a0ff42f290670bce0a44325886d051a028c2e0878386622d9416e810a8c97419c14883fd0bca2d94436828b265206242e040438086282214ed5b92a5e13940e24291853a0a422e1cbb5179a0b8c5f1454d8f2e1cb49594291852207cca39438587fa17945b2886d05020ccc2a685e507fa0cc4436828b051a0a045b290670bce1fd404385c3012a027c3478199070a5f0c30f45c38bce21b414083fd0bca2d942a68331051a21a42e14385833606643c183850c951fd6833854d0bca0ff4198886d051a2d942f3808d0fea024c6e889f08feb0a0443485c08a9b21b414083fd0bca2d942a6833310da0a2c14083fd0bca2d943fa8091055a0ee401a47f590da0a0414583fd0bca2d943fa44938fb2) (ReplayFast.packedGroup 6 0x5bc1e88029035e07a40248e990eb21b0c39d80ef00b101260c08197206e01220ddc3e101a600340aa80a90a261874361873b0e6e52dc0ba81ad02ea167c1d7841881a717940dd80d306a5076e32a8fe68377034c1f480a9076e003481c815507fe00a42fb862b03b616d40438a53149a1e0c34a863f0c72286c0dd8a4e83b74ab432a844303b6514a069d067015205542ac856d0ad60ecc0ff80d30b69076e2f28493043a09440ed92e10c4100360aa83ff01521794006817b8ca61cc45988890801b1794006835302f602a41f083ae82f717940068353255a00a405485e5001a16540bd8655048605541f2833d01120ba4182433d8c2e416419e42e98a5a0dca0bdc891001b02a42b683af001a184404cc56b0ab205541ff80a9005217941ee81d509025d12006c56b0ab2090c0aa83ff015217945b28b31001a1cdca5b80d302ea0262069c5e507d2171204cc09902aa0ffc05485e5001a2d9412180d30112085c16340d3815215b4014821d04e608c48138017088502660aa83ff0bca2d940548b310e6e52dc006824302f607a40ee961b306247dc07784410132034a0bdc0a9048605541ff85e516ca112c0bd861d07b905ee1ff85e516ca2cc439b94b7089600340d682c7051647dca2a8019032605ec20b84e8858b039478f42438152090c1d99205099d090e2f2824305d219540ff8595010e0b1410b8a12858b055452a8a370caa0ffc2f2854d10c60b14529863f0eae286c11f8e7a83ff19540aa83ff0bca18440ff904726160f74045818d02ee5a4c22541ff8c2215ac2ac86550152055401481fe85d31794247859505d1123e12181a7280a0fa483385b484874ab4054815507fe00a42f2848f0b2a0ba432a8087081e28dc52a82430c2e3a641ee83730e9a135c52b4243949a06d450988630486294c2d08f5c85d3188410e85b483ff0ba40ff8494891f055439386110b0e184c24747278ad615640aa85e50e4e18742e24727890e50141f492ad015200a42da844304e608c400b45e985920c9e0749454864b0a8419483250bd1055610b81550ca602a42f2862128c256b42898b65001a1cb4a5b90670ee205d43f683270a261cb4a5b83550e4d1fb60aa86530c4251842f295ad16ca02a400685130e5a52dc3b8817518fa203c1d787ec901f0554329862128c21794ad68b6501520034289872d296e1dc40ba83e90a7631f4be78029101e06b43aa8797075e0b1c00b8193052a5152407cfa11c3a3eac7d983711ef105d60f481752c351fb63b8906702aa194c2f295ad16ca18840549461001a0fa404482c780b60b1c8fb47718152419c0aa86530bca31f41d9946107d216d23aac2c90e4f025439345b9876616e20aac21702a91ce67ab85031eb505560aa83e5280a06de1f285e5295e419411b864125a20f720aac1b720ce02a40148155208e01f474c835f02aa06dc823807d077617942ca856d04421ce4054837d075e30645f38757182d1bde6fd81211eb11a367ab8dfb2c4a3d220c1ce0702423dd20aac18320ce1a341c781548377166c0dd415582aa22544364155805202a43f683d102a91a361c780290152419c0db818301121fb4346819725a6014c43688630ee11a360c183d10a4a435c43e4183871e00a405481830ada409c74c83af0eb11a2e06181ac83070e3c0c144199d8a51520c1c0a90ada0ebc0c142e58dee106434741838152419c014902705ca060a182cfa71f62388c7bf8fa51e510b962b682050c26069c401830518b636dc00b4183a0ce022405481b7204e15ac2b68029030606a402782e503162d62172c7ed16fa1a340c6888c830700a4054853b0ada419c0448741036e409c2b58559035a060c0c58181032e0644061939d02162bf43f685bb1df2140c3aa4183805202a429d856d20ce02243a081b7204e15ac2ac87ed05ca1a34ae48183031a064c34547ed9c462b6416947df882e111a289c5e50792184459841b78bca06dc83387ed0fbe144a401cfa71c463dfcb5e8fb88fdb411cc14930a8fbf15ac2ac80a9036e48141d983e520ce00a417486c31f9612542da42e9810e1e0c4318ac50a9906de05481b7099e0eca0dbc38f05d206dc05480290f071d6474c4771a1ae1d52182ce1d1f563ecc80c8f78858b0b1418242d39f4e3ec471187711f710b3e29290d70fd906de05483b705d24ab416980a920ce17dc3158783059e2b143488677207e36dcb3f8593149a103c50d81b72c72293a3c1c2e910c615323b8c12105e70fc409f42e9a0ce17941698595010d0b4e83382e9208e4c2c169818b01150b4e1748739044200a4054853b0ada1d2c16983b30d1a1fe41794739a96214a2346c6370eaa1a34a6642e9805202a429d856d0e960b4c1d987390c22223c174875914e612523acc88b14a90ba6054856d0766419c3ac87f905d11d664478029015214ec2b6874b05a605523aacc1b18321d2460b42f3a1ae30645ea82f317250b96407818d05c91d2e7d38fb11b4a3dfc59d8fb88e8332246878d291a560dc4696473981521ae683386998ada179e1d985b485a7218c169913920ce15ac5628863015215b41d980870a9b29544258a36888738740f78f7886e3007caca40a981521a64bd883fd0b0a19b432885e521162d942b08371059a1cc48ec95a286e319441fe85e50b0a422c3368b650ac2488c2f3940306e2)))) (q (q (ReplayFast.packedGroup 6 0xde090814a801b011401b85f719aa003438884ce809f029c0238018808b02a401b86530bee33540069067075e01142f28059017e16d2022c02901520ebc01b85f719aa0034022836120ce1c1c38886530df617941808325009e02ec0388fa11ef23eac7d984230bad02fe0bd92d2817714ec2fb8cd5059605d41ac92b501a5013e30c861b0176013a022c5f719aa003401b8653008a05a405f817b8bca085c83294e5253608dc0098b652c3505a602292d2829704646eb40bf815200dc2f28653008a01648338049876e16d2022d0670bee00a40548cd5001a00dc38387110ca61bec2f2861b0c320c0402490472616043405f81b7017601140bd801881774c2c05d9046817f012405480370ca617dc66a800d0ada419c383814b017e05a41d78070838f4ec407241b79a5234b417a8d2a82d3012401480a90bee335400680370ca61c442f283012616043437d8fa11f660bd47d540bf806e17dc66a800d0e0e1b04a5b861b0e1a02fc14986dc817f1b0405f414ba616411c30c861b017713240454049815201240b481a90bca00dc32983010bee00a466a800d0c3615b429d90670e0e1c443a09061009e05d439987950c8e0cac17584a7031a0222027c56d010e07ca024c0a90ada0ebc01480a90bee335400686fb006e1c442b685e50ca60c04024870700e200a405485f719aa003401b87110ada179432983010a761c1c3a094b7009e1d9405d861b0bee335405fc755035902ee1509075046e191a027c0a9006e194c35c40499f423ecc7bc8e1d1f5611bc00f84f70242524a01bc5f7005202a466a800d006e0d8402783e9208e4c2c0c590a5114e4c7c9ba929504d20ecc29d832502960d740248295002d013e027856d2332133c027c04f06ca013c0db804f07ca02ec2f292b8817717dc0548cd5001a00dc30d860f064a02ec764835a817717dc01480a919aa0034027870b006e09f4307836103d202ec21d81c6817717dc66a83b3088601c659180172e6252dc04a80ba809f00dc2fb80a919aa003402783ff017e07fc0a5823103ba01c4bfc903710a60a02118c14b25a507fe01480a9017e013c2fb8cd5001a00dc1b083b3010e294c0a58a4d03fe40fc502414b8bca15642b5860f029502fe02783ff006e179432a821d0a7208c40f280bf2e2108c632a804f0bee00a40548cd5001a00dc1b083b3088608c4a29826914a108c62f285590ad6052e30c85c4809f17dc66a800d009e05ba038c2cb00e25fe437883290296191a038c5e5253614e41ad404f815217dc66a800d006e013c307832522c617dc01480a919aa00343078037064a013c29d87410c3608c41d782c700e21062118c3610766021c52981f3149a07fc81f840e83ff168474941f38766183c528404f806e179432a821d009e079405f81c7253606d429c901a838f079410e8655006e02a41929710809f087432a80370bee00a40548cd5001a17941d98443038e4a6c027853904a259ea0e3c655006e17dc0548cd5001a0c94a0181c703d305a41288646838f02a432a85f70052335400680370ad6110c1d9821d06c216e400b9731054e071c11886cf0e3206b4992809f0d0a029c5564037806e0d940f4414ba12219dc341871881330a6415481f2809f06d44319452806f013c01b85e500b206dc0f4404f806e013c8cc804f255a4a942fb802901523354006809920e6052c1028615250a1ba4bb782d300a61a720a5c04f013202a42f28c7d255a4a94bb780532a7a149486b8884809f00dc0f483e5252a17dc01480a919aa003404c82e9040a185440185e7009e13cc121404f840a200c0d29073009e02241ec87f9148d013e1028803034a013c0ff8738809f200c83987fb009e1fe40a542e9806e07a41f285e5036e188a121c68d03ff0d0c51f805317d107a62fb8cd5001a00dc0b7d4af1bee21b2027c7fb14d21b2c027819c813300dc969405987d2404a01bc5f719aa00342f285590ad6183c30c85c50bee00a40548cd5001a183c2b6853b20ce00dc04c907302de07fc823930b008a014c027801900b21f7c2598aa282df02a404c81690bee00a466a800d006e183c833856d0a764ad40b7870b01a605d4a5787f90656191a069cd0f19fe034c644417b812a52da0bac175296d026605485f700523354006860f20ce186c2b58487013207a40bd82a50afa183c2b6853b03ff0e3c0ff417b805202a42fb8cd5001a15ac30d860f20ce121c04c861903d215b429d940302f607fe044869d1efe39ec0698e2283d31c6429483bb0dd21fec0dd41db811229a20ddc4891cf505eea7f8264813302a42b683af013105be2b58155912e1c6204cc0a90bee00a466a800d0c36183c833848701320a8400b8154813302a42fb802919aa003430d860f20ce121c01b809902ab3eec7ae834317d1034e103879881332c8c00b8295064d00de05485f719aa003430790670c36179404c8b390fb205a4a018647037a07cc01b8299295e00643778285251102662b680a9076617dc66a800d0c1e419c04c808b14a1026605485f700523354006861b20ce121c2b6860f0a760e3c1d985b5208e4c2ca5881330c6e1d2c42d875317d1016629483bb182901267d08da11f663de41448f22801b02a42f2815507fe05ec2f2800d06a60264006c3e101520ebc00681bb03b60d7c0dd80d30152055400688910c2e) (q (ReplayFast.packedGroup 6 0xeec006816f1e5d05a62958168852b1d1c140c52902d1042ec1c873d0de60f7202cc155021601641f4823b0a061d1c140835f06862fcc2f58219261612cc312428184761d1c11ec52906be0e12085c15500b208ec28187470a56076a02cc10b00b208f4c098dbc847b016456d80590216055411e4269801a09a211ec2130e8e140c0068dcd0e460f9413441eb96aa18cc5ff4059821605543a3800d0a5201620b4c35f0d2e2fca02cc5030e8e05a402c816f8e4605ba02cce790a0626944d1874703d637d479c93751b160074a2286f90bb614ec02c41698a06329c3a38e890e4631243a1873d2a460cd433a8b5302d215420f5c3f10a06101440e914f169a3ab2085c10b02aa07ac11e872307ca0fc42818747001a102440e87ad28f60814134ca2f2ea508f608583f10a06055472c8409104a1f0408d83b5027256142a841eb801a3a2473c801f001a399cb9a97248217140c0aa8747001a14a40f5872318921d0c950966d0e7a42245fc82930b32140c3918c49066a2d4c3618065194e076c08581ef09c5042e34186750126042a0f5c15507e2140c0068e89003e0a04a4041bb823211c4a704185a54252ba0b7c0bf18920ce4844941917f105563a385f719aa0152080c3e9043217ac2e48625250e1bbc84240bf989259b45f940b78a1e18a202ac05507d24c2c09282d280ef1fec03b875b0ea6316203bc7fb17fe1d3c5fd405580ee003402a94af042e4194377832b04720a9c1548295016e4d7416682850b5502dea5786ef210a05ba055c1312e9602542158c87016d01de05580bf043a01da05fc0ab03ce015410e96d502a902ae10e80bf26ba015405f92b702020f9410e800d0a764194115822d27e20b4c0dd8127298202ac1a882ad1a4a328c69d8d4f003e5672055c12727e2530411694b9105a02ac670965681570ee4055410180aa02fc1f2821d001a422483282d30376040412b8029030a5612080c21d29720ee408041bba0e6121a080cbe9184e1d4461440bf843a0154a5786ef20f242140d940558b8601541f280b2816b0f941ed847d08f652dc30f40b38bd6085c312405581660154823818b2615015605980551b6e0034acf906480ab0034059966d00aa0874310856d0ad6531c56280b5001a087431094c70ada14ec05f81011f4e3f54ab98fd0820300047d88e231efe0dc47dc40bf8a4a00a205ac26901060eccb9880be816702cc10b80550202003405a9065031f1b7cc1a40b5801a02d49509430816b015408081eb016a003431094c718b606b4a579065065608e415382a9052a00bc2d5818901d21f7c19880a70f522c5c40a8fd11fc60bd47ef41018c4215b4a5c83b3020209e40d4854c820318842b694b9076602d400694c7017e5cc41299064817f110c00084ea816b0df4310405580aa02ce1f482212b35015610b80bf255e00c400681bb2b5a18842b580b32fd648a4ac781a900aa0e9484695e1016902ce0188083031606446db929f074a4234af080b2817f085c0dd9039017e0404405867d2bca0034b3681ad190e52bc610924d2482061420e80291946350c69d88731a8d040614c82a5059e0d6a05fc6210ab256b40dd800d020240fc1a580be820300340dd966d05d236dc043959f047a39ec0c7839b01860402174c6210ab215b4ad6800d03760d441a5932907720e84a0b8275059f095c83241bb83761b043618c5b19c106ee10b81ba85271d0c39e82930cea1b62119ca3f05f628920ddc6210ad608cc0dd81a9059d06ee36b90d70a4a2fe40dd42338c421564ad6800d046606a405f832d06564b32119c273045a1884139856d2bca08cca57822b235a1ddcb5086ba84670cc43d081ac831f062c0c7823284631a2ca5741eb8d3218820a1d683003102fe0f18feb2cae165c05e402994d229d43a78a78801b003483380290bee33543288561017e52bc16d8231042e41943ff93ed036a1dac23292d303d63fd41ac8143249906d606197f903690b962468772815b0824056405f8aea017a16dc5eb0b810ade03282b685a7085c13242cd87ca0992150d0650d59005e2cc8016815716640554283841258620b4c68502d10a0608d95e284fb0a0c1724251a04e1052121c747066508c61e485a283ff0f9457441638d8e058a0f9c3db062907a61fd82cc83bf0fbc8c441b787ce1ac20bdc3df085d05d6103854e82d319f45a34159801a5fca0a5c6bf0639041600692e281a70e9c1c040cd805e16b2054c37f2fd9026e28497ae80e30ea416d4029801a172c006957b005101160f6945523ee03bc0448ffe8053003432885e5008a0ffc5b291850ac217dc0548cd500521f1c39883b100e217643c7864b03d6120410b94e528ea053422084f080530034328804507fe52b48338087005202a42b0809b1d320334038814b20c90336328866d0b6e1a7204dc00d0ac2026c03896a720c9026e00694ad20ce021c01480a90ca201c434e8e98808b02fc02287070e1a00348c285610ca217dc66a85e501a607ac0ef821720ca53949f6929b16ca1a3ca3a8159013603342cb8105015e106a0acc00d0ac221b20a5c6430762173a069c071001a158432880a907621762022c02901520034a56906700e2021c3288044817f18ec0064071842e01c205dc0c902b101c600685610ca25254949929b07ca1c7433685b7035d011674c838f0d39) (ReplayFast.packedGroup 6 0xc7402280d11ae20cdc6458c8d1c2e0fd4aa2843d101a20449c6914f106e389423784f509aa04e4382844d0936376420e933d24990cde2b3919901a201146b891b50f62405c3d583371f3a057c2378260866f400caa280d0863b0114068808d063a4e34293850114d10c766c28deb058a550c8da42c9877629a2022d12500890a968ad8e9a852710f47464145875a159c0f685d928e64f2c0d892d90bd208dc1a740cda1e61ccca3a814505ba0cda022c3ad0ace0e1c0f6844f075a159c1c394a3079a07b42ec947327965df40d8939d019a0b2402280af26ee16ec58c41f980620eb483085b70fde528a0a1c523187903467398eb301a207e41498e9d1d620a9474185431aea07449c08c7f209200841f68573028503460688eb2862f008c01283170f9d0346068982106390d1eb4897810fb90c7618e81f91d3a03440438dc70416285c1a3835103a2006c5bb8a0917220ce40d2823302b90d466d98c7318e214c21a3cd7521ca0cb219ed0f902420efc09f431d85263ac20fcc0d12d3e3acc0fc829306390cd62f890de83f30344bed8e9d000203440fc8fb5057f0ea4018884d211a467c906839f0792460c150d58f01d2609a0fcc0011b8e3a4401883a903f2423400c41f984160004748919f073e3ad41e493f913ba460a068ceb31cc203440fc8e9d0526145c1048341081a443441181cb21b20f0411182a083f33a740688335067a0d1c6c48cf5194e0afc2798af30712466488f81f8857f0744206881f0f4a00fc06a82bf0a4e0c561048314868f0cf428b9181081a208c86c852706020d1c1a5c20917410d1e0378b27023e1b446d6433d87c60cf4072927b109a02948aa433d854a145c1f1927b0752305429384ad22a90cd60688e9d00020a4c7d991c9194e0f8c93d83a9230600c46a2884d211a104c1d1919f20525caa068ceb30526034418eceb11b8e558474140d19d3a0344149831c865b44448da431d9cc23ac4c058d7481a33a74068831d0752022414083df059e425a18ec00101ca386c420804a81a30a941d48031233e0ff406883a0857b418c1c342939ce63acc18e829324ca3a74196831d05260af46e3820b1d06007c6728b91083a3adc6ba815d0a465b0215ed44f05790cce0748b24865b3a74000831d244a3a42194c07d2b550c76194831d05263a74b4f8ea71aea599440e880124923a0a194c31d30420a4a192c3a70b0a0ff494c8aa8863b3acc74e831d064a0ca47168e0d2cc6357a194c20b1d4e5b4c7414325864a0c74193c3a70b690c9674e831d00023ea46cf8e1b303646d218ece9d063a38d47eb80011f6a42747f283f3064a55bc7c84325800249a47da431d863a49a47538dc704ba3a0a18ec2a51d390a4e18e918105250c7674e83051d3a0a941d5852715e6305218ac21517410c1604583018a4e2bcc53442939ce60a4c75942eb87566052174d4a3213a0b3e054927a85273a741498dc704163a0c8a28e60857b00047bb81df1c360a9e00f8b9085474694a8242939d3a0a4c0448001054e456c15183a714a10a9e1ef82a5074e1ff4937803327220e0a152c0011d210a8e7db8e1b1b3e0a6610594f885273a74140c52715e6076a134c12f0be245b48aa91bf0c8a422c11a83cd0eee3fca12ec20b2da5095e912938c8483046c035823d8f66432c15e41eb87fa06e6062855c82e30f84ac180a92ff902fe62d819704cd019e3a38c4700ce02fc3a490391889019e3a38c492cda422403340bf8e8e0904033c29317f101663a3815500b2019c0b78171017e07ac796417182e2019c3a3815502d3146c0b4417182de05c405fc0bf037105c6033815500b23c243a383bb047905be033805902aa1d1c0b78f2d1eca0d1c1af817083d70eec140416f80ce05543a3816f06be1a5c0b8c089147d05be0aa806700b200346f78f3d1e123c54080c2072d69019e0808adb00b23a740808059001a05bc0f5851b068a095c03381710236024cb92853b07e6000470d8c7f109a357a0b8c1eb020205bc28d8345225a20943e0967702e1019e71b801f02360a9c0334257868a146c706912d104a1f0415241eb820201640aa800d1bde3cf478a801f07e609720b7c05902aa00340b781eb04ae046c0888ddc84af51046e341eb868a146c706912d104a1f042a895f282df37bc79e8f151c820fcc28a801f022a5202080c1550e8e0eec294816f26ea07ac3a39373068a2fcc12b810083d7055402c800d1e7a3cb47998f151b1206161f9955c82df05bc0aa87470a520eec1a28bf3059e29a20b7c15500b200346f78f3d1e5a3cccade8f1480b30614c098058817f086409690d280b301640aa816f030a07ac13482990e8e1a5c3918507001a14ac05f4299801a38a40068f6b05323bd41a3850705460814a3d82a78f621efc152d6772be50a8e1a3874706be081c5c54299a3aa41f4a3f41eb830a2b6c006805902de0614134815505321c8c1a285070e8e02fc151821307ca0034517967703d50a8e00682990e461d1c763855502a2084c1f28a2f159612ccacd4299868a141c714811b28421ec43df95f3027204ecb85418582de01640aa87470a521d1c00683450a0e06140068ea284d3016473f41858e4602fa0b7c05902aa1d1c0068f2f0e4605bc1af82a3030a2ffa0b7c15500b21d1c0068f2f0e4605bc27f821307ca09a20b7c7470a52))) (q (ReplayFast.packedGroup 6 0xa060028e7e808b0d3c6e28281008a0d76b1f80d0869f0a04022816101a10a060028dbf008a03440028e8106a6516a0b0c3f1003e2ea2022c161006201141d581ed1ffe2c940748088808b001473f8dc30416011443d8fc2808b082ca3d87b321963a7c2a19690800b0a040028045063b000474a4281800a03440228281069e0c7403e935f07520c54b0640a58062029400c434f85020d3c1a5c34b05690d3e022830530420a06140935f069d0d661ef927b08520ea48c186b507a60ff41ce918e869f0a04912834f008a00141ac8df31ac6602c71c4359869e011400280d107e2012c732434f808a001414080d109fa021c760852314d10c5627b85051e6d0a060228005050203441f88eab081220743d694fd1b950a0602284fd01a10016140800504fe0a0400280452fb6149c579831486970f8c93340038006001ca224327a35656ca140c0052392001402280d109fa0854026834a83535a44516865a800b01141938361000a06a4022935f05010c9e02281a901a20c9c0728337aa7e0b0640e87ad05810c9e10581a9000a00c41d48089265a48c419b8a17034e418c1939582835303440228005057e06a41b042bdafd60af2193c3c9073d06a615f83f109fa102440e820b0f5a01ac08681a901d24664218974b0172111c0d5834e835313f41ac804980023a3a021c8750f19001602280d1008602340028301271a35441f884fd0812207c3d2808d060201240468a51074e602c6e4404994a20e9c6f881d1141200fc1c48431155e5192002c04500860234180938d008a010c046830101a2012410583f109fa102440e87ad00d604343dc8b8d000a06a499f8d6705f7427cac241a987120f7c6538c67233210c429d855b15722ec47e592d7231e362a021c04500860004068835d1aca388c193945d1c7a207c0e887a5007e035417d9199086204c405c81ab035208245ab435d81a2011402183f10fae517440e87ad05f6607c9ec8d6685f7149417d404380860114068832706ba0d860008dc086bb0004024945d103a1eb49c694fd1b3901261f887d68087012402280d100860d1e29182fa80870114068834709e60d746e284f306ba0fc4204882321b2207485583651ac2021c10487052d222de41b08a770a76072c3bd804286cb13cc1ae83f108122074237882321b2021c45b88b51026176c6e481d114120d8404c8b390fb2081427385fd0fea539453b4361942e176c1238a090446026459c87d9034e4a8c10187f514e21fc42fc86ef14ed0d761f88409103a1eb4105910f1ae60d661f8840906a720743d694fc868f011406882fb89fa021c53442c589fa3052130c031082600620a1c43d072230f2062c3c924f501160228ea080df0f8c10a855d0e2a07ca022c06f30420112026c3e3042a45540c69032808b01340228261058a08240628e271ab607441db858d212d0316022806f009a098416280d1028646d43d787a5018a3e9c42c8fd0818b08242188523236a1ebc3d287b321960f7c570853b0c124c8c1a986fb10b212ec0628fce858b098403782c5191638ac6468530858b01bc0268261058a36ac6368c6b0a610b16022806f009a098410483df010e3a9429181eb1d3e07445bb8a0906722ce43a24261809a0586068820902c2356c6d38705024201ac3d890170b8d05866e180d11d3646d43d8901708de13d413041439b360edc21e8391182101460908346809f0484162404d80de0afc03797db01a201140378161072201448cc80d1008a01bc0b0839100a2013c0a181af036601340afc0a70031050e0a18e1704162e745cc845501d22a420a1c43d04122e72027c0d1040a013c70b8f9d02be11bc09082fa809f0114068806f02c20e440288143087a298402790a2828703a410281431c2e3e740af846f2b223ba408b82fb9c2e0b16a5d8260828710f41628ab3185e547422f8bc5187a14943c4877b17e20bec621405186fe15bc028837f06a610f40a180d52c150d4e7d38d271a5214c20a1c43d058a2acc617902708be050a028c35304122e745cc84551522014450b435381d206ac29d8359204e1b741aa8353087a2acc6178bc517e2117c17d8c3d0ef6310a1acc2c506a7385c7ce815f08de5a4487a8260869f2e64548845517390b467d082c5887a2acc6208461185d0586068839105a101be0b082c5207601bc04542c581a201bc04582c4863b0f8cac19033034e48c2168c293182101be0b080d100de40ec162c527069e29a2037c27f0a4e3a6c27a8e5d069601bc08f8b2682c3011406882c5011a05847138d5b03a228243ec8deb1ab60b4406e89d482c30c742188160863b082c0468a1702c20f7c18e8a091d3e07446b84161869e0582162c2c526be0b141d480d10a4e30541a7c50109ea3caa19bc3a9070e48c40d38a16863b069c8cb42c5858a10c4162804501122b8452c839114c2115422989d5297a29d2162c0d10a4e022474d84f514d1011618e9389063a011406898210ace4e3419b834f1f3a0b1406e834120f50d3e1f19197083a551421e880d1022453c414834f1e560d4623784f50e0a126a1a7c0dd0a02119a19bc3e3232e54f46cd843d271a3614280852718790c7602280d1063a0cdc6e14161811a058219bc3a70ace0e1c192922500c20d3c8da87ab010e0cdc751434f9b52575c6d343379d36177445b9354863b) (q (ReplayFast.packedGroup 6 0x20040dbc7110a4604c4a38960f2791059e0598dc7000602cc05a8dc528ba2074400914f084618b41bb86fb0a76224205acdc30167000c05985f719aa015409885f719aa148c38892ff18a602d209ac52302cd02ce09a80b3000600340db8f711e9e56f47b641b7826a02cc73583f109fa007ca1390bd083a5644a4081151da904d60598003001a04d4741801f1d6a054e10394f6826b02cc09a945d103a1eb42e88005040e01aa09ac0b300060fc427e90bd080a107440e95911002137c29d82da8167000c09a815307ca1c4405941539d3639fc74e846f003e108c27a814b824250b20a1cca100a904d669c8054825b50fc9fc40058242045476f4003800a000c73b40d19ed200047af4005800a460409a814301a2000c096808d0a4e0c141d482c4825b000c002812d230239c2096c0d1000604b47374143800a60840688003000a39bc09682151ce204cc59b412dac7e39aa039c07d025e03a493a80728057494c01883a9213a0ba41e482bd073d00160018e7b01a200ac0028e6f025a050c6de820d07e25e8409f811b1b05050e0b980010286054c0a58dfa82a70f7c93d83592b060224054414b80020cdc78141439bf20cdc780412d825a00141a38e6e825b39bc0028e6b26be0232071c6c5074502360008e6c800b0234002812c811b050c0b983f1000202346428dff1bf637e4237870509ee102417a881d021a27ac8a7849b083a490407187f5267a4dda046c3f1041a02347a697a11b22023400082bf1eb1050e6fe820d1ec611bc27a804e826b000c7374005826a379c6ff811f000904d60468e70825b3d8c6fe8f0508de083427d804e811b08341b8402b81a2000c7378dbd041a5af2004c0011eb21bdc002c70505e9000e068800500060024015813502963c641a0812d011a3b8a096c135025a050a0a5c133028712340db9154826b3e1c7089501026a3c6408d975d00d504d67c381351dc6384408a950105e504d67c380011ef634740e4402b80064604015408d8276044409a8b0f02a62b1a015c14b0012000c002802b011a050a015c14b010e0024002802b000603444218e8a8297000c0a590550012001413481510aa2082410a8b4884d3000cb03814a8367586c254416181da5baa0a5c14b000a002400180890287115c0a1414b800a0024015800301a254040a584fd07e2102440e87ad1b7e000473e806b021a0584291829a82c303a4863884d156e423461e845508b630cc622955508661b741aa8b6e8297000497d8e7c828705442a889fc80570a04004c00301a20024015814b02c2022c7328143033f40ec6e541438a0a0fc40a14161801200ac068800302af49946e582072d79052e015800901a2000c0a58e650a0a0fc420388250f82050c6e583e72c26461c728414b87e2415406d8dca8287102440e87ad02c902ae6b4813b1acd00ae0159181000500ae00480d10056022405581611b76354406e89d528ce36ec8b390f6815700240158001011203440b08dbb1b8200c40c481511b7204ec4fe402b801203441f880030056021c42182a71b9d00ae004800301a200ac0b08dce80570fc4291816109fa100c40e880101d200ac0a18dc080572adc863884d1b9242342a18c3d08aa0dda004cea101a20024055808b0056000c004845681570344002800300124604044802b011204ac01580ab25f6587a055d78d08fe07b4891871326ee055c155972e805705442aa89fc80133a940158009000603449328d71003a33146608523010e370c105806919ca1ecc3d5841d2196400caa2813128e23a3490393e70df61c3c38481c909ba4ebc7e5868f1d4602ac96b8585211654bc0cf402b8012000c01592651b8500ae105801f00d21ebc8208d71203e3a7a004cea50012000c82a80d10056370a01ec12701d25d2c2629739051a4822015c1ed0666007c10580690f56400c2918293197e3a343cc8ce5219e0fd420e842100560e34a38814b2efd00260018e9f20aa55846e14003800a000c74380031d5600f40688009000639942118045823e550201ec0d100120fc4001803d2aba35e201ec0d10012000c00284232a82174408c8e5080133a84001c00503663a040d98329000a034400183f12fce3962001c0d1065206cc002804506fa000c8a4945b0702207485580092c923a22004ccb907fa1614134400381a20014a2d881f0f4a206c2378e851ada07441c78e890bba0024001803c871f1e2ca2d437d80fa22dc1be4381800239f21aed09d1d1106ce19480d106ba06cc1c08304870b0624725438180020fc472f8e8f0a0a21340498e4b027619c20d9c35d06520344022969f07e208546b9801d18fe509429d84072c8206cc40f81cb0f4a00fc9678019211a118422a828d18821734608437d916a511410a925b142e04341b9c5fd05e90d9609e913886bb0d74194434f8e3629da194c0051cfe3a6c06883291ae20074237842309ea1c14a4b4329800a39fc74d834f008a0014068836500fa0ca438283731d3d0d3e1a78e9a86e7150c5388a7722f62f7a1a7c0d1008a0d3c1b2ce5d09f611bc10487050cf6047c1a095f5105e04e42aa87f3061e0b5cafb434f81a2011403e829308462984a9e8a58808b0d3c022800501a20d941b980011c0d0dce10580011eea0dc627b846f009d0d961a780d1008a0584000963f1c310d3e6e18e9b04ba) (ReplayFast.packedGroup 6 0xa06134802d195e39ec05980e900860a6c68480011ebe062e01883fb07524404c138281073e563c222818a853700b4059804304d239ec82c89eb01d236f40008705195e083403587b30f62432c80b9647053600c41fd886905021c9476c429b8e4a3b42134c02d1cee09a4059802d008639ec6de80e9041a0a6c8638cec853700047a48f59003e0daca7b8f6084d300b473b802d0166010c82c89eb1b7a083403587b1202e1424b69844d1d9d07060008e9882870a9c7ba4073aac23a4a016c0b320b203a4021802d0002050c8b9871b0f523abc03992531c4601e47df407380e63b020a1c02d1d82070424681430e0a0d3a0e0c02d1b9e00b4104804301664164074829b0f5e410475781311d16395400f8041022a0de422f8a8a8287010c059802d028638fc7cd8ad92da5050e82c848d0f521c6c039c705167e06342848c46805b02cc016917302863aac0a180b3005a45cc6e28143016600b48b980e900e600c41fd83a92202609c1cf8869088a331c155958f0317560c1e687352c3501ce059802d008600040a1917320b201cc7754143808600b4059814319aa45cc290905901d20c7401883fb07524404c13839f10d2070422282ab21e6563cac183cd0e6a07847f5917b0589050e021802d0166062c2909059028606f60008dd701fa1424a0f844c831701e402141438752142460a402d805a02cc29080e913aa29a4231845908be294453a8a6114b254b4a8a922880f3082419e402d805a010c05980791b9600040a18e87040e007c75581bd29ee3afa0a1d1331f5a3dec70f836b003e53dc7de4079805a02cc0218079028636fc07490c7041214846e281bd1406372407fc407103a20042a180ff06ee1bec0c541438286082407493d9022a1ecc3d690cb103a431c12e81bd0f3e4fe41df8ebb203a3a2212ece81040755847544143a0b236e482c80e9218e050c0de8bab054e39120dec1310db603a4ba590c700620fec434852120b21cc443587f705760604c1882c509521c3c1ca91d682873b7cab08efa80f3010c0008dc10166010c82c80011c8e01ce07e81150f3d00b624683eb008603a4059807300c611c403c90c7005a050c0de82071b9506f6743819bada6372a0a1c209028636fc284804e82871c14104836704ba280c07f93351c7501e60598043091a0fac0398001226600b403c8f7b2da6387a03cd1330e0a03f473e847100c60d9c99a956f1c4100b624683ff02861574016809128d901ce82c80e900f2431c0cd8bab00e612341048705037a3754aeb8ee4837b03fc3398dde8337416403c848d109a02440a1c52120b20ffc33c8143066a178c36d87c280f3000472340739bc255bc7714043808601f403c8043016601cc82a8fc71fa601f482c812f1dee1c6c382811913e901ce02197db0166010c290807d209a03a482c812f0b2201cc1e483cd079e439c0d1819b0e6a0d540a482ad24ba47dc0f081bd03820ebc1d284e504060b84610878d0cea1732021c0b3008609a473d82bd091a11e43da92fe857b151c7a58f631bfa0af4444426984d2370a150c3fb22020a84ac142c58f261e5c7f9951d05c509a602180b3058a0434179847925fe09a2179c2c5052602ca162c04301660b1475282e988f21f52162c0b30086003407482c507c2017c1fd9101304e563cac142c59cfe081c9408e9a857b045c2bb4043808639ba155c0e90501010e0218dc2852741642dd4281a13a1cc401885210752609c8cf803528121114879404380863a92134c11520b23bda021cea1008602cc13482931d363a8c140820b0a4201ac3d990cb275e1bec9af94712ac639fa0fcc1f916c50a4e1fd820b02421c1403587b30f62432c80b964920b23bd423884a1083a108c7c480e9075244041c3958f304d09a60b38e9b04d20a0608a842484d3148423c8ea3041601ac3d990cb275e1bec123905d1cfd091e672818b883a51c20b3c0611d463a341b483f70baa59c2021c0b30a420ffc33c87310086059c66a8fc50fee0aec435824706d5059e05980430316082c91d828102ce1ecc03593d90b764d7c76e4167808602cc0c58281041648ec39885210cf20ffc86c826900625d7c0b3426981661cc4290867907fe3e0468882688503427410580b324760a0408a887b1de10a0684e80b30e62148433c83ff263234cc7e182698fee0aec43582478292586c2548395048b17c4322418b86d63a6a0a2c54311cd010e0598043091a48ec39885210cf20ffc2dd8207028a335403587b321b222247c38167a13a17c419a81c5044608dc077982703960914a044145840e1234059923b0b7601ac3d987b1202e43643828043213a00c439885210cf20ffc2f88335038a088c11b814508e2128420e8167075249ecbaf919f095227dc5cd82cb2811059e1f591590bc505166748ef101de4c641238edd0396609a021cea10416123491d873107fe14842dd870502ce3ba403584710f62405c25084231ee617c432281c5028a010a0b3c48d247616ec1058e492da639fc398852107fe17c4322857302cd010e2c986770d0645ec021917482cf11c4382806b009e1ecc3d587b12196400c80b84a1083a11441c9838d00160efc3d38607027214ec4fb91968287062c2f140b3800602cc05ac07d00f102ce0018575016636fc05980b500060034ba7814302ce371c27e8405103a))))) (q (q (q (ReplayFast.packedGroup 6 0xf201bc02903f6010c29180370cca02561f285eb042e4194388810526261b7c11c856b0ab206b41548fcb16b500de0068e9f2ac23a82016d69f006e3a0401b8dbf005a00dc04a8e8906a65f7a04ac02d006e0034743820b0a12103440e85d10f5a4944722407380e63a5201bc0951b8a025401b800d005a007c0a98eac812b00dc006802d012a280c2e886031b710256081802c8123410cb48403781d200b400080370122431c07e8e1902863eb2048c03701d2431c016800101fa174404881b71c3d02460de81210e0a029a01bc5d1006e3aac1018dc4806f00a433285f100860fac074802d03f600dc01883fd242221a4426846d03e6081404a8091017204340cd870508461284417883121964484b4894fd0a863722053c01f29321e7a048c09107fa17c4146828b28ea446c7f9827d0b16193a04ac095012240bc34480a7086e2d841e5905303621aac290873103ba43cc3c84037800244cc00080fd006e04fc0008e1f06923872061c77f29d102fe24c908d2a6d00b6b4f802c808719ac0068668805b39fc6e182072da63a6a014c043005200b40aa83fb0ae200a4016800d0e8e4194a5782172af6063c19781ad04a208c46fb8c5a816f33fc19140b5800232f419140b3998a0c8a021c0290aea00a40168155008601f61f2905905a501de28f8147020e0b743e44043805a010c014800d000202d473e8dc11d1e3a5c00f83f3016d010e014802d02aa39fc7468e9b084a00a495a8dc3022e4c0a014c02d00fa010c01483a90e8e0a4c03b98051d7101de1d482aa8087010c014831c80873a84014c07d2fb601f4021935f005a01dc014807d00861d1c8ad8b8f071202fc380874700023d7428a81830d9a06341738c57218a2f8203bce6f005300b4380807d00864d7c014802d00fa010c8ad80fd01661454204881d215601da059c0011c3a0d0c0c14077841654ec3044029805a1c0403e8043005a1d1c03b8a7707121c5c37786eb005229a425984ab15c208040d580f4805301dc03e8043005a1d1c8ad8b8f071213cc05987170dd200a2059ca7700ef00b4380802d00fa010c3a3915b171e0e2405983df2b0614ec1e9874704120d0c3e981cb304e061c0c981910982420403b40b3805a01f4021915b0e8e2e3c05983890e8e0d0c0618bad0e2e19f434391350a3e064c25582a08187030c62340b3805a01f4021874722b62e3c1a184f307120f7c3a380b30e2e11f437586ef0dd201dc0c890a5019e12f414b8b3521320dfc55140b398ae2ff42318191157d010e03e80b3255600b43a3807d053602cc1578043058a02fe0008a750d9a3d72059c043005a1d1c162872100fa0a6c00080b30dfe1db47ac83a9057902ce1628001008600b43a3872100fa00b43a3871b188e02cc0c986f700620ea4c1381f9017d0b16016874700fa0a6c0218f631ece1bfc36682af0e36315a0c6c0b32a4a31140c68b3c808700b43808042855740ac15540bf8e8e149405f83fb09b60e7a15ecc15184e064c155c1f9304d0a6e1d68292808700b43a3871b14ee00b402187470e361454623819706862ff2021c29b008600b2149c1ed0ace41b2021c7470e361c041a18bfd0086065c14990d7188d0a6e14d802c84bf097c43283c529be100a153c3f11b8d0a8622382a10d9a2af461c845518810a861688fc880fb5a7c03e4165889a391203ec1651cee059473581651b7a01f4016820d2de90786863808c82cb0594743816500fa372c01682072de906de000801f226651aa0b2c1b71b7e01f4150802d068605941d590c7302a064c0c8851517e50596016807d036e1c041a180010e8e03f40b28515081220743d680e903c24f6476d42a180fa06dc01683430e023a140c1c5150d9a20cc88c41658e36060c0b241b780fa06dc104802d2dea102c140cdcd213a0d820dbc07d005a0824b7a8dc90a2a150c36683430e020a043b140c3832e2ff203ece6f036e0a8403e904d079a03a482a802d025e3f143a3871b06861c0c59f8bfd02323bccb9c80c326890a860db807d005a415414dc7470cdd06de7508dc3041600b41a18e7f005a1c040748dc3036e07847248115038106de74d81b70a1657ac7244281aabe221a0f0c74720b24d1cb9c87f925b212dc0618c5a8383007c03687b30f5e432c3f990410c120c44a31853b050e474c74f41b7a0b23a7473f90191d3505960218a7681672cfc0c68c46808727bc59f402dad3e010c059802d02ca06dc1f080010bee33540e0803107f6560c434937f00e24b920e0cd31064506de6e7800d03820fec2b88e8b1d8656f47574165816600b400681650502017a0b2c165008600b400680b3011a0fec0f08e05140637e49fc881d100241640db8dd30c0637fa0f0c5711cf20fcc735801f10910596059802d001a05940f0828187c20a820f0c02d00be05960598043005a00340b290591b7e0a049fc881d229e20040db8db903c23712140ca031bc6101c40e914f100206dc71881e18a1204641b7416583c202cc021802d001a41641fd828127f220743d687b902ca3914a578571109a0b5c740808f000a4882140ce89003e21e4134d6691d59078602180011b8200b40599059008600340008e7d1d2e391c43c93f91d1e508c40e418b81fa2e42077c58903c203bcc13402d808602cc074802d1cf632bc134917305023414000818b1eb1) (q (ReplayFast.packedGroup 6 0x4d0c2d8409781de05cc06781550e0a31ec2ee85092fbe20748a790ab089a1804b238db90a76081490a94e303c6595c9948097003106462169342819f033c0c6cdcb0317084c2f5856d20ca31f412a9214830f1eb4bf08e5081df0fcc07781870316039421393bf000220748a790ab0d6637020c5c00124be37020c3c0ef02ab006c9d140ef87e6033c0778155076e4ab418e415582aa0f840c3855f0cbe087c59595b30c42043420e86fb038d061e04284ae82ab00049488e1e81df05541db8001255a03ba0aac001257603be92f8e1e81a3045ca4940cd818203448338dcd019a5992027c20d009d034692f817301de034407a800107c603fc0aa8ebf19ba523410f8ebb02863b0c3308167a54a15b49794155801a055475997ff2322516a0aac00d01da3ae40a183211d81050e38183450305034693880d11ccd03be0779369020f394c0068e5081ff3a5c0068e9481eb39940068e6681df4da40688e4081db0e9c7f8855329160f8c554832503aa058a068c5110e7e4332060c0d1301e39640b980d1063203042468a5d01da3a1c72283e908e25384745866105a503b628894b3103a453c0b240c1825203049858e8681830fcc0008cb91cb239f410d8511277e047c382881d05ea453c8558e830d6e14eca7192152cae053404b80c1251903a6109928681a303446df40e7abda4ca2068cd6d0632033e9fc80cd903a1eb414f40338312538c01987f4818b0484bf8922a816f010c29482c8808f1d1c01bc6570005004ea5782df00260a14b0d92d2806b08849859065031e1b7c1988786805300047ac4009801200a401692dd213a0312014c02d001200a401a92af0cc900d60148043005a00241fe91010c7207ec01a4009805a00dc8ad8008806f00b4bed8047001239bc01692dd01a200047ac8509019900260238009006e00b40148665000202da01bc0290cca151c0164009805a00248ad802d001200a4441804280130034023802d0052002432b8e7b006e1c84bed804701a200047ac80cd800202946fd4037805a3d8c892850b1ed202946fe4009805a5f6c02380290086003406880092476033401b80cf1bfe374ca1d870513d6142423894de819f08340008f590dee032a066c0471cdd002602380d1019a011c0008008819b3d8c7b48f651bfa13d4052c20d00a500260048f5a808f00b402380a5255e031601683a9005207ec332866700f2609c07380c50d8a16a40779583070e0f241e68bb70e6a418a062c3a9006244049068a33018902960168047005207ec84e83fd0086440431c8035857e00c41d480e900ba0ff4434919f006a1484c18844513ee43cc93d80a5033902d61fd84cc80a30484103806b0f661ec4865901700a101e62d985bf22020f24ac14047805a011c8ad802d008e02d496e80cd01fa5f6c96e803900f237146e683030fb503360168047054a00b402392dd1d4208241d68705019e5f64bdb810d0199033e016804725ba3a8405a8ea32c92214474683690bba370c03081672da102d605a8029008e195c01692dd01fa5f6c8ad92dd075a00e403c8dc51b9e1f6c28482090f8901e60008e9500f23a3a05ac029008e195c01680b51d4903362e98ac8816b4b7475082092fb6456c6e18e9b0a16014e87c83c5009d011e0298029008e199405a802c816710c4a384053805a00a402380b30cc9011e01697db008e0d8402940cb8e0a142412f4053808e00b4bed8dc2808f00a400680fd008600b40fd804711060004103805310de3eb2029c001040e01e4695813f021a04540298eea808f00a4021802d1106011c74d405380260624049802f01da03341564047840e00b4090806b0f661ec4865901701961f7402890f90e0a5a4420e83c50a76013c22f845d09e600a402180e900a61de44eb8867008e4d2c00c405393b2011c02990a30032547405188991d3d032e0068ea0806f0fbc736402d805a00dc06580e903c1032e0168e6e806f00b401b969f1b7900de01680371cd50256a35803d87e639e201bc037007a00b400f8095001a17ac10b9313035e14ecace8e78812b0254053c20d1ced025643d8e76807b00b473a4037805a00a47b396e51ec600f400696e31ed100b60168037012a00040f683331cf900b60169055006e36fc0168029007a00a40168037008602540068e87014e00c41fe886903d60b6440e87ad27b2072472240a7806e0e0404ace7f006f00dc01680a7012a07b419980ca812b00b401480a7006e033c01e800d0052415404a8dcb0412415400680291b9637242a185f100620ff443480430a4603d443582bb072a0564074813101fe08d41df86bb203a1074a47885481eb0a9c07f40cf814e00dc01680cba0aa0d82053c037005a41546e1407387e25d0201bc037005a01cc014803d03da007c10380690f5a2074199800127f23a5a039c037005a0034000801f00e642740c58e9480e7003410380010052010c039884d011e007c034946b0f560ef41f88ffb014e3acc91d87f71ca204e408a80fa814f339420e801f28d60fc4ab094992d963ac204ac84d006207ec8cf80cb012a21ac846409580620ff443481b2807b07ec02186650a46025201bc02d005200dcabd803d0cce3a8cabd8ea10bba082c291801f21f61bec123403d805a00dcabd802903f6461432b82071d4a3a8466283430e02070408a8e4908fe) (ReplayFast.packedGroup 6 0xdec29d821d2eda5ca46e786fb03c31b34391875c82df197c0b781e11b9d08be153801d045e4dec6e4422f845e3734000954f1b8108860008dc118f60d9c27e84051036574c110422f9b8e177463d836700024fe46e0881b2d5608860e48db884070f9403e41e18cbe60620e3c057002a071c18681ef00020034101808503c2166443c83e5001a11e400e837507e656749fc95dd103a081490f90b32a4a0ee49e78a530c1616842cd84a5140a293c1fd8ab484070f94006800108f2147c90f881d27f20786ad08e96838f078402b81c706c107860f080152db6419c6e641e1802a5b6c00e83f326f637240f396d918fd026e1f993f9103a42ac00e9425083a147c098947120b24f9c37d9647040a539202bd06700ae078400a8185301e399c08f801d0135015e00a81e1003a080c1108eab1d5a567429d90470bd6015a110c1eb003a4dec754420383d6079c11741eb87e63ab20f0d06703c200540f582031d5a08847d280f484430074aae807320b20bb4729420383d6005400e8a03107907ae00a81eb27f220743d6942102424fe440e87ad28420fcc00e95dd040a207c3d2959d0a764b3c100c115070907ae00a81851b89078600a96db140655746e2409787120ff41ef85f10aba11f40f54015802a025c6b541bd87ce13842f683fd0266607428f90bf056616bc21f82ba812f025c00a8e6a818b443c3d6881d0f66432c8cc853b27f9025e00a80c50696025a062c015012e06f40068dbd1cee078473983f1018907ae23d8fcb247a49120f0c001032639b20e0c3df15520e9c363838323360c920dec097002a00040b9803d196239b46de801b244a51ac10281bd007a03120dece770ada4a949e38104812f005404b8e70832b0e9c1929586806718ac2cc83a715521614a488567230a10fc5278a4d0a5e15ec423883b0a961a4434a86a30d1e294c511873721fe4b6200ac0151ada025c00a8033271a00046ce40338066025c00a937d1ae500ce8338173002a025c0198195256e35e20cac195027e06f46a880611af6359c6ba80851ad2054428b813b08e6224c9de41bda33206441ef83fb099a319491e4195826245cc8cc8d7b18ca35d42ee945d103a42ac60f80b2827f04ac17d4033a0ce00cc0c58dae81cf13f46d640339b6231bc6ae8033010a361c107811b041a3fe40ca833b0a761344a7180e680670fcc637820f0066357410689f9027d00568338015012e06f4bce8048837b005404b81bd2f3a3a020ded79d037a01cc92f8af3080620943e08e5f07c64d9c08681291d4e46bc72541bd87f6478c0b9925f1cbe0fec0c88ead27f2207c3d28cc901ba00fc0e583e3099a48f4b204197841a445200ad0670029064e1ef916e80fb1c4433080cc802b00546df807d1d1239649fc881d0f5a046c915407d802a3a241f9807d012e00547408dbf00360ee40c981bf27f251ac40e82050f5a48ac086828f1d1614543668251182e294c0cb82fd17d501f60b98097002a3a2474081bd0cbe04c40e080550cbe01f20e0c65f0a462dcc1ab96ee837b36fc0c9c01b03823a1a0c6c3f32d5d005604b80150092063400081bc831b0d8400097871d2d031610697a0802b005404b817303c203140c6817b87be0fecad08ebf19b24fe40bd881d0f5a48ac086958d023639920c6c18b1d5503160f083fb02e606341ef84790712064c66e80c4832711e42ee93f9103a1eb4855819283c721a4656802106c507860b98dc5071211e41ef8c7b07f603120eec3fb074e0e741d383df07f605ec1c141c7ab42372a062c1910b61005604b8015018906f68688e94818b4e340244015812e031400a801b037a3ad40e0c20d29ed06f600d807309fa083485b4193a4560434059c3df08624664a4e84c2802b06f46e68dc7002a373c0598dbb2a76517441287c109fa17745d8819306120bfc8b44015a8ba208c41c84fd0e461c043ae86cd002902ce27e85dd0a464664059853b0df6064a0decdc5031b5e1c75640e38d8e038a062c073018a06f40c6818b159e47b20dec0c500e6063400d818b1d5606f427993f120b906f6a4081151ca10316062818d037a13cc0c581c707be07020e3c3151fad0706218957c837b006c0399481021a062c17d9394836f13f487440c58316607c7554097812e35ac06280971cd5064e0c9840c8367047c08c8e40816f19940018747016d031604b80c52392025cc1080c5818a36f441f8e56818b03146de982f1c85031606288771b7a11bc27b800d009e39da062c1b3115e00f406241b3807a13dc6de801b0c5106ae00186bd14d1033ea4680c1a0ca15b410b8b03035d025e04b80c1019d03be0008da2819f00046b740c18182025c2ff80cf07e605cc07781b324be14246bc8409103a453c85586b3035506ce9b480ce8357113472040ef891a03bc63281aa81df2cac08692a9091a1b8c2a095df02a2538429380ef1ad235d46b3813b16a5033e0678d5081df19846be40cfabae062c6bc40cd8bd642e204bc0c1019a025c077817324be033c0d983e307e64d9c08687671c821c14238833e83674da404b41ab843e0f8c1fd8483072e10d421692f526e2189c31186612509033e92f83e307e608449b3810d26d2062c0f98e6519b2394428893f908e2209424e83270f8210742b791af019e3aca0cdd5411cc1064e8d3860082ab18bca5940cf87f6))) (q (ReplayFast.packedGroup 6 0x2ee07780bb001a37320b6d4af20ca125c19592d081df03bc073d81301cd03be01e83f318fe14ec07380bb0476021c077853b047617ac10b94af20ca04140ff81b507ae373a077c00d040a08ec44e40e7801a039c05d803d047606140e98dc4817700f405d820701de00342fb910f0f5a20740b680f52a7e3ad443c912d1d8505b6672841d01de0f9400696bd2b163ad2077c23b003a00341f994f70af231fa05dc03d01760034073d6631d5902ee00e81528157142407340a787e235d204ac05501565e740b68095007a005405380011ab203940c180ee814f025405580bb08ae02ac02a803d002a568405340bb80aa02acbce80bb02db419c02a4137801a0c3205dc015007a02ea096c5f52f7e308413840bb9aa2066405d410390324f62055c09500aa00f40b980ab020604b409b8129012600046ce8c6f090a4f749bb814d2a6e595c89d412d80aa040c93881030156025402a812d026f04a49b383cd06da4f6a096c03d1af604b401e8095015604dc08141558a22055209bcd69023e4f7409c83f30a224efc40e8825229e1f040b680d52bf61074bb28d78825b015405587690207025402a803d002a040c6ae812d001a5b6c6d7412d9aba361c0c18db08207025401e80150206047c4448d508207040c6aa40ab807a025402a812d015606cc6bc8d730dc6577c382849f202e2084ba440ab837a06cc09b808502a2276c0558d74825b00f404a8055002a04b46bc81c5036635cc1728d7d0dfe44bc40e8823104a453c41c87c1094611349b68e40838b06cc19081c4836706cc6c381111afd07166b98d7b06ce0fccb4c8e410e0a108c9d8412d80aa04b40dec21107d24dcc0cbd2cd04b60992096c09500aa00f400a80a71ba200346a880bb825a35ea04ac09500aa47d400a803d00aa025405d8197014e11fc0068497080231940e440bb812a01548fa80ba833304546b340bb802a05cc01e8055012a065c6a88131041e0c3496682cd0bd608ac116825904b64a2405d81990cfa46b20cbd059012a01548fa801500aa065c01e80eb1aa1065e04a805523ea015401e8015032e0c346b14197812a0154109817f8bd60f9409894e5217d025602a980f002a00f402a8095014d030e1b39698814f0c346a8409580aa54d400a803d012a35446b9801f001a01cca134095a0b2354400682b7111204b46d840559ad600f60de8055012a022c01e903b1b7900f600a805502fe00f40f080a71ced02560de9265018500f602a803d037a022c81d803d00aa025473d801502fe39dc6de8e570a360834020403d837a05cc28f803d0bde030e00a817f00aa0254061417980864f3a061ce771cf636f40cb80a7841a577201ec1bd0a3e015404a8e7b002a05fc00e803d284a1074c0e80870a2a55aa04ac1bd00aa0254045903b00aa00540bf8095014e07846de84072bba20743d680c32841029e02a801502fe05e40de80a700aa00540bf800106ea07146de8e77041a33b20e2c65708f214741ff90dd0e620aec3fb8173038e1c3c0e28e6c838f12fc3c687930daa2a62061c20d02363c2a053c05502fe029c0e340958e8e015400a817f037a00740b98523012a04cc06181e10006509463f841d0a76502c9f384bf0e1e32c47e58231008e49140008f5f26f63d72118c08d0b061992061c13307ce148c0b9981d217e1c3c046847907ce0fec86e842b0b6102560de852300aa00540bf8087018602540238055002a0dd41dc82f71ce5030e00a817f00aa030c0bcc41d1b7a029c6724149857611e429183ff21ba1fdc4358149096a06e20a4c41124761cc41ff92390f1a0d54355918d0539030e0de8479002a05fc02a80870a4600040a4809507fe21ac86e81790cae0dd40b98131018621747364179837a005402a817f029202543fb86570e62021c2918375097e05e43c883b92a3a153204ac01d1b7a029c04a414980aa06f40438173029208c20e2c3ff087e16148eb41498fee052429186790e6221ac1ff958b02620f3c0e291ad2d3908c600a8055037a5b1c043801d1b7a1c2423c958b026241641e487350fe227c404a82f11461029e0538dbc838f36f4a7c8e7882ff05fcc0981bc82ff01540068231038e06f400a817f1b7a101c40e87ad2842046c08a84571c8105fe00681c71b7a101c40e87ad003a509420e83e52842045472193eb02fe5612118c1bd00aa5684046422f8e62079e32b864483c30fc473941c787e60fc47b841bd80aa005400e96691ce1015e1ff83fb1d2d015602a821100aa4f8c02b416f87ce04cc85f981d0a3e11e41ff90dd0b5e06f413d405580ae00540b981c702de0c34006805503c2079c73381352a7d079e186801d01be56720f0c00d1cc23ad40c1d3f9026b20743d6811b28410156186800d00e60004aee8407040a207441187ad216620e4a1081e7061a1bec0f7800d00e604d402a8ec305fa060a02ac30d001a01cc09a86fb040a07bc02a860b045e000427e81e11d3233840e48e54845f03cca7241e7a8423a4466681150392393209ac661026905be0e38057002a0a9c6e3816f1b760a24a9f85050a76208c42f883903ce372c00683e51b9a5c9c6e4821d2eda373c39183450ec21d7c2cd86fb2c7618c20f3cdc71b760074153937b1b92079cb6c828882df371c1ba822f1b9605bc6e4800d1b9a007427e945d103a208c40088390262) (q (ReplayFast.packedGroup 6 0x1475c8eab03a25144b328e65103a41640c341018046005402a8101031a098a080c0c119aa05ec05dc023002a081c05d40c180ae015600680050046005411d80c100a902ee88787ad103a5e84206850903d501560118dbf0046003400d80550029015e0118e86800b008c00a8cd50476001400685f11d0e07041d380871b963aaca7e87ad00ae57047594057801a3aac2c2803d29aa3b02002c0050046005402b92251b7d015e00d922500ab054c7444005800a01540118015031a098c6e54055800a523401180151b7e006c1038f9328d50016002805507e63afa02ac005004600546e58207003642dca7b85091fc10016011800507e6172c744400580460014a468e811b7e4f5c72c4005a0b2008c2b085cb05b61974203881d0f5a0154002922a80ab384c7058dd503763852020c3fd07ce17c42ae82152b4e07ca01ec3ff045d008e01e8041047601540118d73056a00f40118d7300aa04cc02a803d0046498c6b94023817600f40118d752c7e35e2011c0550176010411d803d00ae35cc63180231af605bc15a4057808202ec01e8d7900ae35a4061d0cd0a225f9203dc50900eb169c2064057817600f40208d790412032c08c868080ab02ec01e8041047635e40118d7b1aa2007cab08d7700aa35d40238ba71af9015605d803d008235e46a8801f29361eb440e820b28d633942069499083a59a428b86fb1ae65b1c6b44041807a015401185fe807b02ec01e807b004608ec03a808b0186055c020810102fa0ff481d82a7030101061ba803d047601d4045807b018605f4000802300ae01041dc81790a3a292c28b8e632702074482480212ca905f601e800101ca450c81d881d1b821eb48da40418186008c01e823b0002015c03a808b00f6055c653801d20760604020851701ba450cae2881d104a10743d687c1236a31ec0be404188f236ec103815d00825bd467286fb09e639a420e96be8303329c00e8b91080e50940f18dbb104a107428b80dd0f8205f607386491b71055e7339143103a40ec3d691b51b99030e01e807b047601d4045801d00460dd4134817d01861cbc57983010772103432b966902ad030e00e803d00f6060c000802300ae0604b3480c2830300740c08183800259a47474181807a01d403d80230002015c00e826902fa0604b348e5f02ae450a0c0c5850e62195c122417d803a59a472f8dc50137145c105804080f7008c05d803d047601d407a808b00f6067c04ac517040e010203dd6631d5501d6011803d0176025403a807b24ca007411d809b02020a9c63a8c791b8e517427e937b2b52509411088231b92151429f84210bbe17ec2fc90d91072011c3de8dcf0f9a0d0c34d82490ebe073418f8228820308ec00e91b5172255843d683f11d6220740238692813701cc5c891811b9901ee03a8095007a000400e802300ae01ec3548101013637020b9c3e70ab9040603a803d012a00740808209280e026c6e44101807a08ec0438023012a01d403d800100ae00742c2851f08f24374098809b18ee4614080841d085610ccae282b30d1e145439b81e71b9d040643581310a3e08ecac6927f1b9e14541a190bb147a14ec59a835a80f7147c23c800100ae007404d8dcd07ce04ccc0e807b07ba130420e82050bb61becb8394a481372e44105949919ca1becb64407580ea00f404a80bb0476000400e802304d2598c7478ea728ba13f41fe83f1171a030c404804702ad01d604d8023017600f40008057012a007413496631d1e01d4061c01d06ea04047544075825e000474780751d5e055c88c40758b0a148432b887124fe030c03a41579046436410491c31d5d04061dc93810a86074401096550c79030e0c085e28137025401e823b0046021c000801d06ea09a4b348dc51d1e2e4412e820b2932161467280412dea1bec22f8eaf0cae21c491c817d13a9025605d803d2cc63aac04a81571d65025605d80232cc63aac75f8cd50a3e17bc05d802320b2041cb318eab026202ec01e823b1b96021c0118ebf06ea081cb7a81151d8227c44f386570771008e04a823b0136022c011903b02e5026e04d8095004604040618d75030649946b941838da6516a061c0950476008c061808b2076030c0b9c0950202026c1f98d692fce35ca061c02324ca026c340809b1ae6030c080c09b017635e204dc023007a08ec05d809b0116040481d83f318fe007429d86ed1cbe0d8c010925b042a1342080d3f9103a598481d8eaa81374fe440e809b24ca04049fc881f0f4a207440081d72ab50406000836702023a3cb4c8e46820317741f993f9103a42ac63f853b103608ec3158367025e592472580632d561e8c75382092df611b41fd8eaf0e6a5904c1a876e813759849328eaa804705cc04d8ca707e602ec1b3801d007a4fe40008c7f1046509442f841d0d42060c06d8c7b1b82372c6dd90690a7e008c6dc80e788fe04ac04993772a6e5e248a9871f0559008e6e58c7918ea00041f980630f4611d423b87bd108e0d8c01280230afe5a94a288227039e1f8204dc0bb012a061407380010136040463d81c91b81026e9fc881b06ce04046e58db90bba5aac04d8dc6830b02ec04a817303074fe440e87ad003a0fcc404949b0fcd02ee04a80bb030608ec0fa4183afde02ee00680bb1af602ec0b9c09501cf04046a840bb81ce02ea077c23b03a5) (ReplayFast.packedGroup 6 0x2ce23c83df20b501a60268023002a1e7c002400780460054026800504160184019840d103a1eb4855806900d6001c05993bd1af502ce08683c508da181424880b31ae501be9c68d9c809b013401980011ab200cc000806f02ae3672037c509000a008c00a85f701fa0522026c04d006601bc6a840ab8a2a000c912866480df055c03780330156001401180150066029c204881d215635ecb248d72809b01340198d5080af00cc2848d72809b03bc1f18023002a08ec8a4821522aa0134819871502ee07cc02b4099806613f428b8d8880ab00cc28485171b0d00ce02a8023002a001404c820b003646d43d787ad0f4a207401981d116ee40948bf93f9007e0ae465b8cb3062d00ce011805500663a1204cc0550182008c6df40558046005400285f7013201540608361013302640118015000a02ec10597a1065a0fc428480c51d4d02ee05d8101004600540e88005013203041538407103e1e9401f80d50476021c01985f718ee31ecc0580971b7619948cc843102624d2450440bb8202008c00a81d1000a026406082a7080e20748a7823b010e00cc2fb81b7017606ac332804303f6371463d80bf01962ce43ec96ff089a36e2065ca070efe035a05dc15d020102661fd80990c1a030401180150476021c08081d1000a02ec10591b516ee5e8419687af06720ef427987a5007e035405e81a1034604e40a3810d0fa2142472540bd8a2e142472f40bb820202640ae80330046005411d80bb017a010c91d80c1000a37148828db92cca20748a7844c817b030401180150476021c05e8521220a29a205ec0c10046005411d8087006640d453a80c10d9a373a05dc0c10046005411d808703a200cc50480430a424414503409987f6030401180150476021c08081d1006600142fb866514a2282404c8479071250342e685db14ea02ec105801b16ee0cb4a7b90fb06721d6c27996e71d8502ee0608023002a08ec04380050bee00cc332810114a2074450480990712173453a8a0302ba101c28f881f14d21e94231803e8133008c00a80c10476021c00285f70066199408081d114122c0c50e809916720fec05d820509ce08fc0fe85f5147e0f3c2f982cb2cea3fac21f80bc8177008c00a8005018202ec50184071046436440e90ab0476021c2fb80330cca282450b824b034a0ce451280cb0466591a065c0051c620be4065415d8182008c00a980b1b7504060118015000a0594080815c82cb05740028023002a46d43d6881d006610342848ea882bb03040198dc88203082c06240c182020304011801502ba07440028023002a17dc07e916d04460824885415d820200cc0008e928203040402080c082a706e402141018046040474080331d0a00540e8800502f25994284881d103e453c85587a5007e03542c0816482030304037c3fd0046005411d806e81af1c1450540c1a302008c06080d71d02008c00a8033000a177411d85f70cca4f3c04583b912fa25fcb4c9445109e040206bc0231d110306c1080ee806f2aa422481c08067030401b80011b8200cc01b8153032a035a0a9c03701820d8401b80d7244a0e9c01180150476021c060800502a605742ee8dc511462284a22415d806e03046e64153806e00cc0608dc6806f008c00080371cfa00dc0198023002a001411d85f702a6011c0808023002a001427e80411d1617dc2928e810dfe085438d82091745054e8c0815c8203008c74140378046005411d834b00664e240ef8023002a0014203881d2156453c0808049006e06a2080d3890046005411d834b02a500ce080816f01ae008c00a80010476021c0bd83fb074e0e7452881fb006505ee0b78023002a035c08083a72b0e1074a4892250182001416c881d229e42ac4528005004600543ba8e3082df46040b7916d046e008c00a823b229204042c29389000a3a0465c81e92cca476440e9641215614ca0bcc023002a001474080c31cb105be080815da712008c00a80051d021bb47444101818200046e08023000239f408081578046005411d834a8203008c0008e7d0202054e1f18023002a000400285f70ace465c20e80fd080e20748a790ab02a659247474153800a008c00a87751f5d040606080011b82008c00081011cf905260028023002a102440e8133a29e42ac0d4410187c60ffc10a855d0a9207ca077c0232f3e0052060c0650182008c00a80050bee015201bc023002a08ec00285f721aa00dc86b40c1800a008c00a80d7020203041d391b50f5a207410580ef064a0b641c141018046005411d8087000a035c06083a707f60e748da87ad103a0404554843f05b229440ea918303f6158a080ccdb2cca077475640efaf4210341f88509244a3f6206bc0231b7e008c00a800501ae46d43d6881d2286396206bc0050046005410580d721c25e8206bc299236a1eb440e820b2f42103416c8cb51d12057427986fb2cca44647408e8b08f2195c0a484ba8183001401182990029015607e8262800b00040028e9500aa4ab400280d680ab008c1c0800580aa00146bc403d8b0a0e6432b803d0005015600680050046005411d80cf004635b2002c023002a08ec00297cd00a9015e1fd80b52d2613a4776843f2ce9015602b8005004603bc00a400580aa372c060805519aa04040028cd9012d001602a8023002a001475983f104c50016011801500aa)))) (q (q (ReplayFast.packedGroup 6 0x8c02b805d011200dc24684c706c200c484e8dbd1b92450c1a085170a862074411910d215643640e5901d0c120f0402d85db0e02088c235839502b101a602b82091b79019e0118dba80bb001401b80570046001c6f480011c0e4274884840d103a208c86c884d011e1ee46fc83ff0782088c88d8093066a3754021811101f1015e8338037a30200da022c0071b7d00de01b8023000a0d84022808905d5011601180370cca01146fa8e0501120d0428b8a3f273e076a022c5dd008a4fe440e90ab1b925a3c6de40458bba0fcc0118007221237a46fc8e0f068208248a18bb1103a208c205910d0a7642ac42f8e15039616740d896470c621474a8e9770806f0014022803680a70794107813d03590146002804583ca001c10781ad027a14da01bc0052f360d82015c005000e14da011c005000e00b4011803107f621a416a4023800a001c01690550002322416a4007800e01440028031075200dc032802b0012022499682070045001e003802b008a003473b4051800e003400080451d2900de0008045000a00ac0048ca7000e00343158dcb006e03fa022c005008a001c0158009194e00dc04492310396014c02b817500a1008e0028031075248c450981a7004501460298057000a01141d4802b00124d7c0288e5e80af00140158009000e329c02280371b7602249af8dc50a2231d463c909d1b9200c41d480e32462467c99680c72c360c4c0e580d507fa44042b984390c5610340fc8a4b14a2208c40f8a530a5a149c26d877f0f36209c36684c714ae29542d284670e561b8429e841f1101014e0028045000e00ac0048ca7006e4d7c6de8e571ce208341514045800a00ac00480e5008a013628b82c1081901160228361009a0014015800901860392026c001009a3a3a022c02b011900de1fe91010b1600c41d4919f07c63fc4a45816304c20754831950d024500ae833800780560004002800726be3a5a015c001005500ce0028009006d00ae01592b7000d00ae1f98005000e00cc004802b01ca01147af827f0096387a022c007008a013613f8004808b00cc0158045009a44ccbb9404d800a00240728dfb0a2e08345d84045aa76001a01bc0030e8e05a2019c02b1d2a00ac0029365000e37048cc853b041a5dca015c00526be001e0038049005615d4002402b800e00ac07280050012020c00080331f7a00dc92a8e20806f142405240338002001c74a80070056039400280090106495400080072bae3702015c00700023a5c00080071d2a1444a59881d229e42ac35983f3000200ac0038e6d2aee3702015c02b000e000474b402b80564d94002402b800e0fcc0008e95049e3702003c02b00ae00dc003804d00574abc0024007805600141d480572ffa05c40038089006601cc022841d0a22102440e914f2616086408684a30df602bc3e540458066015c293402b8066015c2888007005602240298295000500ce02b8033000f00140038057194e01740228057006f00dc7554045800a001c02b8ca7008a01761d483e1230615a42ab81712ffa00c4071807125ba084c13080670d1e4834831805d04a609b407486ef01990116022804d80ae00dc7324045808a0014003807300d2015c01883a92aea0814037932c808b001c002806900ae5d440398037194e0ea401880e3008a37cc6f792dd00e25ff40b883e1083a460c204881d229e18b437d80cd042609b4033804c808b001c002806900ae00dc6e597fd083a01146e34007800e015e00283a900624004004403780ae01cc01b85f700f20a44204881d229e42ac01580891ce217dc0298003000a0ea4a45841d012e2d747b8402b8056001204bc5f7000a0ea47f880530a765da40014079800a01a41d48031265a083c037c1e500620152034c3a900fe3fc4054948a80cf4c1494f40578066001e1078005075200c4653800703ca4cb402ac58f035900de2fb8005047600dc02b823b00aa00dc03985f7000a0ea47f880530a76000c3a382430a52102440e90ab2b7e1bec892806680ab00dc11d85f7000a015402bc089005700ac05b4055806e01cc11d85f7000a0ea47f8948b0a761074029800304863ab462786ff27de081440e84ef229e512a029c0050752522c7f880310cca01e42d4804d80ba418c9064037847600ce6538005000e022400283a907f600c492997eb004702841c340158a12145c6f64007875200c41fd839f087e440407183e31fe2522c29a86b5099a1a3a002c005004600cc6b64005800a00cc053801507be00141f686a7000d005602b8052800b00040198037000a123403740058066008c00a804d000200dc002820b067a367201bc0070046005411d80050bee0ff40348055012e0f7c04c8515006e054c00140998156025e02b806880ab01a400383fd0132183402a4069800e0ff402680650046005411d8087000a17dc034805307be183401b81b90be215740218b8f08fa000c53484a504ce41441774053806635cc0028023002a014c0264069881220743d680070066329c03480b318ce025a059c023002a00140268033287204fc6b340ab8326001a034c04d0066008c00a80050416102440e87ad00d601a408d8d8680d3008c00a800500a7082c02940078066001c1f98d7a800f001c000803300d2142403740698046005411d8007000a17dc02b80ab000e13cc059810d00d1) (q (ReplayFast.packedGroup 6 0x1c744801f00023ab400295e901e9000600a8013002e17dc00280f5002600542fb800101fe003466e80071d12335428b802300e642f4202841d103a039c3d6947f020d008e00980150bee0004ad080fe800b001c00280330059005e0098015001a001431a8dcc80270fcc00b802301b6004c00b8029004608ec1f98517081220744008005002a00348328217031e06bc29d8377006a108c6e24013802e008c11d93f9103a200400280150bee335400685eb295e419410b818f0dbe041411c853b055200bc1bb8019005610740098b6b0662132a014c3f3002e08ec0118029000a002407280150bee335405e8dbb1cbe4c2c211810d0336127402081d88053001400b823b001200a2015c16d002900a600a98131b75008e014801700460fcc0254029800a014400b4023802e0114002823b0099005e1f980230052145c0248023002e00c428b802907e60054015930b108a39c4086849d08e260da018c02900460fcc018802b003e145c202881d0f5a5cfa018d813002900ae00b8dbc8053001c735801780460fcc00280170a2e00a4a59881d100200ac00f8fa52902060c0188200805700540029375043a371421191fd06ed00a60038005002a4dd400b802307e63a146df8e812aea0004038800503ca081400a8007197217dc66a81431d161984832884d045600dc04e4017804600a41f985170092001400a9375000e07dc63d8015043a00140f294af20ca005c42681ad04560cac198809f049900a600a802302b600040388029043a0f94ad08457032d00a600a8005043a079401880552415008e03c83f3002a00149ba80290056008c6dd956f1cbd00ae0118015000a4dd46dd802b1cc2517440e880101be137a014c005000e39649078005000e3a1404183af00e24c1c74180291d025f7c40d9003245a00848ae4029800a001c0144053aaf6001200bc007075e00541f2821d000a07942fb8cd520ca48cc03e822d0456409c163825b002d00ae01580e4809b00540068034809304d42024037869a08b4139402bab42005601580370092025400280370476002400a8e64809300ac01b823b002a001400480011d2a39946e58cd500923aac08f90cd103a453c02695691d650136020877c809300548c08dca808300c41fd886902524f74049848526ee05340b04037802a39dc015830d000a005466a80070d92372a015c0071d0e005601b8041002a026c0154037802a00ac01b800500ca012402682eb00a60222026c0012db639b2024c015008200ac00f800729da06fa020c015005600dc002806501ca010472b80892ac20bac7314041802a0c340154037800e0014075802c80570054015800504760024003803680570054003802b006f013472c402b800a001c735920f00e900a665c82d4804700cc0024015800a008c00a8069006e00ac00280290012039400080c31d1d00de0028015004601a4014808c8057460400a4029800a015c00ac023000a00dc0228023002a00a4015815b000a0a041b385dd2c7e51746e2881b2ba6115c6dc402b80460054002800100a6386a014c0230052001402980e480530014041802900470054011802b00ba019c02080491cea01bc0618ea880df54fc41287c10a0a0f9cb0991871c9d01268c085432a7e20748a7880106ee211441190d9000a52a4a5583c10092072c1118215109a0cc43b74041804600ac02e8041000a01740048e62808300140048e5700f6150c07282092ee6010473340679d6201740338e7300de030c753406f80023a442a182092ee6010475a4067800a0024730405d800a015e11d89fb00fe001c183402b802a0a9c0158dc7000a08ec0048407104a1f041b08031031236ec6dc813b0a0a001411d80092c1236ea015c02b1b7900ce0f28083000e5bb40024023802a008c022803300de015a019c23b00ae00cc332805b87ce08548b685f129fe122a02bc00500a308ec0334023802a001c02b80511cd6008c002800700fe603c5798527115622b49cc821b021a2854740805b06e6511202dc0071d05008e002800720aa008c780803300821992028c0071bf2014402bc015008a016c011800500fe001c1d78729000a001c37a4023af36001200ac05d002a030c011403780120224014c2eb06c1008e0118037000a025c0348048802b017400a8023006e015c0028029011a427442281551cf100a600280291bfe01a60f6836480bb0054011803700ae0d9c002800901ca00c484e808f1cce5a64234405780ae0014004800700b6017403a835d07e65f9a01bc01500d2008c03d8099018600dc73a409980460054034807b012e39c404c8ea8813b468c9c540998a2e103440e88232156436410483c12d761e7204bc0231b8901ee0478005001201ec731408f800a002472f4079800a002472b4075800201c60038e7c80d3008c00a806900b601be061805680d30014033c00900bb001c72c405b800e39aa02bc0071d0100de2888074802b0054002807f006e603c81683cd07924e6410d8bcb1652079435791fb0b7a09e413a826b013a482a01bc005000e0b0a00ac045006e008c0158057002a00141b083fb213a2edc8638a0308720354a6b4057800200140298e18806f000400280372dbe370201bc045000a008c01b82770062000403d8e1c806f0004002920f1c31008e23c803707fe05cc034800500ce) (ReplayFast.packedGroup 6 0x8c016804b0e8e48ec0228705012e0124ae78017003646d43d787b10f4a405c033838b004e4744014803d006100ee01d806b002d00ee01d802f00ba00fc00a8203000d00fe01d802f00e2001a01dc063002a001401191b50f5e1e9400d820b00ca08ec043802f00ba148482c917302620114024811513da339422f803f0076239c4e681cb004214ec2c781b080c700bc174805d80ba0014017801300d6008c00b806f00c6010400a85f12fa601240758007010e46d403b87b3008a43643f9809e80df004c0379065002901be00b85f70bba01cc00b80050046006c003820b01250176111802f00d6005c037805d00e70054038c0eb22e60122037c0050046005c00d8013000e021c03b80452f921ecc86c81f080d700bc02786a5008101a6002808480070f24826804f00820f5404080030c8245aa031c00d0081014e00282b4809f013c0294051891a002a026c11f0a1a2bb200fc5430122407a008c0050045002600883c301f500160028009006e013400f805080bf00dc028c02f0a1a002c006802f002e029400a401f800a00240268089002e00dc00383410236007c0228039825601e44f2401f800a002401b804d002e046c0038341011203cc028804928421ebc3d890410f7e5f74019847900be018c00a801f008202341ff89e5244e15740b584b90272290c3fb87010025007e2cc80050012013400b8037023650843d887bf0f5e41043d990d921961eac00f8007040e0d04030808900724c8c1e08175044a0bac15880292a361f9491380f702d5018e0038037023650843d887bf2fba00cc3d79041068215c49138879083a004c1af8519290a28f406a84d900f9017e0028009009a001c01b80170236014402494210f621efcbee8033040e02240188145002a21e40008043055e29d2028c0050012013401b80170236001c02f935f0f6600a4865879b106a00cc1ef804d002e0014003820722b64d7c2189199006200a429d8051002a00349dc8041000247ca02fd439256e0052026c04d00a74604017404d891a002c2f8800d002a001400480370a1a001c8df82d70412047c04c87f3228220bc42b9242800b014c00a92ef0092013400b80052e79014e029804d041a005a029c0530f660014026806b002d014e0268017041a432c83392332aa20102002c04d002e046c0024051a6461a7c020404f891a18ac005404d80fe012c0168052800b00dc002980f002d001601a8037000a00dc2cc87e903de012201ad06700150096391800facde29e419c908928320bba005c00f0082002c012802f006a00540269365004501361f193c1006e1434016804b04364a449b38031025201140318471089a0f1c418802900d21f04bff8032806b0f8c016804b043e4a9c5958071254900960178049005a00943648022804b108c9248805202e009400a870506a2025c019804520b25e0c01b40258846087ca9a86e7006e01142869604801f00bc00b8041001e0092015c12115a9003e020800b001e005c977802f0046006c0c593a30029003e0078049002e00ac01780a7002d00ae0179059006611bc27a8049003e108c0a5400f802e00bc022811711120122005c00b001e001c0178041304200dc286802b008a2c6c00a91b9083a00d2015c02f304200dc2868007008211c401580152c9243d433d402bb04201d40fa400f805e0124211800b000e010401580370a1a003c0228b1b002a00d6bb290f52c91003e01780490082002c01580370a1a108cb02882f2196001c007802f006e044c2389383006a008a015c0070012008c024802f2492201c865812f2616003a005c02f0082005c00580a10092017c012d5d70029002e00b8007005e0284024800b011200dc012804500564bec011402b868201ca012c471004a008c1d4805102e20f2400a97eb041604741c340258a1a03749e987af0f621e9480b91d12c0a00c420e808e801700bc0508049002e001c02080090046002c0229059006613d423780cf009e0052005c01b02b6013401597cb0f66432c0058031291a003eb2480148017006cbe587b1202e1ebc3d287ab1ff6045c03081d123a219fc37e80e101b20e2c005800f004a488418d86e50fc21f8c3dd814126aa01bc2f087b6814f5cec01b40a18846005c003820719c9027e08a809b015a088c88e409d982603240a7409b8412196204cc3410e0a0c3a02dc05b0005025e2388119285d025608b86ff1621024e38090fa811f0e9cac3407988fe04ac049937700f102361af887f0fed020e10a91550aba04a40f9407d939e28ec22a8a3880f70d044154079a2ce462c0584075a5ba4abc326407381ba14348c9407182ce02bc136933880d307cc034405383ca083c137805280df4a3c936406d8bd6085ca57906526260cac0d6823902da070c0af920680af40ac02b406983220fec05a933b1dda4f7a033c705071600ea02ec21320b205fa02bc8632aaa02e202ac20d00d9014e10791a300a608b4115866280a7083c0964051859e560a000c0010ac901360008cc2809700046624049800239fa022c0011c9101060008ea2806f000472e403380023a72018c0011d3d00be0008e9a805b0004660402b800232fa014c0011d19008e0008d70802f00046e1401580023a82009c0011d49001e0008e6e800b483c0f296d70875000600a8053002e004c00a800d0bee))) (q (ReplayFast.packedGroup 6 0x36002800900021cc40098003005e40ec00b80190092004400280090002003400a800f000e002c01b801b29361ec43df87af0f4a082c001802f005a012c06e948519ca476c087841d0052039c0224019800a00240008003305a00ba007c005001204dc00040098012007400c8003005e04c40078523040601b2007c003005e003c218804900120064020804f002e00cc00280130e46016400f802103de197c3669555077230aa010c01f0012000c017800f0862004c02c803309fe00640208723009200b4025830b083a0f940278017000a021c0218ce514ae29bc10285bd0956189a00fc0190012548c832400f800600bc00483e5003a0064020804f002e00cc002800f256e04c402495fd03de004c2cc86cd0e46015c1dc80211855003e0078007003201040278207002d003e004801d0032010402780170066000c0178011221e1ecc3d588392006205caa280290fd600cc003801f008a11cc00280190082013c0438009002e0fe40098723001e13fc26980432ed60124672834308a61d8200fc003005e00241f2801d00320104019847f024e042497f84c309e6004c37d83432c95002600e8011003201040278017003600cc001802f000a00542ee800900920d9c0758007010e526c10590fb0f561becb558045024e008c25f8523003d008e00c8041009e005c00a800900920074075803b000d002600c8041009e005c00a80110036000c0178009000e00fca4d401f8026199c01240098032010400a85dd003a004402780170036000c017820d00460024009870121da045400f4009800600bc1ef801d0a464fac02280110032010402780170036045402a87ab1ff600cc1fc85dd2ba2002409c96b900520d5c016804b0262148c1ef84bd097e238c474819d01a61c3c22e8ab111e1008e0018431005d008608590890995007600c8041009e01a401b801700660fe4001802f004201140a884730276224c0118015003a4adc024401d8032010401983f9009e005c010804508e6054403480370276224c0118015023600740038003005e51fc3d887bf076a080c009402380c2177408140218006115c017401d803201040278037002e00cc0088207232a516200cc003005e006400b802100a6006400e80168043006400b800324ca00ba00cc00d002a00448338007236a1ecc3f990d92196082c00c80130e020d0c04d86090496088c29d81cb223606c416b82870505007ec0f80448033003400a8003005e00b40258011003200c400f80170042148c8338007236a1ebc820901f226a0122010c02120ce001a010c01f006e005c00c8031001a005400894eb2369007e3a3800d000600bc02d801d80065e740174019801a000c017804700325e7400b4019801a011c0198003005e003400a8019006e03ac0248523005a012c89a40198022553c93080288007014483380190026014400680030062011c005848d00be000c018801f0092159c00c801300a20034023803d000e00740868015002256cc20e850d01ba01ea001c007003e0124002801103a2000c01b81752392005a001c00b00660044001801700360082001c00b003e012400e801900a2003409283e30006157410a81f2803f00640098051001a00540088023006e002c0138007008e007c0184027804600dc00e8051001a0054075812f002d008e0088051001a013400a401d80a2419c00e8037023e0014028800d002a1c1400c8013000e022c1a089f513ca1e044f8401d801600cc00c801300a2003400a8011003a419c00380470062007c024927900430144006801508de009c00b401d8022007400d804924f2005a00cc0230042011400c8037001600cc028800d002a00ac00385f1237e0b5c08c820901e100ae011927100a1008600c8037001600cc27c8051001a005437f8747091a00b40088021009214940118785000e1c6c0998c47101a010caa280ed0051008e00c8037001600cc27c846f00a2003400a8011002e006c0154021803200dc005803300a2003400a8021100a405c2118b5c804349240084019806a0014028800d0e8e123438d815b002a001c045835f2399000600c8041009e005c000801500425b8c0244021801600dc0208051005e013c00b8001002a08341204001808201440278017001601a40178019001600dc2cc802301ba4adc02483b910f2274400094d280330144020802f009e00c400b8019004200540f792e70091008600c804100a2013c00b802f0bee00c4186825700910066011804100a2013c00b801b001601a401b8031005a012c017800700ba012444f8015236a082c3d987af21961e94991853b01ba3394a5391db2362107401080290396039c02281b1021e00642c780a3139901760208051009e00c4017805d25ce005202ec007002e008c8da803f841608f201ec00b006d00ee1059562804f048427a8ad4801700ec01f8027000a00f40439059008a123400583ff0046025c02483e3010500fe01d848d001600343828014807b00ec82c804508e2009c246800b001a0054002802301020c8400b801300360252013c03b004e001c01ac48d0069009e01d848d0016003400a80050046009c279852100261bfc82c8045007a025cae78048804f00ec246800b001a005401380130dfe142c9d0403d88e2008c00b801b01a1009e11d803b091a002c0068015000a) (q (ReplayFast.packedGroup 1 0x64024800f000e002c034800d006e000c017847907fe046c1a08039011a27942ae84b1013a13b2008c009000601aa006c00d0012002c001806b00d1) (ReplayFast.packedGroup 0 0x22005c00280090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40067 : (runProg 6 (evenMask 217) (s40067,get4 s40067 0) p40067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3958 := (m.poolC true [55] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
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
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h7 h8 h30 h36 h38 h44 h56 h71 h74 h82 h85 h94 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z4782 u8 8),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R (R Z2009 u71 71) u104 104),Z5750,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6977,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z393,Z3883,Z393,Z393⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4906,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2313 101),Z6044,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2937 121),(R (R Z7131 u7 7) u71 71),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z660,(R Z4240 u56 56),Z660,Z660⟩,⟨(R u30 Z1516 30),Z5132,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u44 Z2442 44),(R Z6462 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u30 Z3173 30),Z7424,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z811,(R (R Z4576 u36 36) u56 56),Z811,Z811⟩,⟨Z1759,Z5441,Z1759,Z1759⟩,⟨Z2621,Z6774,Z2621,Z2621⟩,⟨Z3305,(R Z7742 u104 104),Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z88,Z3692,Z88,Z88⟩,⟨(R u82 Z1140 82),(R Z4827 u8 8),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u44 Z2119 44),(R Z5776 u36 36),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2801,Z7007,Z2801,Z2801⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4009 u8 8) u36 36),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1387 91),Z5005,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2354 u38 38),Z6098,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z2954 57),(R (R (R Z7149 u7 7) u71 71) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u30 Z691 30),Z4336,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u27 Z1572 27),Z5159,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2471,Z6564,Z2471,Z2471⟩,⟨Z3211,Z7455,Z3211,Z3211⟩⟩,⟨⟨Z828,Z4656,Z828,Z828⟩,⟨Z1814,(R Z5490 u56 56),Z1814,Z1814⟩,⟨Z2662,Z6852,Z2662,Z2662⟩,⟨Z3351,(R Z7772 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3780,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1206,(R Z4856 u8 8),Z1206,Z1206⟩,⟨Z2209,(R Z5832 u56 56),Z2209,Z2209⟩,⟨Z2842,(R (R Z7053 u7 7) u71 71),Z2842,Z2842⟩⟩,⟨⟨(R u91 Z541 91),Z4052,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1404 27),Z5065,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2379,(R (R (R Z6138 u7 7) u71 71) u104 104),Z2379,Z2379⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7171 u7 7) u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z749 u7 7),Z4428,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u30 Z1620 30),(R Z5189 u56 56),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2552,Z6666,Z2552,Z2552⟩,⟨Z3260,Z7483,Z3260,Z3260⟩⟩,⟨⟨(R u91 Z971 91),(R Z4712 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1881 37),(R Z5610 u36 36),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2687,(R (R Z6892 u7 7) u71 71),Z2687,Z2687⟩,⟨Z3475,(R Z7803 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3830,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1240,(R (R Z4879 u8 8) u56 56),Z1240,Z1240⟩,⟨(R u44 Z2239 44),Z5955,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2900,(R (R Z7077 u7 7) u71 71),Z2900,Z2900⟩⟩,⟨⟨(R u44 Z585 44),(R Z4152 u36 36),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1496 u94 94),Z5091,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2420,(R (R Z6168 u7 7) u71 71),Z2420,Z2420⟩,⟨(R u57 Z3106 57),Z7358,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z784,Z4520,Z784,Z784⟩,⟨Z1657,Z5370,Z1657,Z1657⟩,⟨(R u82 Z2580 82),Z6727,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨(R Z3289 u56 56),Z7658,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z1025,(R Z4755 u8 8),Z1025,Z1025⟩,⟨(R u101 Z1937 101),(R Z5702 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u37 Z2712 37),Z6929,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3574,Z7840,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u30 Z1110 30),(R (R Z4795 u8 8) u56 56),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z5757 u36 36) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6993 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3890,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R (R Z1331 u10 10) u18 18),Z4914,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u101 Z2322 101),Z6068,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2942 121),(R (R Z7135 u7 7) u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4284,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u30 Z1520 30),(R Z5138 u36 36),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u44 Z2446 44),Z6484,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3187,Z7429,Z3187,Z3187⟩⟩,⟨⟨Z815,Z4592,Z815,Z815⟩,⟨(R Z1763 u66 66),Z5457,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2630,Z6788,Z2630,Z2630⟩,⟨Z3309,(R Z7746 u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3729,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1174 u7 7) u21 21),(R Z4838 u8 8),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨Z2148,(R (R Z5785 u36 36) u56 56),Z2148,Z2148⟩,⟨Z2805,(R Z7014 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u74 Z497 74),(R Z4020 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1391 91),(R Z5020 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2365,(R (R Z6108 u7 7) u71 71),Z2365,Z2365⟩,⟨(R u121 Z2974 121),(R (R Z7159 u7 7) u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4352,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1586 91),Z5175,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2485 u104 104),(R Z6572 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3235,Z7460,Z3235,Z3235⟩⟩,⟨⟨(R u82 Z924 82),Z4664,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1848,Z5507,Z1848,Z1848⟩,⟨Z2674,(R Z6861 u104 104),Z2674,Z2674⟩,⟨Z3359,Z7782,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z175,Z3789,Z175,Z175⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4860 u8 8) u36 36),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2219 u108 108),(R Z5849 u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2855,(R (R (R Z7060 u7 7) u71 71) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u91 Z550 91),Z4080,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),Z5070,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2388,(R (R Z6148 u7 7) u71 71),Z2388,Z2388⟩,⟨Z3052,Z7301,Z3052,Z3052⟩⟩,⟨⟨Z757,(R Z4456 u56 56),Z757,Z757⟩,⟨Z1631,(R Z5218 u56 56),Z1631,Z1631⟩,⟨(R Z2564 u18 18),Z6692,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3265,Z7643,Z3265,Z3265⟩⟩,⟨⟨(R Z985 u81 81),Z4728,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u101 Z1889 101),Z5636,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2691,(R (R Z6897 u7 7) u71 71),Z2691,Z2691⟩,⟨Z3512,(R Z7808 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3839,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1244,(R (R Z4885 u8 8) u56 56),Z1244,Z1244⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5990,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R Z2910 u104 104),(R (R Z7081 u7 7) u71 71),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u74 Z602 74),Z4163,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u30 Z1504 30),Z5097,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2430,(R Z6262 u104 104),Z2430,Z2430⟩,⟨(R u121 Z3132 121),(R Z7362 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z796,Z4536,Z796,Z796⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5378 u36 36) u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2584,(R (R Z6733 u7 7) u71 71),Z2584,Z2584⟩,⟨Z3293,(R Z7664 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u82 Z1029 82),(R Z4759 u8 8),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1941 101),(R (R Z5713 u36 36) u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 Z2734 101),Z6936,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1124 85),(R Z4802 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2093 121),(R (R Z5764 u36 36) u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2791,Z6998,Z2791,Z2791⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z3980 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1378 91),(R Z4962 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2339,Z6080,Z2339,Z2339⟩,⟨Z2946,(R (R Z7140 u7 7) u71 71),Z2946,Z2946⟩⟩,⟨⟨(R u30 Z674 30),(R Z4300 u56 56),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u30 Z1526 30),(R Z5149 u36 36),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2450,(R Z6538 u104 104),Z2450,Z2450⟩,⟨Z3198,(R Z7445 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z820,Z4612,Z820,Z820⟩,⟨(R Z1788 u36 36),Z5463,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2642,Z6823,Z2642,Z2642⟩,⟨Z3313,Z7760,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3749,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1181,(R (R Z4845 u8 8) u56 56),Z1181,Z1181⟩,⟨(R u74 Z2161 74),Z5793,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R Z2827 u56 56),Z7025,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z4028 u8 8),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u27 Z1396 27),Z5029,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2370,(R (R Z6124 u7 7) u71 71),Z2370,Z2370⟩,⟨(R u121 Z2978 121),(R (R Z7163 u7 7) u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4368,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1596 91),Z5180,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2493 57),Z6600,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3245,(R Z7467 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R Z4680 u56 56),(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5587,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2679,Z6872,Z2679,Z2679⟩,⟨Z3376,Z7786,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z185,Z3810,Z185,Z185⟩,⟨Z1232,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1232,Z1232⟩,⟨(R u44 Z2224 44),(R Z5853 u56 56),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2886,(R (R Z7065 u7 7) u71 71),Z2886,Z2886⟩⟩,⟨⟨(R u91 Z558 91),Z4096,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1428 91),(R Z5078 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,(R (R Z6156 u7 7) u71 71),Z2401,Z2401⟩,⟨Z3074,Z7334,Z3074,Z3074⟩⟩,⟨⟨(R Z772 u71 71),Z4472,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1649,Z5285,Z1649,Z1649⟩,⟨Z2568,(R (R Z6713 u7 7) u71 71),Z2568,Z2568⟩,⟨Z3271,Z7648,Z3271,Z3271⟩⟩,⟨⟨Z1008,(R (R Z4741 u8 8) u36 36),Z1008,Z1008⟩,⟨(R u101 Z1894 101),(R Z5659 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2695,Z6917,Z2695,Z2695⟩,⟨Z3543,(R Z7814 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z289,Z3861,Z289,Z289⟩,⟨Z1248,(R (R Z4890 u8 8) u56 56),Z1248,Z1248⟩,⟨(R u37 Z2285 37),Z6010,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2929 57),(R (R Z7112 u7 7) u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4179,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u30 Z1508 30),Z5115,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2434,Z6310,Z2434,Z2434⟩,⟨(R u121 Z3142 121),(R Z7373 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4552,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5404 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2588,(R (R (R Z6740 u7 7) u71 71) u104 104),Z2588,Z2588⟩,⟨Z3297,Z7680,Z3297,Z3297⟩⟩,⟨⟨Z1035,(R (R Z4764 u8 8) u56 56),Z1035,Z1035⟩,⟨(R u37 Z1960 37),(R Z5728 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6942,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3670,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u85 Z1131 85),(R Z4811 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2109 121),(R Z5772 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2796,Z7003,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z447 65),(R Z3996 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1382 91),Z4989,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2348,Z6091,Z2348,Z2348⟩,⟨(R u57 Z2950 57),(R (R Z7144 u7 7) u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u30 Z681 30),Z4320,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1560 27),(R (R Z5153 u36 36) u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2454 44),Z6554,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R Z3207 u94 94),Z7450,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z824,(R Z4636 u56 56),Z824,Z824⟩,⟨Z1801,(R Z5477 u56 56),Z1801,Z1801⟩,⟨Z2647,Z6847,Z2647,Z2647⟩,⟨Z3322,Z7765,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨(R Z1199 u71 71),(R Z4850 u8 8),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2170,(R Z5811 u56 56),Z2170,Z2170⟩,⟨Z2837,Z7031,Z2837,Z2837⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R (R Z4036 u8 8) u56 56),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u27 Z1400 27),Z5039,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2375,(R (R Z6132 u7 7) u71 71),Z2375,Z2375⟩,⟨(R u121 Z2982 121),(R (R Z7167 u7 7) u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z724,(R Z4408 u56 56),Z724,Z724⟩,⟨Z1606,Z5184,Z1606,Z1606⟩,⟨(R Z2537 u81 81),(R Z6626 u104 104),(R Z2537 u81 81),(R Z2537 u81 81)⟩,⟨Z3252,Z7477,Z3252,Z3252⟩⟩,⟨⟨(R u27 Z945 27),(R Z4696 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5596,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2683,(R (R Z6885 u7 7) u71 71),Z2683,Z2683⟩,⟨Z3443,Z7790,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3816,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1236,(R (R Z4872 u8 8) u56 56),Z1236,Z1236⟩,⟨(R u44 Z2230 44),(R Z5870 u56 56),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2892,(R (R Z7072 u7 7) u71 71),Z2892,Z2892⟩⟩,⟨⟨(R u44 Z574 44),Z4116,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u30 Z1450 30),Z5085,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2413,(R (R Z6160 u7 7) u71 71),Z2413,Z2413⟩,⟨Z3100,Z7341,Z3100,Z3100⟩⟩,⟨⟨(R Z776 u71 71),Z4504,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R Z1653 u94 94),Z5333,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u82 Z2574 82),Z6722,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3280,Z7654,Z3280,Z3280⟩⟩,⟨⟨(R Z1015 u18 18),(R Z4749 u8 8),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u101 Z1899 101),Z5688,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2699,(R Z6924 u104 104),Z2699,Z2699⟩,⟨Z3563,Z7835,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3868,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1253,(R (R Z4900 u8 8) u56 56),Z1253,Z1253⟩,⟨(R u101 Z2304 101),(R (R Z6031 u7 7) u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2933 121),(R (R Z7116 u7 7) u71 71),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z639,Z4212,Z639,Z639⟩,⟨(R u30 Z1512 30),Z5124,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2438,Z6454,Z2438,Z2438⟩,⟨Z3155,Z7383,Z3155,Z3155⟩⟩,⟨⟨Z806,(R Z4568 u36 36),Z806,Z806⟩,⟨(R (R Z1734 u36 36) u38 38),Z5417,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2613,(R (R Z6745 u7 7) u71 71),Z2613,Z2613⟩,⟨Z3301,Z7737,Z3301,Z3301⟩⟩,⟨⟨(R u85 Z1083 85),(R Z4776 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1972 37),Z5737,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2758,Z6972,Z2758,Z2758⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z4783 u8 8),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5751,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6979,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z396,Z3884,Z396,Z396⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4909,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2316 101),Z6054,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2939 121),(R (R Z7132 u7 7) u71 71),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4256,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u30 Z1517 30),Z5133,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2443,(R Z6464 u104 104),Z2443,Z2443⟩,⟨(R u30 Z3174 30),Z7425,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z812,(R Z4580 u36 36),Z812,Z812⟩,⟨(R Z1760 u66 66),Z5443,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2623,Z6781,Z2623,Z2623⟩,⟨Z3306,(R Z7743 u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3694,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1148,(R (R Z4828 u8 8) u36 36),Z1148,Z1148⟩,⟨(R u44 Z2128 44),(R (R Z5779 u36 36) u56 56),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2802,Z7008,Z2802,Z2802⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4011 u8 8) u36 36),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1388 91),(R Z5013 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2355 u38 38),Z6100,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z2955 57),(R (R (R Z7150 u7 7) u71 71) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z698 74),Z4340,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1580 91),Z5165,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2477,Z6566,Z2477,Z2477⟩,⟨Z3219,Z7457,Z3219,Z3219⟩⟩,⟨⟨Z829,(R Z4657 u56 56),Z829,Z829⟩,⟨Z1815,Z5492,Z1815,Z1815⟩,⟨(R (R Z2668 u36 36) u56 56),Z6854,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3352,(R Z7773 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z172,Z3783,Z172,Z172⟩,⟨Z1212,(R Z4857 u8 8),Z1212,Z1212⟩,⟨Z2211,(R Z5833 u56 56),Z2211,Z2211⟩,⟨Z2850,(R (R Z7056 u7 7) u71 71),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z544 91),Z4056,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),Z5066,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2380,(R (R (R Z6139 u7 7) u71 71) u104 104),Z2380,Z2380⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7172 u7 7) u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z751,(R Z4432 u36 36),Z751,Z751⟩,⟨(R u30 Z1621 30),Z5190,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2553,Z6672,Z2553,Z2553⟩,⟨Z3262,Z7484,Z3262,Z3262⟩⟩,⟨⟨(R u91 Z979 91),(R Z4716 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1882 37),(R Z5616 u36 36),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2688,(R (R (R Z6893 u7 7) u71 71) u104 104),Z2688,Z2688⟩,⟨Z3508,(R Z7804 u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3833,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1241,(R Z4882 u8 8),Z1241,Z1241⟩,⟨(R u44 Z2242 44),(R (R Z5958 u7 7) u71 71),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2903,(R (R Z7078 u7 7) u71 71),Z2903,Z2903⟩⟩,⟨⟨(R u74 Z592 74),Z4155,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u30 Z1501 30),(R Z5092 u36 36),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2425,Z6256,Z2425,Z2425⟩,⟨(R u57 Z3110 57),Z7359,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z787,Z4524,Z787,Z787⟩,⟨(R Z1658 u94 94),Z5372,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2581,Z6728,Z2581,Z2581⟩,⟨(R Z3290 u56 56),(R Z7661 u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u82 Z1026 82),(R Z4756 u8 8),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1938 101),(R Z5703 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2722 u21 21),Z6930,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3575,Z7845,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1111,(R Z4797 u8 8),Z1111,Z1111⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5758 u36 36),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2781,Z6995,Z2781,Z2781⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3891,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z4917 u56 56),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2325,(R Z6070 u104 104),Z2325,Z2325⟩,⟨(R u121 Z2943 121),(R (R Z7136 u7 7) u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4288,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u30 Z1521 30),Z5139,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u44 Z2447 44),Z6486,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3192,Z7431,Z3192,Z3192⟩⟩,⟨⟨Z817,Z4596,Z817,Z817⟩,⟨Z1765,(R Z5460 u56 56),Z1765,Z1765⟩,⟨Z2632,Z6791,Z2632,Z2632⟩,⟨Z3310,(R Z7747 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3743,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1175 85),(R (R Z4839 u8 8) u36 36),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u74 Z2150 74),(R Z5787 u36 36),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2806,(R Z7015 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u74 Z498 74),(R Z4021 u8 8),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1392 91),Z5021,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2367,(R (R Z6110 u7 7) u71 71),Z2367,Z2367⟩,⟨(R u121 Z2975 121),(R (R Z7160 u7 7) u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4356 u56 56),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1590 91),Z5176,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6580,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3236,(R Z7462 u104 104),Z3236,Z3236⟩⟩,⟨⟨(R u82 Z927 82),Z4668,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1854,Z5508,Z1854,Z1854⟩,⟨Z2676,(R Z6862 u104 104),Z2676,Z2676⟩,⟨Z3372,Z7783,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z176,Z3792,Z176,Z176⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4861 u8 8) u36 36),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2220 u108 108),Z5850,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2856,(R (R Z7062 u7 7) u71 71),Z2856,Z2856⟩⟩,⟨⟨(R u91 Z554 91),(R Z4084 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),Z5072,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2389,(R (R Z6150 u7 7) u71 71),Z2389,Z2389⟩,⟨(R u44 Z3066 44),Z7303,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z760,Z4460,Z760,Z760⟩,⟨Z1640,Z5221,Z1640,Z1640⟩,⟨(R Z2565 u18 18),Z6698,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3267,(R Z7644 u104 104),Z3267,Z3267⟩⟩,⟨⟨Z989,Z4732,Z989,Z989⟩,⟨(R u101 Z1890 101),Z5644,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2692,(R (R Z6898 u7 7) u71 71),Z2692,Z2692⟩,⟨Z3515,(R Z7810 u104 104),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3854,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1245,(R Z4886 u8 8),Z1245,Z1245⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z5998 u104 104),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R Z2911 u104 104),(R (R Z7108 u7 7) u71 71),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u74 Z603 74),Z4164,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u30 Z1505 30),Z5099,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2431,Z6272,Z2431,Z2431⟩,⟨(R u121 Z3136 121),Z7364,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4540 u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5379 u36 36),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u82 Z2585 82),(R (R Z6736 u7 7) u71 71),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3294,(R Z7665 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u82 Z1030 82),(R Z4760 u8 8),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R Z1957 u104 104),(R Z5714 u36 36),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6938 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1125 85),(R (R Z4803 u8 8) u36 36),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2100 121),(R Z5765 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2792,Z6999,Z2792,Z2792⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z3983 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1379 91),Z4979,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2341,Z6084,Z2341,Z2341⟩,⟨(R u57 Z2947 57),(R (R Z7141 u7 7) u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z675,Z4304,Z675,Z675⟩,⟨Z1553,(R Z5150 u36 36),Z1553,Z1553⟩,⟨Z2451,(R Z6540 u104 104),Z2451,Z2451⟩,⟨Z3201,Z7447,Z3201,Z3201⟩⟩,⟨⟨Z821,Z4616,Z821,Z821⟩,⟨(R Z1789 u36 36),(R Z5466 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2644,Z6826,Z2644,Z2644⟩,⟨Z3314,Z7761,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3750,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1183,(R Z4846 u8 8),Z1183,Z1183⟩,⟨(R u74 Z2162 74),(R Z5798 u56 56),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R Z2829 u56 56),Z7026,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z4032 u8 8),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u27 Z1397 27),(R Z5032 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2371,(R (R Z6129 u7 7) u71 71),Z2371,Z2371⟩,⟨(R u121 Z2979 121),(R (R Z7164 u7 7) u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z712,Z4380,Z712,Z712⟩,⟨(R u91 Z1597 91),Z5181,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2511,(R Z6614 u104 104),Z2511,Z2511⟩,⟨Z3246,Z7474,Z3246,Z3246⟩⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z4684,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨(R Z1867 u104 104),Z5591,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2680,Z6877,Z2680,Z2680⟩,⟨Z3378,Z7787,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z186,Z3811,Z186,Z186⟩,⟨Z1233,(R (R Z4865 u8 8) u36 36),Z1233,Z1233⟩,⟨(R u44 Z2226 44),(R Z5857 u56 56),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2887,(R (R Z7066 u7 7) u71 71),Z2887,Z2887⟩⟩,⟨⟨Z560,Z4104,Z560,Z560⟩,⟨(R u91 Z1429 91),Z5082,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2403,(R (R Z6157 u7 7) u71 71),Z2403,Z2403⟩,⟨Z3089,(R Z7335 u104 104),Z3089,Z3089⟩⟩,⟨⟨Z773,(R Z4476 u36 36),Z773,Z773⟩,⟨Z1650,(R Z5294 u56 56),Z1650,Z1650⟩,⟨Z2570,Z6715,Z2570,Z2570⟩,⟨Z3274,Z7649,Z3274,Z3274⟩⟩,⟨⟨(R Z1011 u18 18),(R Z4744 u8 8),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u101 Z1895 101),Z5661,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2696,Z6920,Z2696,Z2696⟩,⟨Z3546,(R Z7816 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3862,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1249,(R (R Z4894 u8 8) u56 56),Z1249,Z1249⟩,⟨(R u37 Z2291 37),Z6012,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2930 121),(R (R Z7113 u7 7) u71 71),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z618,Z4180,Z618,Z618⟩,⟨(R u30 Z1509 30),Z5116,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2435,Z6328,Z2435,Z2435⟩,⟨(R u121 Z3143 121),(R Z7374 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4556 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5408 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2594,(R (R Z6742 u7 7) u71 71),Z2594,Z2594⟩,⟨Z3298,(R Z7733 u104 104),Z3298,Z3298⟩⟩,⟨⟨Z1040,(R Z4765 u8 8),Z1040,Z1040⟩,⟨(R u37 Z1961 37),(R Z5734 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6943,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3689,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1133 82),(R (R Z4816 u8 8) u36 36),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2112,(R Z5773 u36 36),Z2112,Z2112⟩,⟨Z2797,Z7004,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z450 65),(R Z4000 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1383 91),Z4995,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2350 u38 38),Z6092,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2951 57),(R (R (R Z7146 u7 7) u71 71) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u30 Z685 30),Z4324,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u27 Z1565 27),(R Z5154 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2455,Z6556,Z2455,Z2455⟩,⟨(R Z3208 u94 94),Z7451,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z825,Z4640,Z825,Z825⟩,⟨Z1811,Z5481,Z1811,Z1811⟩,⟨Z2649,(R Z6848 u104 104),Z2649,Z2649⟩,⟨Z3326,Z7767,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3767,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1201,(R Z4851 u8 8),Z1201,Z1201⟩,⟨(R u44 Z2172 44),Z5817,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2839,Z7032,Z2839,Z2839⟩⟩,⟨⟨Z512,(R Z4040 u8 8),Z512,Z512⟩,⟨(R u27 Z1401 27),Z5040,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2376,(R (R Z6134 u7 7) u71 71),Z2376,Z2376⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7168 u7 7) u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z728,Z4412,Z728,Z728⟩,⟨(R u30 Z1608 30),Z5185,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2541,(R Z6628 u104 104),Z2541,Z2541⟩,⟨Z3257,Z7478,Z3257,Z3257⟩⟩,⟨⟨(R u27 Z954 27),Z4700,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1878 37),Z5601,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2684,(R (R Z6886 u7 7) u71 71),Z2684,Z2684⟩,⟨Z3463,Z7793,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3817,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1237,(R Z4874 u8 8),Z1237,Z1237⟩,⟨(R u44 Z2233 44),(R Z5871 u56 56),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2894,(R (R Z7073 u7 7) u71 71),Z2894,Z2894⟩⟩,⟨⟨Z582,Z4140,Z582,Z582⟩,⟨(R Z1473 u21 21),Z5086,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2414,(R (R Z6162 u7 7) u71 71),Z2414,Z2414⟩,⟨(R Z3101 u108 108),Z7353,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z777,Z4508,Z777,Z777⟩,⟨(R Z1654 u94 94),Z5347,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u82 Z2577 82),(R Z6723 u104 104),(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3283,Z7655,Z3283,Z3283⟩⟩,⟨⟨(R u82 Z1016 82),(R Z4751 u8 8),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1901 101),(R Z5689 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2700,Z6926,Z2700,Z2700⟩,⟨Z3564,Z7836,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3875,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4901 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),(R (R Z6032 u7 7) u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2934 121),(R (R Z7117 u7 7) u71 71),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z640,(R Z4216 u36 36),Z640,Z640⟩,⟨(R u30 Z1513 30),Z5127,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2439,Z6456,Z2439,Z2439⟩,⟨Z3158,Z7384,Z3158,Z3158⟩⟩,⟨⟨Z808,(R Z4572 u36 36),Z808,Z808⟩,⟨(R (R Z1735 u36 36) u38 38),Z5431,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2615,(R (R Z6746 u7 7) u71 71),Z2615,Z2615⟩,⟨Z3302,Z7738,Z3302,Z3302⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z4777 u8 8),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u101 Z1995 101),(R Z5747 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2760,Z6973,Z2760,Z2760⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,(R (R Z4789 u8 8) u36 36),Z1095,Z1095⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5752,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6980,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3886,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4910,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2317 101),Z6056,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2940 121),(R (R Z7133 u7 7) u71 71),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4272,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u30 Z1518 30),(R Z5134 u56 56),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2444,Z6472,Z2444,Z2444⟩,⟨(R u30 Z3178 30),(R Z7426 u104 104),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z813,(R Z4584 u36 36),Z813,Z813⟩,⟨(R Z1761 u66 66),Z5452,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2626,(R Z6785 u104 104),Z2626,Z2626⟩,⟨Z3307,(R Z7744 u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1155,(R (R Z4834 u8 8) u56 56),Z1155,Z1155⟩,⟨(R u44 Z2129 44),(R Z5780 u36 36),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2803,(R Z7010 u104 104),Z2803,Z2803⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4012 u8 8) u36 36),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1389 91),(R Z5014 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2358,(R (R Z6105 u7 7) u71 71),Z2358,Z2358⟩,⟨(R u57 Z2956 57),(R (R (R Z7151 u7 7) u71 71) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z699,Z4344,Z699,Z699⟩,⟨(R u91 Z1584 91),Z5171,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6568,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3233,Z7458,Z3233,Z3233⟩⟩,⟨⟨(R u82 Z920 82),(R Z4659 u56 56),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1817,Z5493,Z1817,Z1817⟩,⟨(R (R Z2670 u36 36) u56 56),Z6855,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3353,(R Z7774 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z173,Z3784,Z173,Z173⟩,⟨(R Z1222 u8 8),(R Z4858 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2214,(R Z5847 u56 56),Z2214,Z2214⟩,⟨Z2853,(R (R Z7058 u7 7) u71 71),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z546 91),Z4060,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1422 91),Z5067,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2381,(R (R (R Z6140 u7 7) u71 71) u104 104),Z2381,Z2381⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7297,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z753,Z4444,Z753,Z753⟩,⟨(R u30 Z1622 30),Z5214,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2558,Z6676,Z2558,Z2558⟩,⟨Z3263,Z7486,Z3263,Z3263⟩⟩,⟨⟨(R u91 Z980 91),(R Z4720 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),(R Z5628 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2689,(R (R Z6895 u7 7) u71 71),Z2689,Z2689⟩,⟨Z3509,(R Z7805 u104 104),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z247,Z3835,Z247,Z247⟩,⟨Z1242,(R Z4883 u8 8),Z1242,Z1242⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z5960 u7 7) u71 71),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R Z2908 u104 104),(R (R Z7079 u7 7) u71 71),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u74 Z593 74),Z4156,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u30 Z1502 30),Z5093,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2427,Z6258,Z2427,Z2427⟩,⟨(R u57 Z3112 57),Z7360,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z789,Z4528,Z789,Z789⟩,⟨Z1659,(R Z5376 u36 36),Z1659,Z1659⟩,⟨(R u82 Z2582 82),Z6730,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3291,(R Z7662 u104 104),Z3291,Z3291⟩⟩,⟨⟨(R u82 Z1027 82),(R Z4757 u8 8),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1939 101),Z5705,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2729 101),Z6931,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3577,Z7846,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3644,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u30 Z1115 30),(R Z4800 u8 8),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5760 u36 36),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2788,Z6996,Z2788,Z2788⟩⟩,⟨⟨(R Z405 u104 104),(R Z3958 u56 56),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z4918,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2329,(R Z6072 u104 104),Z2329,Z2329⟩,⟨(R u121 Z2944 121),(R (R (R Z7137 u7 7) u71 71) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z671,Z4292,Z671,Z671⟩,⟨(R u30 Z1522 30),Z5140,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u44 Z2448 44),Z6534,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3195,Z7432,Z3195,Z3195⟩⟩,⟨⟨Z818,Z4604,Z818,Z818⟩,⟨(R Z1786 u36 36),Z5461,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2639,Z6792,Z2639,Z2639⟩,⟨Z3311,Z7755,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1176 85),(R Z4840 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u74 Z2152 74),Z5789,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2817,Z7022,Z2817,Z2817⟩⟩,⟨⟨(R u74 Z501 74),(R Z4023 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1393 91),Z5022,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2368,(R (R Z6112 u7 7) u71 71),Z2368,Z2368⟩,⟨(R u121 Z2976 121),(R (R Z7161 u7 7) u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z706,Z4360,Z706,Z706⟩,⟨(R u91 Z1591 91),Z5177,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6584,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3239,(R Z7463 u104 104),Z3239,Z3239⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4672,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1860,Z5516,Z1860,Z1860⟩,⟨Z2677,Z6869,Z2677,Z2677⟩,⟨Z3373,Z7784,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z177,Z3799,Z177,Z177⟩,⟨Z1229,(R (R Z4862 u8 8) u36 36),Z1229,Z1229⟩,⟨(R Z2221 u108 108),Z5851,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2857,(R (R Z7063 u7 7) u71 71),Z2857,Z2857⟩⟩,⟨⟨(R u91 Z555 91),Z4088,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1426 91),Z5073,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2392,(R (R Z6152 u7 7) u71 71),Z2392,Z2392⟩,⟨(R u44 Z3069 44),Z7304,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z763,Z4464,Z763,Z763⟩,⟨Z1641,Z5242,Z1641,Z1641⟩,⟨(R Z2566 u18 18),Z6710,(R Z2566 u18 18),(R Z2566 u18 18)⟩,⟨Z3268,Z7646,Z3268,Z3268⟩⟩,⟨⟨Z995,(R Z4733 u8 8),Z995,Z995⟩,⟨(R u101 Z1891 101),(R Z5648 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2693,(R (R Z6899 u7 7) u71 71),Z2693,Z2693⟩,⟨Z3538,(R Z7811 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3858,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1246,(R Z4887 u8 8),Z1246,Z1246⟩,⟨Z2276,(R Z6000 u104 104),Z2276,Z2276⟩,⟨(R u57 Z2916 57),(R (R Z7109 u7 7) u71 71),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4172,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u30 Z1506 30),Z5100,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2432,Z6274,Z2432,Z2432⟩,⟨(R u121 Z3137 121),Z7365,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4544,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5399 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u82 Z2586 82),(R (R Z6738 u7 7) u71 71),(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3295,Z7673,Z3295,Z3295⟩⟩,⟨⟨(R u82 Z1031 82),(R Z4761 u8 8),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1958,(R Z5715 u36 36),Z1958,Z1958⟩,⟨(R u101 Z2738 101),Z6940,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R u82 Z1127 82) 85),(R Z4806 u8 8),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u121 Z2102 121),(R (R Z5770 u36 36) u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2794,Z7000,Z2794,Z2794⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z3988 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1380 91),Z4984,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2342,Z6088,Z2342,Z2342⟩,⟨(R u57 Z2948 57),(R (R Z7142 u7 7) u71 71),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u30 Z679 30),Z4308,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1554 27),(R Z5151 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2452 44),Z6548,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3205,Z7448,Z3205,Z3205⟩⟩,⟨⟨Z822,Z4624,Z822,Z822⟩,⟨Z1799,(R (R Z5469 u36 36) u56 56),Z1799,Z1799⟩,⟨Z2645,Z6842,Z2645,Z2645⟩,⟨Z3315,Z7763,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3752,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1187 85),(R Z4847 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u74 Z2163 74),Z5799,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R Z2830 u56 56),Z7028,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R (R Z4033 u8 8) u56 56),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u27 Z1398 27),Z5033,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2372,(R (R Z6130 u7 7) u71 71),Z2372,Z2372⟩,⟨(R u121 Z2980 121),(R (R Z7165 u7 7) u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4384 u36 36),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1598 91),Z5182,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2516 121),(R Z6616 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3247,Z7475,Z3247,Z3247⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4688,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R Z1868 u108 108),(R Z5594 u56 56),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2681,Z6882,Z2681,Z2681⟩,⟨Z3380,Z7788,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z187,Z3813,Z187,Z187⟩,⟨Z1234,(R (R Z4866 u8 8) u36 36),Z1234,Z1234⟩,⟨(R u44 Z2227 44),(R Z5863 u56 56),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2889,(R (R Z7067 u7 7) u71 71),Z2889,Z2889⟩⟩,⟨⟨Z565,(R Z4108 u56 56),Z565,Z565⟩,⟨(R u91 Z1430 91),Z5083,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2404,(R (R Z6158 u7 7) u71 71),Z2404,Z2404⟩,⟨Z3096,Z7337,Z3096,Z3096⟩⟩,⟨⟨(R Z774 u71 71),Z4496,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1651,(R Z5309 u56 56),Z1651,Z1651⟩,⟨(R u82 Z2571 82),Z6716,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3276,Z7650,Z3276,Z3276⟩⟩,⟨⟨(R Z1013 u18 18),(R (R Z4747 u8 8) u56 56),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u101 Z1896 101),(R Z5665 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2697,Z6922,Z2697,Z2697⟩,⟨Z3550,(R Z7817 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3864,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1250,(R (R Z4898 u8 8) u56 56),Z1250,Z1250⟩,⟨(R u37 Z2294 37),(R (R Z6029 u7 7) u71 71),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2931 121),(R (R Z7114 u7 7) u71 71),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z621,Z4184,Z621,Z621⟩,⟨(R u30 Z1510 30),(R Z5117 u36 36),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u44 Z2436 44),Z6332,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u121 Z3144 121),(R Z7375 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4560 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1712,(R Z5412 u56 56),Z1712,Z1712⟩,⟨Z2597,(R (R Z6743 u7 7) u71 71),Z2597,Z2597⟩,⟨Z3299,Z7735,Z3299,Z3299⟩⟩,⟨⟨(R u85 Z1070 85),(R Z4766 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1969 37),Z5735,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6944,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3690,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1134 82),(R (R Z4822 u8 8) u56 56),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z2117,(R Z5774 u36 36),Z2117,Z2117⟩,⟨Z2798,Z7005,Z2798,Z2798⟩⟩,⟨⟨(R u74 Z486 74),(R Z4004 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1384 91),Z4997,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2351 u38 38),Z6094,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z2952 57),(R (R (R Z7147 u7 7) u71 71) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z686,Z4328,Z686,Z686⟩,⟨(R u27 Z1570 27),(R Z5155 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2464,Z6560,Z2464,Z2464⟩,⟨(R Z3209 u94 94),Z7452,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z826,Z4644,Z826,Z826⟩,⟨Z1812,(R Z5484 u56 56),Z1812,Z1812⟩,⟨Z2651,Z6850,Z2651,Z2651⟩,⟨Z3339,(R Z7770 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3775,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1202,(R Z4852 u8 8),Z1202,Z1202⟩,⟨(R u44 Z2175 44),(R Z5819 u56 56),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2840,Z7033,Z2840,Z2840⟩⟩,⟨⟨(R u27 Z518 27),(R Z4044 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1402 27),(R Z5051 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2377,(R (R Z6136 u7 7) u71 71),Z2377,Z2377⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7169 u7 7) u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z737,Z4416,Z737,Z737⟩,⟨(R u30 Z1617 30),(R Z5187 u56 56),(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨Z2542,Z6656,Z2542,Z2542⟩,⟨Z3258,Z7481,Z3258,Z3258⟩⟩,⟨⟨(R u91 Z967 91),Z4704,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1879 37),(R Z5604 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2685,(R (R Z6889 u7 7) u71 71),Z2685,Z2685⟩,⟨Z3470,Z7794,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3823,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1238,(R Z4875 u8 8),Z1238,Z1238⟩,⟨(R u44 Z2235 44),Z5953,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2896,(R (R (R Z7074 u7 7) u71 71) u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u44 Z583 44),Z4144,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u85 Z1487 85),Z5089,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2415,(R (R Z6164 u7 7) u71 71),Z2415,Z2415⟩,⟨(R Z3102 u108 108),(R Z7354 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z778,Z4512,Z778,Z778⟩,⟨(R Z1655 u94 94),Z5361,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2578,Z6725,Z2578,Z2578⟩,⟨(R Z3285 u56 56),Z7656,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u82 Z1018 82),(R Z4752 u8 8),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5691,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u37 Z2703 37),Z6927,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3568,Z7837,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z390,Z3880,Z390,Z390⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4902 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2310 101),Z6038,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2935 121),(R (R Z7128 u7 7) u71 71),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z642,Z4224,Z642,Z642⟩,⟨(R u30 Z1514 30),(R Z5128 u36 36),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u44 Z2440 44),Z6458,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u30 Z3167 30),Z7385,(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨Z809,(R (R Z4573 u36 36) u56 56),Z809,Z809⟩,⟨Z1750,Z5432,Z1750,Z1750⟩,⟨Z2616,(R (R Z6747 u7 7) u71 71),Z2616,Z2616⟩,⟨Z3303,Z7739,Z3303,Z3303⟩⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R (R Z4780 u8 8) u56 56),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u101 Z1996 101),(R Z5748 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2762,(R Z6974 u104 104),Z2762,Z2762⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3639,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u30 Z1109 30),(R Z4792 u8 8),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5754 u36 36),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2778 u38 38),Z6992,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3888,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1307,Z4913,Z1307,Z1307⟩,⟨(R u101 Z2320 101),Z6062,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2941 121),(R (R Z7134 u7 7) u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4276 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u30 Z1519 30),Z5135,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2445,Z6480,Z2445,Z2445⟩,⟨Z3186,Z7428,Z3186,Z3186⟩⟩,⟨⟨Z814,(R Z4588 u36 36),Z814,Z814⟩,⟨(R Z1762 u66 66),(R Z5454 u36 36),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2627,Z6787,Z2627,Z2627⟩,⟨Z3308,(R Z7745 u104 104),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3727,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1157,(R Z4836 u8 8),Z1157,Z1157⟩,⟨Z2134,(R (R Z5783 u36 36) u56 56),Z2134,Z2134⟩,⟨Z2804,(R Z7012 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u74 Z495 74),(R Z4016 u8 8),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1390 91),(R Z5018 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2361,(R (R Z6106 u7 7) u71 71),Z2361,Z2361⟩,⟨(R u121 Z2973 121),(R (R Z7158 u7 7) u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z701,Z4348,Z701,Z701⟩,⟨(R u91 Z1585 91),(R Z5174 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6570 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3234,Z7459,Z3234,Z3234⟩⟩,⟨⟨(R u82 Z922 82),(R Z4660 u56 56),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1847,Z5506,Z1847,Z1847⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z6857 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3357,(R Z7775 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z174,Z3786,Z174,Z174⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4859 u8 8) u36 36),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2217 u108 108),(R Z5848 u56 56),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2854,(R (R Z7059 u7 7) u71 71),Z2854,Z2854⟩⟩,⟨⟨(R u91 Z548 91),Z4064,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),(R Z5069 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2382,(R (R Z6146 u7 7) u71 71),Z2382,Z2382⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7299 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z754,Z4452,Z754,Z754⟩,⟨Z1626,Z5215,Z1626,Z1626⟩,⟨(R Z2563 u18 18),Z6688,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3264,Z7487,Z3264,Z3264⟩⟩,⟨⟨(R u91 Z982 91),Z4724,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5634 u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2690,(R (R Z6896 u7 7) u71 71),Z2690,Z2690⟩,⟨Z3510,(R Z7807 u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3837,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1243,(R Z4884 u8 8),Z1243,Z1243⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5972,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R Z2909 u104 104),(R (R Z7080 u7 7) u71 71),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z596,Z4160,Z596,Z596⟩,⟨(R u30 Z1503 30),Z5094,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2429,Z6260,Z2429,Z2429⟩,⟨(R u57 Z3117 57),Z7361,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z793,Z4532,Z793,Z793⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5377 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u82 Z2583 82),(R (R Z6732 u7 7) u71 71),(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3292,(R Z7663 u104 104),Z3292,Z3292⟩⟩,⟨⟨(R u82 Z1028 82),(R (R Z4758 u8 8) u36 36),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 Z1940 101),(R Z5710 u36 36),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 Z2732 101),Z6934,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z4801 u8 8),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u57 Z2067 57),(R Z5761 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2790,Z6997,Z2790,Z2790⟩⟩,⟨⟨Z406,(R Z3976 u8 8),Z406,Z406⟩,⟨(R u27 Z1377 27),Z4959,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2335,Z6078,Z2335,Z2335⟩,⟨(R u121 Z2945 121),(R (R Z7139 u7 7) u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z673,Z4296,Z673,Z673⟩,⟨(R u30 Z1524 30),(R Z5144 u56 56),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2449,Z6536,Z2449,Z2449⟩,⟨Z3196,Z7444,Z3196,Z3196⟩⟩,⟨⟨Z819,(R Z4608 u56 56),Z819,Z819⟩,⟨(R Z1787 u36 36),Z5462,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2641,Z6819,Z2641,Z2641⟩,⟨Z3312,Z7756,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3747,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1178 85),(R Z4842 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2160,(R Z5792 u56 56),Z2160,Z2160⟩,⟨Z2824,Z7023,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z504 74),(R Z4024 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1394,Z5026,Z1394,Z1394⟩,⟨Z2369,(R (R Z6122 u7 7) u71 71),Z2369,Z2369⟩,⟨(R u121 Z2977 121),(R (R Z7162 u7 7) u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4364,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1592 91),Z5178,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2490 57),Z6598,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3240,(R Z7466 u104 104),Z3240,Z3240⟩⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z4676,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5568 u56 56),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2678,Z6871,Z2678,Z2678⟩,⟨Z3375,Z7785,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z184,Z3805,Z184,Z184⟩,⟨Z1230,(R (R Z4863 u8 8) u36 36),Z1230,Z1230⟩,⟨Z2222,Z5852,Z2222,Z2222⟩,⟨Z2858,(R (R Z7064 u7 7) u71 71),Z2858,Z2858⟩⟩,⟨⟨(R u91 Z557 91),Z4092,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),Z5076,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2394,(R (R Z6154 u7 7) u71 71),Z2394,Z2394⟩,⟨(R u44 Z3072 44),Z7333,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z771 u71 71),Z4468,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1642,(R (R Z5273 u36 36) u56 56),Z1642,Z1642⟩,⟨(R Z2567 u18 18),Z6712,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3270,Z7647,Z3270,Z3270⟩⟩,⟨⟨Z1006,(R Z4740 u8 8),Z1006,Z1006⟩,⟨(R u101 Z1892 101),Z5650,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2694,(R (R Z6900 u7 7) u71 71),Z2694,Z2694⟩,⟨Z3539,(R Z7813 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z287,Z3859,Z287,Z287⟩,⟨Z1247,(R Z4888 u8 8),Z1247,Z1247⟩,⟨(R u37 Z2278 37),Z6008,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2923 57),(R (R (R Z7110 u7 7) u71 71) u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z608,(R Z4176 u56 56),Z608,Z608⟩,⟨(R u30 Z1507 30),(R Z5111 u56 56),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2433,Z6280,Z2433,Z2433⟩,⟨(R u121 Z3138 121),(R Z7371 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z800,Z4548,Z800,Z800⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5401,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u82 Z2587 82),(R (R Z6739 u7 7) u71 71),(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3296,Z7674,Z3296,Z3296⟩⟩,⟨⟨Z1034,(R Z4762 u8 8),Z1034,Z1034⟩,⟨(R u37 Z1959 37),(R Z5716 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2740 101),Z6941,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u82 Z1128 82) 85),(R (R Z4809 u8 8) u56 56),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u121 Z2106 121),(R Z5771 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2795,(R Z7001 u104 104),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z443 65),(R Z3992 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1381 91),Z4986,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2345,Z6089,Z2345,Z2345⟩,⟨(R u57 Z2949 57),(R (R Z7143 u7 7) u71 71),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z680,Z4312,Z680,Z680⟩,⟨(R u27 Z1558 27),(R Z5152 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2453 44),Z6552,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R Z3206 u94 94),Z7449,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z823,Z4632,Z823,Z823⟩,⟨Z1800,(R Z5471 u36 36),Z1800,Z1800⟩,⟨Z2646,Z6843,Z2646,Z2646⟩,⟨Z3316,Z7764,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3754,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u85 Z1189 85),(R (R Z4849 u8 8) u36 36),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2164 u108 108),(R Z5807 u56 56),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2834,Z7029,Z2834,Z2834⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R (R Z4035 u8 8) u56 56),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u27 Z1399 27),(R Z5038 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2374,(R (R Z6131 u7 7) u71 71),Z2374,Z2374⟩,⟨(R u121 Z2981 121),(R (R Z7166 u7 7) u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z721 u94 94),Z4404,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1603,(R Z5183 u56 56),Z1603,Z1603⟩,⟨(R u121 Z2519 121),(R Z6622 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3251,Z7476,Z3251,Z3251⟩⟩,⟨⟨(R u27 Z941 27),Z4692,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5595,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2682,Z6883,Z2682,Z2682⟩,⟨Z3441,Z7789,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3814,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1235,(R (R Z4867 u8 8) u36 36),Z1235,Z1235⟩,⟨(R u44 Z2229 44),(R Z5869 u56 56),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2890,(R (R Z7070 u7 7) u71 71),Z2890,Z2890⟩⟩,⟨⟨(R u44 Z572 44),Z4112,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1447,(R Z5084 u56 56),Z1447,Z1447⟩,⟨Z2411,(R (R Z6159 u7 7) u71 71),Z2411,Z2411⟩,⟨(R Z3099 u108 108),Z7338,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z775 u71 71),(R Z4500 u56 56),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1652,(R Z5323 u56 56),Z1652,Z1652⟩,⟨Z2573,Z6721,Z2573,Z2573⟩,⟨Z3277,(R Z7652 u104 104),Z3277,Z3277⟩⟩,⟨⟨Z1014,(R Z4748 u8 8),Z1014,Z1014⟩,⟨(R u101 Z1898 101),(R (R Z5668 u36 36) u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2698,Z6923,Z2698,Z2698⟩,⟨Z3551,Z7834,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3866,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1252,(R (R Z4899 u8 8) u56 56),Z1252,Z1252⟩,⟨(R u37 Z2296 37),(R (R Z6030 u7 7) u71 71),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2932 121),(R (R Z7115 u7 7) u71 71),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z634,Z4188,Z634,Z634⟩,⟨(R u30 Z1511 30),Z5122,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2437,Z6336,Z2437,Z2437⟩,⟨(R u121 Z3150 121),(R Z7376 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z805,(R Z4564 u36 36),Z805,Z805⟩,⟨(R (R Z1733 u36 36) u38 38),Z5415,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2600,(R (R Z6744 u7 7) u71 71),Z2600,Z2600⟩,⟨Z3300,Z7736,Z3300,Z3300⟩⟩,⟨⟨(R u85 Z1077 85),(R Z4775 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1970 37),Z5736,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2753,Z6945,Z2753,Z2753⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3691,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1137,(R Z4826 u8 8),Z1137,Z1137⟩,⟨(R u44 Z2118 44),(R (R Z5775 u36 36) u56 56),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2800,Z7006,Z2800,Z2800⟩⟩,⟨⟨(R u74 Z488 74),(R Z4008 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1385 91),Z5000,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2353 u38 38),Z6096,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z2953 57),(R (R (R Z7148 u7 7) u71 71) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u30 Z687 30),(R Z4332 u36 36),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u27 Z1571 27),(R Z5156 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2465,Z6562,Z2465,Z2465⟩,⟨(R Z3210 u94 94),(R Z7453 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z827,Z4652,Z827,Z827⟩,⟨Z1813,Z5487,Z1813,Z1813⟩,⟨Z2656,Z6851,Z2656,Z2656⟩,⟨Z3341,(R Z7771 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3776,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1203,(R (R Z4855 u8 8) u56 56),Z1203,Z1203⟩,⟨Z2207,Z5820,Z2207,Z2207⟩,⟨Z2841,Z7035,Z2841,Z2841⟩⟩,⟨⟨(R u27 Z531 27),(R Z4048 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1403 27),(R Z5052 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2378,(R (R (R Z6137 u7 7) u71 71) u104 104),Z2378,Z2378⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7170 u7 7) u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z747,Z4424,Z747,Z747⟩,⟨(R u30 Z1618 30),(R Z5188 u56 56),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨Z2547,Z6660,Z2547,Z2547⟩,⟨Z3259,Z7482,Z3259,Z3259⟩⟩,⟨⟨(R u91 Z970 91),Z4708,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1880 37),Z5606,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2686,(R (R Z6891 u7 7) u71 71),Z2686,Z2686⟩,⟨Z3472,Z7795,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3824,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1239,(R Z4876 u8 8),Z1239,Z1239⟩,⟨(R u44 Z2236 44),Z5954,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2898,(R (R Z7076 u7 7) u71 71),Z2898,Z2898⟩⟩,⟨⟨(R u44 Z584 44),Z4148,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u85 Z1493 85),Z5090,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2418,(R (R Z6166 u7 7) u71 71),Z2418,Z2418⟩,⟨(R Z3103 u108 108),Z7356,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z783,(R Z4516 u36 36),Z783,Z783⟩,⟨(R Z1656 u94 94),Z5366,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2579,Z6726,Z2579,Z2579⟩,⟨(R Z3288 u56 56),Z7657,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u82 Z1019 82),(R Z4753 u8 8),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1936 101),Z5699,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u37 Z2708 37),Z6928,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3572,Z7839,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z391,Z3881,Z391,Z391⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4903 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2311 101),Z6040,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2936 121),(R (R (R Z7129 u7 7) u71 71) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z643,Z4228,Z643,Z643⟩,⟨(R u30 Z1515 30),Z5131,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u44 Z2441 44),Z6460,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3172,Z7387,Z3172,Z3172⟩⟩,⟨⟨Z810,(R (R Z4575 u36 36) u56 56),Z810,Z810⟩,⟨Z1752,Z5436,Z1752,Z1752⟩,⟨Z2618,Z6773,Z2618,Z2618⟩,⟨Z3304,Z7740,Z3304,Z3304⟩⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z4781 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1998 101),(R Z5749 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2771,Z6976,Z2771,Z2771⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40067 ok40067)
