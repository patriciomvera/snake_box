import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s35750 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 9445615774628938547260) (lf 57349)) (node (lf 102266259734690) (lf 16643981424) (lf 102266259734690) (lf 102266259734690)) (node (lf 811075) (lf 792721498770374688) (lf 811075) (lf 811075)) (node (lf 1135037413930598572) (lf 8191237152325639897102) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9961448981879698046982) (lf 3375485) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 62126769446959) (lf 8412471988117571960860) (lf 62126769446959) (lf 62126769446959)) (node (lf 134155184283858) (lf 1112510067527876678) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389566549) (lf 122058407919676) (lf 8389566549) (lf 8389566549))) (node (node (lf 51131384602653) (lf 878300894926897196) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120639541) (lf 9298113881832055013440) (lf 8120639541) (lf 8120639541)) (node (lf 14967038111) (lf 6051225687487578062860) (lf 14967038111) (lf 14967038111)) (node (lf 139105067180253) (lf 8560181047596826542106) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10699552943005363372067) (lf 105563317338136) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115557073053) (lf 738668407637180430) (lf 106115557073053) (lf 106115557073053)) (node (lf 131407143526599) (lf 8707908114877520871436) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227913) (lf 9445804910420125663264) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3277149) (lf 8707854102468317904964) (lf 1335443)) (node (lf 11879686309) (lf 9297861658262689251352) (lf 11879686309) (lf 11879686309)) (node (lf 12027664488512300269574) (lf 1044923081459916832) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 110621361574202983892762670) (lf 9445777878926756741134) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5838725143) (lf 13087522846) (lf 5838725143) (lf 5838725143)) (node (lf 105564995961004) (lf 1035913683719208988) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120868889) (lf 1071977669606621276) (lf 8120868889) (lf 8120868889)) (node (lf 991351) (lf 130855172161606) (lf 991351) (lf 991351))) (node (node (lf 990895282651873420) (lf 107214464221236) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16711622809) (lf 1035945569556414550) (lf 16711622809) (lf 16711622809)) (node (lf 15772459235) (lf 8191075021639542636556) (lf 15772459235) (lf 15772459235)) (node (lf 9445872510601273245884) (lf 6936714450018637217824) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 99517413531813) (lf 138548935098396) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523358271) (lf 12013797408) (lf 8523358271) (lf 8523358271)) (node (lf 66527500738601) (lf 129751902421006) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162395) (lf 8191237164420267802660) (lf 3162395) (lf 3162395)))) (node (node (node (lf 122887) (lf 3424615) (lf 8560289158177139441734) (lf 122887)) (node (lf 103915460010125) (lf 783709905562746904) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794243) (lf 1112511164757819428) (lf 1794243) (lf 1794243)) (node (lf 62129722695729) (lf 96767761055776) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101165808427158) (lf 17047249022) (lf 101165808427158) (lf 101165808427158)) (node (lf 11363716797751741530148) (lf 954855487496159272) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14698569883) (lf 1153057309863182440) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284664) (lf 140753461313646) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 105014166282383) (lf 963886881576763476) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504365) (lf 135800423866400) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598382910851810972958756) (lf 8117360102938608271372) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70927023841401) (lf 7231970441589584003104) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 11745435815) (lf 102266124582956) (lf 11745435815) (lf 11745435815)) (node (lf 1581121) (lf 13289021510) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 6936696425724523053070) (lf 1925227) (lf 1925227)) (node (lf 3408169) (lf 8781695104366632828964) (lf 3408169) (lf 3408169)))) (node (node (node (lf 145138219417606) (lf 3441009) (lf 9445795936206219739228) (lf 145138219417606)) (node (lf 105015240155279) (lf 8486529178191163850776) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916691) (lf 891820490371940420) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 127554355527716) (lf 2023651) (lf 2023651))) (node (node (lf 120409073885339) (lf 107212853608476) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515671) (lf 7084387488397454164012) (lf 1515671) (lf 1515671)) (node (lf 16980353237) (lf 8707502790911056789516) (lf 16980353237) (lf 16980353237)) (node (lf 9372081034554964132026) (lf 8191147086930162090010) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 35736342732825) (lf 138546787516483) (lf 35736342732825) (lf 35736342732825)) (node (lf 95509714830349899919622172) (lf 990890333708189708) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9003074085041039229124) (lf 9445615748240659480588) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304358969537) (lf 8781541979780278698016) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 128104984289447) (lf 139650862661696) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115557105825) (lf 16577839214) (lf 106115557105825) (lf 106115557105825)) (node (lf 59930565189677) (lf 8781388847497343172622) (lf 59930565189677) (lf 59930565189677)) (node (lf 3359035) (lf 8707755012281399296048) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286727) (lf 3293511) (lf 8560280145480326545468) (lf 286727)) (node (lf 128655344124066) (lf 139654620758136) (lf 128655344124066) (lf 128655344124066)) (node (lf 1859779) (lf 882793492458659872) (lf 1859779) (lf 1859779)) (node (lf 69826572574823) (lf 8117459183229922230286) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 96217938911367) (lf 3539325) (lf 96217938911367) (lf 96217938911367)) (node (lf 11215908654132681343016) (lf 6862963500321660567580) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1761367) (lf 1062958370958917683) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 140750105870396) (lf 7852433461) (lf 7852433461))) (node (node (lf 103914654638235) (lf 1116999921515298860) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825541145) (lf 1116998268758130752) (lf 3825541145) (lf 3825541145)) (node (lf 1144036915530088606) (lf 7305604284502109274124) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224719037) (lf 8707854079378573721626) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1859747) (lf 126454038577176) (lf 1859747) (lf 1859747)) (node (lf 139100905971885) (lf 1112492471583473678) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076843046387410583718) (lf 9445795892225754628108) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178765) (lf 8117360116132747804708) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3211615) (lf 8707863109667572662340) (lf 1089541)) (node (lf 12684992677) (lf 711652311524687896) (lf 12684992677) (lf 12684992677)) (node (lf 127008023044231) (lf 1112518861070893088) (lf 127008023044231) (lf 127008023044231)) (node (lf 139654017663206) (lf 90170288537626) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14429659287) (lf 13087653934) (lf 14429659287) (lf 14429659287)) (node (lf 434227) (lf 6346436652957855711262) (lf 434227) (lf 434227)) (node (lf 6376104027) (lf 1062971565098647603) (lf 6376104027) (lf 6376104027)) (node (lf 2040055) (lf 129757136912476) (lf 2040055) (lf 2040055))) (node (node (lf 52229017165851) (lf 878307492936286266) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819341499) (lf 1035953266137808996) (lf 12819341499) (lf 12819341499)) (node (lf 1876069) (lf 9445453618654073847820) (lf 1876069) (lf 1876069)) (node (lf 70927023726655) (lf 8191093047033168429088) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 125906229502117) (lf 94569274638376) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 12013830180) (lf 8523341871) (lf 8523341871)) (node (lf 13282196222757368004648) (lf 6051225688587089690638) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440927) (lf 8117459195324550135844) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3178861) (lf 9445777909713082318918) (lf 1543626759)) (node (lf 8707709976289488437388) (lf 864774698855563288) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 1153057305299779620) (lf 6375989319) (lf 6375989319)) (node (lf 13577380161132323209264) (lf 120957017227296) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 101165808427158) (lf 963877532842246168) (lf 101165808427158) (lf 101165808427158)) (node (lf 134702859460773) (lf 9150548923247225389096) (lf 134702859460773) (lf 134702859460773)) (node (lf 51133398294557) (lf 1153057310131617900) (lf 51133398294557) (lf 51133398294557)) (node (lf 8523849851) (lf 8117288053041151606810) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606218076303) (lf 117660831318102) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860077) (lf 16577036300) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307497681093) (lf 8781442889593360089100) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023808577) (lf 8781496943784004911136) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15503581351) (lf 11543642156) (lf 15503581351) (lf 15503581351)) (node (lf 70922862567473) (lf 16577691740) (lf 70922862567473) (lf 70922862567473)) (node (lf 7449960547) (lf 8191075022739054264334) (lf 7449960547) (lf 7449960547)) (node (lf 3244337) (lf 7231970450385677025328) (lf 3244337) (lf 3244337)))) (node (node (node (lf 221195) (lf 3391859) (lf 8781713150650979549278) (lf 221195)) (node (lf 16040452263) (lf 9150620972045170425880) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 999906881429028932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 103365904662576) (lf 2056403) (lf 2056403))) (node (node (lf 981886983952629915) (lf 878300893987373086) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1466519) (lf 7896161321232462676012) (lf 1466519) (lf 1466519)) (node (lf 1135028616763703452) (lf 90169349013516) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889492573) (lf 7231970438291049119770) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1297071879269629976) (lf 1135043453861691459) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 106115557187757) (lf 999876091076919308) (lf 106115557187757) (lf 106115557187757)) (node (lf 9003074083391570215076) (lf 8707754992490189996044) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 17249050817) (lf 8707854082677108604960) (lf 17249050817) (lf 17249050817))) (node (node (lf 128105521225897) (lf 136353669906516) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197695665) (lf 792718200235491354) (lf 141300197695665) (lf 141300197695665)) (node (lf 68727060930605) (lf 8117360104038119899150) (lf 68727060930605) (lf 68727060930605)) (node (lf 3350935) (lf 8707854091473201627184) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 8781713131959281877052) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 6420169582758764707864) (lf 59926672416805) (lf 59926672416805)) (node (lf 1459221259480481796) (lf 891811143248035872) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 61030076833839) (lf 9445624756539425865742) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 95668115988614) (lf 3441023) (lf 95668115988614) (lf 95668115988614)) (node (lf 11216124835161333678120) (lf 8412526031313100505116) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 118211661586583) (lf 1112519963132674118) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114357) (lf 127556503011396) (lf 16712114357) (lf 16712114357))) (node (node (lf 121508719730843) (lf 878307492130979886) (lf 121508719730843) (lf 121508719730843)) (node (lf 12416622761) (lf 963886876006727764) (lf 12416622761) (lf 12416622761)) (node (lf 1826977) (lf 8781343810401557757964) (lf 1826977) (lf 1826977)) (node (lf 139104664527037) (lf 8707863086577828479002) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 55528357437477) (lf 139648178307096) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401697964) (lf 999877188910473230) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 62129454243941) (lf 90169483231246) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293453) (lf 7231970443788607258660) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3342687) (lf 9445777908613570691140) (lf 2483134469)) (node (lf 15906349229) (lf 8486258962213521129496) (lf 15906349229) (lf 15906349229)) (node (lf 1908933) (lf 792723697793630244) (lf 1908933) (lf 1908933)) (node (lf 1144045712696983726) (lf 108861986488346) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429708439) (lf 14228676692) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 1116979577060458526) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 1153043562411065438) (lf 6376087579) (lf 6376087579)) (node (lf 2039929) (lf 129757271130206) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915343) (lf 954870336271843392) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325083) (lf 1144039658134306916) (lf 12819325083) (lf 12819325083)) (node (lf 59930430971973) (lf 7305649320498383061004) (lf 59930430971973) (lf 59930430971973)) (node (lf 140204578824415) (lf 9445471644047699640352) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8412490009117514285188) (lf 117659019165736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575583) (lf 12013928496) (lf 12953575583) (lf 12953575583)) (node (lf 128108608659625) (lf 7305604285601620901902) (lf 128108608659625) (lf 128108608659625)) (node (lf 3277089) (lf 9445624768634053771300) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 8560289170271767347292) (lf 13355835527)) (node (lf 61026184060943) (lf 8412670144302153367576) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989263) (lf 1112497971423395888) (lf 6375989263) (lf 6375989263)) (node (lf 1007715) (lf 130852622024736) (lf 1007715) (lf 1007715))) (node (node (lf 50029859676187) (lf 878288799225069596) (lf 50029859676187) (lf 50029859676187)) (node (lf 1098979476296319140) (lf 9298185926231953539112) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1567303803656110108) (lf 5682236762817187397644) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 17114833147) (lf 7231862351899992031258) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843104918) (lf 1135032463510175844) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311925) (lf 806232303625043980) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307766132933) (lf 8707709956493916209164) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926889525313) (lf 8560172043696106668064) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 3288670245) (lf 105564793733166) (lf 3288670245) (lf 3288670245)) (node (lf 96716463925156082222497824) (lf 15570231400) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16846266603) (lf 6493992582353198022670) (lf 16846266603) (lf 16846266603)) (node (lf 3424565) (lf 8191237171017337569328) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1206988891270258698) (lf 3375481) (lf 9445804950002544263272) (lf 1206988891270258698)) (node (lf 131404458745999) (lf 9372062965723380514840) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132995625029) (lf 1044942873676283972) (lf 51132995625029) (lf 51132995625029)) (node (lf 1728691) (lf 122057602613296) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 878304193193394216) (lf 18143888236557) (lf 18143888236557)) (node (lf 1368215) (lf 1144008871808729132) (lf 1368215) (lf 1368215)) (node (lf 12913288357382577635406) (lf 108861046964236) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 68727329235005) (lf 8117450182627737239578) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12953329823) (lf 1144052852273938499) (lf 12953329823) (lf 12953329823)) (node (lf 103916399665309) (lf 1153019920293822476) (lf 103916399665309) (lf 103916399665309)) (node (lf 61029942616135) (lf 8560280119092047478796) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227907) (lf 8707863089876363362336) (lf 3227907) (lf 3227907))) (node (node (lf 1044936279962468516) (lf 14362214486) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 9445602264933595545776) (lf 1112496870435356698) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13429788193594314407980) (lf 7305757407988951777294) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3522881) (lf 8781650074967428808752) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 8781541999571487998020) (lf 1597573)) (node (lf 33538124849165) (lf 8412417942723020161048) (lf 33538124849165) (lf 33538124849165)) (node (lf 15369543813) (lf 990879886938439712) (lf 15369543813) (lf 15369543813)) (node (lf 110621361578709332567834670) (lf 8781641049076476379150) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14161207443) (lf 3342721) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783081) (lf 963856089681149980) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108007568553853078) (lf 1044956066809086003) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443547861) (lf 120959567364166) (lf 16443547861) (lf 16443547861))) (node (node (lf 846764701413228684) (lf 878307492533633076) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953526425) (lf 1135023662652325972) (lf 12953526425) (lf 12953526425)) (node (lf 140752388325536) (lf 6936696424625011425292) (lf 140752388325536) (lf 140752388325536)) (node (lf 9445872513900345131196) (lf 8781713113267584204826) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88255274378863047984037892) (lf 116558702215196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808193998979228) (lf 1152999578523328526) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129454243881) (lf 108861181181966) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244303) (lf 8707709969688055742500) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3457381) (lf 8560280150977884684358) (lf 13221601413)) (node (lf 130304007577765) (lf 7822194189957278826520) (lf 130304007577765) (lf 130304007577765)) (node (lf 745539) (lf 1112496871106445348) (lf 745539) (lf 745539)) (node (lf 70926084202601) (lf 129752707727386) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 2214797335) (lf 917571) (lf 2214797335) (lf 2214797335)) (node (lf 1482805) (lf 837761897184313384) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 1112519965414375528) (lf 14832853147) (lf 14832853147)) (node (lf 141303956283625) (lf 130857453863016) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88521357615255) (lf 107215269527616) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026805) (lf 1135043453861691504) (lf 35738222026805) (lf 35738222026805)) (node (lf 64328745918501) (lf 8707601870102859120652) (lf 64328745918501) (lf 64328745918501)) (node (lf 9445881521099733975230) (lf 8191147090228696973344) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1368103) (lf 138549740404776) (lf 1368103) (lf 1368103)) (node (lf 17114325179) (lf 12617441340) (lf 17114325179) (lf 17114325179)) (node (lf 136904835899561) (lf 8707556835206096961550) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227941) (lf 9445723847825856102436) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188972293469028356) (lf 3244399) (lf 8707908158857985982556) (lf 1188972293469028356)) (node (lf 12819243183) (lf 8486466127796380549144) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1112519961656279088) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 107763145932836) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957988797898440714) (lf 878307490923020316) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 93696104730989123072213014) (lf 1144006672785473576) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853205) (lf 7231763265011608305676) (lf 14832853205) (lf 14832853205)) (node (lf 17114816747) (lf 8781388854094412939290) (lf 17114816747) (lf 17114816747))) (node (node (lf 1318945) (lf 1135033563021803622) (lf 1318945) (lf 1318945)) (node (lf 33538661785629) (lf 882803942651101196) (lf 33538661785629) (lf 33538661785629)) (node (lf 134706081079493) (lf 8191237151226128269324) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304359002361) (lf 8117459193125526880288) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 3825606697) (lf 117660629778496) (lf 3825606697) (lf 3825606697)) (node (lf 106115691323553) (lf 15838666860) (lf 106115691323553) (lf 106115691323553)) (node (lf 1958123) (lf 8117306060842591354894) (lf 1958123) (lf 1958123)) (node (lf 3359031) (lf 9445615768031868780592) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11543879812) (lf 3473785) (lf 11543879812) (lf 11543879812)) (node (lf 35737416622125) (lf 711654510547943452) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330785989) (lf 1112519962998456388) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131109) (lf 140749300564016) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129237069837) (lf 107213658914856) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515577) (lf 9150539922645040398388) (lf 1515577) (lf 1515577)) (node (lf 14967070935) (lf 129751768203276) (lf 14967070935) (lf 14967070935)) (node (lf 114852675792889672658288700) (lf 8781532969282489057306) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 864779649745649816) (lf 92369177608216) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100906021021) (lf 16577052686) (lf 139100906021021) (lf 139100906021021)) (node (lf 108203214755541699262988326) (lf 8560289126291302236172) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3547567) (lf 8781695102167609573408) (lf 3547567) (lf 3547567))) (node (node (lf 12550791341) (lf 15301738596) (lf 12550791341) (lf 12550791341)) (node (lf 9445602263833815416992) (lf 1112518860668239898) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139104127590573) (lf 8707709957593427836942) (lf 139104127590573) (lf 139104127590573)) (node (lf 3227973) (lf 8117450201319434911804) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 8117459208518689669180) (lf 155653)) (node (lf 128654538801314) (lf 16912449648) (lf 128654538801314) (lf 128654538801314)) (node (lf 1614019) (lf 1112485875721568288) (lf 1614019) (lf 1614019)) (node (lf 138554371768492) (lf 8560172033800502018062) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 9961593097067773902854) (lf 3391869) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62125695672361) (lf 756690506821730332) (lf 62125695672361) (lf 62125695672361)) (node (lf 134154714497220) (lf 999907980940656710) (lf 134154714497220) (lf 134154714497220)) (node (lf 8389566517) (lf 127555966140476) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384569869) (lf 878307491996762156) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543145) (lf 9371900858127027437632) (lf 4362543145) (lf 4362543145)) (node (lf 17114587295) (lf 6493947545257412608012) (lf 17114587295) (lf 17114587295)) (node (lf 139105067180221) (lf 8707755000186771390490) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11208532131) (lf 116558433779736) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472877) (lf 738668412200583182) (lf 139101174472877) (lf 139101174472877)) (node (lf 131407143297191) (lf 8781695091172493295628) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260681) (lf 6936768495413189017636) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3293533) (lf 8781641078763290329156) (lf 1597587)) (node (lf 12685025453) (lf 9371648634557661675544) (lf 12685025453) (lf 12685025453)) (node (lf 12027736546106338197510) (lf 1044923082466983968) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411994799) (lf 9445795893325266255886) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10268893331) (lf 13087604776) (lf 10268893331) (lf 10268893331)) (node (lf 105564995961000) (lf 9371981903129110954012) (lf 105564995961000) (lf 105564995961000)) (node (lf 189121772027928) (lf 1153042462899437660) (lf 189121772027928) (lf 189121772027928)) (node (lf 1040503) (lf 140750776959046) (lf 1040503) (lf 1040503))) (node (node (lf 990895282853224588) (lf 1116999922052169780) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1531963) (lf 9150621006130030886998) (lf 1531963) (lf 1531963)) (node (lf 15772475619) (lf 8560009903114404757516) (lf 15772475619) (lf 15772475619)) (node (lf 2089087) (lf 7231862355198526914592) (lf 2089087) (lf 2089087))) (node (node (lf 125905692598437) (lf 139648446742556) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228341791) (lf 10738393120) (lf 4228341791) (lf 4228341791)) (node (lf 66528037642281) (lf 130851414065166) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195163) (lf 8707745998485074772004) (lf 3195163) (lf 3195163)))) (node (node (node (lf 188423) (lf 3457383) (lf 8707863110767084290118) (lf 188423)) (node (lf 130304812884133) (lf 810731503327019032) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925315) (lf 1071955128611618852) (lf 1925315) (lf 1925315)) (node (lf 70926084186161) (lf 103364830920736) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10738671766) (lf 878287699444989976) (lf 10738671766) (lf 10738671766)) (node (lf 103916265447589) (lf 9150539916047970631720) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846119067) (lf 1071986465699643500) (lf 16846119067) (lf 16846119067)) (node (lf 1121531563521933496) (lf 6051252716781923729434) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122606352326799) (lf 116561319690324) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064504349) (lf 135802302988339) (lf 33539064504349) (lf 33539064504349)) (node (lf 107598678058756990325784612) (lf 8191147079233580695564) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70927023841393) (lf 7305757417884556427296) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 15503532199) (lf 105564659515436) (lf 15503532199) (lf 15503532199)) (node (lf 35738356162593) (lf 14764703795) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449976939) (lf 7231844330904412749838) (lf 7449976939) (lf 7449976939)) (node (lf 3457321) (lf 9445777891021384646692) (lf 3457321) (lf 3457321)))) (node (node (node (lf 145138219417604) (lf 3457393) (lf 8707908159957497610334) (lf 145138219417604)) (node (lf 131404458762415) (lf 1026904285441196056) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698602707) (lf 1112497972765573188) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 129753378816036) (lf 2023635) (lf 2023635))) (node (node (lf 120409073901723) (lf 1116999920441557020) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023609) (lf 9297996777246626889772) (lf 2023609) (lf 2023609)) (node (lf 14832803997) (lf 9445372553860781031436) (lf 14832803997) (lf 14832803997)) (node (lf 2072701) (lf 8560081968405024210970) (lf 2072701) (lf 2072701))) (node (node (lf 10625612834976808796184) (lf 138551552344176) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 95509714816837451367415836) (lf 1112510063635562508) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9003074085041039229092) (lf 8117459182130410602508) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 17249067201) (lf 9445624766435030515744) (lf 17249067201) (lf 17249067201))) (node (node (lf 101716705222821) (lf 117661971955796) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197728433) (lf 17181335680) (lf 141300197728433) (lf 141300197728433)) (node (lf 68726792478765) (lf 9445471634152094990350) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391803) (lf 8781541988576371720240) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286731) (lf 3342663) (lf 8707854098070271393852) (lf 286731)) (node (lf 1417261) (lf 139654889193596) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 882803943993278496) (lf 1613893) (lf 1613893)) (node (lf 62129856897071) (lf 8191246159524894654478) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10604372102) (lf 3359103) (lf 10604372102) (lf 10604372102)) (node (lf 91882494649641645491191848) (lf 7084324429206577840156) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5839151175) (lf 1062958375723958342) (lf 5839151175) (lf 5839151175)) (node (lf 16980582645) (lf 108864805060676) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506840682651) (lf 1135014320024813612) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639529) (lf 1135012667536048192) (lf 8120639529) (lf 8120639529)) (node (lf 1827037) (lf 8117261023746805940236) (lf 1827037) (lf 1827037)) (node (lf 141304224653533) (lf 8781641055673546145818) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1351717) (lf 10201464856) (lf 1351717) (lf 1351717)) (node (lf 139100905971869) (lf 1112496869630050318) (lf 139100905971869) (lf 139100905971869)) (node (lf 9076870068535266164902) (lf 9445804899425009385484) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195149) (lf 8191147092427720228900) (lf 3195149) (lf 3195149)))) (node (node (node (lf 106501) (lf 3244383) (lf 8781650085962545086532) (lf 106501)) (node (lf 11611185293) (lf 7084306412609045069848) (lf 11611185293) (lf 11611185293)) (node (lf 1035945575395639430) (lf 1071955128343183392) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407344877742) (lf 96767358402586) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10671546515) (lf 13087703092) (lf 10671546515) (lf 10671546515)) (node (lf 483379) (lf 756691606333358110) (lf 483379) (lf 483379)) (node (lf 6241869907) (lf 1062971569863491678) (lf 6241869907) (lf 6241869907)) (node (lf 2089207) (lf 130856648556636) (lf 2089207) (lf 2089207))) (node (node (lf 18144022421519) (lf 107214866874426) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685107355) (lf 9150621013826612281444) (lf 12685107355) (lf 12685107355)) (node (lf 59930430972003) (lf 6493992581253686394892) (lf 59930430972003) (lf 59930430972003)) (node (lf 115457138711704186634747966) (lf 8560027928508030550048) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 125906229436549) (lf 95668786282536) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341855) (lf 11006828580) (lf 8523341855) (lf 8523341855)) (node (lf 13282196226605860044840) (lf 6493947546356924235790) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178785) (lf 8191246171619522560036) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4764852231) (lf 3195245) (lf 8781713137456840015942) (lf 4764852231)) (node (lf 1433647) (lf 9150449835259330035736) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 846773490995847216) (lf 7449731143) (lf 7449731143)) (node (lf 13577380161132188991536) (lf 122056528871456) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 12349341849) (lf 107212585173016) (lf 12349341849) (lf 12349341849)) (node (lf 846777897163571364) (lf 8486529186987256873000) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 68725718605853) (lf 1153052358504087662) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 8560009910810986151962) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218043535) (lf 1035953271707844708) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860061) (lf 806229005090111500) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307497681061) (lf 7231970430594467725324) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023743041) (lf 7305793446681575456800) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1384489) (lf 136350985551916) (lf 1384489) (lf 1384489)) (node (lf 70922862567457) (lf 14899634270) (lf 70922862567457) (lf 70922862567457)) (node (lf 8255299691) (lf 8560009904213916385294) (lf 8255299691) (lf 8255299691)) (node (lf 3309873) (lf 8707709976285125509168) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1155085) (lf 3424627) (lf 9445795937305731367006) (lf 1155085)) (node (lf 12819226767) (lf 1116976278525575192) (lf 12819226767) (lf 12819226767)) (node (lf 1744981) (lf 1112511166905303108) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 107763951239216) (lf 2056371) (lf 2056371))) (node (node (lf 981886983818403986) (lf 954870333990141982) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564839) (lf 9150539918246993887276) (lf 1564839) (lf 1564839)) (node (lf 1826911) (lf 96766418878476) (lf 1826911) (lf 1826911)) (node (lf 70926889492541) (lf 8117414153830718210074) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1297071879269613592) (lf 1135043458626453624) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 106115557187741) (lf 1112511163147206668) (lf 106115557187741) (lf 106115557187741)) (node (lf 9003074085041038983332) (lf 8781541968785162420236) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249018049) (lf 8781641058972081029152) (lf 17249018049) (lf 17249018049))) (node (node (lf 828759099802173604) (lf 138552693194836) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 141300197695649) (lf 846761396367941658) (lf 141300197695649) (lf 141300197695649)) (node (lf 68726792429613) (lf 8191147080333092323342) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375425) (lf 8781641067768174051376) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 8117459212916736180292) (lf 1106053)) (node (lf 33538393350157) (lf 7084252369413516525592) (lf 33538393350157) (lf 33538393350157)) (node (lf 11953940565910645915652) (lf 1112497970349654048) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69826438324271) (lf 8191345238716696985614) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5570224147) (lf 3473791) (lf 5570224147) (lf 5570224147)) (node (lf 11216124835161333661736) (lf 7084387479601361141788) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1108007568553951430) (lf 1153030368271532102) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549861) (lf 129755526299716) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914654638221) (lf 1026927929101942830) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622745) (lf 9298122900026426048596) (lf 12416622745) (lf 12416622745)) (node (lf 2105565) (lf 9445426597056309575692) (lf 2105565) (lf 2105565)) (node (lf 139104664395965) (lf 8781650062872800903194) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 55528894308389) (lf 92369446043676) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401697948) (lf 999877190588547086) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 66527500755045) (lf 96766553096206) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326221) (lf 7305757420083579682852) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 9445795923012080205892) (lf 4630618117)) (node (lf 15906218125) (lf 756688307798474776) (lf 15906218125) (lf 15906218125)) (node (lf 15570878660) (lf 792723702357032996) (lf 15570878660) (lf 15570878660)) (node (lf 62129856946281) (lf 120956614574106) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429642887) (lf 14362894422) (lf 14429642887) (lf 14429642887)) (node (lf 1532083) (lf 774711502401011752) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 1062977062656868403) (lf 14967087323) (lf 14967087323)) (node (lf 8121131113) (lf 130856782774366) (lf 8121131113) (lf 8121131113))) (node (node (lf 86441664369572614550798358) (lf 963877535526600768) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16845856923) (lf 1117019159479058534) (lf 16845856923) (lf 16845856923)) (node (lf 59930430971941) (lf 8117306059743079727116) (lf 59930430971941) (lf 59930430971941)) (node (lf 140204578824383) (lf 7231916398394055458848) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8412526037914533249156) (lf 125355600674856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114341567) (lf 16577331248) (lf 17114341567) (lf 17114341567)) (node (lf 16712016103) (lf 8117261024846317568014) (lf 16712016103) (lf 16712016103)) (node (lf 3326241) (lf 8191345250811324891172) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13355901063) (lf 3342701) (lf 8707863122861712195676) (lf 13355901063)) (node (lf 61026049777679) (lf 954846691403137048) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731087) (lf 990888681219186736) (lf 7449731087) (lf 7449731087)) (node (lf 111830139851395718072385586) (lf 140748226822176) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85231410240267290920763402) (lf 878296495806578716) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1098981675319574692) (lf 1035920280788975656) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1567320846287716380) (lf 6051171644292049518604) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980599019) (lf 7305649328194964455450) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627843104910) (lf 1144039662764933220) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738221912093) (lf 720652914179440652) (lf 35738221912093) (lf 35738221912093)) (node (lf 130307766132901) (lf 8781496932788888633356) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926621089857) (lf 8707745996286051516448) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 57727649128485) (lf 11677859886) (lf 57727649128485) (lf 57727649128485)) (node (lf 96718788228421268288241712) (lf 16577790056) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1941739) (lf 6936714440123032567822) (lf 1941739) (lf 1941739)) (node (lf 3473717) (lf 8560172052492199690288) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9887652997285959254020) (lf 3408249) (lf 9445804952201567518828) (lf 9887652997285959254020)) (node (lf 8781505959783715618958) (lf 9372080980121890029592) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6241820741) (lf 1112516664463523908) (lf 6241820741) (lf 6241820741)) (node (lf 9224480056518695862450) (lf 127555160834096) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477275) (lf 878307491728326696) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023591) (lf 7084387492795500675124) (lf 2023591) (lf 2023591)) (node (lf 12913148743045081579550) (lf 120955675049996) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 68726792364093) (lf 8191237158922709663770) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10805813401) (lf 1144052856904466556) (lf 10805813401) (lf 10805813401)) (node (lf 139100906021045) (lf 1153057303689166860) (lf 139100906021045) (lf 139100906021045)) (node (lf 61029808365639) (lf 8707854071681992327180) (lf 61029808365639) (lf 61029808365639)) (node (lf 3252619) (lf 8781650066171335786528) (lf 3252619) (lf 3252619))) (node (node (lf 1044936280432255142) (lf 136353804124246) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 9445602264933595545760) (lf 990876586591281178) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13429788191944845590572) (lf 8117414147233648443406) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3547567) (lf 8707908134668730171440) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 9445624786226239815748) (lf 1204359)) (node (lf 59927477723173) (lf 8486204919017992585240) (lf 59927477723173) (lf 59927477723173)) (node (lf 1026937276495052932) (lf 1112510064977739808) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 110620845065368920025317422) (lf 9445723835731228196878) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161240211) (lf 10201096216) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544936) (lf 1026906484464451612) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120885333) (lf 1044956067815817308) (lf 8120885333) (lf 8120885333)) (node (lf 16443547829) (lf 122059079008326) (lf 16443547829) (lf 16443547829))) (node (node (lf 990879889489084556) (lf 954870335466537012) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16711688377) (lf 1144030862041284692) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 7231844329804901122060) (lf 6913040483) (lf 6913040483)) (node (lf 9445872513900345000124) (lf 9445795899922336022554) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274414894044026257412) (lf 117658213859356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592315) (lf 10335182874) (lf 4362592315) (lf 4362592315)) (node (lf 66527500754985) (lf 120955809267726) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260687) (lf 8781496945983028166692) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221798021) (lf 3539301) (lf 8707854103567829532742) (lf 13221798021)) (node (lf 103915728511117) (lf 7895981166252251250712) (lf 103915728511117) (lf 103915728511117)) (node (lf 876611) (lf 990882084149420068) (lf 876611) (lf 876611)) (node (lf 62129856913457) (lf 130852219371546) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 204823) (lf 1597552) (lf 204823) (lf 204823)) (node (lf 11363464596172608782372) (lf 8412580081105698816040) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14967070931) (lf 1153049056546455603) (lf 14967070931) (lf 14967070931)) (node (lf 141303956185273) (lf 140753058660456) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521357615247) (lf 1116999922857476160) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026797) (lf 1144050653250650224) (lf 35738222026797) (lf 35738222026797)) (node (lf 59930162274341) (lf 9445471633052583362572) (lf 59930162274341) (lf 59930162274341)) (node (lf 9445881518900173848766) (lf 8560081971703559094304) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 3154452519) (lf 139649252048936) (lf 3154452519) (lf 3154452519)) (node (lf 12819226783) (lf 16577429564) (lf 12819226783) (lf 12819226783)) (node (lf 15638241449) (lf 9445426598155821203470) (lf 15638241449) (lf 15638241449)) (node (lf 3309861) (lf 8560289139485441769508) (lf 3309861) (lf 3309861)))) (node (node (node (lf 145137145528324) (lf 3260783) (lf 8781695135152958406748) (lf 145137145528324)) (node (lf 11879702671) (lf 963853890657894424) (lf 11879702671) (lf 11879702671)) (node (lf 5704933395) (lf 1112496872717058108) (lf 5704933395) (lf 5704933395)) (node (lf 2007251) (lf 108862657576996) (lf 2007251) (lf 2007251))) (node (node (lf 102815008792731) (lf 954870333855924252) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515699) (lf 6862999537914772619308) (lf 1515699) (lf 1515699)) (node (lf 16980353243) (lf 7305550241306580729868) (lf 16980353243) (lf 16980353243)) (node (lf 17114816731) (lf 7231916395095520575514) (lf 17114816731) (lf 17114816731))) (node (node (lf 18144022470681) (lf 1144040762276560998) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570810925) (lf 1112496869495832588) (lf 68723570810925) (lf 68723570810925)) (node (lf 134706081079461) (lf 8560172032700990390284) (lf 134706081079461) (lf 134706081079461)) (node (lf 17249067261) (lf 8191246169420499304480) (lf 17249067261) (lf 17249067261))) (node (node (lf 7046832169) (lf 12885819456) (lf 7046832169) (lf 7046832169)) (node (lf 141300197744817) (lf 16577822828) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925347) (lf 8191093037137563779086) (lf 1925347) (lf 1925347)) (node (lf 3408183) (lf 8117459201921619902512) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11544002701) (lf 3539321) (lf 11544002701) (lf 11544002701)) (node (lf 62125695688749) (lf 9150296715071022415900) (lf 62125695688749) (lf 62125695688749)) (node (lf 134705007206597) (lf 1153029268759904324) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131093) (lf 107764756545596) (lf 8121131093) (lf 8121131093))) (node (node (lf 51131384569883) (lf 1116999921246863400) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543157) (lf 9298023806540972556346) (lf 4362543157) (lf 4362543157)) (node (lf 17114587355) (lf 130851279847436) (lf 17114587355) (lf 17114587355)) (node (lf 141304224768237) (lf 9445615755937240875034) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1335331) (lf 94568200896536) (lf 1335331) (lf 1335331)) (node (lf 106115557138605) (lf 693632411363393550) (lf 106115557138605) (lf 106115557138605)) (node (lf 131407277777123) (lf 8707863078881247084556) (lf 131407277777123) (lf 131407277777123)) (node (lf 3383707) (lf 9445777888822361391136) (lf 3383707) (lf 3383707))) (node (node (lf 15772016813) (lf 136354743648356) (lf 15772016813) (lf 15772016813)) (node (lf 565315) (lf 738678303241830432) (lf 565315) (lf 565315)) (node (lf 138554371817700) (lf 8781496933888400261134) (lf 138554371817700) (lf 138554371817700)) (node (lf 3260741) (lf 8560172059089269456956) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 8560181066288524214332) (lf 548869)) (node (lf 128655344124076) (lf 17046683760) (lf 128655344124076) (lf 128655344124076)) (node (lf 1630403) (lf 846764694902824992) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 8707745986390446866446) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105863866925062) (lf 3416479) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 62126769446957) (lf 9150341751067296202780) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098999269653364932) (lf 1112511167039520838) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852564565) (lf 129754989428796) (lf 7852564565) (lf 7852564565))) (node (node (lf 10478164998020239958042) (lf 1026927928967725100) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4362543129) (lf 963875880890449984) (lf 4362543129) (lf 4362543129)) (node (lf 122610245099679) (lf 6936669403027247153164) (lf 122610245099679) (lf 122610245099679)) (node (lf 139105067049149) (lf 8191345245313766752282) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1351843) (lf 117657945423896) (lf 1351843) (lf 1351843)) (node (lf 139101174472861) (lf 846754799298174990) (lf 139101174472861) (lf 139101174472861)) (node (lf 9076870068535266394310) (lf 9445777877827245113356) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293449) (lf 7231916400593078714404) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3342685) (lf 9445723865418042146884) (lf 1597603)) (node (lf 11879686285) (lf 7084261376612771282968) (lf 11879686285) (lf 11879686285)) (node (lf 15503909063) (lf 1112516662047604768) (lf 15503909063) (lf 15503909063)) (node (lf 140203773485231) (lf 9445804900524521013262) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671562903) (lf 11543085067) (lf 10671562903) (lf 10671562903)) (node (lf 105564995944616) (lf 1116978477548830748) (lf 105564995944616) (lf 105564995944616)) (node (lf 189124053745688) (lf 1153057309057876060) (lf 189124053745688) (lf 189124053745688)) (node (lf 974951) (lf 122060555403356) (lf 974951) (lf 974951))) (node (node (lf 1302559) (lf 1135014320561684532) (lf 1302559) (lf 1302559)) (node (lf 11585104751533025091634) (lf 1117010363386036310) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15504007331) (lf 8707583855704349605900) (lf 15504007331) (lf 15504007331)) (node (lf 70927023825007) (lf 7305649331493499338784) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 125906229469349) (lf 10604118046) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341883) (lf 16577200160) (lf 8523341883) (lf 8523341883)) (node (lf 13282196226605860044900) (lf 140747018862606) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277083) (lf 8781532974780047196196) (lf 3277083) (lf 3277083)))) (node (node (node (lf 319495) (lf 3211625) (lf 8707908146763358076998) (lf 319495)) (node (lf 130303739076749) (lf 9150395792063801491480) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925339) (lf 1112519960850972708) (lf 1925339) (lf 1925339)) (node (lf 70926084153393) (lf 107762877497376) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 101165808427158) (lf 878307490654584856) (lf 101165808427158) (lf 101165808427158)) (node (lf 134702859493557) (lf 8486466136592473571368) (lf 134702859493557) (lf 134702859493557)) (node (lf 9224371956933029675162) (lf 1112519965682810988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315186360) (lf 6936696432321592819738) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 87421577519247) (lf 1135023667417153620) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860085) (lf 1112467182681440268) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304034852) (lf 8560081960708442816524) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 70927023841345) (lf 8117414157129253093408) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15503515811) (lf 116559775957036) (lf 15503515811) (lf 15503515811)) (node (lf 35738222010401) (lf 14765416540) (lf 35738222010401) (lf 35738222010401)) (node (lf 7315742819) (lf 7305631307199385174030) (lf 7315742819) (lf 7315742819)) (node (lf 3178801) (lf 8781713118765142343716) (lf 3178801) (lf 3178801)))) (node (node (node (lf 106507) (lf 3482023) (lf 8781695136252470034526) (lf 106507)) (node (lf 131403519221903) (lf 9150611964845915668504) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 990899682174271556) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 130852890460196) (lf 2023603) (lf 2023603))) (node (node (lf 837756402579759250) (lf 1135014318951071772) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564851) (lf 864785693971841068) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 84671790792716) (lf 16980353181) (lf 16980353181)) (node (lf 70926889607277) (lf 8707655920994969059354) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1297054836638056472) (lf 139646433361987) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 95509714830349899516968988) (lf 999876089398845452) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8707908163813707907236) (lf 8191246158425383026700) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 17249050873) (lf 8191345248612301635616) (lf 17249050873) (lf 17249050873))) (node (node (lf 128104984289445) (lf 126458065109076) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197728417) (lf 720660606197432346) (lf 141300197728417) (lf 141300197728417)) (node (lf 68727060930661) (lf 7231916388498450808846) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277117) (lf 8191345257408394657840) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 548883) (lf 3162443) (lf 8781641074365243818044) (lf 548883)) (node (lf 33538393350181) (lf 5829873772398985314328) (lf 33538393350181) (lf 33538393350181)) (node (lf 1459221260487139394) (lf 882793495881351200) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 69826572574767) (lf 8560181040999756775438) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11678113926) (lf 3383707) (lf 11678113926) (lf 11678113926)) (node (lf 11216124826914795126824) (lf 6862999529118679597084) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6376054855) (lf 1112518863621029958) (lf 6376054855) (lf 6376054855)) (node (lf 16712114405) (lf 120959433146436) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914386186381) (lf 1144021519279570988) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639513) (lf 9298276011418640646208) (lf 8120639513) (lf 8120639513)) (node (lf 14967087265) (lf 8191048000041778364428) (lf 14967087265) (lf 14967087265)) (node (lf 141304224653501) (lf 9445723842328297963546) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 55528088969251) (lf 136349643374616) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100905906333) (lf 990890333842407438) (lf 139100905906333) (lf 139100905906333)) (node (lf 9076870067985174806694) (lf 84671925010446) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244301) (lf 8707655926492527198244) (lf 3244301) (lf 3244301)))) (node (node (node (lf 303109) (lf 3277151) (lf 9445732872617296904260) (lf 303109)) (node (lf 15906218149) (lf 7822176175558769311768) (lf 15906218149) (lf 15906218149)) (node (lf 1630405) (lf 1112519960582537248) (lf 1630405) (lf 1630405)) (node (lf 139654017663150) (lf 103364428267546) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 14429642899) (lf 13087752250) (lf 14429642899) (lf 14429642899)) (node (lf 417827) (lf 7084324430306089467934) (lf 417827) (lf 417827)) (node (lf 8255152219) (lf 1112518865231642718) (lf 8255152219) (lf 8255152219)) (node (lf 2023655) (lf 140752253354076) (lf 2023655) (lf 2023655))) (node (node (lf 34636831121423) (lf 1116999922454822970) (lf 34636831121423) (lf 34636831121423)) (node (lf 16845873339) (lf 1117018059967430756) (lf 16845873339) (lf 16845873339)) (node (lf 59930162520133) (lf 6936714439023520940044) (lf 59930162520133) (lf 59930162520133)) (node (lf 115457138711704186634616894) (lf 8707601881097975398432) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6641602578041397330052) (lf 105564391079976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575611) (lf 16577232932) (lf 12953575611) (lf 12953575611)) (node (lf 13282196226605860028456) (lf 6936669404126758780942) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3211553) (lf 8560181053094384680996) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10134610055) (lf 3244397) (lf 9445795924111591833670) (lf 10134610055)) (node (lf 61026184060967) (lf 9298023787849274884120) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302181903) (lf 882803945067020336) (lf 5302181903) (lf 5302181903)) (node (lf 1007733) (lf 127554087092256) (lf 1007733) (lf 1007733))) (node (node (lf 1269787) (lf 1116999920173121560) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759972) (lf 1026913081534218280) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725718556701) (lf 1153057310265835630) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523833435) (lf 8707583863400931000346) (lf 8523833435) (lf 8523833435))) (node (node (lf 122608365592719) (lf 125357412712548) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221977645) (lf 1112473779751305228) (lf 35738221977645) (lf 35738221977645)) (node (lf 125909316706469) (lf 7305757406889440149516) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926889590897) (lf 8117450185926272122912) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 2751782949) (lf 138550008840236) (lf 2751782949) (lf 2751782949)) (node (lf 35737953509409) (lf 15570108467) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040960235) (lf 8781370833098833657870) (lf 16040960235) (lf 16040960235)) (node (lf 3375413) (lf 7305793455477668479024) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1206980094170578948) (lf 3473779) (lf 9445804944504986124382) (lf 1206980094170578948)) (node (lf 16040452239) (lf 1143997876692451352) (lf 16040452239) (lf 16040452239)) (node (lf 6241820755) (lf 1044942872669356083) (lf 6241820755) (lf 6241820755)) (node (lf 1859795) (lf 108863462883376) (lf 1859795) (lf 1859795))) (node (node (lf 981886983952621714) (lf 107212987826206) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564823) (lf 9150548925446248644652) (lf 1564823) (lf 1564823)) (node (lf 69825364451359) (lf 103363488743436) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889361469) (lf 8560136011600552755226) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10805829789) (lf 1144050653250650179) (lf 10805829789) (lf 10805829789)) (node (lf 139101174472891) (lf 1062947927746248716) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 9445624755439914237964) (lf 1892455) (lf 1892455)) (node (lf 1157564759124410560) (lf 9445723845626832846880) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 8560118009301034123428) (lf 139652204838996) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 141300197630113) (lf 882790193923776538) (lf 141300197630113) (lf 141300197630113)) (node (lf 13429788193594314408036) (lf 8560081961807954444302) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408193) (lf 8560289146082511536176) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 8191246189211708604484) (lf 1204357)) (node (lf 59927477755949) (lf 7822122132363240767512) (lf 59927477755949) (lf 59927477755949)) (node (lf 15369674949) (lf 990879885126164512) (lf 15369674949) (lf 15369674949)) (node (lf 69826438291503) (lf 8560280120191559106574) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5570256915) (lf 3211649) (lf 5570256915) (lf 5570256915)) (node (lf 97318524526761) (lf 8412553052910864777244) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108007568553951382) (lf 1153057307581481030) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549845) (lf 130855037943876) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506840682637) (lf 107214061568046) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622837) (lf 1026937270790029396) (lf 16711622837) (lf 16711622837)) (node (lf 1810593) (lf 6051252709085342334988) (lf 1810593) (lf 1810593)) (node (lf 139104127525053) (lf 8707908122574102265882) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 55528894341157) (lf 94568469331996) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808194401632412) (lf 1152999578522771470) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 57731273498665) (lf 103363622961166) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162383) (lf 8117414159328276348964) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3375461) (lf 9445804930211334963268) (lf 4630814725)) (node (lf 103915728511141) (lf 9150341748868272947224) (lf 103915728511141) (lf 103915728511141)) (node (lf 745551) (lf 846766893926080548) (lf 745551) (lf 745551)) (node (lf 70926084202605) (lf 122056126218266) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7895918115861830975622) (lf 15302418532) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 783718701655769128) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 1062977063395098728) (lf 14832853203) (lf 14832853203)) (node (lf 8658034793) (lf 140752387571806) (lf 8658034793) (lf 8658034793))) (node (node (lf 86441664369572614550765582) (lf 1026927930309902400) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9224227824150620029082) (lf 1135033558256975974) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731139018789) (lf 8191093036038052151308) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445881521099734106334) (lf 7305703374689027883040) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8412526040113556504708) (lf 11275206696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819325103) (lf 12616958003) (lf 12819325103) (lf 12819325103)) (node (lf 15638257833) (lf 8191048001141289992206) (lf 15638257833) (lf 15638257833)) (node (lf 3391779) (lf 8707854084876131860516) (lf 3391779) (lf 3391779)))) (node (node (node (lf 13356032135) (lf 3162479) (lf 8781650099156684619868) (lf 13356032135)) (node (lf 61027123585039) (lf 9298113859841822457880) (lf 61027123585039) (lf 61027123585039)) (node (lf 1728595) (lf 1112511165563125808) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 96768029491236) (lf 2023669) (lf 2023669))) (node (node (lf 85232590831888008332066826) (lf 878300893853155356) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 466983) (lf 9150620980841263448104) (lf 466983) (lf 466983)) (node (lf 12839492372788973043740) (lf 6493893502061884063756) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599003) (lf 8191093043734633545754) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627843072142) (lf 126456924340326) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723839311917) (lf 1112477078286237708) (lf 68723839311917) (lf 68723839311917)) (node (lf 134705812644005) (lf 7305793435686459179020) (lf 134705812644005) (lf 134705812644005)) (node (lf 14167680482238421467248) (lf 8781532972581023940640) (lf 14167680482238421467248) (lf 14167680482238421467248))) (node (node (lf 3825541157) (lf 105565599039546) (lf 3825541157) (lf 3825541157)) (node (lf 96718788228421268288241696) (lf 15838576691) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943843) (lf 7231862345302922264590) (lf 16040943843) (lf 16040943843)) (node (lf 3506485) (lf 8707746005082144538672) (lf 3506485) (lf 3506485)))) (node (node (node (lf 94568470126724) (lf 3424633) (lf 94568470126724) (lf 94568470126724)) (node (lf 1450033) (lf 7822131141761518780444) (lf 1450033) (lf 1450033)) (node (lf 7852499029) (lf 1062957276212330564) (lf 7852499029) (lf 7852499029)) (node (lf 2007157) (lf 129754184122416) (lf 2007157) (lf 2007157))) (node (node (lf 51129505521691) (lf 1026927928699289640) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023575) (lf 9297996781644673400884) (lf 2023575) (lf 2023575)) (node (lf 12913288357382577569822) (lf 122055186694156) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 114852675792889672658419804) (lf 8560172040397571784730) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12953329821) (lf 85772107743256) (lf 12953329821) (lf 12953329821)) (node (lf 103916399599773) (lf 9529876494) (lf 103916399599773) (lf 103916399599773)) (node (lf 61029808136231) (lf 8781641047976964751372) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 9445732852826087604256) (lf 3318163) (lf 3318163))) (node (node (lf 1044936280432255140) (lf 138552827412566) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 9445602264933595480224) (lf 999897533902471194) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13429788193594314358828) (lf 8191201123528620867598) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3178821) (lf 8781695110963702595632) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3195229) (lf 8191345268403510935620) (lf 1335431)) (node (lf 59926403915789) (lf 702645112269930520) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 999897534305124384) (lf 1630279) (lf 1630279)) (node (lf 110621361578709332567638062) (lf 8560289127390813863950) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 2080579607) (lf 13087473688) (lf 2080579607) (lf 2080579607)) (node (lf 864788446912544936) (lf 9150611967044938924060) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5839167513) (lf 1062970470351863900) (lf 5839167513) (lf 5839167513)) (node (lf 16443416757) (lf 127556637229126) (lf 16443416757) (lf 16443416757))) (node (node (lf 990895282853224602) (lf 1026927929504596020) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12416524441) (lf 9298276022413756923988) (lf 12416524441) (lf 12416524441)) (node (lf 6778806307) (lf 7305631306099873546252) (lf 6778806307) (lf 6778806307)) (node (lf 9445872513899808129212) (lf 9445804907121590779930) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125905424130211) (lf 10469900316) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362592303) (lf 10335739930) (lf 4362592303) (lf 4362592303)) (node (lf 66528037642341) (lf 122055320911886) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293455) (lf 7305793448880598712356) (lf 3293455) (lf 3293455)))) (node (node (node (lf 107763146522757) (lf 3359079) (lf 8781641079862801956934) (lf 107763146522757)) (node (lf 130304812916909) (lf 774702706307989528) (lf 130304812916909) (lf 130304812916909)) (node (lf 876635) (lf 999889283538378788) (lf 876635) (lf 876635)) (node (lf 70926084202545) (lf 140747824168986) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 270361) (lf 16644595832) (lf 270361) (lf 270361)) (node (lf 93091568025198314593337380) (lf 864783494948585512) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846151899) (lf 1153049059969204328) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284712) (lf 130857722298476) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122606352326811) (lf 1135014321366990912) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026781) (lf 1144052852273938544) (lf 35738222026781) (lf 35738222026781)) (node (lf 107598678076773038304280644) (lf 7231916387398939181068) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9408965512754617893054) (lf 8707655924293503942688) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6912548903) (lf 95669054717996) (lf 6912548903) (lf 6912548903)) (node (lf 17114325167) (lf 13154803780) (lf 17114325167) (lf 17114325167)) (node (lf 16712016041) (lf 6051252710184853962766) (lf 16712016041) (lf 16712016041)) (node (lf 3326245) (lf 8707863092075386617892) (lf 3326245) (lf 3326245)))) (node (node (node (lf 145138219270148) (lf 3285391) (lf 9445777921807710224476) (lf 145138219270148)) (node (lf 16040468655) (lf 9298122867041077215256) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 990895278289027123) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 120957285662756) (lf 2007219) (lf 2007219))) (node (node (lf 120407194837147) (lf 963877533110681628) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564857) (lf 7084360466799689891884) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 8190993956846249820172) (lf 14832853149) (lf 14832853149)) (node (lf 17114816699) (lf 7305703371390492999706) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342749213) (lf 136347495825475) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570810909) (lf 1112497969007476748) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307497435301) (lf 8707745985290935238668) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304359002305) (lf 8560181050895361425440) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 89464347826477860678582308) (lf 136352327729216) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115557171377) (lf 15972810803) (lf 106115557171377) (lf 106115557171377)) (node (lf 2056427) (lf 8560027918612425900046) (lf 2056427) (lf 2056427)) (node (lf 3424567) (lf 8191246178216592326704) (lf 3424567) (lf 3424567)))) (node (node (node (lf 94568470126724) (lf 3187075) (lf 94568470126724) (lf 94568470126724)) (node (lf 35737416622121) (lf 9297870667660967264284) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269653364932) (lf 1153057307447263300) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131061) (lf 108864268189756) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477261) (lf 1135014319756378152) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825639465) (lf 9150539925943575281722) (lf 3825639465) (lf 3825639465)) (node (lf 14967070879) (lf 140746884644876) (lf 14967070879) (lf 14967070879)) (node (lf 141304224768221) (lf 8117459189826991996954) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 2617548835) (lf 98966247473176) (lf 2617548835) (lf 2617548835)) (node (lf 106115557138589) (lf 720654013691068430) (lf 106115557138589) (lf 106115557138589)) (node (lf 131407277777095) (lf 8781650055176219508748) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178761) (lf 8781713116566119088160) (lf 3178761) (lf 3178761))) (node (node (lf 15772115117) (lf 15435956326) (lf 15772115117) (lf 15772115117)) (node (lf 581699) (lf 738678307805233184) (lf 581699) (lf 581699)) (node (lf 130307833233580) (lf 7305793436785970806798) (lf 130307833233580) (lf 130307833233580)) (node (lf 3293509) (lf 8707746011679214305340) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155655) (lf 3260743) (lf 8781541995173441486908) (lf 155655)) (node (lf 128655344107682) (lf 138555109113976) (lf 128655344107682) (lf 128655344107682)) (node (lf 1728707) (lf 1112492472791433248) (lf 1728707) (lf 1728707)) (node (lf 69826572574827) (lf 9445615749340171108366) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9961593105864873598986) (lf 3441021) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 62126769446953) (lf 6641602571436743295004) (lf 62126769446953) (lf 62126769446953)) (node (lf 134155184283844) (lf 1112516664597741638) (lf 134155184283844) (lf 134155184283844)) (node (lf 7852564533) (lf 130854501072956) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521223397517) (lf 107213927350316) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120705081) (lf 9371972915721065496640) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612319) (lf 7231817308207136849932) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224719085) (lf 8560280126788628873242) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368227) (lf 125354526933016) (lf 1368227) (lf 1368227)) (node (lf 103915996946589) (lf 846754803257671694) (lf 103915996946589) (lf 103915996946589)) (node (lf 9076870068535266394278) (lf 8781713105571002810380) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326217) (lf 7305703376888051138596) (lf 3326217) (lf 3326217)))) (node (node (node (lf 873787397950718084) (lf 3162463) (lf 8560289157077627813956) (lf 873787397950718084)) (node (lf 15906250925) (lf 8412426949922274918424) (lf 15906250925) (lf 15906250925)) (node (lf 15503777927) (lf 1062947929088426016) (lf 15503777927) (lf 15503777927)) (node (lf 140203773452463) (lf 87971265249306) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893319) (lf 13087637548) (lf 10268893319) (lf 10268893319)) (node (lf 1466419) (lf 1144000075715706908) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1112516666208354398) (lf 1794139) (lf 1794139)) (node (lf 974935) (lf 127558113624156) (lf 974935) (lf 974935))) (node (node (lf 18144022454287) (lf 1144021519816441908) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178124558541550665754) (lf 1144031961552912470) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8634112179769926238370) (lf 8781370831999322030092) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023726687) (lf 8117306070738196004896) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 125905424130181) (lf 136350046027806) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228243487) (lf 11006271524) (lf 4228243487) (lf 4228243487)) (node (lf 13282160193960349040680) (lf 5903651735997144842254) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490077) (lf 9445615761434799013924) (lf 3490077) (lf 3490077)))) (node (node (node (lf 581639) (lf 3309929) (lf 8781695123058330501190) (lf 581639)) (node (lf 130304812884109) (lf 8412580072309605793816) (lf 130304812884109) (lf 130304812884109)) (node (lf 15705260226) (lf 1153019921904435236) (lf 15705260226) (lf 15705260226)) (node (lf 13577380161132323242088) (lf 108862389141536) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12349284502) (lf 954870333587488792) (lf 12349284502) (lf 12349284502)) (node (lf 134702591025317) (lf 963862686750916648) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810525) (lf 1153051258992459884) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 7231844337501482516506) (lf 2056315) (lf 2056315))) (node (node (lf 105014032031887) (lf 117655261069323) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064438813) (lf 12013633548) (lf 33539064438813) (lf 33539064438813)) (node (lf 130307766132963) (lf 8707655913298387664908) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023808625) (lf 8560136014899087638560) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11745419399) (lf 117659287601196) (lf 11745419399) (lf 11745419399)) (node (lf 35738221944865) (lf 14764925020) (lf 35738221944865) (lf 35738221944865)) (node (lf 8255283307) (lf 8117288046444081840142) (lf 8255283307) (lf 8255283307)) (node (lf 3211569) (lf 9445795905419894161444) (lf 3211569) (lf 3211569)))) (node (node (node (lf 122891) (lf 3359091) (lf 9445777922907221852254) (lf 122891)) (node (lf 11745419407) (lf 1035911484695953432) (lf 11745419407) (lf 11745419407)) (node (lf 14698569875) (lf 1112510067393658948) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 140748495257636) (lf 2056419) (lf 2056419))) (node (node (lf 981871590655615122) (lf 1144021518205829148) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466535) (lf 9298023798844391161900) (lf 1466535) (lf 1466535)) (node (lf 139103053717661) (lf 87970325725196) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727732019293) (lf 8781442897289941483546) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1297071879269629980) (lf 139651063988336) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 106115557187765) (lf 999897532962947084) (lf 106115557187765) (lf 106115557187765)) (node (lf 9003056068993060733092) (lf 8560181039900245147660) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304224751809) (lf 8560280130087163756576) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 128105521160357) (lf 14227996756) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115288670369) (lf 738675004706947098) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129722662957) (lf 7305703364793423233038) (lf 62129722662957) (lf 62129722662957)) (node (lf 3309885) (lf 8560280138883256778800) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 548899) (lf 3195211) (lf 8560289152679581302844) (lf 548899)) (node (lf 26941055082509) (lf 6346382606463792283672) (lf 26941055082509) (lf 26941055082509)) (node (lf 1459212463387459588) (lf 1112496870838009888) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 69826438324327) (lf 8781541969884674048014) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11678236815) (lf 3408255) (lf 11678236815) (lf 11678236815)) (node (lf 11216124835161333678124) (lf 7084360458003596869660) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5839052823) (lf 1071965574978715718) (lf 5839052823) (lf 5839052823)) (node (lf 16712114389) (lf 122058944790596) (lf 16712114389) (lf 16712114389))) (node (node (lf 121506572230797) (lf 878300895061114926) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526453) (lf 8412679184486756958292) (lf 12953526453) (lf 12953526453)) (node (lf 2105567) (lf 8559982881516640485388) (lf 2105567) (lf 2105567)) (node (lf 139104664527069) (lf 8560289133987883630618) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 29140078370853) (lf 138548666662936) (lf 29140078370853) (lf 29140078370853)) (node (lf 7084401006900703232156) (lf 1112510063769780238) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1908841) (lf 87970459942926) (lf 1908841) (lf 1908841)) (node (lf 3260685) (lf 8781442902787499622436) (lf 3260685) (lf 3260685)))) (node (node (node (lf 565253) (lf 3318163) (lf 8707908145663846449220) (lf 565253)) (node (lf 12684992653) (lf 8412471985918548705304) (lf 12684992653) (lf 12684992653)) (node (lf 1908935) (lf 1153019921635999776) (lf 1908935) (lf 1908935)) (node (lf 139654017630382) (lf 107762474844186) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10671546503) (lf 13087801408) (lf 10671546503) (lf 10671546503)) (node (lf 417811) (lf 1026907583976079390) (lf 417811) (lf 417811)) (node (lf 6241869851) (lf 1071978769118249054) (lf 6241869851) (lf 6241869851)) (node (lf 2023639) (lf 127558247841886) (lf 2023639) (lf 2023639))) (node (node (lf 52229017165839) (lf 1144021520219095098) (lf 52229017165839) (lf 52229017165839)) (node (lf 138001394393243) (lf 1135032458745348196) (lf 138001394393243) (lf 138001394393243)) (node (lf 59930162520101) (lf 7231862344203410636812) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304358887647) (lf 8781388857392947822624) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8412526040113757855906) (lf 116559507521576) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575599) (lf 11811577904) (lf 12953575599) (lf 12953575599)) (node (lf 15638257893) (lf 7231817309306648477710) (lf 15638257893) (lf 15638257893)) (node (lf 3244321) (lf 8781541981979301953572) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11208351879) (lf 3260781) (lf 9445804931310846591046) (lf 11208351879)) (node (lf 61027123601455) (lf 9371810764144247308312) (lf 61027123601455) (lf 61027123601455)) (node (lf 7449862223) (lf 1112496871911751728) (lf 7449862223) (lf 7449862223)) (node (lf 958563) (lf 129753110380576) (lf 958563) (lf 958563))) (node (node (lf 32437673631771) (lf 1135014318682636312) (lf 32437673631771) (lf 32437673631771)) (node (lf 1098981675520925874) (lf 9150611973642008690728) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1567320846287716436) (lf 78074720927756) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 8523833403) (lf 6493992588950267789338) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191075032088930599054) (lf 1117018065000661092) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738221977629) (lf 720652909616037900) (lf 35738221977629) (lf 35738221977629)) (node (lf 134706081112293) (lf 8117414146134136815628) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889590849) (lf 8191237162221244547104) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 3288670247) (lf 139649520484396) (lf 3288670247) (lf 3288670247)) (node (lf 70922862469153) (lf 15570722920) (lf 70922862469153) (lf 70922862469153)) (node (lf 15906726115) (lf 9445453619753585475598) (lf 15906726115) (lf 15906726115)) (node (lf 3391797) (lf 8117450194722365145136) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1206988890263601156) (lf 3252619) (lf 9445795942803289505896) (lf 1206988890263601156)) (node (lf 131403384938639) (lf 9298275989428408090648) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933445) (lf 1044942877702815812) (lf 5704933445) (lf 5704933445)) (node (lf 1859763) (lf 120958090969136) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 878300894658461736) (lf 1286173) (lf 1286173)) (node (lf 2023615) (lf 1116987273641852972) (lf 2023615) (lf 2023615)) (node (lf 69825364418639) (lf 107761535320076) (lf 69825364418639) (lf 69825364418639)) (node (lf 68727329366109) (lf 7305793443383040573466) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 106113677910169) (lf 1144050657881211000) (lf 106113677910169) (lf 106113677910169)) (node (lf 103916399665325) (lf 1112519959240359948) (lf 103916399665325) (lf 103916399665325)) (node (lf 61029942616163) (lf 8191345237617185357836) (lf 61029942616163) (lf 61029942616163)) (node (lf 3162371) (lf 8560289137286418513952) (lf 3162371) (lf 3162371))) (node (node (lf 1044931881915957412) (lf 126458199326806) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7121298999747529801888) (lf 882790197346467866) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13429734148749317144620) (lf 7231970431693979353102) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440961) (lf 8707863098672456384560) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 8707755023276515573828) (lf 1335429)) (node (lf 59926672416781) (lf 7895909108658213191704) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295801989) (lf 990890335050367008) (lf 14295801989) (lf 14295801989)) (node (lf 110621361578709332567834702) (lf 8707854072781503954958) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10403111059) (lf 3309953) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 864776897878818844) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108003719927611542) (lf 999920075568562268) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549813) (lf 140750642741316) (lf 16980549813) (lf 16980549813))) (node (node (lf 121508719730829) (lf 878304193998700596) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953526441) (lf 9298185950421209350228) (lf 12953526441) (lf 12953526441)) (node (lf 2105505) (lf 6493974566855176880140) (lf 2105505) (lf 2105505)) (node (lf 9445872513900345131228) (lf 8781695098869074690074) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88253503491431971867082756) (lf 105563585773596) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298010295745849426076) (lf 1153019920428040206) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 66528037642343) (lf 107761669537806) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211535) (lf 8560136017098110894116) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 8191345269503022563398) (lf 11074117765)) (node (lf 97318390243469) (lf 9371702677753190219800) (lf 97318390243469) (lf 97318390243469)) (node (lf 876623) (lf 882803944261713956) (lf 876623) (lf 876623)) (node (lf 62129856946225) (lf 127553684439066) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1253401) (lf 15436636262) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 810740299420041256) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 1071984266676387944) (lf 16846135515) (lf 16846135515)) (node (lf 113643749955258445950943288) (lf 129757942218856) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86441664369572064459407374) (lf 1035935129564659776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 1144040757645934694) (lf 1548349) (lf 1548349)) (node (lf 64328745918533) (lf 8560027917512914272268) (lf 64328745918533) (lf 64328745918533)) (node (lf 9445881521099734106302) (lf 8117360113933724549152) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8412526040113757855876) (lf 136350717116456) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325087) (lf 12617932860) (lf 12819325087) (lf 12819325087)) (node (lf 16712016101) (lf 8559982882616152113166) (lf 16712016101) (lf 16712016101)) (node (lf 3522851) (lf 8781641061171104284708) (lf 3522851) (lf 3522851)))) (node (node (node (lf 891803995751956615) (lf 3211631) (lf 9445732885811436437596) (lf 891803995751956615)) (node (lf 11879702695) (lf 9371900836136794882072) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 1044931877552939056) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 103365099356196) (lf 2056437) (lf 2056437))) (node (node (lf 85232590957989897477251082) (lf 878304192388087836) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 516135) (lf 1116985074618597416) (lf 516135) (lf 516135)) (node (lf 1567320846287667228) (lf 6936615359831718608908) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 16980598971) (lf 8560027925209495666714) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140077751713934) (lf 1117019164512288870) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311901) (lf 1112492471449255948) (lf 68723839311901) (lf 68723839311901)) (node (lf 128108474179749) (lf 8117450174931155845132) (lf 128108474179749) (lf 128108474179749)) (node (lf 14167680481138641338432) (lf 9445615759235775758368) (lf 14167680481138641338432) (lf 14167680481138641338432))) (node (node (lf 7046766629) (lf 116561118134336) (lf 7046766629) (lf 7046766629)) (node (lf 106115691421857) (lf 15839158380) (lf 106115691421857) (lf 106115691421857)) (node (lf 16846282987) (lf 7305649321597894688782) (lf 16846282987) (lf 16846282987)) (node (lf 3522869) (lf 8781532981377116962864) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10470137988) (lf 3449251) (lf 10470137988) (lf 10470137988)) (node (lf 26941189365801) (lf 7895918118056491204636) (lf 26941189365801) (lf 26941189365801)) (node (lf 7852433477) (lf 1112518863486812228) (lf 7852433477) (lf 7852433477)) (node (lf 8389599349) (lf 130853695766576) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025421) (lf 1035935127954047016) (lf 33537051025421) (lf 33537051025421)) (node (lf 9076653869361316282518) (lf 9298023803242437673012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12913288357382309134366) (lf 127552744914956) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 114852675792889672658419772) (lf 8707745992987516633114) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12953329817) (lf 86871619387416) (lf 12953329817) (lf 12953329817)) (node (lf 139100906021037) (lf 12013649934) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563847118798886) (lf 9445723834631716569100) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3416479) (lf 8707908125872637149216) (lf 3416479) (lf 3416479))) (node (node (lf 11745468579) (lf 139652339056726) (lf 11745468579) (lf 11745468579)) (node (lf 9445602264933327044768) (lf 1112516661644951578) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104127639781) (lf 8560136005003482988558) (lf 139104127639781) (lf 139104127639781)) (node (lf 3195205) (lf 8781713125362212110384) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3244381) (lf 8560280149878373056580) (lf 1597575)) (node (lf 59927477723149) (lf 9150287705672744402968) (lf 59927477723149) (lf 59927477723149)) (node (lf 12027736550504854511682) (lf 1112511164489383968) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 110621361578709332299202606) (lf 8707908115977032499214) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2080563219) (lf 13087506460) (lf 2080563219) (lf 2080563219)) (node (lf 97318457409704) (lf 9298185919634883772444) (lf 97318457409704) (lf 97318457409704)) (node (lf 8120885273) (lf 1112518865097424988) (lf 8120885273) (lf 8120885273)) (node (lf 9298276040562678857908) (lf 129755660517446) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8117414157133615939724) (lf 1035935128759353396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16711622825) (lf 9372081013107238862932) (lf 16711622825) (lf 16711622825)) (node (lf 15504023779) (lf 8117288045344570212364) (lf 15504023779) (lf 15504023779)) (node (lf 9335178535360133824700) (lf 6493992592248802672672) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229436579) (lf 136349911810076) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592287) (lf 10737836064) (lf 4362592287) (lf 4362592287)) (node (lf 62129454227497) (lf 127552879132686) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326223) (lf 8117450188125295378468) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1105927) (lf 3408231) (lf 9445723866517553774662) (lf 1105927)) (node (lf 130304007577741) (lf 9150359763266782461976) (lf 130304007577741) (lf 130304007577741)) (node (lf 12175328519692063621130) (lf 999897534573559844) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 70926084186217) (lf 90170691190816) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 466969) (lf 16913031292) (lf 466969) (lf 466969)) (node (lf 11363716799950966136882) (lf 8486457129393218813992) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967070875) (lf 1153049056546578536) (lf 14967070875) (lf 14967070875)) (node (lf 9445854497302812360888) (lf 140753327095916) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88521357582479) (lf 1144021520621748288) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311931) (lf 135800021213210) (lf 68723839311931) (lf 68723839311931)) (node (lf 107598678076773038304280612) (lf 7305703363693911605260) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 2105473) (lf 8781442900588476366880) (lf 2105473) (lf 2105473))) (node (node (lf 6912598055) (lf 98967589650476) (lf 6912598055) (lf 6912598055)) (node (lf 17114325151) (lf 16577495108) (lf 17114325151) (lf 17114325151)) (node (lf 1117020816129425576) (lf 6493974567954688507918) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375401) (lf 8781650068370359042084) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1188972293469028356) (lf 3309935) (lf 8781713149551467921500) (lf 1188972293469028356)) (node (lf 97318524477583) (lf 9371909843336049639448) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698586323) (lf 1112510066856788028) (lf 14698586323) (lf 14698586323)) (node (lf 2056439) (lf 122056797306916) (lf 2056439) (lf 2056439))) (node (node (lf 120407060603027) (lf 1026927927893983260) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515687) (lf 9297969755648862617644) (lf 1515687) (lf 1515687)) (node (lf 139103053766869) (lf 8559928838321111941132) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846119099) (lf 8117360110635189665818) (lf 16846119099) (lf 16846119099))) (node (node (lf 35736342749209) (lf 136352529055856) (lf 35736342749209) (lf 35736342749209)) (node (lf 95507501207548606221221916) (lf 990868890009886732) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 134705543946405) (lf 8781532961585907662860) (lf 134705543946405) (lf 134705543946405)) (node (lf 17249067257) (lf 8707755003485306273824) (lf 17249067257) (lf 17249067257))) (node (node (lf 97318121824421) (lf 138551351017536) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557171361) (lf 15972884590) (lf 106115557171361) (lf 106115557171361)) (node (lf 1941613) (lf 8707601871202370748430) (lf 1941613) (lf 1941613)) (node (lf 3473719) (lf 8560181059691454447664) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 9371657643955939688476) (lf 62125695688745) (lf 62125695688745)) (node (lf 120960574963908) (lf 990900781685899334) (lf 120960574963908) (lf 120960574963908)) (node (lf 8389566565) (lf 120958896275516) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129505521677) (lf 1144021519011135528) (lf 51129505521677) (lf 51129505521677)) (node (lf 3825639449) (lf 954868681635692608) (lf 3825639449) (lf 3825639449)) (node (lf 17114587351) (lf 5903651734897633214476) (lf 17114587351) (lf 17114587351)) (node (lf 141304224768189) (lf 8191246166121964421146) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6644080675) (lf 102264782405656) (lf 6644080675) (lf 6644080675)) (node (lf 139101174472885) (lf 1112477078420455438) (lf 139101174472885) (lf 139101174472885)) (node (lf 131407277777063) (lf 9445732841830971326476) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211529) (lf 9445795903220870905888) (lf 3211529) (lf 3211529))) (node (node (lf 15772115119) (lf 136354877866086) (lf 15772115119) (lf 15772115119)) (node (lf 680003) (lf 1112479278651703328) (lf 680003) (lf 680003)) (node (lf 138554371817644) (lf 8117450176030667472910) (lf 138554371817644) (lf 138554371817644)) (node (lf 3342661) (lf 8781532987974186729532) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p35750 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x740d651e384da17648f1520790ba1e0a902c0330a621dca901c3cf13b5480605e8060a3ff04a48fec0bd02c91e06092808a80c721bc3c0806180c6000403051fb88e645aa8fcc2ed07dd47de149878110de1f228fac78f239205aa8f9c185036547c63fb87aca3df10242ed8446a3db17742ed867282df28740b78a96a3d709b48e347b38fd21eca8f4d1e7088d45a63579168a3cf175c2ea8672a3cb0f1c0b351e38412007404851b9827a46e284cc473099d212e84c884aa3c3008c22351df897e03a28eec1890411472e01b91caa3b7102433951d98bb208ac88a51d7830a08028eac1850359474e0838076a3a3005407551cf83a234c28e6c22b21f5470601b818523811f9642e87e48f271fa43c951cb845601f28e4c85d0f611c262ec82090e12081240ec87f1039471e2ec862ca38b004c04551c38bb2111a8e0c22b035946fe13691bd8bb244528ddc5d9041146e625f80e6a36f00ac03751b585ce19bc2c351b3805e14d40eb8847908e10423d0c06d0f121e2c43e887f0f421dfc06a800700b946c6132808ca35f00ac02e51ad865603a23d2c85d0f491c260c282488dff1bfc3848672a1b7074c86d51ab865a1b828d4c1850361469e8cd806ea34b08d414d51a38de6087c08185f1211201c28d0c5f1233f2144411519d856e0ad4013519ba11217c28ccc1d1032d436601581db21b1465e136808c8f9720bc3e55195827e050417b5193837a41d2428c82f10a1464618e80c8a31f02b424a512f8d560ee489747398d561ce28c6c31f03e5462e36486a30e861834395431385620c4c167518980b61e563ca887d0ef9461e68b80f91e6d205640a843ea30b0ecc1f850e98d5243a28a4c86f0f011b1635486c49117452444551838f2e460643f884aa14b1aa48525133a2660afa8bfc321214945f607f8ede864f0aac0678326a2f70aac193488d911a222a8bcc4b1026203528bbc2ed07ed45d60ba83f4a2e7459403751718f2e1fde43f87f6a2df2004424516da1161e228b5c3fb22cf00cc8b3806ca1d316f4874516988ba125a8b3c40f22cb1e4c3f487fea2c7201443787988fe31fc43f988888fa321dc3e847e1911a1f828b0c0f91c5d457e0e18588a2bb391467780f11c5d456e67d87cf81e238ea3bbc7770f9e0afa8acc5470ce5455e0a982bea2ab1aa42dc86bea25b1aa4896515387620fda8a8c6690e35453e1de862aa127077416c90930f7d04ce09990ef85b243bc3d447d782063a0a3bcc7790fad0afe15482bea29b1aac3688734a29704c47135149911a21c23e1c8650f85451e3f7887590ee21d28a2c6930e350b4e15882d2a2870ac418782ce9c5b03c47164153a26221ca0a7c14f05da054a8a0c165227f1e2c43f87aca27b38b407c8e7ea2771a5c38d51398ef21fc289bcf071ae203c47b3484390ca210a433c6a90d220c5435f477b8ef6219c32951358a3e1622899c7ed226322143e7512f8dba1ce23ecc77b0fb20b6241ec88d107944b634586be90c72194431512b81fe389a894c66b05ed449e34d82d087a31fac1e85125a246339c07a8cf2a24703e40788e48a2430acc35586dd0ce50b3615882cc85a30ac4168511f9faa1ba47e7511d8d960c961558324a23720f444687bea2331b4439b51178ba644560c282028e4312e407342cb85620b2a38ec7210cae1c72889c6a90d1a4392888c6930e3e442e3338562949b1aa48854a479492291c2f28a4ca21f1a5438f510d85b2424c3f550e18d5243822b5c6ad038a14942c345658cae19a424043f98aca19642b540cb88e6366a061c0cb05c2030a1fac3f905ba0fd2885c31f0d1e1b0a884c2dd05d607c2584cb0916721d1459d5107822a441601c8076a2071a642b051018ec60ecc39c43e9863a07ca0b7c31902de03221edc3e907b60bda87fd0d10a62211e3fe85a70eeb1dd442350fd848a43ee01b8078a1f3433c87bd0d121eb21343fcc86f0ff143ce17583f0a1e30c6c36248178fee21fc40b50ef90ee1f72876c6a921d143ae01c8078a1d30c7c36248458a6218fc59644878b5a212c43f884488ff11fc32d8486a1cf195c334847c846f08dc03c41f58386162a0f7c1ef05be07d2872c31f0d85438e19086c4a1c30c843614a5794e2297c24d8a56a1bf072428f8586a1bb1a3435e50db8062083c86cc06f21af0a3486ac78b10fe1f1a869c25d0c5543461fd8531005e10423b9c06f0f1a1dcc3fc8410a19f14c42f750cd861e0fca865c78f2193217441050c787f614ec20850c587f614ec01a8410a18700b40eb805ca183174c22350bf8b9a111a85ec1890ce542ee11985fca1731ff43ddc82f0f7542de25d8672a16b17342fe50b3809642c61288084a15f12fc22350ad8de617ca037c06500dd42ae00b90a0a15300d40e890a7808e0172852c68b0d81428e1198078810b019c04250a1844a01e284fc25b0119427618c83f6a1372214434480190fa200284cc87f0efd425e31b85eea12b0b643e69093911a1f62848c04b0109421e1df86d1210d423e3c4908d90fa1e52845c87d0f414226428882f0f211ee643787b8a10f1aac281875b0e7142161dc86dd0669420e3558627210307242c64ad5a1022ccc2cf8ad4a10316442ca8ad6a0ff070c2c3507d8b22146c29f507b83d2078417b507980a610aa83bc2fb06720f4a83ac51b0aed291617d83051489) (ReplayFast.packedGroup 6 0x4c562e9822704054c4e105806ea62300ac0eb92cd24ea46ba987c4c10ce54c36922806ea61741ec1f382a2a61309b488b5307907e209c29f523d8bf61c3e3878701249648f43395305a5fe48e2981c5cd047217f2980c20f21524bfe92291b6a5fb082c97dc5d30bf94be611685fca5ef0c4434e82cea5eb08fc87552f380820172978c1d124a14bbe01d855d08354bb6368873ca5d70ee436e873ca2b3153c8ac52e98c764362973c51f0b0d4b9629f883910194b8e3ac871a85b3210c16c52e18116013417b52df8f721e3403952dd88ba125294ec45325394b6e0ed805d24ea103a96cc4af01b14b5e25484d0a5ab1e4c03652d38f1201b2968c40f259f20043fa52cd8a6a1042965c52908214b262a985fca58f092c88b52c5876a4892961c4f3258320b440352bf9006490c03652bd90021df295dc02f25731fe494952b78bde21343fc8410a56b1b7c19a52b3815602bc01352b1a11a020a3d2c7a50f36020a957c48309d14ab637486430be94aae1129254a55314cc2d352a78dd2190c2f852a5805a074402e52a3a4ea1042950c48d0efa2004210529f844a43aa94ec04121614a6e2cf805ca53311cc209529784b6023a94ac033252711cc20740d7895e035a948c43d09a54a3e2a6855f0ce54a3642f861aa517422c25780d5001a1f6a944c57108454a1e21192858c364a0e42f8808a503072c02e5271805601b2913c033081d481612d82a2a3f701040415193842e46da8bcc265011d45ae020805aa2cf0104042509380a2465a83bc051012141d60258897891a1082442c251212120ce09888331107001c041487f8b86094430e487d8096108243bc051011521be0208789211a0212436c02b2125211e1fd884690d7197c913486980ca459a432c06523f521761fd920490ab01948b5477387f61dca419c06922f11fce35291928d6f1a9483a45798d4a15e22bbc6a50aed103e1fd840e88270fec209440d87f61032208c3fb08211a8635086b68e5b1a8c396472b8d461caa069c06901a5036603480d881af01a406b441f87fa107a211c3fd0845035603480d4810f019c04342bb85520aea15ec2a905790b0615482c08103019c040408380ce020a210c3fd08411fa61cd907680db0194036407180ca01c2039c06500e506063f981808ca721dc32947b790ee1eda3dec7e90f791e7e3f4879e8fbf21fc3ef47a790661e9a41cc865107120de44288688ee322143b8482f910a220a413c885106d1f8e44287e2903320bc44b47e7905e1f9a409c85d103100464378010900b21bc40247db90fa1f6a3b7c87d0edd204643e8854901f21f4413465390d6194a406c86d0ca510fe408843e8fbf203c21f47dd902610fa3edc80d087d0b663ef82d88f6f1f7416c47b58fb60b620c0c7b703011dc63da818080231dc4008476f8ede0042848c44d00ce42428bfc6a922fd462e1d4918aa2bf1ab48af518f88ca463a88cc6ab2231455618f9154a26b1ab489a51018d564402871c6a921c5437635490dca1e31aa487850e58d52439286fc6ad21bd07d635681f4885710142155079880a41e239ac6ab0e6929161838a448e7b1aac39e47378d561cda234c40708d11b0e35486c28d7f1aa435f46bd8d521af239dc6ab0e751b0635486c0859f0ac416745898d5a1622840c6ad21011636356858c8b0b1ab42c2507f8d5a41fa2c3c6ad0b0d162e356858a8a4f1024293441b8806106a249c6af09251256357849489331abc24c51b5880649c2332c6652369445e1169116a22716e4889527f84b649f609d808ea4f7014484f52798c3a13d442dc85b105b217441652778442445293ac7f70efd49ce11081b0a45b07940d8478b80de1e2c43f922ca4e300ec23d855f083549be3938b3aa49712dc925526d8d6a2802935c48d087e1084407887f1005097e12f82f690bf20bc42f52698442096c0c28201222a177419a808ea4cf1c9c30e526584ca18aa3b9c033043a14ec3b952638dae081a930c3d904c60a8a92fc11524bb089403d525b8b861872849d1af00b60c2484945a58ae2169288dd11b03b9496624e805a8f0f1fa43c352578d261c6292ac5d904ba080a929c6f309a5494602391aea49f02f40b5509b808e486a0dbc2d90ca6426c3ed41af836e005c0d7426f809e09bc046524d88be1312925c4b50ce5481e0198772a33f467c2f947a390fe1e8a3d8d2070f61492618b83eea3bb176c8ee5237897e052491b4d059dd6346468280f51a9d3bae92480f101fe3baa924cf4501f23b12923c1db00c149163bf924390fe1e2a920c1a303dd48fe1e786e913bd48f62038446a4770f3c74452398056483a800cff90dd24002842c2b321092086410885d0ff548de07392358036022a919c6db0e7148c637985f0a1ab00ac0ed806f21aa0a4a3d0c02b0f4148be13582f6a45b1dfc02d522b8d5e013424c4d0b8d6a35e219ac2b3076e0cd267fccff01fa03cc0808d0a9d9309b40484cff9d92040c07d8cfe9d93347c07b8ec8a4531bcc4ef52278cce175c2c48630a44b0acc19a522384da176410152218dd61bcc70d44978d5e125a0b1d1c902c5487e1e3828ea43b1e2c43f877f243702f402d52198bba19ca90bc1fd088d48561159213830a081a420c877108148462ec8204a413004c904520f83b6429a434c8690ca54836048801b01d9482e00e81b0a413)) (q (ReplayFast.packedGroup 6 0x104a01805c95132a2456d834f15c12b8ea3d8d3e95bf52845738adf06722b8aa50d4a115c20d1456e54a1867e0d4456d478b80561e2aa4fce0d02623c02a4ed0850c61028e05380a3004d526e842862ca93300bc02d5497806601ba8c4c04123120212a4ac1d31599524e2b0822d0acd20ce845908d08a220caa48d36f1d21431e863916500e5523e294936ea91b151c925536f80664dba8d9c0ad004d3f2e24a842a9f330ad40c4924a9f070fec8d94d519aa23e64a46821f043a3e0a7cccf991f9608647c64f998426083c7cc4d5199d652346a8820d1a7134de69b853b1b012a7e0208080952b0eec1db91ba95232a7c54883451529523610b8211042a34b29e1c67d2785522e43a8860a9131f844405487806645cc20754858d5a1aac3145483888a01f400b8206a5b700bc96d548188820ba4a3fc057233951f62d79134a8f712346a154798f1201ba958c04125621e22441c88301a94ae695c878c89a3432c2685477840e080c1da826905ed51d60258422a8e751648db547181e2085c038546f888a038c104546d86620ccc39b546b8066501aa34d0c909ad519e08b9465847601eaa31c01500ed466e8cd8072a8c3096c1f082a0a8bf08cca2ec5d3040d135641084d4a73f1124246939ea8b704ec0455459805601048b38083235e016c1d3809d04ee06ec436545781d651560108206a8a7011c210545181f2513e019806ca89b072c8d7544b865603aaa24c7c31019511e39d873505ba195c36050e58b7a4392a22c1c90b0d440636884ff22011b4e36986d5088d0ea61d4872aa887004c00e81b484e309c4a20c141011d4fc6018853327e1481e1fd9206a87f176493b543d8da21d6c38b517b8d9e45eaa1dc3ad244950e60ba837d07e550de028808ca86b1b2439554338d2e1b5c91282dd076a445c16654318e8a0e841ea542f81b60cd2a16c5cd0bfd50ae3688738a85312a426954138f1a490c3fc90c728261042a13c4b3088d155e01d81850aae48b2a12c031043a01ba9f9c3fd27e5508e25484f0a84315c4a0e541f8e5e18baa0ec5a70eea2022934d27f24d1506e1108185088a12e425b9115040e09649125419877e1cf2a0bc03f01155056272807a846f00dc11b5413808e1dfc401805b00ba108c184911aa82317342fd47c183ba1f0429f540f888a17f23e0c8270f81503602683daa8171a848a383d2a81300aca03c0ff00d9501625c80eaa8074ac43be5401a192133a9a5c6030bfa1b4c9a553ff80221e329fec4450bf54fee125808e8b9f17442e793f988f611e433953f787da0a929fac12701051ef63de8852a7e74a242e193d2a7e317bc844806ea7df12bc3ef53ed828645e23e2d08d0f894a4e0179292a79717343165171a2e21042999c69b27954a362ec93328fbb4a343ee53eb80120172854c02f21514fa636b9224a78f11cc9e353e584224f929f3c02d25414f962e193d7275142e685c8198a7c700bc9f0c47327574eac410840ea7bf072c14f53dd8f0e01729edc25f0297052c04553cf803a080a854d3cf21514ece25e93b2a7b312f425d93b8a7af21443ee53d5806a14ec20953d3900a10fa9e8d3ab1036207c84587f901aa000c20753cf8efe14ec3fb8410906304bc228804b091a13cc41893cd8f3e4dea9e5c1a905994eb605e93ac810f094404353c7a78e103a858c45321614f260878076a78f208496b53c58dd2135a9e1c3010d410ee636e83b90e6d4f0641786f6a77f08fc03c53bd9026201a886d10d07a51ec63d88164a777130c26093b98a92156433953b7895a06da9dad2d726f61e7c41253b38bba111a9d8c44d275f049c8fd53ad80824e0a9d5c47309a14ea629d9096a74f02c424c50978b86425a40bc40f102e128a9d2c6930ac54e8e25990c0a743113c3ed539f81e212c409484f3105220ac3d1880501aa001c210425f8116097c046522f84ce48ba9cec49d02c94e6e0a5814d05ed097e1dd825ea733119424b5397a72a426a950d09b008e112495053958efe490c938539385ba05429c8c129096203529c7c56b08554a262259288a71b4d34223511b837a446c3f9521d808248729c5c4af024e1e9406a5389803a06ca9c3d24521354e1620290bea70704bc9bd938182ca4dfe8e4879aa6fb1df4846937a80ab015417b537b88a204bc04153298ba64ca29bcc083211e01b2939c18524e542be2e690aea6ef1574981537583ae429a9b9c0bd22d54dc6019853126df4d44036536d8bb242ba9b5c203040e07041da8272a6d300e49b25367848a00dc03e5365846601f29b1c23300f54d863ca805ca6bf08fc03d535d841e01ba9adc1890a4d4c8e3489322a69f4d3c8485355891a4d529acc25704054d5e2288131010d4d562258571083d4d26019820f26914d4e0379351a2ca10429a7c797248601ba9a6c5d12697173c339526f8d6a49ba9a4d17325994d1e2ff84470dc6129c26a42d38d360b4a9a2c7f725954d0e0c48566a68306b40d8855b059d4cfe35a86390b594cf6211824b0ada18aa99dc805103d4ce625c90c0a66f1dd42d65335a49619cc2e88446a66709b410453318fbe20a2997c403088d4cb6261833301d54cae2289166a653089c2fe5327a53a4c963ca8058a6470c543605321804206c298fc453258e021298ec42322c6424298dc4b70972489298cc20f03a246dc98bd245235d) (q (ReplayFast.packedGroup 6 0x540ea81878cab231ffcac7c78721354df6020937d24354f760ed93dd21a11e0601f8780a42f043c25c807700f6005400c921701d556361228600ab171a3c35e5589a67a1df28f4c40308f213648f453df84964f7a869c5d921a5561e0159239248a205aac2c3fd095211243ed55838c5618bc1df85d70a061ce2ac0c56d084555fe0618978aafb011c44b557b808e1e244008896aaf3174c10152b581c64ad285cd0b9082155de2288082aaeb11ac91353dda7ba1ffaab9c06700964fca22ec45d09254e8625493a0aae3170c31985eeaadf083c039486b90d648920a9d55902a64f0a8e2d1c500ed225e2248896aadb1894223543f84ba50faab5c6cb0df155a633f86cb0bca1bdaab3c687057d341667f8d048d6f06fc30586b6aacb1f8488e55638fc21f32ab0c4e5071d557e71580f919d5502e18185a30cfa1d4ca0550e58d1e4392aaec6770b461a82aadc683057d556633e82bcaaaf0c3c166c69705991d9e3b3831b2149555635a8d80aaa71a2c35e55518d2e1c62aa7c7d1057d55361de873aaa971d14364872caa9343b40d952b1a56249c2aa3c82f10e553ee22994faaa8b0ef4a1554eb895e53ac8b68070a72b00ac020939500b9550e188869b034a0b42a9fc6912a7d55061d883f2aa7f0c54361553d862a1a44166533d889a4cf2a9dc07306c61f943c755398e1a17faa9bc7150bfd54d63fc843e8153101420380a88eb31d64852553386361d848c255318d1e4382a97c1c904e554b68b19288aa570e041fa552981fe01c2a93c28d06060a3a7fecffd04263572544c22f1511549608b9504aa4700c49ae55218972512aa8fc7130ce554760988adaa6c34d8494e551b81e201b28d6c4b9022246b2a8cc2f7245e0ca4100551783a2083c14954a9808652a2a8ac04300b1544e16181e70359544694e82512a1d38162288e04aa1f1f14146550d845e01eaa82c0372a09542e117807caa1300dc1208078aa0f0f1c9275505848201f2a81d14924011dde3da86870eed18c62ec8630a9f753ec042550180964a22a7fc265286d535e11294d6a807500c02d54fd824e3bda905c013241553ee3ce885f0c394dd60169374a9f3112c211528588964a1421154f78b0a162c33391dd23de0bac25f9224a9eb147c2c254f3a57a017aa78c20129df008407554ed81da008410050a7808e429c95e928880eb044c03a54eb81f20352a74d0cb00e1539e12185d3267153962ad854b0ce549e6045808d024a092c93c54e38de6170c8cd54e1837a15e628d8578a9bf03bc9b754dd865608128f0c4c3065e4782a6dc22d2425172e2e185cb25c953662a9824521694cf6025908d10024cf404254d784b601e4009808ca9ab091c03d53cda0ea012c9e6880aa9a7011c24692c30841534625780f501a9533e08084a924a553361178078a99703f40395363808251640c891aea62301049885339830a0cac1034423808e108a277d3630a2a13bc9b1850b1d6611242168ea0902f085c0374699a1363a82277d36309de3a84224850b1d6513be74a8e51005e02f42778cfb085e3ae434c8e7703b601843bf87f721a24b3475e90fd1cc91a6601782371cca4b340eb87ff0f0e0182277ce511d2a030c202842f017a00bc9b18eb9267239dca658ebd0d3203c471d84b9088e17442774699817a00bc036936f0f1a4524030859f131513be75c936301de03f4743823d0e2a180c274869908d6142c28986bd102e3acc39a8ec109de1ad453854cb805e1dcc9b890d110ba399407880fd0ffe082c71d8e870f0e0cac90d81850402010412d8da2a67300bc9b181db00c21dfc92187f700da43440788ebd267238eaa64c02b01fe4e5aa63c40f298b20842675363a6c63a842248eb31d5614442878e51018602f44c594c508623a5423f8473130553167608eb90d6a263487490dd12f2167c4c352998ff24a62a5fc45d297302c424a5363a9723acc75594c50052531c75e842d1d2a11cca5f840f19f61fec86492d701de4d8aa63d4c5298e10b474a54c7805210d423994bf081e33ec3fd90c925ae133c07786f300f608bc74354c5885a3a5423994bf005e103c67d87fb00ee432407792d6a97f11cc2288da30056103c3fd90c925ae03fc07c8e511c7604ec43b54b99d5610d4a5c8ebd297e531467d85110a1e394476080ff0dd2134c412879328115316a628435085a3a5403b80ef27c5531675e85110a1e394476086e9298a33ec01c803701863a5473280bd08e614ec528842f07f153160148435298703fca60c4d325ab4b5441254bf885a11faa5ec09b08d152ee34a8480a97310b420285d3088e12fc71d8eab1d2a10d42888e5101ea4f8aa5bc14310ed207e40f94b58ff21032a59d16d00d952c6386860287bb0f740f182a489a303fc02ac4d100e1014e0298054a95f20cc3c454ad8072106aa55c04700b552a602287d8a94f00bc9b954a5880a111aa51c0f1289d02a60548496a9430bb416e80c8a8f7209c43951e1a3c203aa4cdc99f1332126c4cd538980264e223c5c0410f1521f6226887c9c3f018c3c64e05826247ea6efc21900e52b9e27086950e2d2b8628183bf0e752a2e5458dd51bba14c46ef4a8b951614d429d8e1e951738142998e029513045c03e4359a51e0d4e01d841a868f0d4c1ac834715e52a1e5448add150e0ce45454add95120cf41a18adc95b7) (ReplayFast.packedGroup 6 0xad40da516d807e4a049054eeba10210bc2c34e2d81fa38b267fc06b19fe3baa8b2c59713f531768658072829701340a54c57895e03e42694c5381fa2faa625c4450bfd30f6027825e987709840474c3580a221dc09f825e980b1ab43578c0180a210aa5f9c0fd1cfd2fae72481031c852fa60399165081d2f9e1f083ed1d112f961f381e905492f762398bc4978708f4a9b4baf81fe4b5a5bac44b28a52d0e25887da9683078cafd436385620acc1cb435f856e0acc075419b9e4e03e476140d397ba2dd41b1851501a6082c019806f0f220d7c5a080d303362d0a5a0c51506c5066e0698231168203f40cd4b43844e30025a0c22718952cfe2e985fa86c7034c10582af055a00cc1fd806500de1e443c487bb0ede00fc1b18b3f011604ec1169199175d2cfe1b1803301a6082c037879106bf1f9c59f8b41045a0d7a5a0c0d3041600ccb01806e86c70d8c59f8bc317c90d8e0698b3f16862d040cdc0d3041600cc03787910fce0aac15485d3044e08b46258c3106c6066c3718c570bf52f0e11380d29687089c6294b3f8462034e06995728217042c09d92350e410a9e0c2960081cb15c4a7c40d381a6145459f80d329662f945e1852901ca4dbc153916d02062faa153cc5d01ee2fca072c52926ba0abc15382ad00660fec032813b0116006c01f801127fe1e34077806f01ce039410984c10dbe2d0ca728c34978752cc0698b3f17ca2f9c045813b0ba618045e186e322da54ec5f54be7967e0abc156803307f60194009801d007e0134008878d00de084c9174be587f601946258c5317d2040c09d941727fd2cfe0698515167e57fa5d7cc3b22da2f9a59fd5fd01a7034c59f92fb0a524dbc29480332be24d4c6024b3f81a652cc6258c0101fa2cfa1afcc3506be2fea5a0c1032bca301259fc5d3291e17f2069d4b32c0a14a45f28baf26de14a49ae92df01a6152c2ad82a7167e03c45a0924b29b64304196840729c92cfe2a5855b054e2cfc92594db21820cb420395d881a72fec5f380d30252142c61e52df8a524d74ae44be5ac0a14a4ad992df17c95816b0287150c055816aff95b3ab9256cc10795232c071e443dd9198ab6752cc5d7535384264d4a987c4c3261d315e2948c4b18ae56cc2a98c30ac03081c9628202a45f2d0c1539523186a445c0da81b1062248baaffcbc322da2e6aafec109027657062e995c0abd300840724be997d245b4629553b85560aa40198213020654eaa59d5e92ae5050e0a1808ea50b15c494240d3855e0aac01980f12966034aafdc2c3035d57e632b86670acd4b868ca92e0abef03fc5e155f58d5e02c417b55f38e1a50aaaf8c0fd176957be14f82a12bdb0c5c0f855eb8bfa159c34985fea5bf4b7c9b755e98ba6096c10195e7803a0232af2c0fd01fe3172af1c0f126dd2f965f2916d18294b7e07f80f117e5066e019821925be066aaf0c5d3040e536c9a15267889e499a59bc5710c721c9c59b55df8e4e2812aeec0ff26dd55ce5ee8b74a17300d485c54eb889655caa71c21f29c54e2e07a938aa51701a4945540b850e502aa69c0f929d54f3622494d295bb11349e64347868e2b729f8c21d27e1576e017921a90ff18dc43f51a380ca468a8ccc02d2331054e1808152aabb1d34aae5075889a41d2a65c02b299552061739480a8730c3ca1c52cd805a4b32964c2392591060615681808ee30ab43b855a9846256a235bc5910d6d55661809558aa970e84aa55475889a51d2a70c59529c14ce611493388aaf08842ab543386e650ca8bdc3a522f51fce2ca87f2aaaf0dfcaab54db8ba6536a9adc5db26b5463e357918ea2ab1a348aa55d9854e2f9c59f94e4a6bb00cc9ae4a0b941227843a78a0aabaf0f8415255d5859e06baae9c45322cd574625c94a4ab9f12e4ae155b380660864ad9806eab9b10149d155cb875e09caadfc65b0d8156de38a82310bfd4d769ae820f2b671e443dd95b697bb4a545e1803307f6019c15782ad00821dbc3c491b704162f745d3821d04322f545da8715263f174c2ff4bddab662ebc1fd803300ce0abc15680410ede1e248db80110f324ffc94a8bc3263e2f5410f8bb5287e2f7422985c3010610fc09280d1235a2e6a98fd31f287e2f7298fc041263d56ce1fd803300ce0abc15680410ede1e248db820b252a2f0cadf95b304262f745ea8bb50e2a50b294ac03307f6019c15782ad252a1fd4020876eab93539c5d355c7895213caae2c5c30bce186aae1c40521815706195945501c956fe03382af055a010494e80110f3156e607c95b886bf084c1af419b80660ab415485350432066aadec25d054145b607c945122da56e2addc25d29b956e615782ab25b14ffe15782ad00664ffca27514fa29e18a283fc51f0b6241faadbc2ad055200c40cd55b5807201f28ccc2ad055246621afc2ab055203f41af55b3855e0ab49ff8816ab631d948bf55af8c8217ba1afc3c706bd52660239498a75308449d455ad8972044427455ab86da0de40bc413d827a56aa194c2230652096410055ab897e042407355a98ba60ca410255a7848e01e2a96c48d089213ca859c04b089a54b485955a58aa606c2ad1c3210d81568692c8420ab3f11441259166ab3b11cc96b559ba90e1fd43ff908d0f0e5162accc4db088d565e95d878cab2b01049bd48818ef6220437c5593842e21728edc40723b5)))) (q (q (ReplayFast.packedGroup 6 0x104464cc7ff0f0e1fd484680b68273082c2948b4104160f84b4d8185065250fc0c582750a2a04e475c803308a6326494a803300da490c5e892209933326c64c964d874e01b209ccea701f22f3c5e98e3705ee04e4b264e19843e365428b8da52d3a00cc29884110fea1ff4428820b10da0fecb4f85e30dd256f4371943f07c20e5419585151c3236ccb2885111c255a7ea1f968f1b455a7621b8d9ead37077c12b829aad2f05d44ef56938b8618d42f6568f8b8618cc2f6486d886e145c4369685240d1f5e3eb8ea6ad0b14ecb47486d8416087410f969310da0f841f38f971d125a147cd825d24aa061c0f8829ead0b18fc01984110ffa21442e185ed0dd214547ca55bd81de4dc2436d693043a082cade85df08160fe4733968513f218d47e040b7808245ac8d780b7039621b40bc5693843a5a3e2988e60a8070104a0156878d5618bab42c63f13f159e6a1f9686a4431dfc3cb9458a2e30614100837309d110de28b84372442082c10e91712cf20f8415082a50496072c28a8041235e1dfc3be87f7211a42442179624acf3087c10e8e56a2e3082c10f85df03ca59f414f8e890496145438e943f1d0e00cc31a84531406459c2f59170ace318d4a00c6e9140548869109400acdf040c75654fbacee3ee2a00c5150ee650043ff8793236d50069498e5ca44310dc28b81e5244250048db87891d82423422991670496504e110829ea80309d4302858f236e2fa42178ea2a44310dc13a851524424ae611089c8a44318d42c791b717d2521c2178dfb88e63a626fac63529c53786110820697d300cca094859a57201ca21bc5171bea10dc105821d043e378c6e983e12d0a0a846f0824b0c6a170c2888ddb24ce216421788051bf510de6fa8517086e14545f44dfb9bae011cb384be980662fa46fd86e91b22426629d90c52c7a1fec21e8e25a19242626fdc03317d2378c71296790a7659bc2178e1097d3376470d968f1c3110de28a8df50a2e10dc5f483e12d092fa60198dd31d1237cca7d853b218a1ba4b1e87fb087a500221bd221006659cc869856d17d214ec862963d0fea1ffc21b88010f26108c03981031c112fa65f48dd89beb0794b3e96930416087c14f825d1bf614542e1806507f637cc94987f5274214446fa560d8a7658348625551a65a5542b3cc40f218a59e2b49c1e52cfa00ccb4b80730f1a1fe4b4956998c6a5872b4bc5151b2a5a560818d9aad2700cc207851501955a466f8957d1be95a3e29d95d8acf70f84b3d55d98c6a5762a09c44d28255a368db924522d55a2e1d391b6ad131bac07b919aacfb0f84b3e46618cc21582b43c45309dd0e9e22980410f121e348469149010602141d3805a90db21b414e568584ba59eab41c0650ffa1fd43ff88510fb61e4c2f984cb00e55a0698780ecacff1e64402907497d300cc239810317d159f611a82a4a9c7040ca71567b84460a82b3cc4731bb153ee2398df2953f010401985c308a62a7ca7d567788e6521a54fd1670bce45c2436c12504962a7a1d3c09d074e094c4365675a2ce092c110829cace715f48695639ac721fd2b38c8971bb559be01987ff0f2601cc3fa806507f6170cb1884cb2c7959b607f966b8dd2134ab34c4731c91599e35186a50c2d1a6601986991ca1568602395a09903301464052198412477490c51e3a10a478ab32c1d11c3e548ab31d4e12a96186292ccb75008e4962b30c0f102c9433e2e18633219d597e0ed90a69537168454d50d78392162a445c88b0e55172e86b88168b9317242e5565d8bba080ab2dc13b2c99596618782f6acaf1fdc8624075806e01d2b2ad6510fe9090612091d289ab11cc26a9292aca7170cb28c44f1685593e94984af2c621fd29f2c44f27c9593699c832b0212111407447dd8b861f72120c01328b501d61208074ac97085437985f4ac93004c8cb549d84da0614a4e91beac8f1bcc07d84d2ac8b1d7488c5643891a2502b20c39903f20e4ab1fc3af07e158f6208963ba1ea17cab1cc8012af958de2e193a0ac6b1e8c9c856338af618a2b18c5c308961f6ab17c5c308961f7a9f5c02f218a14ec10881d10ffe42e43c393eaac5b03d4b15c4af27c55276114949d237558a69498e6eab0356043145469a8d21feab13c7f7252558969498fa8ac471ffc3c39200ac43426c72d500ba526402ab0fd2931d510d861918360ac3b170c2f8561b839646a601b822b23514c1e28d93070aed586605c87b4a597079c1619513035e00a49655617830a08a416181b4ac2b076c6c056138e3e1db2b08c6ab0d5a18c61368630ac0b170c31b9604ac1f12a4a96560d8ffa21442fa560b8cda1582b04c53b0a623caab03c35102a5581601a853b04224adab01c2b1056a06caa68c00329a157fe1758150abfb123427955fb814a0bda90fc215243d57c64009288abcb08a48df55d98b864ada9e8c473095e03d49e855c981e64792918c215246148d60a4923501d956ce95a8208aae7043c8e5553b812e0bda9f2c3fb27c952ce1e78166a8a70614a295483806a14ec9d487bd0331514e1958229040113ce09484b109e51f1e3e38292a343533c37991a0a82f08bc8e8c32b021a520c8e8807c8f8f46043e34b4380d22d0a9aec32b07294d4e1db8150a64314ec10885eea5bf0144219512b84c2023c1d882a0a247448c8958e32a5030054990522f8562) (ReplayFast.packedGroup 6 0x514c19584b9049603ac8b39281268a1e5a54fc4530b86082c3b9803300ca0fec5ce8b9b24421fdc3ef8411081e129c294846b035e2c1c2858513049638d471e8727153d2eb60c28d9516f236346cd8b7706523b4a577c20b0ee62bbc12d808d011e00740268201076e3984159829f175a41ea577c7731cc20c2410f8773027209d40198d911cae2e9c5d5853700da59345f48e652ce6396a29bc0ef01e203fc7148e5d065646b425c80eb0042025c194850b02a911662e180410ee600cc03283fb27fe01b49b785e708b10c26105813915de0c2472681e52d490c2609c8e4d0272087c76b83091c8511663c8885f074e114cb33430995de50fc0f281391ca22bbc0c2820b0ee604e401984530612092c14e820106ce06bc29484110fea1ffc8468787173e2e8ca2c430988a6170c0208773027209d4019806507f62a7c8b391890d461e5c3ce87990fee1f7c42f91490822103c22c86cd235e14dc29695c5061206f45cf944903b93b5e09c8d8e9da7514c19584b904ae03ac00a80972a260bda712c1cb035d1cbe3978cb784ba471a5fbc8010f112f9e05e80f102ca44fc03641e183c249525a1c22104b6482c0464b41a87e3942583c0ef22e2514c8914af187c60a72577c773027238fa548c74102a50cd632a865f0d56584a165c13b01d9050e0848178827304e4205814304ca50dc165843283c309948dd91eb04461b7419a4143828604e420581e1168650dc219808f02820234026804f0a2e332c666930b25c107860f08143027200cc2fa8b4305960234047804f15de2bc40f1851715212bc6b4f813895df04e40a181e105962d0ca1b85150a2e00cc2fa85c307f63f0c824905d0822112cb414a91997a33048ca4857900253e2165c1391686145c42b8b4303c204e4047851515de0a8c0f482a10286177c1118e890e3a2bc40fe85bb02da53ec165966f0a762a42578c08f028204ec046804f003a204410492e10cbe0cd2577c14300662f9cb3790c729f5215e0f2969e90230acc15a82088beb170c2988633256d17b60f282a483c3087c105814316862f9c150414382720784205814304ca097ea1b8432828704e401985f50286097c2f685310c7e5a8a2f6c13903c232dc65c8b43011a023c027919503c65a7a12fc1390bea050c12f943703c21326205843284bf00ccaec85310a5218d409c81e10e7e177c1fd82611022144439d825f046a1454264871d0dd6538c59e872720a1097e125863510ae022c12f86eb0bd9215e39f920b28860a644338ae515e21d24577425f8496019409d813f0112215c12f8e8290af18d42e18c87194e2fdc93384b12c5e215a12fcb4107c2097c2f682b105661b8c1c84811849600ccaec85310a5218d42e1813903c252dc43b813b102208d428a84c929c65a2478344c980665764298900f2012113c2644811a96e17b437188110dd63a0a408cc0507c22d0461a82b105660e422f6c6350b865a64424881124ce3aba0a1c5f503c204e410581430c7e38920a1c20b0bea04e40f0873f0066102c712853108221ff4428877504b602340a1808f003a013c02681410e76177c93b8b070b8217b2712c25b1c492c1e93492772b7a08041f085db0396078c15985ad2a321d043a786550ac22c1a712c08d009a013c00e92692b7a08040f182b317a654625a1c25b027117d609c81e100662d0c2fa86350c7e1454a6f905b08221ffc3c9807301f2096c93e8f168beb2d0c0f0813900663894a6f8411256e1ff42e088510bea1bac374825b011a007410182230a2a4032712c0332d0a57625a1c13924f60874105813900660fec712853108221fd47698faf04b602340a1808f003a3efc09d820308923b642e08b429da720041fd85c304b602340a1808f007e04ec9448ed32ca23eaa712c21f043a082c09c81e107f63f047d68f970b86096c1f08143011e0a6c7dd813b03963b5c92896510ef9310e3759698987f08d45a041e1827207840f296a083c304e439f917928c249ec0f08c3f0dd204e4b4e8c43095242648628e250ff542667d78c45ac724a4a621c6e9006642647df4c3f8dd2131c01995d92d32132429d884d08961fe4b1241e18e7e082c10e969b22562f94b4e873b2d4e078461f8c41188a310c9704c418c6a577a61fcc3f18824b82b53c20b2d4b096c14f44c98dd200cc03283fb0b8618d4b4c919b109221343ed87f90992103aa30d46103ca5a8409c56a3a56e170412d9276ad4359f4934569fa4d246961f091a4a8c31cfc09c946122f309948bc81712b0616d4151546182721454a3080332d3e14ec86295d90fea2004b4e90552afa49ec81e569f8a2a3972b4ec25b0285518609c820b28c20794aded5bd24d1518610f821d041604e428a94611f295a6e10591b1003a4952adec3e104b60a6a7e1c53b0a623f0aa6fc53b0a623f0294ac4510fb5386612e82230539326e111925490db092ca2948598cd21c5a21bc6930e2d04e609c885d10da04e421b851500663a9c3eb885890db04e442e886d2d3a326c0779395039659f264dc86d046a00cc09c969d07c246dc3c4878d211a452405b413990da10dc28b8139193650fc10f8e890a2a3a1c019853108221ff4428968f0dd239fa64dc21f1d0504e609c95bd0416386409c83e1006614c464d413990da10dc70c813929be21b410583e1086e386401981391937)) (q (ReplayFast.packedGroup 6 0x20c6d093111cc514de2b690d2810302047698537290e2ede2398ea68a6f2edc769853701023772762c29d0bf937767538ddd1c9a03fc7624ddd9d4e082c01985111d5e11446ee92929da7020429b85151c9a2fa476c8e82976f02046cf45378102020c75b40b7800e225a040c0b700663b4c1058bb7200e02dc019900b0a5210449b787f50ffe42343c392f30396020429b8c5397d6314c807c0ff1cfd14de01987ff0f0e4bcc0e5820b0a6e10bc6ee8103089a3a62040d5d72246174cadd80330ba60204a6e8e510496574a805d329016d2ede05b80331da602dc994852926de154c5f48bb7043203f45ddc5151c7d2ede10593290ba617fc380854f0a8e2eec5db924b23b64302803c0b700663b4c80393290a524dbcb4a80ef0416366c6ca80ff01f2363c6c695d707c20cacaa1838ea00f2fa46ca82191b223f0e2a9932897ab0caca7840b7816e3eec041803317aa5a345ecc0bd1c9d2f560418e4f17aa03fc7e18ea897ab2f645ea803326de4e54036819124864884226842f1d3d3f0e020808300663f0690d877d211a4dec2858eb0816f020c7dd80b7236e1e343fc85152c3d02de105808300661454754961f10ca1fd43ff80ef1f7e42343c383e1016d3efe74281031d513eee0418da0853b174c14e4fafa4c658027d6d4a508653eae345871a9f2f089c2ff4603847a180c388934a9e571bb4a144ed380de1e343fc8ed29e2f11142744ed981fa3b12330c45128050a7619585ff0e225782040c5d3265217fc29484110fea1ffc84687870102092c330829c9daf03c47844df981fe219229bc20b1bf210bc288829f049600cc99485370a5210443fa908d10025a4484895d3200d37e61058083006637e429b90110a2a114c6ee900a9da7104429493289d9b3da407c8ecc9d8b523c9944ec384b256a2716c78724353866a0784c122b137763fa87ff211a1e1c6e6d2f31b4f4f7c8b34be98ba62f0a5efc72715b12f2639384f0978f450c1524bb9876618b25dac11101d60ddcad648458d6a21125d6c65d0d812e7615882b503592d06271847e8cc30db4102453784ba0a7a265c25b28250c26088952084bf4244305947482b7096c12f40838bbe00cc20583090b1e43443ff87870106056c42e820b04b6023c0468013003a00fc027804d22da46bc0e5829b035a0ec42f0869b0cc1056e18480830b1e217410580d184b60234150829f009e57b2041d0d10ffe1e1c3fa908d00664dc442e820b043e14dc5a0808301e203448b5815b2cf247ea068cd9528a63632041cb410b1e14c486887f50ffe1e1c9b8885d0416087c29b80ef211a1ff442881390bbe019420583fb173a01048d781cb175a50fc93b8f490b8211142ed968f08a6034437180830fb63b1409284cb01ce3d14940910309d12eb686893710fea04e41fd8065287e514c728804101a2389a5cecdc1287e49dca298dcd0b82369c07c96511b8e142c6e44b41a1a21fd43ff87930f0e4dc442e820b043e14dc0778801211a04e4019824b1682502407880811b2a163c6cd8d8d287e095c12c832b267246b425c8da30bb603ac07285870036025c6cc842b0a0205525a0c24b21a21fd43ff878726e22174105821f0a6e423409c8ed722ce114c5a045378ee6423409c83fb173a14dc0778dbd1e4201048d781cb175a0caca6e8201088a53ba5d6c0651d86066c0688f2f24aa38642ec8cb7004a0f8ca13912f0409034684685c308a6020c06887da973b1dcc09c803304962e746c88081808245ac0ad8080973b092c6de916704ba114c79746998a1e3d9222cd0a50d821a3c27443098d321164019830900de1e348a492070a522e7401f909e973b46bc5a1c1cb16851a6634c8309173a00cc037878d2292529c6cf4b9d8272393234cc459061207949038529287e2d0c019842f0d3201bc3c69149017a426cb468d988d3300cc037878d22921e244009487027210bc34c92591c8d2e6e07f8e5c88b300cc184806f0f1a45243b9813908b23cac5cd8ddd24f6426c7d64b9b8ee604e47958b078f1a4524a53445980660c24037878d22921dcc09c845904b6023401f95db1c7d1786158965888b300cc184806f0f1a45243b98459294e00cc037878d22921dcc2f04aef8f1a2a7e8a495da90d309748dd45e1885e426c6eb45378a6e395a22cc13904ea00cc5fd8bfd1b7a5a2c7978be92ce63c92184c30915dd0ca63c3916a86130c2410f820b00661784194825b011a1164036936f0f1a14a48a4916c88b3096c0788e8328a638da194c5e1287e09d41948d9f08b23ae2194c5e1030a50fc184821f01de03c407f8d9f1c6e3a9c5e78eb91d062f4ca29832b09722a7c194825701d6078ca9d45e184160794b52943f043e082c13a803300ca0fec583806d26de21a43c4878d0bc242348a48b9b008211649ff8bdf09de4d8a5cdc78907f6032ca1f8da31b2a131c5cd8bad022236325cdd6510a163672583c1e5287e0c2410f820b0ee6177c01980ef01e203fc5d68b071d0e2ee45da8e2d1cfe114c91084b90fee1044207852908d6144c0d792812aa213a2583c20b0612079407f80f101de50fc5cd84ef1d562c1c71d4b9b830a0ca4105830903ca03fc07787730272114c54f91232bee2f145e38bc928a64ce4195922104ae111407587f7012e4b2c17b4a9f88a6082c18480f101de04e454f8b078066) (q (ReplayFast.packedGroup 6 0x1ec28e3d1c710115b6e0e896d983b63982b0fcffb0a763982584c7231611550e1a29542a2f3100c8bc55c1846257021eec23507b93bae0e48eea986b301461a487f88a621faaaec1132c3d2a363448a8c864b0e9419242c783ce0b1a06ac03301a937860c28de096071764581539986165572056c0ad273149e622792788f4301a43d056d78db2111ab6ac1db00c55b4e0d892f703695b4689f944ea59700b496556cfa43a502298ec62d0c52092c2b6931cad9b12c4a4756cba11e5022b18c50f1d014e2e1fe9630a51703e4229812725161e24a03800100064e2ab64c40323854cd62a39334ad8f104441084d2a81b46c4137940cad8b170c9eb90968ac719b42b156c38c52453c9195299806a4ea429d92991099589e94e96270f2d51ce401880b24861e1c3cf952328e55b061059486a1b718ec12890daad2b19b432c8480ab77087431a85c32d294ad63ca9246963f465c2ec826d003a007c223808f256a46ea043c453010d2c6e1e7924e82c7058c3cd4b19816203b2581c2232b752c0637486f31d112bfe57f8b0116061d4458f4b018e861d2c5804aff96322bfc3a28b1aa42708a49094fd99fb240bc81986451fa93f66b608fd30c7e3f62b60c6430c8240c2b5fc1031bbd38c607c8e30a507540494196bd8c6615c42e1844b0c355aee25796b982623f22b5bc36b040d45868b08e8cad67083c10b8fb4967b5acc7494b0da28633ba585cddd1d25282e5058b09961a2c2459e8b0a961b1d1c3a5874316192cf63a9874916792c2e3a3874116152cf63a78b3cad6b0ba43388494ad5f0a6418b963e9a6f5abc69b56b3843a085c7c256b19d2634f41088d2ead5f14c429a8d38aa1f543c0424a9f953e1e62b56c6230392547a9dacbaf01fe4ed441280012a5b1e4ca0352c1912e4b04a9656ab8a5252b28efc12323bd5aa625f94a4ad4f486c9229408874f1e2484683a6ad47174c2ed8562874f4a741d3550d82265432918c5c30c6e48c290fc637243d5a860899464a803190ca00569fa5265a760178e2d808238b43ff569b848e5a66386942ca54f085ca9487910f1e214486492a7087a59b2b03c02b270f4e1c40b4525821a54120e2c1c50a4a1622961c0710f221e3c42890c925234a442f94fc988a21234961887c95270c6c346876b0d812a3e3a79606951b0bfc1604a87950e084c1078f90950f3f2410c8f84868f19c432e847c814f2a1c1a380a7151a0cec54740a7869a0d0454940a5814a029c04556958dd2469ab49c08d0776022ab48ce4d1d4e03fc67b43258d9e0c92b46c4fb088d5a2e0e890b8ad1303e403656798082049c9c58003280559ae087925caaef0104abb56678d1e1b024d5c9b5135a0a044d5565987660eb437042b5856a0acc1108200ac9b044ca6a56398b9a509ab17d4a90fd5587e15982b10476587ab12c2e705ca0b6c1748bd6ac3f0f841c7528d856a0acc94656138aa217eaafbc23128bb0ad4159945cabe30f1c45755ed817a25e2af5c3c71205576617382e5056a0acc10082070bb209ca3e2c7c5243d517e15a82b328bd571601c82452b89574e11d811c90d30ad41598868ab8b0ad4158855d036956f615a82b3044e5172ab5c2650b9a18aaaa8c12909624f3291ac4bf24694e460889390aa871a0cab5553b848e01f29c8c4b906bd4cd62a79334801b03c400647b18f620182006d08b2ca200349c8528182024a02a90c6332345547e2918586aa27096c5eac22317a90b1e1638555035d433e2fa90cf000257c4424548d8a9e5232a7dd39b18760bda0fac1f529ea15ac0d854f981e23bc2a79c727218f431c40454f184b6088c1958200a9df4e1ca6554df8ba64cbaa47c44b091a55f43939461900e20b42785459897e05240735413805a504aa24c4af01ea59aaa0ec04727e7112c9f9541383ae429a9ffc3fd09524dee9e9957ca6e3049494b5221805a48829b1d2cf01c94d2e3749692a68b088ca6e530b8ae218cc0eb8533283a53e28e8c23b23a14b2e02381d729e64a228b7d28922de17ba95cc32b02454a6e18581dca5031bcc26b4bd5897204445ea527d89524f32910d09b043a4c328e3c7750b551ef63de85ee9bbf00c46ef51a58ae212344f74bdb893e2622480c90103262412415c21f043a3e42279ccef01ab00c472c40b7891a04a427984b101e620a441587a3100a02dc06a4bd797b62f5c17b4b4d8a6a41625a5cb4d16960bda593c25b26292c8e3938b26958b2b1459085a3164545e620484432bd545c62b8916d8d6a18e45995151881e450e2398cf29daf03fc76b4cc39986331417b41438276050a89ec65b22a13f2e33886651f9544ae89e80f7020638ca894c0f11c71309e6138c2905ed449e08d8994a207449c1c84bf381fe2fca863c85f0c2d426605281508e0b1c14a8f501181da039c1b583750549402e11182029f77197c8944c999f7632640408083006601bc3c687f9259a398c208914900824a6c95c4fc181fe3aa27dfced3234937762398ea89b9b393c07e8e84993337747dd8c991b9a00cc036878d2292020c020921b1c9d37366ee8fbb1932020c02080331c9e03fc7e08ea8993300cc64c806d0f1a45243c4908d0066082c041943f1d7a114c6e64c998106326428a8fbe9933082c1f0851501de020c0198c992c3d401e22694029db3114ca014ed383c6077c17b4ddd8102) (ReplayFast.packedGroup 6 0x162431785170e710ade15b82652ee20234a1b803f16490ade132866f0b1e0b9c20e85892ee2023c092862b088a1704317806505ca0ba415982b72b06140c3b18151054603ac0e580ef0f62305c5378c1c85973f2c5d89771080619c417482cb085a125cbb5919d007e27f45924bdb93fe2f6c4f749fd8cba0b6c2c786c30cca00ac5fa89fd19412fd62c7866500ca2fd4a048c2b0ae24a24403882d18223074287916d185d304622584a9091a29bcb7a84f093fb15c485389ff0b4627f25fac02b0f121e34400914901ca486c6154b2598fe304401596a685972ec4ade82ca95931ad424681d715910b2e5d8858f2eca19947e597710806197416d976b0a2e1444361919d007e0b2c63f8c9d1942328c2b886332e450b2e03282e705ca0b6c17482cb164a322c6558cc3291e331a592c2e90ce2125c32e82db0b1e1b0c5fa8c8f199632bc35a863f091a2c925fac63327e6320a165c4a7095e12a41658bf4990719ac17287390cba0b6c2c786c3192649bc64142cb85660adc1654fcb9762142c337858f05ce3f2c2c4866b05ca5dd428997770e72323c132862eaeef197416d858f0d860ba428a85130192304464980bd0d6a18e45354fcb85d201448d88fcaaeeb5dd432e82db0b1e1b0c17485150a26032460e977319615dd6bb896f30a2a2e82a3fc40305ce51fabb5c43105ce0b6c01d841903e25daabb9c6b5017a2632bb8d29f168d5dbe2cb88ba958b15c42468ac4aedb18d48d3576b8b1e19bc32e82e705b610b43618589159d5da628b8e78aecf00ac8d3576585d20144a5b8fcaaec7092c437c86f236d5d86393848d13ed5d7e015965eaebb00cc2fa4c97992e55f463f5089a36e422484b550f84a2114ca8748278a3620fc4138542864b0c9437c51578602455abadd0a91cc15d660899104a71b15649c65757882a11fab9bd73714015d4620484432ea145ce1b39212882700cc8b98412840b5a8c10257558dc2476aba9c74113755d4620185ff0ad153e6a7c8d56ae9f0ecc39c574d87661d841fb574b9dae33baba2d1232e8a33caba4c6db216d5d1e3318480ae8b339c07a8ce49daf3a3407f8e449d9b3b5c76656b3ad6635cc1088d32a26f11040134ecba26e5d1468780ff1d955d16ba29136987b0bcc61e54f9a9f23d32ba2c0f501f2348aba1cd4503ae34aa551c8bb115209fc451432787460c9a306c60d0c162a8a46fc8df004d0ea630683a8ae8326844d18741133d5cfe2db953eae7b00841044ec7ae7a3b1c7a680f31de15cf67fc8ee901ea3d02763c10101f63b1ab9dc3b102a1071e1d781c70bc15cce703808119c5575607e80f71d8d060e0c181b0aa8f1a44aea953ca25744acb998cec8deb551c37a57398442475a783cf0720023a12783c6ed0dd64082776cf071e8e3bb407a90089e0f3c1c76580fb1ecd3c1e08080f31e0d5cde2cd89fcae6b16644ff4b2b86a610ca56ac52916562b52b99d12b19ca03ec6794b2b8b42167447c4ad591f6257c2cf894e959f2b2c56a8b2d159e2caab98c04f0119317e10f86f325852d5e62f8b5516c604045ab4c5fae62317c07e8c1aae6303fc0818c06ae5f1234459572d809e022ab95c6411d21522624d8a009ffb3ff410a82171a950c96a448324ae53511421556cf80565b3a7e4c12f09523f22a96c6390d6a2cea312c4450a1218941de850f0e6d2096a96882498af1ba462b54298dd250a2b93c02f25415c963ff87872bb519860978660ae471ad459957218ba608b4a6d81850bfa17fc2ad854b1f5e1b5c8ed86732e3f1304223571d806603fc9e3556b8b9a09bc132956b28fa023c31690870bf54c76025844d26395c6e35e90dd0d1617ea8fad40901fe47d2908c25d24215b860d096e0ae3319e42ce86a0ae2f1b6439a5715838209ca2edc03b030a49dc110965d0bb60d6694783590ce61a740da522b90ee48ac0455713863611629e0c4e5070a1c7233ec67d27864f0443956d9805a0162b1ac6df2c0157f6afe96d91f1157f60eb81d11fcd4b0629d8533203d15d683a92cf218906de2b98575036d02de22480b69b733c440978db8905312c409484492bfa4b0441480072c695c46202840308655c3e257806928395826b878f50a217195c885519fa33e134a9ffc66d0cce1312948c81d23024a42787c40b2c125c3c7bb481f88e6207c26b4a6f88924ffa52eca6f14aa126c52e4acf8b322b3a594c12f024e3c3a565cacb16522b342c98ad2965316842cd8b28a917522c3504acb8b46165c2ce8acaae1f5c3479685351ea55c3629885331e45224e3048892ae1718148404429a31e009c21480b30931224e395864910c6224ab84c2eb05ba07aa9eec02f27b94e3620193d927195c1e4269096ae0b4f64a07570383ae4e5295fc02b257e51d2b80c5cd265d5bfe316862903921622b7dc0f12df55bf6a509098adf720cc3c494a2adf304a4078914129455bde3cc88052af95bd63038b20ade700ac95056f18fc20c92b77c4b32d915bb6117811cadd715c453356e9880205fc3b756e788c2117c07556e5a5e61dfc3fb92ccadc744bc8dd556990822182a45d48b0c911fc63a8833f07a61fc4ab456e186220b32976c3bd25d944762d792e695e70e8c88e435b86b60d2457956df866648628abc67d22ae4f0a8a3c3d3228e4f0ab6ec7490e962b5a57ac33b06aa0d3457a47b1817a))))) (q (q (q (ReplayFast.packedGroup 6 0x539255ec4bd29c92ae62c4978529e92ade74482131cf11c562fc85f70aa6157438a80171f5a12e47d74ab59bda020470149bd939226a413f89bc956700dc2ae85531ac2356c13c8d3c8fc300dc2a98d771ae2350413cc64504f10c9e1758589229d09e638185f70bf254dc0d381db156606ac01b854b0aa6062c349945d064e0e1455e8279282a2ad41de9124864f0cdc55b8019150652d455e836d183a2ae456b95590f9a1f841938ad907664496a87942a864f1b3c8bd8327224a05c4555550f80321aacba48446a96b2acc1e08279071e2ad41da94150e6e55b4a1584bb2241505656c86bd2db91b5635786d528294a1e2b382390ac1172eb9e80ea865355f4194880a800318dc10b950f04a200042e54249967e0922807c44b250d0c0618097189a330f0414389aa97d72fac6734ced9a32403c6768d4e9a332fac68c443fa96a10fabccc5af29e95e5e22f847caf2b0ec41d7808eaacb02741cf87d8a5fb0a6497e4b09857a2c2483e554f8ea20a1c1e95331a66213d2aa1d56510e1221eaa1954f110d139e273910e863b0c7405180c6adc30e24b7057938b3a06540a9555b910e1f44aad5569861e0dec1f746498c161adcab48648af23014c215578f9d4e33cc73795871d315e3617f955aaf171334719578986361b02bc3c30f06f60fc2bc2c629039218b2bc1c55d0bf933b60808cecaf0300c410c806eaeff07142c48409004d5df62e68628a58340849608f9eac9f01a41fd964e8c9f1e5497945458df617ea2a0c5410c9e15128ddc25d201521ae2ec91bb20164214435577ba66a42fab91c4412e455de623994c6aeef1314b6457758066205abb5c4b70da613a2bb2d0dd2b16106ab91d3350bf5431e2b890c701c926ee39389baa37b08a48de55b78ba656dab8fd275248d53ce0238897089215c4a7951e7a49611e48f3932eae030b8416e8154adeb17dc2235335896a4cd2b63c70d2d5708c4a1656a7a7b25c02b33d6b700f958961878317036557ee2218025075a57ce1d78208a2e745cc0da5313a62617faaf3d58d0bfd574e1b88206ab6b1bec38391daab1b1c0c38891daaad712a437484cea4935c24924555d83a200b49555547821a08ecada551185d60b740f954b98bfe17f437185292d8d141628294b8a53706ec13f929aa8ff0ec40aa547982125702a34c5cd2e354ee625384ce962f2c0458b4fcb8b863f2a429c217212e2124429908d0f2642c40008816a6af084473453379cd208440e89294a6133ebc2ff47618ec21cda97ec317038207aa86fc38107e5320e2b294ac97ff070499b81f28337085c0cd8e4e96ff177419692128ab72dfc6028c128337082ca2e85d325fa084c1078c83033644542a994db0aba156c2a5824b1ea20c8c7a08c0f26720cb471394e523b620cc7a784472496118c7a68bff1b864c247aa90df0056597c6008f4a97ff03e49ab81310f2e1e8c06b48338976111a0cdd45d17fe3c8479185490ab251a46de94792d9250b425393d924961b8c3818f291e4e4ee42608e270336134c419881aa8f351a46de85511cc23cbc8599478a8d351742a88e6117fe174c997802b27b251a4797965f28f310b4792546984da50b48f595a92be5320e105945d0ba64bf41098c8329b6156ca3493390666301ca7291db2e3d51a6721852926de174ca9b91229917153c64585fea82b118ca7252ef80664bba9f8c63b03b654429f6d69302a14fa60ed92a3805e4a8a9eec04127b94a8e95192f2a6c355f499d92d6a66f0b74139530d8de64a4c2399468a5df4cf4a3c52ab80824d8294ac6372a212f0e2e68bc2a3d300c49869374a36743acae99104a2df170c319916ea2db176499e50ab88f647a2847c6b5266e1ff27e5c63327e1332e85592aa998f0104861462f82a20efc3178cc38c5a148c2c44cb1964e096caf34caf84ca50dcab54cab808e328eac4805c9943131c8918864993b00cc07c84af2755325e37994c0991f075c7964c8b8e0619ca641c20f1c7d31fe03392949327264c4ce8287132d30be154839f212a2d1a615c3ad0ed20db41f94c1d86361afa608c31b0ed6599a5fac3b3246503a61f99541075a03a25cbc3bb2bf52d1e341835105792c9618a9546961f1a3cad142d18d220c5416840b3816646ca584c8390fa529761bc93e894ab5c5c8a685fe8b9f4d9c2ae92ef0b9e139cac64a5188d65aaa523c11729a9005600a80e690d3174c11994150bfd19c615b8bbd0ccb2ec4ade86652c4919be270847c8ccb0b9c5d88b0f046e0b6c33881f1056e19bc32e85df0ad22f3c32e82db0d861994567467197622c3c21782e9164a0adc337865d0bbe08dc2b4802f05b619c4063848310d2291c5ee8a5504762c4c5288a530bce28e252acb1314a9291e1748671085e125c2ef866b0cba0b9416d94670a16144c36087390e320fcc5898a5d14ae291c5848c2f19622e5c7448357275921a6288955d0a2a0ba433884970bbe19ac32e8bdd0e3e295420788690fea200464b85170cba0b6c3608b01093e2c72592cbb129ae2c3a589c0bd174129562ef866b0cba2f7438f8a5114a6179452a4b118e8e296a587cbb101062d1a4fed33d0f1121a65878b130bca2c4215bc2b708622f3a165d08f2aed0ade15b82ca8ccb21a433242cb885a5dac174947e856f163c5d8866f0cd60b9c1728fcb0596099415b93ed286e) (ReplayFast.packedGroup 6 0x25be2218025044e081a49fc93f0e961d4c4b74375844e0dd265eccbd0e961d444b94cbd92ce1d144b1493f927e1d1c49d4c5d98ba24f43a6893a98bb1d4c3a8896a988f0b2460ec8bd0e9a22fa593cb270e9a1d44471817512752c9e472896b02ea1d4c49e4ab7a85649842da914e91ef3174269437588860094203926285934b6c1648ebf183a00cc1ba84430bfa14a49a88c1d164e39e447b844306ea17f42a985ff0066548c0378c471892563455b4b2791ee30742c78025164e020260ec8f705920dd4a668443004a101c5b88b7324c6362247bd4cd11ee00bc6c282c91b122dcc5b884052dba0dd422184070bfa17fc8bc852929ca1b449b18c1d1b1532be8bc86d129c923de65782c906ea515c2218ccd1ef632f4660906f2bce23da666ccaf1cf200ccb6e8375088633342fe852908221ffc3c3920e999b32bc73c82c92dba0dd4bad81db2ebe5e6c83991bf1c4532be20282c906ea110c204801f199a41bc04085ff011a5a4c65788bb223242049324ccd880a0b24204801f199a3264046808b117646c4840907315c25eb2666d6dd04ea1994023803306ea110c2fe91790a5210443fa880125123334ba497208593100c74b8ce301060b227d8c12f26f1338e1648375299a100c01280191ac2338c29485310a7636149168d3a99c7100ca668d61005e10443ff8787080653346b096dd005e515c84d8d2885935b74a6694570806338c6b08d29005e0b24294959108210b26a668ce32dba39e42018d61215234ec5b98b7106ea009400c81b5245e085474482c91f6148be1ba88a699c739e4b6e94570806338cb038f569f632dfc8ed4ce39cf2085c1ba80332dba515c03792070ee6521c3c685292292241cbd886370bca33344858fb119c63cc27d8c03321365b72671c37508120064203922f0e0a4ef25dac4432bcd23de55b8e7906ea515c74483f52bd50dd6a668cfd11ee1104011837519c611ac5da8ce3277a4b6a671d6c125b5221e38295ac86eb38f410592db292e1e343fc95752f4a03c496d88f719c60cdc44f88b1071a0e1c1c08375117e22ac45788ad0d020bec4434ce3a99a515c263811b277a236a47bc20b28ae100c7448fb119c623dca778f56a4cb5eb483848f7803e57c49438ce311761024932840521020a5447b973ca50f007c046926519c622ec7d88e890416515c20192871eae381c81a94cb0f12097e846880104bd4a1e67195f10102163cb8848f78b1e102420197b711ee167c2d1894b250e255a932d71124ca338caf88fb11d12082ca6694570806007c2c797b9011a5ccc04094751eae200c92194caaf7357c42c792651f625334201824b04ca5ccc226947522c7458c8b3526599c657c47d894cd28ae110c201856d24ca18ac12582952f72163c04097331eae113405e918980564622bdccce32be222ec20197b7010240c2bdbc4090806165c2cc859111f64a1c47a57b58b2e166447d57b3888618ac4ab82952f5f168c47b4ce3a99a57c445d8409003e1014bd78ce3011a022c8d8908115c25eb46c557af9f6222ecbd9877d2f5d5ecea668443211a200499e825f1b155ebea6694571a52100ca538d60a50f1a3494355f19d125334a2b8e7907ea5ebcaf88d28af5f22eca2b83f51cf23ec4744820b2f5d5ec6a2b83f51cf23a24bd7d5f128ae100c7ab94970f1a4524457828724a153be01594ee9f6322eca2b820b080a53346b68403203600cc7b18e8901fa01cc3c687f91f620fd4af88e78a09f070c2c64fb18812007c2028fb1011a022c8d8908115c2413cbd6c8b70c1223027d8c4050806406ca668d6d0102326496682391f615eae1bc8206af53006403c57a786f217fabd0d5d303595336bd094cd28ae006403c80772a5622babcdc02f080a41342218cab255641caa66d4572f425334bcd8e88a99b0064a66579b9cf20f1c729575b88060fe42028e7903de5d6c0ed979b11e95d6e824975b20dd5e6eb42979aaf4b515c72957a392320d1449457a180324282bcfc01900f20e0403b579d91560ce445652638bfa17fc9319158999b110c666579b8a6a3f1aba4c443047a579ab9ed09f01011c0622084030cae1c02666d48519995b960ed92aaadbb1014751550f8b865a1495b54b5822601daa48c40308fd515e2018e970a2a100c23f88b1277b11cc756538588e6327296dc4031d2d232624d84a111914abe0eb96e4a2ef0b848bb44a3a77a128a892c4b9270921ae12e886a99db042409d95c095b30cac11894568e2b154c67b47018cd21c0495746d5847217fa13ccad90bf217dca2e82790e1a004ca5286d50e292b662a9855d08652ace02092da8fc303946b2471588561ab4b904279806e154c13c8cf704f215742a9852929221c542a985f7224a3a9a13cc6930bf217dc2ae871515b2517467686ad034e006422386d3094e1c6ca7284c10a32575c3f0827922c22aca13cc71500521b8cbbc8ead04f239ba3f0c1a70d261c5400c86d30e3617e456c85f70a32575c22384a7005252d43f094b9156552d638a80190bee14a42ae8447094e00a4371936f29823a32676c019002615742a985f7088e1b54215843295b30064009855d0aa617dc2fc945d15b2111c21984f908552fae5f58ced01fa040467954158952531a9b1d785226a18a2892c0f90fae4ce471b4c1da6c6104256cc6ad003217dc22386d30976)) (q (ReplayFast.packedGroup 6 0x45641778b268e031c043bc453d8a7a0dd4201890c8e03110c2ff836907020b242208403080e1b841d983f702ee1c042428c1d12be232c25089429213110c2ff854106ea0b2420182e305b6476c3bc8381048e0f7c8f088fba2ba338a3bcc2c90882006401183f522ea05c407380770e0244ac666418f8a7a072c1ba82c9080600643bc8c4f121e063c17182db2b1a242403c8a86831f1504aab8ad50a7a0dd42018911120e248413b818f122a30dc61c88fa921f1de429e81cb189e2b5448789118506229a487c54106361aa4aab8ad50a7a0dd42018907124209dc0c78915186e23eeac6963e8ef315041ba8443004a0e0c3bc831b12dd1de61ba85410706252c29e81cb0bf207b42ef82c9081210142df88fb0b1a4f2c1d7963f2f0e0be4487877912a625343a3894e921f24844918747124d23ee29e81cb0bf2150456a83750812100c20283b321065e1c47d890f04fe2534408c8111241243e2018913121e20460c98e588a8315041188ad51022244429e4c4f804a0064ad24541902214f456a85411223240c14189388a830b247d58541045a54f462e45419f562b54408853d03da177c1648409080a17e449a893904fe18f462d89110316150441a883d0fe624dc8418c4e9f57204429e81ed0bbe246417e8fab0bf224d43bcc1930d0e150441d877905813eae22185fb059210242018c5d0d1a23c4a494c5b8592110c20482b12a7a317449f85f9245a1aac91e4c4fa6464992480c901031e064448e4ad588060dd47354811989e20441e082c9088617ec478c5b718b9204640888f108062efa408c40315aa316c4084ad586ea0b241e484031cd5243662681d1186d23ee01280190aa606ca478d5f72b1920462018e7b177a563229ec8fb0a7a1aa456a8403214a4c8c16d831f2b1a23bc7d588f1067239ea29ecad511f6204462781ed0bbe0b2422184090806101c20290f3121a420c1de85fd0b7e50ac0fc96e10a7a1d4c27f8949093619be33789428a7b253c4ab892d1246146c17d83390d0e14f2486c2c915aa3f5c48650f395aa3f5c164890d11f617e4627854f0886102401284072242081a56acfd711e623ec164893915aa2ed449f4ad59fae23ec4798811077a50ac56a893b176b0c7c8524ad58806101c27f8933093624c4337c6950cdd23ee7eb8c4f059223ec8798c5c91f73f5c164912d11e520467eb8bb511e60b2422180251022082456a91791f5623e43a988faa2f30b24896c8fd0ea223e27d5c6a90886102436b870f1f552ed6627844308120094408820915aa2ed435485b921e648f436b8faa976b2b54221802504123f5c62782c90812101c8bc893b24ca4214897912128da44b434a893109fe2ed2932c93f127145e66278fd7059245e448652638e92259a8bccad508860094104908528da16d431550f3888616e42fd4fd786ea110c01288a3062e25bc7eb823121e544b6221862b0b6217ea879c4430bfd3f5e451831706ea110c01295fb195f0fc4637c36d0706081a627c1ed08063a4229ec53d10761de415f4bb5893624ca4b7d63f12de0fc2593c23107e12b5622180250462080a4b7c3ad0411252e16f90f2864f13fc24941ed8b1e110cb8d840306ea0b2445d8645189a163c4b781ed081210141938c5d127e563493186bf22be2b5462789348d7f255c2ce894a864f163c1ba8403059222ec32286391fae0c9c4b781ed0812101435f82df062e1624bd78956864f110c2048405064d1afe2018375189a0b24220801900460fdc1f894b52b1a2ed469e836907022c9c28a80eb22c107b68bc86bf225a0b242c7896f22f21afc36a856d06ea110c2018caf0c8a165c6268c6f1276253c8a7862b062e0fc40e08bb5034607b2657c2c922f21afc35a895e92df110ca42896e8dab5ed436a895e8d7f163c35f8caf063624e42cc88f2a2f3163c221971b22f148be2c8859511f145e6627912d8b2616444af4c4f87820dd4164912d189d32be18f86be989f163c201840712be31744a78645127e17e46268c4f195d44b635a82c898e71aac36891da968f0bec5a34a87950e352c69e820d1a5d31be20184051fae15c47e645378d1a159a1bac2750ce20b241ba8537044e45e44b7922f2e4125be20284090b0a100c6318c7312de31e247ac0250032219c8aa81ac8dab166c47c4537a45e0dd42218403080a521436a853718de4ca49b192631f2d1b56221971a8d7f110c89686bf0d1a17ea29bc53708865214917837505921024201840511ea25548af858915aa0b9c16f82eb2f0a1b544a648f5a45e0dd413a867108865214164840908061014932915f0b122b5416f82eb2f0a23d44a786d5a4c61b5462e95f92e9e14441f952658886521431497b3285a498c85a48f585921d342d188f511fa498e22184090e1e1b448a2522f86ea0b242218403245e31cc931948518f1498e201840518c61ab44b7c5710c7225521bac2c906ea25bc917d5f72e9125be221823d0bfe1aa4355896f127e259c4af8749127125be1b6896ea45b0b2489d953d0da224fa484c443080e17f448486d122b141ce2218441063659641f94c5d98ba258c4af874f1271388e00f82970119338e47288e10e9a238a666cb2711c1243649f89670e92257a1bac2c9121a56f41ba490d80324efc22192c908061aa43558b5b1872316c10c82271213243448387471211) (q (ReplayFast.packedGroup 6 0x3174164419191b606441688195090a1394471419181d20b240c888d918b90d7e38282db2149064646c835f071624940c890e911f906460c882fb031e0b2420181931f46204473085b312c62564143863522352046164863f12c50e2e1af819105920e2c3a8840310210e2e0c882c90ea2244a1afc195090a13940c882c906be25443a8894c86bf0b24201818f07f203a4478419181d2063c164840908060d7c0c8856907f21a4c478419181d224d41af8195090a03a40c782c9080624e4272893d18ba17947d190e911e6064c0c8891911f6240a1afc485004a00641af88e111ae0e2c1c681b491c3100c16480e911b224f40c78e930dd639ea46bc0e906be0b2462e88e12646235a470c0250032219caa448d9832a1394242435f832a12141af84e501d2063c16488f1127a100c74986eb08123fec2b0868d0d6a24ea1afc48506be0e3411a80e9031e0b24201893911e23f621afc48501d2110c1af88d906e2484a46cc2c9004a00640d6915518b90d7e2218379242506562428195088603a41af890f12790d7e074818f0592100c47a88d907f224d41af92c091b3100c164818f11ea244478380e911b2238449a85bd11e6064c0c88903070e246247ac8d90592063c2018f070dc6110c01288f5070e574a47ac0e91272063c20180250032235c7ec823511ea06d246bc2c9004a006447885bd0365065624284030592063c0ca8f0711ae0e1c46c822908060b240c789110ea223844a689210326244e87488f892233e8c3748f9e864f101c202832691af0b243a8818f122223644708907129a17ac46b491188060b240c78f070886009400c97a108060b240c78f070886009400c88d922aa574c0da48d985921b8c46c419588860654242890f831e1c741c680252f5506560ca88e2921b1a6c2b448e3859223660748c5c832b121446c819511b6238c47dc3872a79238e46d90e9124a063c470895111fa064c47148e7907a18d43f948e58d1e11f2471c4031cb12386204840311c1236e0c784090806236c34685b70ac1236e0128019264643a40d9419591b2063c20180250032242c0ca88db12a206d40d8886703ca258c14285e71fa9236e012801922aa4c8c0d64195890a063c204840311b60654470c68d0ad1236e22180252ba654f20cac8d912a2242c0c78403124a06547d185e712c52366242818f0886009438e868b0e2e1b5c1c6820691af100c7494485890a2354470932311c5121647088e311f603a446c818f0806101c17d890d11ca1c743458337090a1c5ca1e88db0dae239c34482bf11ae5bc43e6490d91f6063c16484030e0124263748e8c91c303a446c88e1059123ee07488d9059223ec47188e18ea6238247dc0e911b20d8cad888c309c2236c2208407080a11641708497093a23721b1c2c90882100c20388e509d21d3c47181ed8d1e120a074c2c9088203a40ba88fb07660d8c0f6850d2e2650ac67141ed86c603a40ba81ed031e0b24201871d1e0e23921b1c0e902e205d4011844101ce23ec45d83b3003201dc0c782c9080624241b1853d0a1a50aa484c0e902ea008c220817101ce07b447d90850886009410480e902ea008c220817101ce07b447d90850886009414b820691f703a40f6818f11f6145438e4905893a252247dc0e902ea008c220817101ce006403b81ed031e0b2420188fb1e0e44ac47248fb82ea11042748c11183a15564af89670e82258a0f6c0e9031e0b24220802307c222ec0f6838106d20e0c075979f06c711041b184e9182230721b1c4030a7a2394484911e83db110c01296b7088600940f6836286eb2ef4382436386ea03a4bd488bb07c25c440c782c9114e0d8c1cb8403065a15543218e6a8aab100c012801918ee3f546ae91db041e3e8c2aa81b486eb110c012837481d322ec47d818f088600940748905121a1c7448782971c46142c9e082090882008c1d686d7244a30acb8080e6921f063cb888443081200942028203040e495414c90810dae495c2df490d81d2110c0128c6e920b1d9c074437f86fe4332074c0e92646311a074c2c901d23072480c44311bf0ebc5dc40e991be0c6c07488fb2e22110c01286c10cae142cba789010b7a16cc4828297075e5adc1f9490591f61104011829f0702437caa083ad01da5eb4201840520323d548158fff016e3be2480c4430b6618a246fc0e911f65c4446f831b0886110401186c10cae16f42d98629229e5d3c1f9979f0236140c80848df831e0b242018e93080618d474a48d38bca241240ac7b3102903a6480818f059211042018c4701d245744728c1109d21c06746835f8dd23a4a074c31b0d5224040c784430882100c0128019003e008c1af80eb01d247841b491db0d1a5c4cba588e511a61c0446f4901803201da47dc2c90882100c01183f511f654ac1b4838301d624041fb831b19c65e7c8ae49098c863a4a480c443004a57ca47dc443004a23ec1fb83af040523ee1fa88fb088600940f648fb87ea0064012831b0592110cb33844308060094103836b065623ea477c503225d1de659e96b08e03009400c81b50886100c2f58d5d1f46240410781951faa23bc14c900a8a8325342f589628a7b458467741ed86da081a0c7c1ed0806063c748437586ce081a0c7c5410886063c2fd854f2f12110c0c785fb0a9e154c2ff854106ea101c484853d0e02) (ReplayFast.packedGroup 6 0x1014219939910f644e443c88630b4619dc18580a10e7e522c325850f0c0a179445a85af2f5a1d8c97588af060622b222bc0a10e7e09d4b88858f11761dac3af85b3115e230422b88b688b3102420186750cfe19dc2b4894e86070c0c1cd833f2a9d115e36483a111250f466a586f31aad0e9e20484030a6d063e1d9818e8717174c56c43758ba2151215fc689057d0da6203883286c7168c94d435f847a54e21add5c50b9d0cf61339730866b0d541ad42fd80661042160c4630a090af61d996448553199462640a18dc6028214ec017214507b601583a683bb08c414e41b98d520cd205ac211290502a645f80a183ba0284623895e8143028418d86a9016a02a4204840503da41cc1f982e505d60ecc1d6890123b64c8c493892f0b1a19d4346834521d206e20f6c0a1063602d40548443004a0cdcb8890e90b6616dc99186c10cea195c0dc83b32e9a46ec3b041b992ce23fc4ad8953124e179417e8193161102861c580a10372246434182c912725c4487485b70b1e16cc4798935126e0bf40c981bd0bca146c3e0863d260d06e6991838a816b02d409ec0a1115d02d60f68441063604f40ba84e90552033c5d680b4819f02a446040b587ae0cdc0ba8023027a05dc0b8831b0d52007c19380b505ee06e415e88ad2646033a15ec443004a0da4a3b83b8819f008c22080e7057a23a446a891b019e5e2a15ec2ab0046110407382c1067a133446388eb057a250219ece33019e2282160c2ab11a2230c46e82bd87460bfc04e978d0d4e4252154c1750046006403b844102e2039c89581ba83db22f40eec2c90e9a22ea0dfc1bf115106ee0ba889e832b0eb4187836707e1064618783ad06ce0fca0c7c44308820bbc1d69754815302a416487230aaa05863a3874312d502a616480250032058409e818f26460644492868901510646164813d031e1a040b08025003202a68788a930b1e43a42d981b30151063e4a28743128502a616480a912a2258c49288fd12b20bf40c986090fe620fc89882c081531c8c22186290d461d0c3648921129a23e44aa82a905fa064c28d81bd031e02a44a484570ef61f3441a82bd0dd614fa0c7c92105fa0aa435188cb151a39943e6872901761f620b0c0a1059224f43a1893881430584050815f8b6e5c42050c0a1059225444b1813d128a1a14b8890e90b1e16cc47e932312b20c0c14381bd124a146c0c981dd0f82239c3df413d8806101c0f640a1814204f40b0815f031e0b243a88409080a32f44a1894d064e420c340894912aa43a43538457245e146c47c932312420aa40c98b470f9a1f4c3bd88390dca14fa0c7c2c90ea21a34ad18cbd1286232c19389048143058416480a1197a2b84b8885b32b05057e20184070d1e063c1b1847c8143058416487510812101c65e891511da0c9c1ce89490d4e02840c8894d22aa1a3447c95a322420c0c0dd827d119624ac0af82ab067e55941e8419185921d4487488f926460c0c0dd8921032630ba0c7c403080e138c472416185920f0462e413d85920f0462e80ef05921d4401280190a1a524499197110b6e16f44a681b31286248447c8193099a3972074c2c90806063c0c880ef032a04f40b0850d1d2603a4484897281d306541648161067a100c0c880ef0a1a12140748745124a0d3c73d83930656235a19ec19101de06540b0850d01d2063c16484030e0224f20b0c375032a1aa4204840706be05840ca868b032203bc0c784410806008c38c86d701d639ec71780f31c89058628a8374827b12140748161027a24f40ca819101de063c16484090806101c2868f07072644843478931099a3a320b0c195032203bc0c784410d161b44639871705b6116209ec195032203bc0c78441080604f458784e902c206440778485032a04f4587844109d2100c492834f1cf60cf446b413d827a064407781950a1a063c201816182c23a4a286c4410806101c0f684e882c30b24374819106ae121407780e9031e100c80088d907325d2c7a6823b079e447a09ec19101de121401180e90806233c4928161069e39ec7228393225e04f428688d6890b4c8c0cac0e90592065462e433d8882008c07588ef01cd065607482c9032a0cf4158869718e624fc9318697032203bc074818f0032121403e83890e3a0c4c27088c5094224c2242c0e9004606440778441031e12140758403080e101429e915d1022138428688c51262124c24e89328687100c203847c867b03a419e89190686100c23f89310942126c46280a912650d0e16480e90322236c1a1926491b7100c5de43438d5603bc22084090806101c0118705210e39ec0738343210a24a219ec2c90e920cf41ba48d9832203bc220802311ae03ac09e912e86eb063c38e819101de100c00c8375031e1c740c880ef0882008ca2548d7880603bc00c8375aa1614f219ec1910592100c1ba8e7b07960d3c19e8e45124e245c286912e86eb10242018407177e0dd20cac19101d2102420184071276065446c8923069e2efc5de88d691b30644074893b031e1024201840705621214496833d177e235e3828e7a90231a5c15884090806101c1898bbf0e09121634b86d706e61c620cac18f0e3a0b240c880e901de110420180190046257c49f908701ce065429e837700f9065620180ef0882006401180eb00ee14f20c8c195090a13940c888e28717)))) (q (q (ReplayFast.packedGroup 6 0x58414086ad01d200643ad873f08861024203833f0b6218b433886ff055222ac45a88a7069a5e4a154c0e903f20a54bce8e68850303a400c875b0e7e00941a8815f067e063c46088ab0c0a0e6c1d341bb86a25b840af416180321d6c07486ad0d2e102420382b10ce61b5c0b086c70e7e10140dd8871111a23041d4872b2e1622a20ddc0190d5a1a5c2048407056219cc37e80e9060e1cfc20186a10cf6439c458401f80321d6c00f41b380321d6c2c7801f803e22da0d0c6d10d164b8a011c0231169063e45688bb03f20a04454416187420e6c497415f914e0a1445d413d842a393a074c025115d033e33c85930d41009600c802511621a5427083428153100c203866e803f1024202801f0b09009645d8019019e440445983b301521b4435580250812101c07486730d16126c45e40e981d2006416d866504ea0a0c1f88383114d033e05482c90032230445d87470ece22f2054c7690031009600c88a3004a0af446088bb0ed200641648747176a22f2012c8a30886009400f85b50c51009648080a9062e006422180250eba32ba054c4430812101414c8560814314d429d8ff2803302840b080190bbe0e94011c1a9061900660b080a9027a144c287851702be028418584430882100c00c8407004610140d0818f070e0dbc03b80eb019e17ec34d847d116206cc2398fdb1dbe3f949cf8d408367100c2028fcd1fa25bcc69e418f8616057c054813d0a1e144c20284070926063c7ed972f1fc9063e18580a102be02a409e85170a1e144c0d08405080e124c2218403031e1a6c34e85fb1fc23f547f784732c85063e054813d031e1014203850f0926144c050840308fa0c4c45888c9017a23320d0c405080e124c22184031e663cd479e8f391e6e11cc2fd848d0d3611f44a0418f82c202a409e830101420ac422184410812101c18a86910ebe19cc370836f059d0586054813d0a26143c28b830102be028415881a10616110c22084090032101c03c85ff02c21db4348973f0ce62c9424286e1065e033a0b0c0a9027a057c0d0875f0365033e2018fd51a8e3fbc7f480331d9a4f1a054c4430142033c1bd85ff06ce008c220837d01d65e7c0af830b015222fc188889f1e7a351c0788ee481530f9405440cf81420c3c18581610a2e4614067416181420c3c15881a10616102420283ef05d6063c480869b0d2216342df971082bf068445188bf014206841a8830f0616110c45d8aa305060ebc453956906f64ccc2fd85cf03f23a14456834b037502860d088a302be22f415488bf11565c442c780a10e7e115c45d8283114e2a8c1a881f9115a1b2c33e863702c21d8c46044578552068445188bb0506229c55188ab117e0d140fc88ac860705dc84e42a982be06840d9c8a3060622fa0afc15f0552068401280190366110c2fd830b08ae0e947c644578342064a154c1a105520cdc18583512a661dac0674193914622ac0c988b4874b173c45f42a9917e1aa40d0830b0812100c20380a10ebe1dac1a882a91cd20e9433986b92e21007e2218019003e008c20297852efe18a21d2c443088246aa1a8c8a311760a1c4574311917617a4453430d8812100c48643018d521aac3b641a1917e028428b80c3117622fc18681c1074a13fc20184050866163c2dd85bd0622115c0c584e90342141433f80a10e7e0d4449b893b123241f4a3d830086a319fc522845912ae248c1a88b0888b319fc050873f0d422a3c43c891f107241f222bc18b090a06842a085e50a090c4645d8403080a10cc2de88bd061a070418581eb05f222fc0508403080a10cc2de84430b7617ec22c84ff0eda0ef42c785130a1e1cfc350887910c60c44873873d0c0a115c323431190e620bc18681c1061607ac18882db117e02842018405086616f422185bb0bf6116427f876d0d56163c39f8409080e1a7c89086730d8e22d42f286f72f46028439f850c8aab15542dc895e8b9f22d42f288ba8b7315544aa8593129915a609180ea8a83255449c895f129a150449045558d7e16442cb894e89ff22fc050830d0a2e0c2c18b83af07de110c20180250032101421992fd0b7608a48b943a5881210142aa416182c20e941d3c6cf064f222c9e1430d88860c9c316833f061622fc46088a9117622dc05087432316224442088750d6e22d41d3876d117a19dc2cb86a127860c34455889d0562069434d81772ea2063cab443a78b720e9a193c8bf01421d8c193433f881210148274327917e0284457832709fe1d7c45488bb05020e742218409080a22f419f85618c56070c2aa433f860e19dc050873f25d622b419f87f107a622d43f7907f10ea22dc2cb86a089ff100c45780a10ebe140c27f88bd114222cc0ae889f1682126c4584327917e028428788a9115e22ec14080a10a2e0c2c2028f351e720c9cb9745558b6a16222a2c2e105e207ca2a0c593151d14fe1da94da8a6f0704ae5450d917a22b418386a107360cfcaa1450592a224d44a78a8f123913a609e873f117e22dc45e88b5115e229c33b83070bd6146c350947b0a7d0e9e221840908060e9c34681a30bfe1582242c4851216234c48344858a8217a42f3895086170c2c45f97110b1e028445d873f04ea16ec2de85b5116a22f445b85e50c92192c4548861053221d445783072e31115e2f288b4861709d445188bf08ae0c0e45e88bb0806) (ReplayFast.packedGroup 6 0x2b7a474cc83249a52b2473c04108a24bcc3cac79501092396b6d8f3a91c70efca1548e1a52649d495248dd80124a9246dc78d22924bca46cd4af00e1235ea81940691ab1e3c8e491fc8f4303e425787a0835301040d448cba7da022a441c78f219247243c4880f01fe04bc22888cb175d1eae3d687ab0f46423444148d3824e04bc76a48d1800e4de2467c47b23cd233609791e491974e74ae348c99caa084c72b48c79dc63fb407c94af28a10f6610c820f1cd1098e13183d9054123160818ddf21964b5a461d5f910ea1ce49b148c18c4e0bda45fc47508da194a45ec749154d22ee2618e18916f08cc37f810700f522d625494b8916708cc9b280170eb922c6097914a8c5b2fd431640b381661262457c109071522b6b4494071c4d035e09880d686cb17342ae92f885730ae41b248ababf24ffc262865b0acd22a63ad942a914f1c8c98e487382124eec1c54245848a21ca451d3bb088d22860eb8f8c913f5cdc2d19734913b5b6c734489395062a042ce8a84911726d44d9859d136d21ee2bd871a90f30b6c17381f3173921d61759135229d21ce2ae90b490e3087c10b8e6890c703f47414861824e38ba41cc1031cd120cea738ff8905f03f4743481181fe3aaa3f9c5d9267238e23f8c1031cf51fa60c280268e631cc498e47d98bb252723e9c4af2c8d1f3611692fa8dc3174437047c588ea11b441b47c18ba61f023e1d14f062618a23e0c23129b91efe8598cea8ec31d8471447bd844e50b23d2d1e323d51db695e8b748ed74ae407641bb82063caa0d9c1b303751d867328e630bd6397a342d4170d091d7e01792ae8ebb174ca9b84428eb3074456d472ba77e005c11f84428e03061422146ff8466174c14e93088dfb041c8dc46f78422083474246c78a621b1a372d07520a51b8625e84468dbb3c1c81246d58dc64ee2369c5d926711b3e52892808d9711aca5646c788e6103235fc24329611ae619592348d6f12fca6f46a78202541a350cadd19e91a7e56e8d3486c71734a4283628d3712e42a04691897216c2347c5d90aed0f2e33d8e79079639a2346c74514091a26111832b29d91a162d08e808cf3158433c441f8d4a1a9c20f4681910a09443e2467f84be1df233ec5d3217519ee1e3923a8cf3521485b84468ceb01a49f7466f90da389a328c22315e119362bd84c48c97068c8df401980325bd2324c0192ed50c7600c831c8c8f0064acc462780324aca059c0190165028e00c80a28bdb006485f4429803210a22f5c019215d179600c968c8b9f0064ab645b980324e8a2d8c0192385168600c936c8b0b00648ce457b80321b4a2bbc019284d158600c93b28aab00649a3454180324302223c019088d009e00c80268a4f11ac20d450d81f2389a283c7f705f90d8e00c85cd217e0d8c99a86590af63e642934505811e01341df815089ff0064b1c443b89625ae2007c00f08761ef40cc44e98976456225ad635040d035e3d280d6890b00e4544447d83a64aa21a8c10d06a10786132808f2362007454a85d90412013483d8cb703c20a8c36e8149281a5d3a22cd1b1003a326c58f4457845e2c7a221c5d326111106842921088131ab4b434407891a34821d4c3a91ea110160408f4e8807347c1f2c0811e990ece3c39374875f0ecc3ae942a8753020469143a7896a11e4a5e43a5805e39121cdc02b005e346a1c3c10324a50d8e00c85cd2ef648f21a8c4af1c4d0d3631392ec855f174c10442ad855a0abc3b741c3838616c489a434b8262114407c93788687066ca4b433f845e43aa19dd27521890ce673784731cd50cbe27184e107310c9e00c83b926da44ba189c01924665b5c39c431193f21684500430d87fa12a4935430b861603c48be430ba30e389a180c32b021257a410442cd8a0e48ca164c7731fa50af6101911526850aa632090d4850300ac65541bf83663e140ddc2151f2106ce10d9356835303fc7d84193aab61be20c7c18f20b23fa431d905e831f063c7f386331fd5063e31b864120b5058617091f882bf00cc67440e99c5639a407d8e6e819f38e474280fb1d5102a6086953a804b0944019934e80470bbc1fb401fa7aa43d49904019803e0b240128019115e22ec0118753117a1a2c63982db0eb1008e00f82c9004a22bc45d874b1181007e012801908861024203873f0eca1d6c074801f0ada18a40b0830702be0ac434b818f032622ec46097ad074202a41e98337035256d433986c70dae1cac4568891067621d445380cf004506a61718c5919720b340f285ed035216fa0c9c56d0812100c2c786d50aaa06942b340a98fd622343f7887501d20e840b08307003e006439f86a10c9a19ec39586090151063e0af80e9003200940dd415f80321d6c4608161003e15b407480190eb61cfc1d0819302be063c36788bb11565eb42cb83268327058400f873f032622ac0d9889110ea5dbc9e141b381d20e840b08307003e15b400c875b0e7e22ecbd688ad0b2e1cac9e191470ca221c41a6883d114e15dc0fc81be832703a41d08161003e15b400c87650e7e22ac183840908060ce43f491470fde163c2aa87d10d26159c0c5955882c300643b288bc803f00643b288bd117606cc00f88b70d5a058414080e900321d6c39f8409080e230445588a307424f0ca058879069a5e743e188a705661b5c0fc867311521a4c0c983628503)) (q (ReplayFast.packedGroup 6 0x8fc9df807b002e043c3ae4b0f9c8e08dc7278e3f1c8a15d47254869acfe2212375cd432aba34d2264c4b107fa170c49e43a5874a33cc75384c9085a21a46cd8e6f27e2557410590fb1cb913263758e99099239ba375d29f086513268598d9a874b145472684c919ce1bac2168d8f1c82076c1d292aa8dd709d437544c99c9a339c6c78b09046e4a7c2648f2328263d2a584ce472166390257dc42d15ef33dc66787bf19e12bd631c926e90d3392428b85db1d4e3a3411b8ea91cba3ab4319853121a2075c84746eb885a39044348513046e519c7228af51eee3d1c7bd8e610c6a1baa57ac513046e519c7278e3f1c86394c31986ea95e314547204ae18aa61afa487cc0516b906b61b8890f03592b7e0408f1e8dcb1b9481d4ad980fe326256ace83282e38da569c13d04223c8255ec8bf11212ae60939660954f39f4bc08e5a8f8b1f143da456b8ad64d6497348dd843a3972413c72712c9066646e81988af3209c2bc46f18de220da552c4bf088d2a8eba28aa1823625d2498c0bd1ca1232649893408d9b09d4b6d864f83de26d230fc8c9236d12d6a9285d90b62061411595d10969005608784b9002a4f2230ec529240d186ea6d91170a820ed498d427b84f60a0c32791668b93187c2e487df0c3a186c366851b25c9187e35186a50c3d21ae54a886a85375974b9c943b05351f861e082a08dd71bac10d960c8dc31f846bc41df84c251020c1c1df030513a6370867d09d2150254ec12727024eba54dc02d1cb12a5ea1f8d328e171c2c52244a3aafa12342514a9385e257fa547c0bd19cd2a368c78b1909292a1600d83089507087410f8f9a9503049c76a40aba35a0c2412c80ab02a929ee458957693f302f479e496b817a39023d1c02b128906c601d91170aba08b40c28bff03610e3e92187a329a2501a084c10907c2088c19589f9071e1a5c4b548af8656174c4579479040e0b0400e938e92d71c5c2ee896a94a31b8c522c5d31f2d000e10c800293a715644e94a0984960ad24fdc2270ba65e0a4fcc10926b904ce05d813293ab01a453749d3a69a228a4e8cc8f1eed139e2bd84e7222252b2494c21f125126f6a1f8ce8935712fc2a0499f8462174ca9c4189abee08c42e987c10656081c0108187031209ccae582ef05ba0eecb40871122061802340c6370d0126768c1923092e75a0c9ea496f8426085c742496ba8aa4cb2000c21700de1e44000878892cf1c0c2ff49638abe1c5a4afc6b50a662cb24adc533255925662468b228a7f14fca9748d190e25d721ebc3df07ae0bda001c0f929a6000c46849578a522cfa3e9c3fd095e1f6c40d87d28e131764a4d870892ab262c4f8849f093a280487289e692a715c42468b2092a300c4ab7494f893e13c24a6c8bb1cf51fc63f88e8c929715c45504949805e4df24a2c63329c500063e5885f211a00024a1cc0518c5250607895d51dd115f62be893f8bb21f0a00fc5c3003d24f6224937a8b0b0ba417380570b0924ee23993b4927311cc9689074926f1e5c00287de926b11cc9ea8821099d1196231846501d52496b4289b28d07190449241a9805606a20c9c683032524ce32a974692630b7c139492f8a6655c2496d3a7245524ae0fd84469253040ca7483868ac7196c2b149278ae22b4a492c5332929248e05e878a92435ab4215491fa8424d52267c4a90de6133a48ec6370b8622e49d0487f8056530a16cd57b232506f609395c8809311e48f64001842e18dc2e1825108a6214c00090b110fe221404395270c3606f4a70804907560b6248dc2172ced1c7e38f910f0abe106a48cc5590bf51cd62578e348db75c5c39a86db088d245e36b9144917708c42e988bb1d890b2e16591b692031bb448041bbaf02432c0dd48bb82120e2e45d838a9227244c25d4915a1ba282a489d14d111522f655288bd152d09fe4d589131a3209fa489c9db04fa274a488c5d3045a17fa487c53f2e29240e4818e9891930f64464462d888a18b20d9c2750365241e11687009183112c863430b80d60c2a0f0d61103c122de334890685670acc46041aba1ba06aa153c445054d176eb2688b6896b111425a453785ce176a14cc2990a6d24362a38c8a86b300ec1ac490ba1ae53da484c51f1571241e32f96de920b1cfc78345db85e230f2102d1d704090ad615a85da8c4f3c3cb04427f84fe27420abc62702ad079e99190a503ce06ba481ce3119e1240608194c08ccf1964333871a85e70b8c17981f288d344dc23448399a7e20e47ed48c18dbe119c3394867861e06ba3a7c74f1c023d3c0938ef28e9f22c46e181291b5d12ee3a784bb0ea21d4c50344bb93ba1d344ef42c389762af20d5c86721da06ba0cfc2c3033e06ac46048ff9342267c3a6899c91fb26ac4de82770506274a1aaca01140a1d0450140a7814e39a21a4c34906aa2752153c6df054d1a364ed868d140523e64cb899f0e92268a445c88b11f21d4c3a58a0891f712844e248f994021d24502474f940628043a789da86830d0474447d78fae33da47ac9b92ea626da479c3bf062523c67f38d452cee3f4a445c9db13ba1d1c4f0431191160c442d1859f13f5231e7f38d451fa6231c6f648ef8af64512449c89311de168c54d48ef954a167c54e48eb941a29d42508a7a868359bc67e433591d62b7c19a8af706822bea476d02526de35da475c3c115ea) (q (ReplayFast.packedGroup 6 0x4afc3c4908d0fb618448b342ad8062019cb5f878900960ff4156878f21921e348a48801211a0864081845322ce2dd4211805d24b2094c12a841f0916123c2b981d500aa135c3da84ad0de12a2e229806707fa4f4ca804a818b8600b422980670a6618cc0eb85f3001e4f5a375d53527a91726aae8f3288ef163c0408f2288df11bc23b85c887e7189c375803107e629966118c211eee000479d43f38c4e1bac018890726923cf410e83f2920f30346048f5300023cca3dfd3111f963d4a30fcfcb1ebd0b26aae861f05923fca30fd3111f963f520f6c02b280504c62638b0f0262241c53281ed2aba2bc20f6c0d50b1e2eac5d387bf03da56dc30f4a65886204c251ed57d1cd9241e098858f098e2c3c218851511a702047224853843a1e2a3dfce551cc62eac5d380008dd73c7c4298f2c82631bac0988e612aba39ca098c6eb098e2c3c229879500561c3c72a941303ae39b456d85d30b72529473884b9026238aa3cac02b0e1e39547e58e748e1f5b6c95546eb97761bac38785151c991c3e13a8671098e2c3c28a8ba5262239142e99329148a1524387475d8e4e2642375cbbb098e2c3c3758eb7010650947488789085a200474e957d0a163aba375c4c7161e3264375472b9f96393a375d4131f963a4c370c42d1d3d1a7e6368001205d1a060408f508bc3326472245dd843e01ca23cc3c7041a0a22079c3a50322018c21880f32cd611e405e83ad06b739ac4a4850b1ce103ce0ac80c301e60d6c23cce5504ae39621adc0bd06b60eb6016804103a24c9a1adce2b06b639aa079c50b28ce03ca1b5c0bd11a625da079c159029e0894395807b01de03cc05e93ad12ee25ec7408127043636e2079c0bd275a2a044bb406381e6018a0b1c63b0b86085487c40f381e6367c07982372a4a058c9b3810f120d058e6c9863b2a4a056405e81631b4208546ca41638456030c51e40f383a608dc0b180f32ae6095c771802f017a049c76c40f3aa4a3f4c7fd80bd010e55cc77a4087878e049c079808682c7074cab9816286b70564093802f12d63b620b1c23708a605640b182571c5600bc4b5836a82c70e54735408782c6021a0e9c1d3085a0eb4128929d0f3a1f2c23c9525190e40141ad921f208911e6a928bd306b63adc3408e82875b08dc73941d3872a10b411b95731cda54044058e2b0f3e4ec2031c3ad00c6367c0f78d911b2618ec0e98159018602f45194397817a55fa031c3ad08f2018c73083971fa601044a495db1fda1dfc2dc87f7218a3fca031c4790bba1784031869f129216e4738469f817a00b4a0986611f9a57347e845e18bba018c7c289490b723e2a2eec0630bba0fe40f7875f1faa075c3198533159917762ee8063817a5b6c031929c8bbb3e342f08f8488f310b423c8e61072e177223cc4792aba11e4a098e6c8bbb3f7c9f3850b1fd911e672a90b31cb50eb63ae83ad1b3e364494f83f91516056406180bd03ae28bc28990e914ca1ad46d243f38c6600d4a8743ada53e59aca3381590186114c1d683f9044a428401483f31d6e02f44c3897b0436587a1f9c45307e602f44c394030a6a53f21f9c533017a261a1d6c15901860fe411290a100f600a408780bd130e500c0938ed12d0a398a1b5c12728050a6602087952bb5095e0208298832333cc1d28257032256dc30d4191999e0644285842d059f0104167908d2b2a33d219ac66516b10a6654f929c83230644218850b0d420a646b242cf8efa576c6774191832209d457b4299929235520d2d53f222647520c8c433056e064469f87bf1a8906460ac850b086600ec302822103ea144cbb286db0d3e078c0c88299059e06941b585dd03fe0cd4ab08390866b495c50583351d110dae110932f0c8e506c26e8398859f061401d91b506a64d6c0da82cf08f213845bf867314162dca0c8c69f03c60614110803b2e7249dc15083ad03220fcc61581b506d6105478b469f844200ec93991d5053e0a9420a825906fe0644a1c8f171bc1097e097825e84af0e9412b869f19a61b84217850b19b64f9c66e46e199aa337c31d86cc8d3f095c05e8ce9005a142c33086ea84af095c667425f824e343212bc25704be5734674802d017a17d63308cf484bf16e434f802d017a114c0ac86050cc24dcc6b2877d211a200412f909108461854061870b044e295453642578dc2334c670850b163210bc3708cd319c2142c66e8b190b8600b45a28cdf0a6610b466c83fb0bea4344105821b0ffa1fd466b88512ca25a3c12b8cd09633337466d930b2afa337c40187f7218a10c466c46e18dc210bc370842d1631095e37182568dc3142c370869f086202f4016916b0cc21dfc6ac96571af51b86020869f017a00b402d86610efa2004370469f8d3e34c258ccb19005a4dcc3bf87f719f243146774b199cc234bc69c85e1ad3a434219dc33b2bb50ec62e98541291a48f21cbc041253a02f401681d126490a6e0c2822105350e5694e80bd2569018e031879884af0cac08891ad17aa0c241cb83950762095c04b85e0874b2c3c7248b0f16320e946cd91cd1cba557473743a5874a2c3c58c8d9b0bb64a7c7548511046e10bc72e8e991d4a15d47464b1999e62c3e1d28515085e2c3a09ec13d1885007e31b801e961f2c3c58c8d8e96433cd421d8f389633142c7208e4710d2392a587cce71b1e142c2188b0f0ebb) (ReplayFast.packedGroup 6 0xf942c78405085e12a403380811e9629bc156948f0b823d041af8f56887f04cc098800f01aa06ec30f847700620f942298651120e10fc72746518262003c06a81bb0266187c1f28453115e11de1f28f291e4612a423986511e5a11dc28c8f1f03360154081899f1e4119460198bfb17fa163c0008ade87cb3c9c1f288c68c3f10c40dd4613a68a111434445c9839619421ecc3fb08a6019c2e186ea83770354007813102660f640dd86811c7d0fce79c89391e6906ee1ec8e3f0376393421683f28ad7174c99482270ad50fce01884530b920fcc02081d72e060d2c56d80ef0206389c09295c11e850fce25483f28b93504c7ad41bb87b238fc01884531ece305c60d8f6503ae06ec2e9941315b63cdc7ac88b126524eeca5243f388a6184a1ecce3f0e563932099c00f19cd0356007813101aa0f6409983f30f7e20e4463861f0b91231eaae8f369073163c13a86710102303c12a47bf9e4e3c8c23b96271e3d0fce22983f300621efc4838839087e221479e4839982a30647b480011e6d1efe1f9858f07ca20e422987be915f163c3df883981023d4a3dfc43f1c890f962c783e487e73c8c5fe8bfb1e5a00cc00080831e3d04ce1ec80d5001e06445aa8d1516a2346caae8d170266349412ad3290ba615841b4915882674a4c3ff87870fea4234020803507f62d3c5a984eb08a6019c2e187db095e47ec042805b04a6095405f813287b310c406ac00f026203541ec8e3f07e61a0634088390f7e3d44b138f3a8f7f436c9888f328d031a043df93112e06040c07c93291e82077471347bfa6223d321f9c3f30f7e1a02442c19b2ced20e67b38f4d26923cda30fc473193a26ac713443f88e620e21ecc0d5001e04c471f888507b210fc21681bb1e6910fea09955d1e750f6630f843f085a09d43388c1307b24ca221fc2750ce200c45878c25087d187e457842d0c3e3d72457cb0f1c9922167b38c17183606eca098fcb1e6e3d647b493290ba64f64a52443f883e389c99485d311450f669ec94de81ab003c68a8d2301aa1d7c68d40d59a2a035469142c98ae2471a06ac42d28263472007c13101aa003c28882c907b210fc44288ae8dab529436a85fa910b589c72c95230f124234442842f1d1522beaae8fb310d21c3e2178fa8887f0644aae96271a5d0f6609880d5001e1444164858f08a619c421f8e6f0e1e10bc1ec483987f600c42e1821d0a7625ca1ecce6b006201041ec893918a221941a5877310723b7445d8fe087b311cc0188c551fba2194a43841f0ee603bc10583d91dc20e2c7f7470f9f0a30cc61884732b364a4a21fc1911a8634ac69e8035127210bc69f42c9859206ec38742c98c0a294473586f1087e3954164931111e2231c10588af07b11bc63788f8894a30644ba18d451a5634f429a92930ffa1dd428b933f1cf125367f695011fb91e568ac85fc8e1f0644aae8d2f08e634bc5598e608de33f3c9888fe6801f10c406a8511001e06ec09880d50a22003c737842d087f114c020843f0de212a438780310f2a3f7c0eb834b15b64e5476e812501de570441c479588a61234abe84a9100e20b427887272ed11c3e2298e611f0e184e5458a512a02184c8b146f19fba3e2ca098fec887f010421f84a90de21c3c7f08fcb1fbd1c3e229806720ea0c3440585c30f0e331c7f946f19cc23e34a758f86887f1e547f6400f887e0644aae8d430952145c73c948f085a34fa002c005001d10fe6958d35253a1e64402957d085a34c20ddc02b0e1d0356098843f0de206ec2c785111646020413a8671164a10bc06a8e591d1e01041a58bbf1d1638bc156894c964b035472c8e932b76145c74b4b238376163c0408e8c940b18e435a87271402511c50241bb8a222c945918b270a2e2cf40dd8e90965b077499441bb8c0a3a5c74786390d6a06ec3938e7b047a2954aeb932922262cea593c47f1cc2145c72c8473165a399a4afc6e912be14ccaa98b2e964b2c9c28b8e5d164a2cf69888080964b181480f901d164a4092596c63913cd2c9e5538af702723f2c80f4b23993239647488fcb1d252bde64c9020954f3ed409c8f9e8de310fc09886f092bb25743ef88950ea91bc621886f090e73ac431a8eb48de309d43388af70de210b45918031154e3a7420f82ad17a638dc741887326512a9e3788511085a2c8c0188453198e075ca098e9b0efe2b6c47393952486049412589030ba60c045534b258d6a18e43939329044e437452a8b3a9647398472d95011006202c921879f236e082c229802b1b4e429a378c42d0a22145c3788e611cce398c58cc6350d6a1ba4501ca012aa6280a378cb191d3a3aec3788eae96332c3c7e58e9e961f54044058787198d2bde218842d1cba3a9ca098e98959b39747538fcb282640ea528c4532a021234a3044878c661ad4243934a8ae735949858d7a887f04c40c88ce9087e15cc5868acd14a210bc67b4a5195e212a428b8cfd005a523c6aa8a5128292bc62888cf4959b15cc674851703ae33bc67e8535259a18e48474573885a144467a84a90a2e33c4a478cfc887f04c40c88573153e33dc2178cf919d2170c586845300ce14443088d551aca0fec29d84a9087d2a7e2188cf68de312a4a47461194de33d22b9cce90ae62c3423f8cf90b1e0fe42998633162915ce2168cf1261633e220fc3fd08a6019c25780f92d12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x536c97589ed13ca18244f341ab8146056403f80d700d6003c00080d3098e02bc22992c70056459c3cb924300da01ac03f86050fe2062429e4157a5aa4b5a051c0af02b201fc06b806b001e034c28884c700fe145c05140d781a609ec0ac807f015e06ac87e80010082055c26394db06460ccc1958ceb2c4e14f406b8d06866706ac057822d0ba601fc87e81570c0a06fc0148ceb2dca1c542fe427b82b201fc05781ab21fa00040ab80d30a2214dc6ac415781a602bc288807f0356145c26380a3a9b6445c0c2932904b224440f18279065659f40ab80a32b5506ae057815900fe176c09940d3815e177c0ac807f074a01ac007818b076a034c0d5851504f639ba0f1d4db2652245c48841ab815e056403f83a500d6003c11c83b50066144430285151f86145c0d58a5503c60f84a6d818526522444221833322890ed60ac807f074a01ac34f41bf8ba608b4a6d9117030a4dac1da88c8815f02bc0df807f02b20f4403583a507da589c73a43ed80fe05641e8806b074a0fb425481bf08e600bc9d580ef24b90fb632880af837e01fc0ac83d100d60e941fd80670b8602bc1e891cd037e01fc0ac83d100d60e94b1383ec88c310bc28b96a108160fe4263846087db144473881bf0a220f4403f815900d60e941f6810724b90fb62398e5f0e6a0f621e8c1bf08ee589c1e883ed1ce911de0df815900fe003c0c583d1074a144423b861110d21b5421781bf02b201fc007818b07a20e94308803304f65b9465946d5991209ea308c07f193239d223bc07f195209ec64c8fee87db0f4403f81bf193233e21e8c1bf07f6144403385c307a20fb430880af08ed18460df83d107da170c1fd851100ce02bc29bd6271a850fb603f8159074a114c1f684878a2a39ba23bc45307da39c21e8c1bf0b86056403f83fb00ce04e41d283d1015f4e8405743d1837e04e457841bf837e3a4c0df83d10a2211dc243842f1d6239d494e8799100a55f474f4487a1d6082c3088e74837f0f4429b81bf085e01fc0ac806b074a170c033848714de3a2a243c5111d1d06fe1e88537090e543403f815900d60e94288871f095247340df86d5266e3e4238fd0271d023f4410a93f0890f14dc24383d08dab1bcc72c8a811d21121e03f815900d60e9411b8517090d14de21883d121d6082c01c91d32eb201fc0ac806b074a170c2888067085a11dc36a8a6f0a6e4a54375d1cd2db514de73485370c663f7a36ace810daa267494e46d59fda18cc29b4477a53e0f460ac807f00023a4c0ac807f0002114c1e884771cd60fb6128821710dd0f461e8815900fe003c000851108a60794b3e84770daa131c01583ed0e3a1bac25489292ce23a22375ce811bea40b236ac47702b201fc00783d103ca59f42e1800108a600ac1f685151ff2409436e821f2ed90fb61f693f70546082cbb1447782b201fc1e885c30002144403383a51ab229bc2178d5487a3170c0ac807f0002144436a83d108ee114c0338d591a7a356c254929d126e5b921e8c6d5098e056403f80010a220f4437585170e3e0104015834b02130424717472b8d6a257238fd027163240b2375c3d10daa131c0ac807f001e000428886eb0952145c38e89291ff63a2411086e90d6a06ac50346eb8b86409ca908e8087a31b542e1815900fe003c000851108a6019c3028d591ab612a431983d1046a145c6b081ab0dd21c9c35a8755112a1f7c4b4914d12d90f46319815900fe00042888d590952131c2e1845300ce0f4428b8d610e3a1c9c35a8755112a25843ef447788ee39aa36ac07f02b21a7e00086818a2a3a32328c5111d61187e29d93d5043658ea30bc5d304660a74b0044618e3a1182308d3f11d6d14de22980670b861bcc2f88849100239b43e995011dc5121e72c8e910a66075c2438e9688df154c3e6427b80660fec128845300ce4a74b72886f04f61e5c3ce87f710be1044237922688ef00acb728c710d3d1186b428b16871708c41c54189a9ce062221fd5f71175104e01d871e880b0ff449e4255ab7a0952018c0312b750f9622296c283c34a340f043598cd622da0c3c18726b10c360178a9a85630b7c29b419f8562067a152c449061907d648685fc81af114406b41e783ce554a06ac3fb0fb602be3fa92928003009406a80af000106ee43891b6800310c43028511036210c421681bb086207d40158eb717a22f3400041f580565b920ddce731cda114ca8085711012202c7388e7510be1e7c2e1863329d6185c2769576815f035401282750ce202ba0d2c57b0e2d060eac590dd06a502be0c2822113f60f94218803b0c0a144421681f5016602bc1a9855f034a145c0dd81cb014600ac4aa8bdb10e6182c47340af830a0884263856512665a541ac8461082a00ec0c28027085a088493996d30306072c18e83e100ae02bc0bc80ef2729078e15282a11116072c12588e720ad028e0f1819d01450f9628886050862088401d842d03ea145c28a8e991d4a3a9c75686db166d06eeb3e81ba855b078c8ea40a38146031a0ddc221178e475206ac02501aa10c457d4131885a33c206ac9fb032214442168cf919e2170c0338610804b04c400780d5037604cc30f83e508ee10fc15680251c8a11cc4628519133e390a012cf4f1e7211cc0cd9523082600943c785291eb6174c86486d4855b10fc0998131001e03540dd861f08ee) (ReplayFast.packedGroup 6 0x5b3c9b991890efe1df412592431002514c0728475200603f42ee4187830e5b3c82c4187817a5b3c8c4878b0496087ca299008825b021405e8003001e114c03f858f010204b42ab886103d904b60018fc300fe003c2c780810aae3a4c096850b025a01fc007858f0102000c2ab8085000202ac74780bd005604bc1f08e7a825b003c03f858f0102114c042800303ca04b42ab8e8c825b502400c878907824234b3a412b86f203b200cc0bd23e9000e04280bd001e00ac229807f030e000c0958019025a02044a4875f2806326409385b91da904b604280bd001e00ac000845300fe500c093874f0b723bda00cc0190256061c007808508a6020c09681271da23f2c77a40198006061c007807f0b1e020400c81a917d23a4a0d4c07f001e163c040812b030e0214229812d024e3b44910842f1ddd04b6015804123f64de43cb80f124865094768401980fe003c2c780810256000c0c38085017a00044a093ad0652006499495bd0b72151c63583b08257000c04280bd001e114c096812b0a0e2f52096c00309720214007804100fe0204aed875f19321df42e98801294a039472d412b825a000c25c8187010a04ac007412d830e1782095c541003300ac7d18e8504324874a654003830e021405e800f08a6006400184ed044604ac30f85d30ca104ae007802b008202140008453010609ec0919379024e3bd2001c019030e021405e800f0002114c03f858f010204b40018123035204ac12a874f066506a6015804108a64de403681270f121e347688ef1211a4524018916700b23bec12585c8824701ac07f94f88007114c0428187003201fc007858f010204b400081a90246000c12a812a825b02f4633967917e1000e03f8e811de640747d0874f000504ae05e90212cf23bda091c00f000233fc04280bd00560104229882b26f201b44378127025a04ac3c782531da23bc45f68bef1dd243248fa892918be0c8c9404019830e021400780190246107c596861e883f048c0c38085001e000422980831dae11b2091c0190002030c0c38085017a003c03584530c0a048c629853f0bc24eb430f85d30ad65aa450e8a1b1d1e182c14c4019830e0004042800f08a601fc2c780811dae4eb420f846d1d1e12fc00c8e9288db00ac020846d26f2092c09286128ca34ca42ff86930a0e0af230fc07f2d9e2bda2f0c085017a003c0418328883f01fc007858f0102061c0428453083e06a42f084bf003106a60d493ad01fa3fe22f0d3290a8e153cade807f001e163c040818718d64c3c00c441f883e01fc007858f0102061c04296cf2041107e03f800f0b1e02040c38085017a0ca6415878a830f0214007841f0652187c0c395b72252142c2f0461f8652000403f81870c23142c05541878002107c1948431010a02f400784530c22174c11381872312092caf746118a1617d2055c0ab17a917d66e685e1a75a3ac2194c085017a003c03580010c0a030c21885e10c22448c08d842d0bea174c2b58ec306be0ca450e8a1b0e6e182451146118bc210c404280bd001e114c21685f50a0e1f022fac085001e5b3c56645e1886210b429fc00f0002314c04280bd018601ac09184530c0a5b3c8c48a1d159a182c2b58a1a88eb4164072903a883f107c21884748a6f1dfc3be9243211a5094aca8e5e8a0f092c8c444ed8002030c0078085017a11de035812318a625d2236d1672d9611b223ac00f010a02f44298e6088db2374437441f801e021405e802b1f965b3c33083ed9cbe142c72e43e181fa45042ee43d9a61e529200cd32900322912194c23d12cd09ee2e18fcb1f3e4a2c7684085801e09ec042806b00fe00940008453222e4ca4125852922ce1e5c2838e4484f7003c042800101e701fc2f04085801e01ac03f802513f6003c2188001010a10b47248e4d005601ac03f80250002393c723863329c64a0c20f866f1c850216007843100560004216850b01ae021472640d79ee22f641948f5e810b18cc2e1800108a6019c2858e471c96507407288c1101613b43cf91fa801f09ec11b80d701e609ec186800f047e01ec077845301090f1633f909a82d737ec8094085817a01049b9877d0f0642348e4808504961f840b5427b81e601fc0c880d72d3e33ba099c4c109865394a0740f3801e4bd400789fb001e035cbb880bd0ba64ca4674802d1692028c2fa40d7801e000403f83a501e6035c11f807b1c8a03bc94987fb219211cc2e9855481e703cc97a800e81e7003c03f89fb0265003e000827b078a08dc061800f17b203cc263835196160cee23f898281e701fc079902108fe37744c1400f800209ec0618237078a010422985c306a202f444d833b2d3e003c72c8e2f044a505c4bd821b1cf50cee1a8827b046e0f14020807f01e6397419d8e8c86a3170c000827b078a01fc1d283e1046e00047228e431c7e11cc11d83d906a201ea1f0c2370de6391471f84730c3d0f1694f827b99f20f1406b807f03225a7c05e8001098e030c586974b08fe294c9d6863504f50f46061898a878b035c1dac431017a0004061898b0c6633da199d38123f50c8e1e2847508da14bc9db427b9ac2143c6ac41ab82462fac4ba40d78002339a069c53b269502beb188e8881470da49c6400f8cea1e5c9fa400182b201fc06b806b0002034c263847f035611cc051800f015e144430291170a7e)) (q (ReplayFast.packedGroup 6 0x123435a8218815f02bc00780ed0a16102c167433b8d1e003a057c00f015e142c03f80c3253e59ac3a7814f066702f44bb4329891a0862191c691001d02be0768cef085a03b40078cf10a161a82007c0af001d064612e85d92016071486940af81da064405742519aca55ac6b64191ad3e06440618237081611fc02080bd2bb6260c3bf8ddd2cae39720c8c0011ae635d402095db0efe1fdc8628a96815f02bc007c00f017a0642007ce7504a2003a12bc57b0825003e216800e84a310c42878e79018639cc31f896b131508ee0768cea815f02bc11d80c317b24a7c1a8423b815e03b467c40af815e3a34057823b046e030c12880bd061a19847474251846e143c2b08251085e0fe412b427b8c7e257a12bc0bd130e39642998e9084a311fc05e830d130645ac3be8e8b1d2e2004374887d131e126c38b868b131908ee05780ed017a030c23f8131961a260a057d29f015e03b467940af826208dc01c80c300ee01e421880ef0476139c05e93ad015e263a0d5c1a5167104c612b80ed04a202f406181ab04f602f409882350652143c19143298bae1cc2191c98b12f6179c2f4898712c6263a13dc0ed04a2095c0618431085a33c413d80bd22d61df4400908d13164244a3a824b0ada507c67b863f19f909ee0168ce8815f1bcc37480ae84af030c0768251017a09ec21689bd005a1984581825684f702f40d542579aca3434226967884a34a7c0d6c00119f503b60d680ed1ce906b603f8c9904ae06b4128827b086603b419182b72dde00ac9b9877d100202f43309043195a3c4499e887d0baa122446783a7110e17d2191c001017a00ac330850b20d109ee076842d1d2509460d680ed04a210c480b96f30a1640a2128c0ed2ce6000475e41ad84ae03b40d6825101da2f64061806b160606aa128d6cf1e1106b600096cf20bd03b607681ad160e528a0d6c0ed035a094456c85d90b6215dc25c89491dc1094607682511bf239ba128cad901d906b60768001035a2b644a4850b1fe106b60008ad92d3e3faa076c0ed04f6095c0d6818704a106b6a1f81ad1c5109ee076827a856b000473b427b800209ec078812709de4ac213dc0011c75074e755800103a638ea12bc0f104a300ac90e806c81db03b41288257287e39aa12bd6cf287e39bc25c96c884a30004498800109de248c10f918910da3a1a076c0ed035a3962076c25101d9094e05e802b0cc1094601593730b4214da076c0011cee0004498807f01da094430880011d5509460008a830f1503b600089310186131c07f82510f1e220c8e48165024a094c12a842d154a12fc19585610d1203b4056862484ab00047594253898e11da128d42528123eda10cc421100e204c25241d3824e0e3c3d68ab8837f50949228cc6835b02f442941a9a9b6445c0c281ad037d061e0788e2a825b03fc6754003800633aa043c50f07e900962878e78801f39c456e8e6c80074ed47384001800600040438e41004a0004229807f04a2589c00783a4810f009400182572d3e39bc01282570816000c1ad4025800204b422980bd030e00940d4929d0f321e6c8a491c926e600a40e9821926ce094c7469525021e39ec0438e2e84a702f4b3c86a71cf602a47174219835202f41d681871cb1074e0d48187017a00040618e930c6e262a0d4c187000639aa0c8c0c306720cea012c187004a33ba0c3c0bd032210c40c38395075a398412a81d31d4d061e0c384310006181403f81b10862000c0f780bd0002030c216898b043239540eb8978832300940c88395153d06460c380250006181403f8191005a10c40d88d2a832302f4229802500fe0644b3c80031a06061c33086b71a85061e0d481870862074c12983951d4e095694e80bd0f3647241ca84532cf21a9c56a4253886202f400180010186262c12980031ce5061e05e8187017a000c0008431018610b44c5821904a718cc73a4219800639847ef802d078906a6012843103520e5467b41a9804a000c1da8d46830f0e541d684311cc100960008025025b39140018001086210b45848e4c804b0094001802b08a602f49b986612312500c3bf877d04a204940939243025a3f4476d85b9235a06ec749412d88a64624128800308622004216850b129902167ce842f1cc10096001800108a604b401280851e650096035807f004a000c3028431036210c4015800300022994b728e40825b000c22980bd2d9e46241288e6e81570f3c00c408584a2003e0cd886e8007021405e800f0056000c229807f01564624a01824b024e445c64c8e2f0006003c04280bd08a64624125807f222e326401593730efe490c09680ab17aa3a4c8db821f1cf504b60558085017a003c015800308a601fcb6793732312500c3bf824b024e490c88b8c990c3e3bc48db9453043e3fe2055c003030a021405e800f0056114c01d8187085a142c05980ab26e6462433094030efa092c093880101ca3bfc64283a7056902ae0c3812d0a16021405e800f08a602ac59481ec8157000c0c3842d030a00ec03f8001025a142c0598085017a003c22980ab074e218c9d69189194e28220c3c085017a003c0158453030e06a4b67937328061df4093880101ca10b477e41a9830e0004096800f00d63b2c22980850056010403693790f1a049c8a4909b085a3c020c3c00313f604b404280bd001e00ac229842d030e) (q (ReplayFast.packedGroup 6 0x3a010d3630e720f9417591348007003c1ad835f007202a4001802125ea10b435b8001076a06f47598fc91d4106f6000900d078e06f21dac0011fd63fc47e48fe286bf000c0078021135600041af83b3ad3e3a521afc00106be408a1b0ceab08e63a521adc35b001e1adc1b0436b8766202a1b0c00306d606b40008931076a0004408836100964e0c12a43b5885a0d6a1b5c35b001e12e4a6f436180023a821afc94920a90d6e0078003004226ac0008e9500023aac67d893b1d65008625c8541001d000e007807f0b9a521422384c109720084001803902ce106c216858513a5059ea5d89190901000e001800f0b9a111c25c85eb0666059cb4f8e8e86774f8401a876086673a944a48e8c825b14a485a4021825a5b3c00785eb0b9a0084096800302024eb4a428b67114617ec371842d1aca4cf43be881b2136135c01485268043000c00785eb025a059cb67802084a714a4981416782024eb2096c00f0bd6173422384b900060cdc5f593ad1d490086b4f8d588007003c2f58021025a000c01c80a91d023f242168e7c800704b40108003001e17acb4f83b4825b008400785cd088e12e426094850bd601fc28c812d085a059c740870d27fa274c20c948082cf3f24199412dad9e0cec6774021801e173422384b900421a140968039015239fa096c021001e173422384b9025a25247fc40218006003c2e684470972129c2f58167086210b4010836b04a640dc0ed828082cf003c2f585cd088e12e428c8cf31d1a39fcb4c870d041618749fe4003801e17ac001812d1cd23a0411f807b01de4eb2096c5cd088e12e42f580afad361462001c00f0b9a111c25c85eb02ce0d6c00785cd088e12e426094850bd602bc00182b71146180c73840af801e173422384b9098252142f58003056e228c301812d2759000e00785cd015e000a0b3c00f0b9a111c25c85eb02ce0d6e7408beb2759059e00785cd088e12e42f5800f0b9a02bc73740038672000a057c35f0a3100866b788311ac5003e010836102ce02bc00780011d563af408082152d3e1a9c74a835b0f5906f600081bd20a90d8628580af001e000401083c7037a3aca010c001015e008474341bd817a04bcaca937f02d1059e00780af0042059c0d6896f000220bc74380710f1e472400081bd1c75059e01080af001e00040b383bb19f625bc75e8beb00e21e443c787e723923a1c1e38beb23ca3aac09286f306c2477a1ddc50b02cf0084057800f0002059c4b7882f00e21e3c7438eb3239223320b3c0af0359008601080af0002059c75584ef1c76049c25780f50f5624c40b24167a82e059c01080af001e00047558ebd19f64a9c2878ec0875b417c10b8d7482cf505c0578021001e00047558ebd19f63acc10b83ac8043142c01080c3000202bc498800f00fe053c04b85131d8228a43218ebc8043505c01041559e3a41b4b7d9034804302bc007800100420f040b381551d79059e010800f04ea144c285917700fe51fc8d64021815e000401084ef1c7633ec09380f12561055671d8cfb024e03c4a38878f2392059a04bc127025e3c4a010c0af0002044425c939100fe2f848d6832b0612008404b809b0a1605541dd91dd0b9648643828f170d3a0e4a08fc11f1a0a265a1b5c36b20a10d6e40e86f30d9e4a4211dc98113b212744eb40af801e02bc11d850b018610b41ad8bd91d523a7c22696790b4238e21adc0bd0862262c320850f0c863aea11dc0af0476003c749835b1d1a030c05e83c51d161134b3c85a11c5d0f1605e842f2e56262a1adc68f015f02bc11d800f076a0d6c1e28eb11d523f2437043c5815e003c11d83b501860f1405e843107c23abc320898a87c32b744c586411d390f16057800f047610b41da435b815e003c11d83b5018600e413a807f0d22053c1e28eb117b20d6a1e2c42d0a2602f41ca8eb515ba3a8a1dace8f025e010405e9595275a1e643cd80ef229247240b483c71cf6541472c81d12db102be00780af076a33e41e28ea90a1e00641e78ebe876b0ed4057800f04ea0f1406184310a1e10b4bc796cf19fa02f41ca43c5876a5bbc05743b5815e08ec0078e9319de1a3c74692a70a1e3a5a057c0af1d620ed42168add1d3d02be1da800f04ea02bc218842d2f1e0cccb6786a0866701046788e9b01fe02f49c140af801e01fc0618691029e02bc0938332815f02bc67243b58476003c7498cef1d1e085c1da86912e963a344418070876b33bc8ae88d91c5d0eb64419528872b190c4c5436b95ba40e21adca8906b508ee007823b06d65a7c754436b86d60e54b4f94a71c661df484693b1085e3a621cac5a12d3e2524752436bad3e4f74753423b847625243478eb084770dac348868f085e252474d8e35017a08ea1b5c68f001e4f744a48eae86a35b9c241433bad3e33ca191c2172cee3a642ec92ee815f085c491400f800202bc0078e76847700bc0939006801f0cec1a880af0476003c191836b090a39aa1b5c07f029e030c4b58e7106b704bc28983cb07ea28921a8c0af129239c211dc23b015f003c28580af06b6003c03f8351018659ac0a7836b0e9e0cca1b5c001220a03bc9d68333024e3c4a1a8c0af06b6003c000807f046e59ac061814f06d60d444a49068871f00047508eb30aea39921adcccb015d0d4601a8e2d21890b3e35a85310c7e2ac486e8aae81db) (ReplayFast.packedGroup 6 0x8b448895d902661b8c0e98e2681e703cc68f415581ee50fc0aa9329148a434c2c780e884bf000c12f8f3a825f176468b8f1f244e1fec3ff90c90f265afc7348231216a15540ee830a81ef03dc665812f05860b2c17e85d90006010494987f511c2398499e842f1e490bf62ec80031e764a4c3fa933d085e3cd20f6d2930fea200401785d9000610bc79a81ed0bca1134ac042cb8b62176401b822b030a48548e580e1054e0dc48e081b5039614a495142c381ae000c724412f81ee332c06b8003025e11cc5598e40825f3cdc9ee8f6881ef03dc0aa812f053317640aa82530006097c001888500064a4c3fa933d085e3472129c0d700063cdc68f8f6703364bbc2178f5882ab035c001807f0752100c86996730ada020468e9293089a4b3c21140f781ae000c07b825308e62acc09740f78b1e035c001807f287e32dc0aa8c9901ee434c68a86270e461b1c2b680350ffa1fd43ff804103ae3e0c3ba880f0f0e017c2d4863f093e34a43978d2108a2508a12fc8851a45094e79b8d1f1ed2066c42e41ed80060fca079cf370686010407941d3895e000c0e980f9005653020e9cd1b08e60e6ca0a94c71a4212bc2f58e2682ab349464c8f52825b59a472240f79e9a326468f40f383b64c5a06bc0030002394434780f701ae000c07986911c4e10bc0aa40f38006393206bc0f301ae1734093c12702ce22ca06bc12d0006391401781d3025e4f7406b41d3800603cc09686910186163c25a81ef07f2189c0e981db27ba2f6451741d380fe053c0618f3912d622c4513412d999603ce079800100063942079c68f01e603de348842d0006055471340f38d1e02a4001807f01e6163c07b86911c4e04b40408b2103360d0ca43878b0f12127484688011c0a21f47ad412d80063d3c21d8f4a81ef03cc289857c81e701fc00180a90d2203cc7a88f6f010222c479d819b059503ce03f80a900061a440a780f301ee144ca34802b025a3ce47ba86b50c8a2802096c45111622b6c4d285a3134d03de7138bc3025a3d3c740931101ee3ca4129936e825b00ac22888b114f62b6c3cb81d70fee04b430d8f22825b0b2c17e820b025903ce00180f303a63d3c7b893dd1e71074e0158451116229ec56d81ed0f2e076c3fb8f3321a227e2079c00301e5059e25c844682ab000c725843b1c8d04be0018e408153000c67340978c8e17ea043c2312169003e2e690b5071a17ea001c0030002021c00780ef126238ec2778a9c801f003c0549369010e000c000915b012e24c40e981ac812f000404389310186003c00185b900fe053c04b8a0c8153021c00080a907663aaa054c00f06be021c00180a90a1600040d68eab1c764e1474a40a98006021c007800100fe053c04b80a90ba6191c2898001012e1b6c0d681550f9e29e453f874314f902a6ba2847f06c229d2043c003001e01fc2e6812f088e021c21880af26d2049c08e80a9048e5a6ca56842d047650b2057c0390b9a111ca4284b3015252b421694812d4d02a622f8166810f003c2e6812f088e521400180a909660da4043811d048e02bca2f81f4815f50b485a85cd088e521427d862901d208dc01b88790585021e007812f0152000c057850f010e17341b48561088e12cc209867c810f4d7c28785cd06d215842239485285a17ec123854f22b2021c16d86c117c613ec50540afa6ce1734223850f015e13ec314867d01d31a4c28f8566815f4d7c9b381ef0186173422384b3285a091c04383cb04be3bb407480bd03b628aa054c00f025e000c05480af024f173426e84468153003c05482990a3201fc007812f0152030c14c847f0006053c2e684472d360ccc19d8375098a118c0938a0d14ee127453a41278006049a19dc00f025e02a406182992d360ccc2e68447094e0cea199c00306650a662e684470a260f9432385cd0b5e17ea054c00f025e000c0548299015f02bc08e4299815211fc03f8003029e003c2e6812f088e4d9c9af88ab018607bc85a85fb048e15ec262913d05320cce763969f06650a663b2829886bf000c459425f818602f4509412f801e000c054811b2e8a04bc218825f0a1e51a41af85cd06d2059a12fc07f0006053c05497450236030c12f80bd141904be00785cd025e143c1e283bb0832429434582db0bca58cc33c44198b9a16dc2fd43bb801e02a4001811b2e8a0eec09744138b9a52148a295f722b10f86118866686bf17341af8446878b003c001812f0a1e51a4054974502360eee2e6844708fe0d7e27c899a825f02a4097851886b71934223429991d6224c594412f81860a6403f8003029e02a423f974502361d944758127824e04bc71a429986b6003c2e685fb018601fc001814f015211fcba2811b001e17342db85af067623ac31584350e9e092c14c433b801e154c03f8003029e11fc2ef80010b6e23ac093812f0e9e0cec782435b815211fc1af835a876b1d6cb7f435f80fe000c0a797450236030c12f876511d5097e093812f04be5b3c782435b801e17342fd8911000602a400785cd1156111a054c00f09fe003c05484310a261734216932f0c8e12dc010c0210bf508ee9b18875285502a600784ff001e173428980a9085e111c32383e50bf615fca3e41bdae9e0a5c9e540a9801e56dc28980c30b9a02a41fa83cb0866111c1f284d9084a08ea054c00f0152173432340a98f7a)))) (q (q (ReplayFast.packedGroup 6 0xb0c001851705960c0406b82fd085e3974020830d03a201749f585d90efa4cf480942fd8e3a09d41fc82fd03de57f496086dd15a10c9e2998ffa8603019ca86800285fb09d4afe81ef12490b2e0338ccb05950b0e8e6806681f712bc07d84d4850311cca0a412fa4be000a079cf032d1240ea033c0f300cd02b621680ac8213196c42c406780ce10c4084812f1af6019c831842d20860a047f7923922da1df2097c06708621144084806700060bf40978281058614541809045196a32cc7f994732af90c0600183012afa202c3c392391ce90c0601584511fc240ec0ed85d911ce2b6c9ca824b024a040c1808e8485870b0c78a843b20890b0e015845105863f8478181db2a390b0eabe843b10163b943c392388503000c0dfc515058504be67c8109821210c4033410985fa0424140812f1ce2464c0f6878922da4102097c2fd0212019c001807f08a204bc10b919303da21bc3c4824b211a2004abb957d024a527c28a85d92d9240e418084a712524012097c2fd02120a04033804100560b2c254834b125239a40df8fdf1dc655f4369812f100506fe0df82a71cf2395435a863f03062802191c5151fcd0b2e24380028213019c2188cf519ee0a0408482fd054e33ac0208323064e33a4165884b25490c9e6b68d3b06d641d2191c06705020a9c6758641030649b467e42fd885a019a165c21112b50a0603380030502131c161c517085a10c42ec825d0586434c65b81c5064e0822161c42d08625b2412e90d327fe18b48af82a285334424930428180ce000c0848515085a3a64752827b808255f4401880b24861e1c3cf91b7235e4cac10593de825f490ca128e608213000c28a8cf280cf000c288812f1d26019c140827b025e035c7468e8f000612a474590751006202c921881d0f3e0e1c73d85171d2e55aca1483390a7a205c848886d09e5019e140812f0006019c28a81092052408480b8451095212340258421054a201c2e0882d114e13c2084c28104f604bc00185150532145c74780031d2e3a2cb5d90751006042440e87f128510a663408002850309ec09780d7085e3a44749828103da39aa140ce910006145c7498e970d6a000c31f81bf1402280c86e86c50dd21b7461f8aa684f733bc097c0030a2209ec14c828105860bf4165812e85fb0bf4165ce9f1d625bdc16542c381ae0c8a140c07f193239d4001877305023e1c7c58c450a2a3e22140c281101628f473842818f3e0a0214cc27b005e000c14c82c30a2a0ccc3bf92f3085e5b6a199d2430fee46dc94996b286173aa44708e6285870b0c06b82fd9bba3aa4a43885501f21fcc4b742cb9d6238143488e3885874f7410b9487085e035c5db429980fe09ec64c829905863e34988842f1fe50b0e14c807f193200bc1fd80030ee63e2c28a8f8908e64a4cb3b84a90fea531c2f18c7e853301fc64c8e750006145414c87ff2c510a663c981bb289e39bc369955e85031e4c0dd91bd04964cac738427b84f6035c679929319e245b43fa427b99f20a0413d93eb19d109ee0018511085e0a0401780031a6e0fe420887fb0ffe43243c3829908e609ec6a1956b2ed109ee239802f08221fec864800304f635e428b82c284f711cc01784110ff6432415382c31a6a09ec6bf42c3899e55ac869825d1d12160c11195ee854f145c00142998006010428a8d33218635c2140ccf9085e0a049ee8cf6850350fc675426983de1a0a097ce9f006604bc10796b312723ef212fd5550c8a16b2097d4970f122004b3b86e481e7144400140d78a2a000a054c6410a664a94425964a800700040018e51000603cc05485cd01ae04bc97a82450862398479d802d03a201042168ca31eb904be06b80a90b9a03cc00184311a4604bc79d819b085a46dc4fe8f5c825f03cc054843104ba434c98a842d0389035e05485cd290a03cc2c780d7265e08cc33e945f285a5c142a4842d076a08ea06bc0d7025e02a42e68003267a1df467392391c81035e09780a90b9a03cc06b800304be56249ba425f84ea19c49bb85cd290a3454793802b267a1e2445691b71146082c85a412f825e000c72340a981e610c400180f3015204bc03f85d91996097c14c82a7050201041348e60854f10c479d429984be03cc097800308623d72140cccb2d9210c402b425f8006097c7274269ab124a9212fc25f0c82076c0548ccb025e01fc07996c90b1e015c327425f800602a46658e4080af176401c8585045647640c29215239609a436f80e1054e0dc48e081b50a8a0bcc2a6855f251e015c159845f08c611a2054c0a9000603cc129c4311c9902a62ec812f0006163c0548d251ebe094c79e943f13a20a02129c19b260902a6001812f0b1e035c05481bf03da094c7938f1f1e4a434c0c8856d1e42040c95f4253800607b4a1f8e4083db00ac8c981db11b5074e79b95871eb104ce9488802825f10b407940f798ae389a079c0f300063912079c0f70b62129c0798233285a1b8c097813302ab11cc01794c6826719f4119942d0d26517c66585b10bb2521406b80031e6e3d9c01784e929b2151c7b28f27261e11444588758825f03dc079867d046650b43718529199616c425380d7000604bc23994c5081904be9f48f3681e717640aa80f30532094c0f6825e81e703dc0aa80d70006163c079847302662acc097413380fe16c42ec94850006) (ReplayFast.packedGroup 6 0x1734a4288a280ab48a47444041a8d60d0a01ec06b29f2048c286400fadb65d0a001c23d2859000602a84310006019c0208055007a003c000807f03620482001c055000610b4288809900cd015606f80d700ce00ac05492930ffe1e1c97987f5211a59dc007800100aa13bc13b916681af019c01580a925261ffc3c392f303961fd484696770416219408180030a22575c740959f053d019e01e80030bb6019a054c00f0002035c755403d801e000475e803d022a00e40078003000252d4883843100823aac7438eb92142473473b80a91cc90456000800f1d7a00f42188114824339dc98c8e64822b04540338001001e39dc0f68eb8822b000c2888067007a10b404cc001001e3a8413d8eb2807b003c0008e95001e000475e8099007a003c00091cd024239da04cc00f00023af404c847f007a000c11b800f00023aac23984610a220e3a04cc03d001e000404c8ebd000604548e5800f00020154090d3eb1cc90266097803d8002003c74a815f00ce00f403380df0132057c090850b02d5026603f8c9902be10bc04c416b801e09520afc001001e3af201ec0030272003c000803c8243000c09c800f00020154bba8789100241d475040df8002003c74a4099801e000473b95931d71019e00781ac80ab003c15a403d9cee246c755400f80aa00f4033800f0005021e2e685510619003e28b85110b9a4cbc1f28515085a10c411d8087001e199cb7f858905d650aa043c5cd0a2a144428b932f085a10c411d90b501322fd41c180868133145c288842d0b9a10c411d90b50a2a037c09040878cce5bfa02ac0670006145c288803d0b9a17ecb09842d061900f603380030bb600f2029c6952f2d00f600185110079012e2bd82310e3500f615380870006019c01e805302ea000c033804b054e00f4043805301de1734263815f013242d42fd820b2856453c1de85b5088e129c13f833900aa33aa0afc5cd052a2adc2fd40538b9a014c2e680df0bf616bc49f40dfa856238c17682dd018e05e204cc5af0f85021e033803d0b9a10bc02584c72efa15b404c90b50bf61b8c043822d0b62129c0af80df0fe233ba0afc0df09e653042638b0d1aaa135c99d9474813300f403385af2ef900f615380670b9a00f404c85fb02be44bca15914f077a06f20afc0670b9a012c26382a7007a02642fd90b502430f84b7f40df88e6531c01a815e81331734461823b122100f603382a728d2012c26385cd013200f406f90b50bf6082ca1583af2a220ef4188827f11e1037e01e800300ce0264153804b0a52037ca1686e32856238c1d782ed05ba54441de80c702f203bc47e881f1cd5037e01e806701320a9ca3485f92482037c18983bd04fe12ec73c40df8b9a014e46f8312807b012c26380670b9a4f2c3148121216a05ac029822d007a07dc06f405382d6019c09090b50b9a18a49e58099045a00f40f781f70852019c153946900a6012a0b5c067010e048609080670b9a18a404c94850bf203a413c88792e420484033809900961734a42862901d217e413c88790e0653943498581098e11fca6d81850b6210a4159842708d1048603385cd0c524f2c04c82a728d2012c263847f285a17ec4888121248200f416981f903ee10a406f816b0fae0d0435a81a1161a11cc3f841a195862be457e8b1d068a22720b5c4c708fe266a06fc5cd084e037a090d6ab00cd026603382a700061ef465b86d10e72098c11c829880a7131c23f83110fae266a025c0670b9a035c1538121085e012c02990b51d324c74a1585af229d014e02580d7054e019c2e68121085e02647378053041605ac98e942b075e0b748a79709214a0b0a025c0d700ce1734090842f013239bc029942d041605ac025933d0efa4a9472e409982420a9c03385cd00060abc2fd8ab7054e019c2e68121085e035c15785fb216a08f404c93cb052e0682157c067052b17342d7977d229e0c4a090c2a700a6035c0339469024207bc75395fd05960a5435a864515ad0a566bb902526223ee20dec1c5055d048603382a728d2014c06b85cd00063a9c14c81bd28564f2c31480e9216a0a5418840df8242111c06f8026837b1734a1685fb047a14a4afc81bd0e72282c1a088ec85971bc46a0405380ce0c2c029416ba02605aca438d62858706841a6827e83434c74445903e81330684165405381ae019c161891100a623bc17e405380ce035c23f80030586244438185cd048642d411d8279290a1c442a5805310f219cc03385cd088e0f9423384270fd1014e13a967d0ce20f74131819d1da619cc0298099092211a2186d36310ea0c4a185c55305fb08b485a42cb8b665df2161c5cd290a2444386822d28ba5c82033c0030a22000c03382c30a2e441c21697590e3a0b2c742803923a6441417e8ccb1cea000c75f86ed07925a5a180d58b21ba52b217ed0531e1210ec81d42c385860b2c18082fd1d26131c73a804106150c0616580d71d510bf666580668597000c28882cb0006019cb64803923a6441c474806700060b2c2189107058600e48e9856322165dda165c0030a2e0b2c263847f06021c7417e830d28023a5a186c473160227aa17ec2cb00ce000c28b83010586144417e8ccb1cd50bf62398b01061a00d417e94c7043612a4740430d960211cc72b830d01de4c32186c0770052505472f42fd8a7658f421e94c68597)) (q (ReplayFast.packedGroup 6 0x6a62138431084900de01b821e820f030c1b883a881334d9c01b82330c0a06a203ac4c700d6098a005c00b00ea062c115829901324a7c21340b5885a120204cc09923a201d429d803500c6170c26b86f3043658f204cc00b00c658b427440758016018c03a8107016a041c04c80750016018c11b83f32c5a12da083c09900ea002c0318461046e14941f98e6902024c3204cc0750016018c083809901be11a204cc09909ad037e06f84668133002c04c8062820f01d40319417020e541407784272c5613a2083d41700ea002c03180b588d258b425940758016018c03a80b50c6e002c0ac847c816b131c0ac82992a8e46ca03ac075016a4a7c23640b58016018c2ef8237086239a424386f30c6602d41ee94cf10362004072842d076502d611b8431090e131c3028257085a0ecc48585711669026610a8101013101d603a80b481f710b421040b58862107c21681b5084101d6031800b0c6e170c0808215234202641a5850f00a9002e03a800b0072474c273400b89ce01d4083807b044a01d4083807b0416474c01b81f700c60a64230842709da074405a853b07f6113c254800a80eb018c274807509ce09a437980fb084d09a6a8684d680eb018c03a84e9098e09dc1349759253e39a213bd1b308a109a603186f30b8643ac105843104d217c4319842484d3018c257806910924e2c216929f076501d6031827700ea389c252826909765d6425e923110922004072842d096909a60b1950d097901d613b8063095e01a42738425283a1204216842702c609a403a84d684ef09dc2c2c431084d0e96218841884ef4734134c0632532118205bd71f21a1018e03583a5016e09fc031827704d208ac23642778862109c21782992a4a09dc10a84d684ef00bca92827708424a842858e8084ef120401786370b864adc294961b04ed09a605b806b031609a42c783a500c608ac27c4269816e01ac2c282990316171205bc0b728ce09fa05bc27f00d60e9494f82372cd6018c217850b08c2135c2e180b707f643143fa84e92ca213b205bc3af097602dc1dd422b845606d4134842d06be084429980a92e0d09a6115826908d243440ed962284d308ac2c785df07f209d4134422b80d608ac2e2c4310b9108ae2e3842d0756171411585c988c2581421345c7870e581473045c58a7e10c40da84248b0b14fc131843a88fb030c1b8c0bd131509de023802f078e47dc02e422ba39a14fa0dac6370b8615c40239289201e2024125877508fa161413b8529084e00dca56822b030a472c8d491d7036a0dc497b42778ae2170c31b8047201e4a244048775100646042d38277212d16162b88637219e14c413b85a688fb18dc2b88047251220243ba847d08c1160e2bd8ae68b032084363457f88920ca22bec65b2c15034e87a80d28017002cb624577842e0a622bac825175d159e2b88a1a83c3096c158927b213e0784047801d10d5158625385b08003000455a455b8002156a065c0010195155e0008b7a8aab00045c3455380022e2a2a5c001171114fe0008cce8a6f00045c84527800236ea286c0011c2d141e0008db289ff00045c94137800204da09ac001026913e60008de889e700046d244ef80022dda276c0011b3913a60008d8c89cf00046c744d78002365226ac00116f113060008e0e897b00046d644bb800236ba25bc0011b5512d60008db0896700046d444a5800236da248c0011b69121e0008dec890b00046f944818002366223bc0011c1111b60008dd088d300046ea44678002374a230c0011b21117e0008b8288a700046e74451800236fa226c0011b8510ee0008e148853000470d44278002365a212c0011b3d108e0008da2884300046f8441f800237da20cc0011bdd104e0008dc0881b00046e344038002381a1f9c0011bc90f860008e0a87bb00046f543c9800237221e2c0011c390eee0008e00876b000470943b38002379a1d7c0011bf90eae0008e0c875300046e2439b800238421c7c0011c410e1e0008e0286eb00046e5436b800236f21b0c0011bc50d7e0008dd686b300046ec434d800237fa1a5c0011bb50d160008b8e868300045be433b80022e62199c00117090c360008b8c861700045c042fd80022e52175c2eb14762bb42508ae885d70bac51c849f15d50bae24e849b147d0b4e31d891e8597275c4ee849b13b10b0e15a82b993c627cc2508984856b0ad44f4849f13050ad624e849b13190abe46a9408854f01940398449091a12a43c4878f101e5614864960f09e217142e392d72852134c1d58abd28690a7e0008da0853300046c94297891a518444b4295a39a57f213fc0011b3509ee31e8bde84c7018c1d242558b8618cc460423b8ba62a941b490bd088501562ef827502b2131c38e83f5079648fc02a4239897a1b64223421f83524d9a0fcd0f703f106862e181a083f314c4b4741f7820e518c37e41eda27e52ca0dec8331f3d06c64fd81b0835b170c10f90ac834318d493341999fda03947ee41918cae0d620b5c5c30c6653ca0afc103192d04be258840481ab019406a41238426532a090c637051e552c92d4115817a599206fc6a723e24a4a06bc051296e50dc43b93ff05825ca2054c1d1005a45243dc8198813348c437983c70132213c0e587e50572470204cc63724620f1c3e3407f885a064202bd6c9086250fc216805680cf) (q (ReplayFast.packedGroup 6 0xeaa05fc427089e12a42e180d4813b04d429f802b08460a7c04e829d017e03ec0d881dd07e64f1c07c8189096d0776212899f09d618ec0ee840304622954aef41dd889e12a406a85c10c76076c22784a900564a4cbbc96770ffa1fd43ff86e304161dd440787870c02491c29488470b5a183c4a741b181f6108c09a853f053e027414e80bf085a10944cf82310ba65c6c2758a550bfa24240d8975f166e39e20d8caf5073503ee14f809d017e267c11e81b101f6575a0d8c4eb098e146207dc29f017e131c04e84eb053a15ac99480fb085a108c09a853f084a00ac0e590a7090103ee52286931d8657dc2e9823d086607747d695e106b622ac23183730cc609e41569790817f0a7404e81350a7e02fc07d83870056107c08193c681f710b409a853f053a02fc20f829f013a0eac0d88e612af65afa05fc4d7026a03ec0f183b50a2e14fc116878d22921fe41ec80bf08d10f660eb92cd240211321dac13501f6108c0f1842d0a2e14fc116878910020394240422da8125afc1b541e3853e0a7404e81350a7e06c4116945d03c6152cb9041e3845a174ca2e802b02065c8425494b90aa503ee279809d026a14fc211863903c60ed423381d701f610649668535211d03ee09a853f013a108c1da84a9291e03ea1dac4a9005624020f1c09d053e108c27584c70ba608b40c28a5503c64dac14c863903b62f7a14ec43105390ebe3038106874f10bc240429d884604d429f829f013a113c254802b053a4a4c06a97790ffe1704371879326250a7604e8423026a14fc14e842f075d0a762548c452de6523c226851708050276276829f074e027409a853f0a22163ca648431089a234c14e43a7813a04d429f84ed0a2210bc1d480ff10ca10c41d7409d884604d429f83a7013a13b428883b529920dd21dac51101ca200c921940909cd027604e83e0874f107404e84ec826b005409a409bab5a044438283a701364e9c39043b38b0256721d1c72714bd09c6138831323d5085610a84328717143c1588265011e560c2818cc286e3427c00e825b011e111c80595b2842b10b413a82b70562144c13291b10812023c00990ab2b0651f420d41a18e4e113c0288877286e10bc092824b042a216c0d043698c725baa1acc5d32e350cc611892fa84db09b48cb85d908ae4f3a166d1eb04da5b1c11895a9059a488c00e8ec885e3588c94942df83ae076c78f42bd83ae076c7c3429dacee066c2284041ab2e010205fcdf906d5027604e80150a7e14446fc84e6813b02d4213404580565a243c691490f12422c07c81db248e46bc3d080bf0176001c02292d9074643bc04e4297871613a209ac42300160a7a04ec09d026909de3b6925084e735a469c92cb1b0d09a6b6d88a084c71a2c38b42599ca603f467e4257817a394a123d44f2daa1e32122d29301061ffc73c8793232508fe7f2903720a25d7c6b7423b888a189411c8508846f1a4c59c423384da5794384422b8aca4932112c723020d087e3919362841b1c9c10640178a2e09bc218842d002d05360a68c3a84372c1454c83f507020e14625421589ea13dc253848912423eb2106c44f091a15c49aa8809100e217c41684f109ee10f409293fb0c41081e0a49235154a07fc04741ab8e7e1ba431f86b50d7a06aa101c26d232e023c00e804d152a51bc0a8407d8e6e053403e41f7a37e3ed20fac01d2c4a0fc40f9920b06f64e220dacfbd20c6410c9659068835335e4b668d66824f13041d5892f06bd041e224829681830304074c0392145037e1de8312818303042e880df088e130c37f40df8ba219ac334865f048e1c0c30090fd03ea57e2060c029148e485c30b40afa8321cf403ec3bd011d00de75781d71cbd00a62e9802906d201f401b4099988a3e4a03ed64d048e17fc38685188053111c0148037888e08cc14e82070c2e038403d4029802a5354ad3810d0026131427e808a802f16241f24015806e00542768029015e109c01485cd088e129c119942d005e1b8cbbc4015802a108c06f8017084e091423093e70169005e00b803780521734093827e805300542114017802a108c06f84eb002e040407a84d70b9a111ca4282472d3650b485a84ef09d20f94349851f261d005e25493e2802b00dc11f93bf25ea4d7c014801701de174c5228203040e096436b8379285e297400a8aa5084e09fc45a84ec806f08cc30280370532037c03e85d3154a041c2ed82330132102cb6d81ef0ba618142fe85ff0d2603a4af082bd06624bac13982f105be030405e817b946e28c43048a32820f0a6406f85d300fa2a94a0b945f013200bc11985fd0a9e151c237810708c207444d4820d0a963a041ec92a10841041e2e982330c0a0a749b540df8bb6139a03ec107053208cc03e899f09e618f44e4407d846619f42948099020e0a64221817b2d1608cc04c870100fa176c14c80df06d501f608385db0ba6517c14c823303521c0403e840d068a12141ac83c703a206d40fb85ff0e0e1bec11d41f78a0e10341da814f02522aa49248aac836b103424283c707ea10a431e8ae480fb08cc2e9807c820f174c14c8233020e06a438081b500fb17fc2e98faf002e139403e41b5890a08341ac41a9ab6e09fa083c5d30466131c03d829d0bb6081cbd3811c81330a6404c81a90c76176c083847d0899041e2ed82990c761184a09842d020d) (ReplayFast.packedGroup 6 0x10a427c840d0c7a0f3c05e898b13b652841814005884604d429f809d000a001c00880250062024a008c007000a13fc288834100b2108a003c007000a027409a853f084600440128043012a0d2c1dd802b128a3a0431985c300ca10b41f0804727e615c4257900f10da124204ac011004a00142888095036204d429f809d000a001c021844d084600ac4a281890c66170c032842d0752011c9f98571095e19bc807409588460044012851100b30274319847c8087434404187ff07ba1e4c288940908a1009609a80070a7e0274002804300b2009409a853f013a0014003804300b20254287838e812b04d429f8007013a00140218059026a14fc04e84310106143c2014059878a0f7421880830775010e0038005013a04d429f802b084618d4a7180431d020d2c1e283dd03ca08d4aeb83c9280e03fc3c8878f10a243249a580952789010e211809d026a14fc015800700860164a0380ff0f221e3c42890c926964f142bb809588d614a40418585070e0d4c73040598a2211441ba843111a5010e211809d0c6a1ba42e181352ece14fa008c423013a04d429f8031026a14fc04e84231f96001c09a809d000a004429d853f01060f7428895dd08a10046002809d026a14fc01584230172501c3c8885100b200440d6852f00b202e401594070f1e43243c6914901fe0abc900921b0032057c940839f039a075402184ad0f89016629b850f05f9004609a853f000a001c05c809d0846006429f85c3043a00ac05c94070f22214402c87bb00220b5c16a81cd02fa0f4c8998196802314fc05c80ff00220e7c15740598dde14e42f940118056501c3c791c90f1a45243c887bb01fe0874008809500b207541e987ef0fda1edc0b2809f01761b9c25694c081770194a0387892dd203fc10e80bb117e134205dc21d00ca10e4255876f02fe063441b86ef258502e605c83c508620eea05cc5110a1e114a04ac009012a075417d8196812b58bc1e94011860a02e48864007800a108c04e85c3026a14fc0159193042e18dc8d191a70f221e3437488510f961eec8a485ef039e001c8cc951703a20a3412780930022065c0048059017a464c3c887cb0c6e545c0e8878d229200ac02c8305042e0a3412785c30f7646640e791a70dd2468c1ea87ef01761eda008c02b05f600440908776812713fc287833a80230bec1ea87ef0fa2559a003c09d084618dc09a853f042e170c8c9879110a217bc3c4908b10be00ac8d386e92346001406a8095000e100428e851b0a5a14ac05f801109ce144427640118a7e464c3c882170c6e1f2c0e785c30f1a217c01591a70dd21b9c8d18065098e056407f80930496549c147861907861cb444887b70086004404f82ae817f0d2c28783608127024c1d2841e812b14fc26386a30d4a155427f845f0c321444125834101fe024ea298229224d001e2118135000a14fc04e82170b8618dc8d191930f221e2484580d50f9621442f7878d0ff200ac8d386ef00ca02fc1ff800721aa0a4c14781d90496093c00c81890362024c06c876f295220d404a40d9826a14fc04e84230c6e00ac10b85c3234e464c3c6879110a217bc3e581cf000e43543fc86ef030220ec04ad2930a85024e04a81dc800f04d429f809d23261e2421185c3017e12ac00282170c6e468c3c8908b01aa1f2c0e7878d229200ac8d3809301fe0f0c1e680fb04fa049c3b881210f6e1ea40f18007045a1f8c57980d9026d08b607f82ae83c712ac1ff802b00ca1dbc22d84d081f7085c31b91930f221f2c2e188510bde217c01591a70dde4ba407d88350a8611c442a40fb907a223407d4093826a14fc032809d23261e2421180bf09564e2c10b86370f221f2c0e785c310a217bc3c687f910be00ac8d386ef01260e741d092e90c324a4c2bc41cf849a073c1464093813a108c31b81350a7e00ac10b85c3234e02fc11680052346464c3c887892116035442885ef0f1a452442f87cb0ee208f43f787eb1082223407d827d03c6001c0498059060a1eda0f1c423013a001409a853f042e18dc01585c3234e464c3c887cb10be21442f7823d0fd622343f7884101f609f48d1878907fe019484580d50f1a452400881e3295108f6211809d0b8618dc09a853f2346464c10b878d229200ac8d386e907aa0c140ec8060845b0014211809d0b8618dc09a853f2346464c10b879110a217bc3c6914910be1f2c01591a70dd2223c41f87ed01f60f5413e81e3860a01820eed45309d102fe2118135000a14fc04e82170b8618dc8d191930f221e2484580d510a217bc3c687f92292217c3e5802b234e1ba437386ef0ef6194c4068837106a224442180fb049e093494980bf0a86010c86a9247060a1ed2093c27d024d06c61a5851106d5062674085110825049e1e687b5024302e4a8a40fb8c6e170c090828f051a112cb3140d58a7e0aacadc830b0666155c114832b138102fe015877b106e1fac41a854303b64ba486a8059049e0934182961907a90016211809d026a14fc05f84a90b8601942028005090218cc2178424800b01942e184a9080a03541d380650b8612a4202842d00ca0d7c1d5821d0a66075c09380052c6e212206ac4a90b860194218842d080a0eac31980d5073622e4b1b87892812145c1d440d5886201942e184a9080a0eac319873f03061c9c374844f0952170c03284050e56))))) (q (q (q (ReplayFast.packedGroup 6 0x406a803101b20164218807102420ac417b8c0501a23ad463e8cc9192a020c6228b732cd63292068c00102420ac406a803101b21cec03882f701a249fc3578c270ab6307c616863512b10346090815901a10486000804d028a022a068c00101b201c41588fbb05ee1aa4357805908620364018873b01aa02f40688121195a31ac0418b6b2cd61462090c001180a1abc3938c91008e11242468b11065103465368a5714e21d345738a7280e309d4338405984ea19c400092970242016403880d101b6000412d973881db03b45358a330b36299a076c0ed1462165c51a40ed8b32168c53440d18002059c06a86491e2e034493d8b2a81a30004a89925680e3000409d813680b30004090813b028a049406c80310e76035415880d1041604dc0b3966b0972547c09a801b0026014496f8059274e106cbb285212d4607f49d2865501d6282c17b80ef062e0d5403880ed0c7218fc7be40ed9ef218d47bb40718186235447a8071113e02f40768d6680b3000412b8051024e0164a898e8904b2051c46a91b6828f3e0479892cb1ec504de018851881a303440004127824e3612090c0010276051401882b125ba048420a84170a32138c0b38135003600740449405026e07f4b6995ee826f0004018813b0a322a1409ad09f0001049e730906f1ef6488482441218a32040e00081670866547c60040ed808e03b46c18d7901f712341d140ed86d235f424686b50892086206cc00104c2051c04740d599620002065c103005623da05fd27f000102ee2ae855103dd02e69609685169a3ed205ac635131502b616f88e48147000412d829a813f3d540418f7c80ff3d2c0418f5e80ef52244f34045800201d4022851100fe022c00980772dda01e203fc07f017a144472480451c4e01d4287850304ae027c722910521d610c408e838d0602282c8d9952a813f12bc01797790dd203045ec407f800201d403f80770026023403d84fd125501fe2888075008a047419f8511018611fc4c1800100ea140403f94d70a221404287847f01860ce404a91530636027615a8984812b262c4c0828712f101fe2878511018601fc874898c81270004a6b807480ff1444061849b130901d6288803301862a3c28880451545019e68b81db1a450116103800080670004022806b0b4212fc03f81490a22019c01980750a223912022c0010a2201d4713806b0236448c01980931c8a39240228e41056210c4287842d1c9a095c1c58e470b16394431c894a808b14445cf8ba309d60114129409380021444061807500d6046c891803301260254158809d025a10c42168e4d1c8e0e2c2c585671ca1027600080750a22448c035811b0066024c04a82b10186285423f9695086210b4287958b0b12287c50d97571432164c72640958a223902049c511033601c43c69149248e39342188e4480cf02b40334081850a0a1c70f807080eb01ac03a85110186024a019c08100661444b34840f0ffe1e4c42a8343224600c472040818a22030c05e8df90102143c7564093817a01ac049408180d614444c580810127448c550408180621684737863d1d5501fe00084bf088e0524284823b0a1e0ee490640758002144491a92b9246d019e3b5945880c7052c24b40599ada361469d92cb1b15015e12d8000806300040a49296802b3cfc68b8f3d11a23cea003d24b29bd001610b908880070744178400180c6000c28884e7000a109400180010a1e13ca000c0050e7e000c00385110002030c05e86b5131618fc14f80150bd651a429f811b2246287a002c42f0902011c2c280030a22139cb9292928007015c031800309da31141d34003800614fc00a80630002015c06584ed084a0a7c1d986c701de1fec86484cf09ae5414a32846127d60a62001c05700c60004065840b0066001494987ff0f26502403384d509da139c21284a9278e5de464e80310dc613a4001843f00b1000e0018c9880cf015c2c7808100c64a4c3ff87930066000406584d509de13b414c93c7232632740778031052e0a7a031c00104fd015e000827f084e001402b843109de018c14c9329196e089c03f80670881018e00a8431084a14fc1b28461041e47a405a405789da10b424080472afa202c3c380630a7e015c6658461254a0a62031c29f09da10b4240957d1006490ca64919309ce06fc14c4059884e0a64ac9829e80170974b718cb680030004218800b0902109428985150a16011c27684e709e6112405e80ec801710b4000c0010a2a139a000c4270a1613b40ac800b0a7e030c05e96f313165be424084e900b23264892800080b30a642178513084a1914279400b802a0a7c28584ed02b2002c0a784e9096204a49e684810a2610bc27982cf0849002e00a829f00161a44211400d801a4b4a021c313141500c613f810309ad0046336865909050006216842f0846001c00884ed04ea000405e870b140a100cb7c869b0a4d00461e488d30a26281422940078022163c0028423000e14fc00a806300ea1432003c0110a220014211802b0a161034003802508ed001e00380050a1600c464c842d069900c600380050a1614442068345061a174c9948aa50a52028c28395e30699009607292bd2135004600880050a1610c421d4011800a108c0038011001614fc04184268023142c286834d002a020429f40078a220014211850f0a16) (ReplayFast.packedGroup 6 0x10b42c58511125a362c6b68d7f234a3612049c057012606260ef800082b7056c000409380ae1454049817f87ce0596000825b24f60a8c0f484328127000402b810b04ea19c415892e105ea535c049410b88b20002049c00104ea0cd4158800b05ee2d2c5b1890f16b6593c5b740578216015c049410b80ae0624080800b1ade343469080f500d212bc9f18d59086210b46bc8d65031a50746be40578002062408085130a16042c02b8d7d04ca023c0a285b52b05015e00081890a1604040058d21021602f42898eb50c0a18d436d8057011e0514b7e85b514da290430a8a66828b0004005817e8217000408081890a16348405e85131d6a2dac5b385df0562002c685810b1af235f43198165028a3594219858b1a6a15c40c18b3282cb000443b943702fa2e5c0b2418980020404158800b09d60624028842d29fe21dc465817d016241e4217856d223a547c2c386590d8606442898fad094e06846c18d5f108a362a0d0c001085e50dc125800b089e06846c28d131ac218cc03483fb0fb90646000800b09d6062443b8051119602c4a7f9079030250da0c4c001032210c408081ad1aaa0fec0dc8d1d025212c4034800b036e144c6b681e1037e113c0c441ad837212c403484eb080a17040d641bf800213ac00581e1035a06242e08727266106e60008101001634240c884311a0e00bc0238e27017a55f4401880b0fee1e1c20890c500be14a45a18d00836f34746b193d11aa906d6000800b0a0a02320d8c00b1a12344412a8d0e835b0004005825b213e023c00e804d26a608220c8c00104b606420cbc6332509064600084eb00160234047804d2e76054415182a1044244220c6c0010562002c13291b1011e013431741898016344469395511ad50606775852327fe111a0bfc08d0546023c026973a82fb0b849c9416f8002170c02887270c6a49e20b2c6c514d5057e0158574809311ec0244135ada20592080d4d7000103662e0837080b341a407290428017000422c800a80633d7c7b8927d1ed1002e02c8135003600740af8059026a00740b7817d01b2002c28980ef220a05fc218842d006203540c08189020203fcb7992211f65040606a800b0a260164218842d026a00740b780ef220a05f40bf80d9006206040c481011a6635d49858d708203002c2898059086205bc07791050a2e0404b48800101aa002c2898059086210b409a801d02de03bc882817d02fe03640188181031253c4696930b1aa5062600081891ac60404a788d4c831303fc81e90391f963ea20c0c1811ad203fc81d40d98002048413a82b701b23b4c2654181836a5bcc1398d8082fb000415881210016144c13a8059056e145c0b780ef220a05f409a801d01aa53c40dc417d87c62d5c1ed416f80b205f40b7417f80b205f609a801b003a02f40afc0010016145c13a82b70862144c09080d50562535c12d837129e211140be83db02be0a820becc1b180e30a45aa8c250f4630b20b7c001026a007402c8431085a0ac42c5800b0a2e09d415b8031024203540be817f2322096c0c88201011e0a8405780db07820f6c3b4816f1422283c510860d0bd233120bfd6a5000105f600081350036002c28b851329ae0dc4111844502bf07f42b44149891a01c452d859714b105166be85731af1027e0a2809f1462167c530414594ce28cc2ca8a62813f16442cc8a2e813b285c50a849b143d0166000927b0016016428b80c280ff027c098809d00fe3472098c15f1ee10276023957d10061fdc04e81451a363d342e18065054902769498f690106347a02cc00b0a2e144c0188059017a392c7238e49188a391202cc0010062002c28980d50866145c496812101b20ac402c8bd70d7611fc04e4059800200c4005851301aa10cc496812101b20ac4a6b847f026211fc0418ed700b204b403f8f4f26c23d3202cc02b130a01b415a878d0d521aec8a482f721363182005c001006201648d8801d0015042e00094ff042a1462068c6ed0dd23a1205fd27b000102d68328d831ef25bcc8234071808e15fa02cc00124fe030c000805908620364018873b0242035403882f9017e0344085966b085e126407d8149029e02d40afcd2101063d3a05ac0bd02be020c05a902a82bf2da46be8b650c6a29b452d87290e4a122c247815f14d64c8c2d985b71486299c5318687036d057e358849b06aa160c529414fa02a020c6b2414981f6310404f80bd028e40640418d6a828f011c224848d0652296c3a38a5e81f70514017813701f6027cbb08f5e81f702f40a38d6901f6361a0a3c0bd2de61d7482541379ee2410c83480bd1322426c4c5877d0c12215a068c0bf00e200c406c873b00b210c406881370a3105167a99029202e5bcc6ae4137800203541f3814308fe1c745858afe81a300040188145017e01c406a80d90e76016421880d10a320f9c0a1847f0e3a2bfc58681391d29027e04f8d2681a300c428c80010c6a170c01881450862035409d8be507ce05e4105814308fe03bc38e8aff161a00ac09c8905233502fe01880591d6a10c406a80d1026e10bc0a280bf024d051600082410a3102fe05f8145204a3d5ca648d60828b020c6228d76826f41848198c45085e4132068c00108620354085966b085e03447bf8d892de64132068c0d1024f406c0418d6c81a303447ab96f31ac103460418cfc80e3)) (q (ReplayFast.packedGroup 6 0x488284e321d61444120816d045624ac04741379ef218dc7bb413585920392098c20f135104be0058e70824f002cb6d82691fe5042e000916902961172080c00b1aa103ee000804f03820232048c2e7012103de6918d791ace02f425140f3a54240e206fc00111e6037c04740f1801625ac5ec8a8f23261e348a480ad24a202f472340bf84da0002056c00b12d6076c04140a38c8226d203ac5d900e9020e05e8e4c80eb000422380830a2e01d410140838002020cb24841a810701d4051851909b216c2011c00b05c60bcc01180828123002c04840a3800209c403ac00104da01d2048c2db03e6580a041c6ad0d562b3c5058cc080eb142c03a407fa446000202cc00128de024202bc00b015900ce0058cea804b101c68e400d80163ccc0cd8d1a801700046588001001a09d433882b103120094288810b00ae04e4019800b25c20f9c02c803302b5002e000805700ca002c6358c7917e213244a1405983d24812019c001006610c400685110016016432a865f0cc624cc2628447213e004c20d96a3020249a202cc033001a042c28885170db610b402b802500ca002c02c85c301063ad47518a6f00fd020e00082750ce20ac40c492e105c210b4218851100ae00ac032800b0b8618d4051808329c63a047578e9b283a4c2c0cb84af04963efc76a40a3800218d42e1842d125a015c035806500161c9c4ac89031d3250a440d89652741020e2888ea480ff04bc786405980660034216810b0a223a8400083710b823acc02b8065001629bc0978f0a80671454006c001001a10c4158800b04b6427c047804d006605f40a883b72e7207c40a2403380ae142c019400d80ae00940418001001a144c02c927b01e10166000929700b201fc0858f5480ff000402c8057001a144c051841d181e09d433882b100d6181403f814b27360f6c0b240a3800249ec7a540598002002c02b800d0a2600f4012805924f6015ca04878f239201ac0058eef23fe143c0a74059a992015a006c057004a01ac005800d00b200f405f80f10146049ca648f5681e3002c02b803d00563d349cb90128147000402b8065001603c4a048e271e96028c25781e110364e2c7aa40f180ae00ac00587890f1a1e3c40091492192028cb369449278a10d4ad08eee8147015c00580f680b3020c02b400d804a015c041800100ae002c0068efb1c4e02f42858ef32de63bbca7f88771df21b6cb7e875c801b00049b88025001a142c02b802b00d62f9c098400d801a12c402b802b279a2f9c0008f4b29fe3d52006c4b100ae01942e1812f001a3d2c0b78f56801b015c015800c804b000493d810b00020ac409a80fb004a1444821902920d210c428b858b00b2418c75a88090ae218e435a87750b56075c7de818313fd0096000802501f6015c01580a30f121e34400914901e603c484d9017026e0abc3c0921a8147009402b802b0146546c0794137826a10c406c850b00b3016483140f381f63df47af8f5301ca10c47bb40a380020ac409a80fb001609d4404880b0eea1e1c07986711efa3d7c7b88f531852052c0a6843105ee143c7bb8f7f0ae218e435a85a50b5614a40e589d1187e028a079c13500ae00ac005909b01e6142c821413582163af474f800109d624b41588025096203ec02b8065008e5bcca4781351ea63dfc21885131eee162c7b48953075e0a9209ac0250962523c28b8ebe804b000407d805700163bdc781843105623c540128f112de6389c0c4810b0a2e1cec78c858b166e3c6a012c001001603ec77b84311e2a3c0c02b802b0a220e2c71380251e3103ee000800b04ea19940c680fb056204d45fc8f09026e3c0c0bf8f11029653ea0bfc05700165bcc28a8e26826f000409a800b031a3c242898f1b04ea199407d810b1e322fe41588051186a50dc43b813727b6389caa68b970e4e02f44c84135800249ec09a4137800203ec13a8665186a10bca1b810b00a25a4c15888772bea10aca2286590d8630145cb93db1ee241acbb99062826b000415880fb031a09d433281350296053417b850b193d04d6085818d026a32b46468cc5193e12c4a478513199104d6000825b000209d433280fb0562023c8ca8001036a002c04796fd024a042c02b802b028a04dc0e584b1279a3d7c07887b081f700040c68057001605fc07d8f691e123b34a5180bd026a1e34092914910ee526481d40fb8002064439f817f05ba102c02b806b0016142c0be8313245621dc0478265018603ea0c8c17f00ae002c0c885130a163dfc78d906b017a5be20c8c00102fe063402b800b1ed23c24a5180bd0f1a4524a4c819082ff102c0bf4191a4f640ea0c6c00b00ae32840c6800b1c71063602b80f90a223ac402b802b278d0406000825b2cf50036078800c81b311d482f40d5807e513202bc00129ae015c06a8cf8812700040288877286e232c04980b120f1024e88e951f012e060202bc19100ae14440858093085a040428a800b01b234346b28d7d2e1e35ba06cc19100ae024c28b818d0d6a0364085842d0202145400581a11ad634444ea8d7481b3036400041a180ae024c28b818d032218fc288810b086210b408081890e7614542e1844f0e4e05ac0d88d630dd21d5444a867512e2554c4b6419180ae024c28b818d0202042c218842d0a22002c6c181a91a1d063600080570126040408582b10862) (q (ReplayFast.packedGroup 6 0x142188031001e10b401285110a5235a46bd957d10121dd412f85171b11003e005800f0aba58546a340318016008c21880050062003c2af85df004a144403390dd01be017402b8515034a0d52033c517004901760058e7903b6361202bc00b0c8618fc6a240318002002c0128511085a24b401184150862001402e809101f646341f48ae3057100962188001004a008c018842d00ae09bc2d091350fb1015e01880250a1e060c011842d000a5e648e680b51a4500960008023006215742168005125a0094bcc91cd00ad017e5608ac7093a126c51990e115ad015e0058d171a4634746928d211a4e19044a940258002002c216892d004600c42ae800500ae345c69180671a4a0094320864b158d015e8e680318002017c136800b0002029c011841500ae07bc216805f01d2158c031910b2f3202bc06180311ef2020c0bd4031818600c45ec8f5f02923dc2018c00b03de015c0618e4100621904563849d1465018e00080631259017e005805f085a001468e80471a46345c0f78057004602a4bcc8d270c76249a054c5491a3a2d445aa85cd2d4e17b4b7f8d21094e089202fc001085a001468e8d231a2a34949858d2723d616c42ec85e50405012627e80dd27fd001602f80490862008c28a80050aba5b6c04840058002008c216809103b65b6c20a855f0a2224b4294851721ba037c0d280a9000a4122054ca0b06aa05dc0ba8643056a23fc0549058800b00ac8379067197e32ec82e8217000a123415380a993c613344fa409180b200040058511085a24b4011841500ba03ec88983e903e60c5c15a82cb050a27c202cc0010a2210b44968023082a016402ec9b1135e127424d8979136e145c8714059801603ec920911307d20baa024c42d0862017c03580230a5201642ae96db0092066c8db930500ba1e3202cce4f0862016402f91930f1a45240cd80230a525b6c928842d00bb02a479240598862024402f91930f1a45242ef802b00d610b402c80f129563d7202cc0010016464c3c691490f2221442ef819b005601ac01185290c8243640ed95af049601742e0803f088e08cc0c280588123008c294805f000a066c7bc9305085a3d8203ac00b1c81017e02f8075000210c4216802304de44d404840758016017c218842d1e6a011c03a80e51e7901d6000800b0bbe03cc02f8431085a3cd479d802304de44d403a8f390a1e142c86e8e7903a61ad40d586e9046d01d60238561020e1c8c03a40f38016017c218842d1e6a011c79d80650046039479e863f1cf2143c2898f3903a612a453781070b82087a072c00b1e6a300c5d880230bda1734b5384a726c6089479c405f801600ac011852901e63cfc218842d02723cec79a8571008e0394404880b0eea1e1c08585a900be169c25086331e7a105405d8abe8217002c0008f3b01ca202442f88032302300c29481cb00ae00ec2af855d1e7a55c4b5e820b10e2092c10291d5067a023c1db819e81e703cc21880f78a2e002c288842d027203dc01190dd1cf2042c7f691711fb9042e005851101be39e4393810b2a5a3f7a085c0010016523c10684a9064503de000800b0a22008c7fb8ff10aba02ec2a8842d0a2e3e3c7fa8fe3125a43745648e7881e703cc0058e7681e714542888431085a019401185290a2e002c73c80df01e64d2c4248801033218d4413963681e7002c7f38fdb02d63f92048c5110a2e24fa03ac6310001019e00580668093002c79d8f5d1a4649440cd92fe8063002c5168ac1010625ac31d8930804710c40058023006201d4216813900760d4c0248acf01f60fa404840b59a4e34a48b88d1c81232b3c1a9810b17b625542c89164809354fc52691f2804700c48e680a7014600c403a842d06a6042c2358139026a02d408f80230a2603dc01580492992057c8204049801603cc11f4023807602441a981830a32136427084470046012209ac0a7014600c403a842d06a6042c01d851703061b6c09a888b20e241246c28137091a3ad209bc9f113b20a1c13b41358002002c28b81712f2a022cb9681f4823f02d47ae8d231ede123413b89ef13e20a1c31e860913b23dec3b189f6814f142c022409f80160fd433d811e8063002c2168031014e145c2878513013e3f7c79d8fed1fce532405e8d450d96128a04fc00b014e145c01881ef00ea10b409c800b018625ac04f40a78002002c01881ef00ea10b409c8135159e0c04a9f958b21c643c435e95530836027c32b801312d6022c046945b02da59049628249014d04d601880a3801639ca018c00b026e07bc03a842d02722b3c01885d3167e1d94b8d4031801600040f796db026e052c03a842d026a05340458125011a04e4567953f0062438c8789553013e03c428a945b02da590489589928063145c2878513014600c20a6c075085a04e45678013083654c4ac5809f0a2e1d9459f80f08273000486b97310b1504d607490eb295a042c09c81350c7619047be4135adb62b1c0a68f2f1e4a04d42468acb1e5208bc485414d8d063d7c7be8135093e4b2a0a5c00b026e5b6c0f7800102b202f44bc80a501920c84188413780165b6c0f7842d026e052c1cb8f5c829701d421690470a22145c36d90411376412209bce61005a01d402386cd026e4c640a2cd830c7a361428785171af24a84691413780165b6c0f780e9295a04e41cb81368273) (ReplayFast.packedGroup 6 0x26c05d80dd0022036428c40dd800e026c0cf81970062570ca6d84fd0582038c0c0842a8177001c04d81b70ce2267cb904007813610bc04d8209000d02be104809a802300440cb84fd294900460cf81970062188c280842a800f001c28580070a22030c05740078136067c09c80310382022c20580bb0022078c25c95d12a3e07ec0ff842b151a11942be8111002a54fc00381ae802b144c27281d5026a010a008c09b0176067c09c91cd006207040cb808b081603640a896fd02fa080405881ef08564474b5685870cb2004436180150452484c0d7836706e6144c04ec04303a900560458119002a02740c3803281b3145405dd1cd01760534102808b005e4f1c09740bb813600c40f180b38116102c23f82010186072c4c140af8a22022c205847f039608044c1407d847201f2051c4fb0a06173c041409b81ca026c0a6851303aa14542858201018604bc06f820d028d01ce39f863500e5026e04584c7188a01140974097811639848628176811700140a2407381be2562038c125032d00ee21780d68073035cae1402d888a523404b4025889e5b12011c957240d002e01791b7290e1e243c6880122925682003c0fb0319001600380bf000e47340028431001610b4053802d0072001c074820d004a05fc079863301e2062409480bd004653d487581a902b2442c10e800115565bf40bd4025808e001c875820b01d2029c00580230a5200ec012816e8077001405e8431004610b4a7a8007220a03bc87581a9001601c441486b1158a04fa01cc0dd02be55440b5402d814e001c216820d220a03bc875820b007203a40058431000a0564011852927920434061820103b200b4039803b014501ce07b80f101e612a437985c3233d00ee0238431004610b4a7a800721d6082c07480a7001614a40168149004b45bc0a54007800e00cc005c00502b2030c002843100160244b6d95ec801700140ac80c30016001405e8023004a444c216898d038626242cb898a804b002c00280bd03b625e2005d1cd086233dc003c007000a002c0ed842d01ca5324b79814d0a1604ba005c023001615740028431085a00ac0518eb7270e3a72005c431000e5b6c00581d70115002e21880072db6028a003c0052a06002c003803b005a001c33880050056008c01281bb00da15340a0818716fe4fe4285842d013500ee0038005005602bca03814c80170014003802300160564061820112f1001e01d8073000a00ac2188023000e48043bf9243102e3ada003c5490ab22f3c5e980068077008c20a800502b2030c011803b001657b201dc0730a26036405d800502b22f640618431004643741618431004600ec2b1842d092500ee2188023007610b4059819d038a03b206cc50b00e710b40398005005603640fb88d71d3107de015920f2cbe1dfc921940702463aac73f82150b61036600284311d4e532474e407381760014218842d00560564900877f0efa490c400940720760364b7990530b423b344a88073041607da05dd193015f1e348a492010009002e00580ba802b002c00a4001815e0002101c2030001087600582bc80fb01f4000421b8d72000210cc00b04350856166800083ef07dc000420d925a000206bc0d7000106ee00581ba830f002c0c34209a1260002103cced00010816005955e8403002c4b541f5919600020f9c7a5000107c600583ca8143002c0504161801605820f7c00b0a8906560058194831f002c0c741eb80162a1a0f4c00b22ed0796bca800083c7516c00041e1a45600020efd72d0001077600595fc83b3002c73441d5801639e20e9c00b0ef1073e0058fd8839b2c7c00041cb80160ce2052c0a500010706b4980008287050c00041bfacb600020dccc81000106de6028000836b465c00041b1a5c200020d6d2df000106ae83b80008353002c92041a5a38a00020d0c2410001067ea1b800083335464000419790ee00020c8d1eb00010636005918c809f013c000404d809a00020c4c00b1db9060e0058d4682ff002c7f0417780163fca0b7c00b1fdd05ae0058fec82cb002c7fa415f80163b8a0adc00b1fd5053e0058d40829b002c737414b80163fc20a2c00b1cd505060058bb2827f002c773413b80163b3a09cc267000102260448000826f002c1f7413580160fd2099c00b07ed047e00583f08217002c7f3410784d6000207bc00b1fb503ce0058fe281e3002c7ee40e5801639b206ec00b1fbd02d600581f28153002c0f54091801607ba047c00b1a5502360058f8c8117002c72a408780163e3a041c08f0001019e045800080bf0234000405d8276000202cc13f0001015e0a0800080a3002c6a4403180a20002012c00b284a395200bc0bd130100162188025000a43ac10580590016005c012842d000a441407790eb0416441cbac8511004614a40188e69052a002c3798e711cda04ccabe40318dd60012016c00b1ce9005e0128005220e5d6488280e90a22145c0ba830101be1c745058ebe801f002c8e78d3e800b002c0128511000a008c2188031001e351c07b85490002005c2f6400f801600040118005086200c400780250a2210b4496841500ae36046b3855d0176156428b805f1cc2021c016814480af002c0008023000a10c4018800f004a1444216892d082a14a402b80bb0ab2145c043805d0c8a017a02ecd6d1d6a0b4c6c540578046)))) (q (q (ReplayFast.packedGroup 6 0x3ad2016c097167e00b43548547026d008e04b8029004600b435485d32e46111a011c02309d60322010c04314160efc1de86db0e6606ac2e680210b61032628a8513026a025c2e9971b02ce010c50583bf03e61b6a011c5131d12025c06085150a2600147ab81d5098e032410980228277025c59f41398d921bd2016c513085e00b404bc4db0a8100b601483630a161b6c28a81350136001450580c10a8211bc0168c4918fa2dcc9808096826f00a41d8413380ae142c72540eb80ae0d0c3c88851033618dcb0e86e30b86521c235878907f6594471385132b5a394c0758e4282633d9421780f7aafa3d6206ac801019f55f472340c99a52144c68f40c780ae00040cd80c8818b080c2d8406183ca04ca008c1e50021015e28a801f82b2018402b801e80c3176c00fc01f0a2201840d0950d019e3aa401793c71d61018600f8cf9003e3aa4239801f02b20014064885500c203e40d681e31c71007e00380c508e6056400f91cd01ad007e062847302b2031c00f80d501af000410b80c881ab5434254802f2ef21bcc72b401f818a031c2398935003e035405f950d1d0d035606284730422056406440c788e6031c00f821102b21444a438001017e3aca064d4870001031e2888e5e818b056400380c5000202fc8e68eab2c0a3972062c007042e521c8c9878d0ff243443c488010a2202c65db8ea5085e55f46fd409d9bba2152030c0070a2a027410b851101620a0c6ee9227135e1ffc21785bd0f0e08344f48061093e278a058cddd13cd0276002847e80af000405380070a2e037c0c880570a820314018851503c6035a02bc541094e174c28b80df005e10bc23785150322015c105820f0bfe1b8cbbc8fa91f663edca478fb880af145c06f81910a2a10bc2e9804f292e481c3c6852922922cfc19886670af644f438d858d06b61a2c0f180d50b7d000600380a719ce000406340399ae635a46228d7a801f041c02b8082800300e467c85150072065c02c803103c60324302800f000a18dc07b809303f2027405890d10a6215b4352856f0ffa02343ba8495297e16b422a86690afa1acc35a8001162a2cc423986c916be220207bc5c307f635c46bc8d0f2caa4a4a01cc515001e00c40f180c90c0a00e2064ccfb0412031e00780c5800a10ca007c02f018a03dc94984730ff64324007842f1ad6031c0988d68801f031406480f725261fec864802f09525de43718473085e04c46b4851708de037c59f8d6d001e16ec13d41318a2e094207bc42f0a2a358a064c0c5085e3592062c0c519e9031e28b85b1094e0f94bbc85af0dc65042062c047005e225c40187f70a2a4542005c19b001500a601485151742001401485150a260b94285866b0e72031401782db05d20324099865d0d8219c405e888b1d6a4a84649842f016a0252062c2db05d2032417281330cba1b043388c0b18f602f41e78a4f14921d1c525402981ee03140778005068e19ac32e82db018e00a409885110a2e05ccb5a86c1058504c616d82e90192260c05e8c0b10aa2d42063c005068e03dc4f380c50ce20b9c17282db0262473405489af018e0a0c0ba813707022712098c0f7018a03bc002813116da215463a41318ce200141a380f713ce190c06280ef026200bc42a8b6116e24f1c2878b66826319c4002834701ee279c32180c501de2d646328c7b0056055c2878c6881ef001409840c78ce2279c07b89ae818b031428896b5000a0d1c32e82db05d204c44f180c7178a2ef45e582b5188a1b0c2178bc0818b001409c80c5239619c45d08bc5177a000c5d440c585b60ba406283472e962f74589898282730d1c4cc813197ba2ef2027c04f0272017a097c1e507d606c205ac0fb016904ae6ba8d7d188a35aa094cf251e463c9c6228f2880c7018c28441279ee231147af40bb82b2131c05d847f01862f644c140e78256039a08ccf530c6e3d52085cf692c0a3c9a081d7211a6503de14389d681eb564c7e040f382c203c618c80c8804f0614a6d85d3004e0acc22340ed889e2f2204fc159013d010e39f804281d7177c09e4085800a0212074c131000d0396123800681c70eb40ad40dd95a6393a06cc6cd000d02ee2638b0a816f02dc003407d80fa1b6a059c093240102c60b18006815f06cc04540a19ffa022a04ec09321fd012626e804880a7137c029404d809a071a04bc1b71929024e0ed8006811b00c42154087800a06dc6314037800a31e200acd071a3603d4a7c4011862e04ca003c0070166001c057809b006207040cf81970116102c2858513085e0754008842b03925ab4a2281030c8e19640fa86bd03d2010a008c0b10582463c24a8151294a196c0ff86bd061200540754007815e001c04d80310382067c0cb808b005e14440f18515002210bc28b81810122035c1ac808d294a1b8c2fb8acf02d60a040854011813600c40f18511015e001c04583fb002210bc0b2809702ee05ac04e815e8023001c045858f006e004404940378b1e145404d803103c61444057800701160fec09381d7006e0774363808702760276b2987f48127001c045840b0b1e0fe404885150136065c02c803103c61444057819f005e10443fe877501261ac42d4856d0856125432d85170d79024e0c08ace811b145c0b8809c80235a14050808c800f001c04d80110a16145405795cf085e065c54980928023) (q (ReplayFast.packedGroup 6 0x1cfc02580e9012e06fc39f804b01d2025c1058029009e0614013801300b2536c88b837928660db40449209063a05e202cc02116fe003c064871703621a4cb0b402780421cfc02580e9012e2dfc027800f0416144405a801f005200140338059004e0324131871703620f5c163853d039e05b445e402780421cfc02580e9012e2dfc105801f0a2202d400287110a82536c9ff84c506f20db4331802704f214f40f388f8812f008400f8511041600140f5857b22764514a2181e3012d03a6288820b034201ec0898096819703ac07d407f86360182025c0e9009605d402580e900fe05c40d2407f81d201fc010801f004501fe010800501d2007c7468021000a03a400f85111d1e008400280e9003e01fc0778e930462008425480e9003e001473d86ed019503be01084a9000a03a400f8bbf00961ba407783df019639ea077c1e5005206c40b881de81bf03ac4ef404b809603a4288873f01be282c01080e90a221cfc06f804b003e022c87480ef01f71a344dc828713bd03be39f851101be03ae34687510e862782025c02101d2007c03f80050e7e03ac345917f214a0c7c077804b0042022c38e838d028614f44c940ef804208bc43d40eb81d21cfc28880b5111503a6010804500421cfc28c40d59e8a11cc06340cda406001a064c0210caa197c38b40b5aa8a238c04140a39346265c3a289a0814304d40f4810d2e75025e010871d227a174c1ad407f812e01fc4e740978e7e01f606f80a300f901fe4e487430e8e1d2c4e689cb0ece270a00ec07f003a06d2024c385026900c61938f908043145404b80a10186045c0188007009203bc01080bd01922c6c4c587ad0c8602d2064c0970142045c2898cfd0092025c05081110062144c077944f0f1e38f48e491ff0a163ad205ad243289e33e2024c049012e0014050811719dd028601880bd0a2600c428a80c3016902360028e928093001401080491d2501b610b82a88093022c8c9878d229200ac0188005213602cc745842f1d2100c628a80051c8a1454066806d0062032404b80290a2a028467380bf009e065c0e0850b02fa57d4046842f0b0e01248f740a180da14540039593085e3932036c5150042393c28a806d19ce02fc72880070a2a01b467391cd014101b628a802f012e03bc036813301aa1e22064c007012e1454010810f02ce339c72780c90bb23942067c25729323a8a066c0211c9d02b60028e44812f14540618097017a02b428a8ce7012e033405380c51ca103360038605000a14540108bd912623914064c0eb026502b604b8007000a145401091cd017e2f644988e450143581471f4097812e0084050857b015a25f41c486970a261c62056c9750a2a02b419b834f1302144c09a40ad814202b404b80070042144c0648e89072a3a12064c0c90b1e144c0038383130203344c685bd0129033600380050a2a00844c587531eae3dfc9f581528193144c28a9553131a03241c18981019a3dec3a9898a819b024c4bc80910346261c2ce898a81933a2435a8f46814325d404b898f0a1603244be835d0a26145406f8991019a26040508134819b1b2426382fb0e8a064a064c50b131e02b44ba80970a2a131c28980c9066e0d5c09a89808193037c9918991131a1d0436486771d121be41bd8889130244e41839430815b025c0038515098e144c05a83370a16037c4c880a113020f3c056898f0d9203241b7932312fe263433b83248193144c28580df132202b44c786c9000e145404b80b5014226041e683cf066e131c0c9897c815b02b40038515012e144c05a850b01be26440508981079e0cdc0028021071242944be898d1d7e3a5c05b9156815b25d428a80970a2602d428580df132202844c0815d12ee001c1e6833702fa03340568377071213844bf897d130645ecab182be815b142c4ba8515012e144c05a80df132202844c0815d12ee05f40b380052b5a02b41b782c506a102b6289850b01be264428a8097016a02840fe839281430cdc003801100c20c6c1bd838312f226344be898f012607445484097800e001428a802100f6025c056897b014225bc0008513016b04d40f88980815b025c28a800700f60084547896f132a02f405689bf0a2604d44e1834f1c8502b62898515000e01ec0108a8f12de02f400281350a164c8c4e180df1396273c3a48f570942031a04bc51500f6025c05a80c9015a26a428993230022095c4e589c30ea62722056c515151e001c05e802117b2464c3c48801000a14540568e45085e033c09940c98a2a01ec04b8a8f000e02d419b89bf0a2603240c581d101d203ec00880a90122270c1cc82dd063e163c4e591570e92273c28588a8819301ec04b80b5132a02f44df84c7066e0bfc15d87d50f4e041406680c907321c4c09b86c113960cbc47d41378a2a04dc4d4831f1396127c4e3850b02fa078209bc9c3000e0a1c4e440c98a2a018418d89cb093e12844e389c50a1652fc0f04097812e25ea05ac515151e001c28a80bd0335025e00380970506262a04bc51512f2144c003801113020a144c540438022244a016c1e901e1008e0028cee804356dc2dc80430046144c0f88159026a00b404b85df098e1b1401080df016a27744ed89e113be26b433b81392731010e0118159005a0b8400281ad0d3607d2011c097004600b409d85150a16144c06f8135122a) (ReplayFast.packedGroup 6 0x3a4c002899f1cf500ee01a842f011600ec10b802b00de1e348a48043000a00f402d4043817a004201ec0471d1500ee0188022806f00147484035802202f401080110062001c01a81590186001423f80331306262c5868285010225ec5f59691048603d201ac00500420564ba5847f018602f44c18b0d1d2249c43c69149016500ce00380912db655fa018c0210022001c1e3804f239a0114018941702b208bc03c801300ce05f405481c121320f0405e80948063008406091cd000e01140028e851d0200c42178e7b27d602647ca40319d0a001c04883f92db626ccb428030805b003467e402580420034016801b07f600440ea81f119fa3ab4022822f2a12030475a8e671d7e02fc25482110a763b044528024805b0084006802d0042003400d80112e3a3ab2016c0451d69006e00680051d2d0046010800d0022001400f8e970a2e004601080750022001400d8ce70182542402280c5282e389c7228e4b00d212c47278e3f27ca394200dc01b0159009e01080f71ec9006e01080750336525c3c48801014e006c44281308037003401080750336525c3c687f90022006c86892cd240e14a49498f6d1ed21afc793401b80424a4c7b3401180ea008400881cd015a009c06091cd003600cc01a8021001a00b434c8f6c806b00347c0850f1ee500ce0068f7f0a1e3dc2016d2312576213200dc02100363df47b589351e5d006e010810b0952006a013c005003b04b4063401b805e4f8c1ab9778802300147a0801101823a148e681cd1e4258147a440118042001406a8f40801f221404d400d8042012c006800f0022082c39f801b00f201ec060801300ce001c02280a1003a043406d80dd0dee07c44ef80d106923e5200ec0210e7e012c006800f0022082c00d807b00f2004c03380450142017c08e817d003a0b441c881ff065a111cadf84c4803b0084007801b0096082c03c80450026019c00680110e7e01ec050807d1415006e010804b001e006c006801102365d14053804b04160074006800f00221cfc36d974100fe028a00dc04b001e006c080873f0436003400880210a31006e025800d04164c7a008c0210416001400f8011263e074a008c021000a007c04580c12a1a02bc37b8fa2801f004400d804b041600a4027800f004e1aa401981b1063e06ba013c73f00fa0034505801b0096082c39f8027288606548eb80210096082c00d80272886482c39f807d0022007c87d800d000a0134b578b5b06fa06fc8b09740804f009c008c01b0096082c006873f005a01f450580610022219a016c73f00fe001c006804b0e7e01f406f82850d19006e006873f00fa006c01681a70196001a019c6a9062a06c2016c04b041600b48ea801b0e7e01f4991888a805b006c39f807d001a4554505401b8042013c025820b21f600a4002873f03ca006c0168011062e144400f81b1023e022c5ad865f0cc606fc10b84c50a8231da016c02103ca1cfc025820b009e0074014800523aa0c3c0ca806129b6144400f81b118d6021c01b86af00e631da00dc73f00fa069c025801300360c6c003800d11ea0a0c1aa402782e2019a00dc0670e7e05c4030400d8036012c105800d004e00b487d8ce6805b1cfc014804b0416013c0068185006a006c87d802d006500d601082ed05de0b7408381992af21c72016c021079e012c105800d21f6009c39f802d006a04d438e94db0a8201240708996806b0084025820b003a0034013873f29ce2dfc10d82630e2e1a4c34b8043035d00b6010804b04161cfc1e7800d21f6009c04f8b7f02365d144cb803b00220dfca6d8437035d006e010804b0416009c371873f000e085c0cd8035007a00b443f8125094e12a4257819700ce020c00d801d0a82041c38e81092232039c0318f10807b0084013804b000e066c10b820b001a43ec01e974500423f04024c02129ce2faa01ec021004e012c003819b079e082c00690fb0e7e00f409a871d013e265ca6d80e10a8100f60108007006a009ca2787910f96012c105801d03360f3c00690fb0e7e2dfc01d94db23ae038c38b824b0c7a1a4c34b8e25052100d6010804b000e084c013819b079e085c006818b000a00d47fc9021037a536c01e803b86f20db44cb40358096001c01380ab033500b607f81ed289d003601080270096082c39f800d00f201ec060801300921c7403381c1000e0114a0b9099005a393c1088e3e805b001c1e78016801b0084025820b003a1b8c006803b005a0144047814f006a11cc029818301a64f52029c541094e5de2016c02100760034025820b003a009c371873f00a615042538059006a5de468f8d750c7a2a3c066802d1315016601081551a65014e01d8ce90096084467c403b801a012c013803b000e00841078b9b033500ee013804b000e066ca27878f23922c6a006c021004e012c002808b001a074c0f583cf0076083c00c8f9e807700842e985410e06012c105801d004e0014ba5808b000a357c31e8027009600345ad8053079e1b8c105873f0076356c35a875711321ecc58d403b805217f43ca85b708c601dc10c402780421b8c025820b000a1cfc288801f01d2025c01381d3003a081c2a084a700b2357c6ac803b291e355201dc02100750166010808b009600141078fa11f3e3e94768863d0e4e03e4269882310362064407875501da1ad42468084804f))) (q (ReplayFast.packedGroup 6 0x1c28b8003239a026c00292930ffa1fd442888010016031410881d10a7642e49d480091ec2225c7b9400b814e0004003800525261ffc3c3802f0006473404d93eb2c410006003809b0006003c00880570002008400580bd0c6e02a409080f113150046003809b0006001401e803b007212a424686370b8610141068946801f001c04d8005000601948c982170f1259dc007807b123a0222007c0050032001c04d800323261e24400957d0a2e025a005c00700060014673800b00de00ec00a803900d212bc1fe844b015a170c40a400b800e001401792932c5a1ffcac78d08800f001c217800b036e000c2ef800f0022473402780a32db6024401889b3005202c2008c01100160074002800319ce246c035401d8022015c01b40118016003c0db800300220074012c51719cd0076049800f0006177c8e6804f0146024401889b3005202d2007c003003a0044320800f003f0004015401d80c2015c031400b8006002c3d6924323261ebc8a487f7085e00748e696db240100760029293016600d2007d1cd01b1002e05e807100f9001600e800b0006177c0078027003e02f4002400f800e003c00580030022085c05c9486801710bc005807e803b00740038003239a003c005842f27d6012a00ec0030bbe001c8e680a3016e5b6c04889b2801f002c05780030bbe022c0408059001e47340cf8209009e014412580990422074431b805f0f9245242178085014602dc04880b3015600a4041400f801601640458003013a004421780848017002c00780810a1e0232007c0030016107404d800f27d6007402380a7012a2bbc8c9401da39a0fb2007c0570016029c047400b883a026c001800f00ae002c8e680bf003a0104b02809e8017003c02b841d0136112400e800b00010076b93800f883a026c001800f05b20272007c081239a145c02893e70105000e001800f0182009400e80bd006600fe94987fb0ffe47243c3807d2bb6049401f80668067007401280070056011401a80b30f064724353899f006501160158025017a0564287842f007a083401d93e7091a0114050898515c203ca012c0c10002339c28b802a800b00140124011802201b2006c00d019d00a6014812e8043008409540c5800a008409440178022005a061c005023100560108005002902ee0068244817300845db40198022006205bc005004202e205ac0052e1902c60028626815f00840dc40ad8022493a055c011157502a600889da814700141fc40a18022276204fc0211ed5027601080051aad026601080052045025e0028f4e812b00846b7408f80423d92046c00500424072044c0052029021e0068005203502160108005203d020e01080051e9902060028021001a409203fc0211d3101f6008816880f7001480c4077801a3e0203ac0051ea901ce002902a80df0014683406b800a3d42031c005001a40c2030c00d1ef5017e008828a80bb00346b6405b800a3d2a02cc021000a404a029c00d1e61014600280211f3d01360028fa4809700847d44049801a34ea022c0051a5d010e002800d1f4d01060108f26807b00146ac403b800a355201cc0051abd00d60028d5a806700146a5402b800a00346b04027804235c200ec01d0182007e00280210002355a00ec005004200740608d57005e4a840538d6e803b0084002801d00ae007c7ac80bd018611fc6fd8982803f10bc00f824b033d007e010800d003e03046bb401f803a015c00f80c119cd007e00f8021000e024cb6d90fd1ae1007e0088021017a00740038057037248043c287cb05120a44105801f1ae2009c31d8d4f2d3235d2013c02100520cdc23c8102803f43f4019401d800a00840608d56801f003401080050006003c00f801d0116409480985171e9a10bc80f80b30efe490c091803c803b0014010806b00ae009c00e8006804f009c0068021000e045405e81b91d5a00a4010899f2e4239847ca80fd01c9009e010802708de1c3a013c115085e026a00fc00f000e007c020800f003e004400280191c89007e0108005001a145c00f901b032e10bc092805d20623bec04987a0801f00840068005001e145c00f8e96801f009ca648005004e10740078e44804f0014010841d013600ac7a680a706862fdc013402b800600340028021083a026c015909b0efe490c09180351ff2267c8124035801a0084015909b0efe1fdc9219497289e10441058bf30a5252c47564003804200d4046809d000500d60468057000600847e08e4e800700147498021000600e401a91cd085e143c01d80431f6a40ec9f390528087001401c842f0006143c05d803b8042015c0938f68800700840068057006a001c8e690611f8e000c7bf4039800a3a4c01a91cd01b2008402b8035000e02fc8e6818f007218ec7be80031f8900e602b8035000e47347bb80031cc100d60538005004200446b98d5d000202f401c9293032e1fec09291c902d100c600880912db626b2012c0211aae02dc6b94011804201140108011000a11fc01d802f006a163c0188043004a01240e58ddd042e01bc3c488011bf202c2024c011017a008400881590186294c0249487050a0532024cdf90021010e01081590186450c05e8982804b00ec0088df9004200d4008802500860f1c0a64043817a008473f814d15c2599472e403d933e3fe201dc011000a00ec012808b078e) (q (ReplayFast.packedGroup 3 0xac854805c8017002c0ac8001000e026c002800300aa08bca0b80a700f2004c0fa80a503d2005a005c001003e02fc00580090002001c04d800300ae014cb0280768013001c04d80030012464c3c6800b00ae4524000800c8017000400d40098002473401640018006000405f800701360014004800b08e6035a005c001001202fc01280070012143c001809b23261e244008517000e016cabe8096801300040028019017e008c00280bd007d0006003809b0006029c00091cd0a2e0834004800b017a0f4431b804d00e64f9c03d400b800e026c00180050bbe025c061807500b612a424685c3128e1012004c0a70002) (ReplayFast.packedGroup 1 0x1800701360004004800b23261e348a48005010e4bc402140058006002c00080bb0009002e0048001000e026c001800b0092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35750 : (runProg 6 (evenMask 217) (s35750,get4 s35750 0) p35750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h10 h36 h38 h44 h72 h74 h85 h102 h103 h104 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s35750 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7696,(R u1 Z3 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6301,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2804 u102 102),Z7132,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z321 u8 8),Z3873,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1210,Z5082,Z1210,Z1210⟩,⟨(R (R Z2166 u74 74) u108 108),Z6580,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u57 Z2952 57),(R (R Z7243 u10 10) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z687,Z4320,Z687,Z687⟩,⟨(R u27 Z1398 27),Z5723,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u112 Z2415 112),Z6918,(R u112 Z2415 112),(R u112 Z2415 112)⟩,⟨Z3192,Z7366,Z3192,Z3192⟩⟩,⟨⟨(R Z852 u21 21),(R (R Z4740 u8 8) u72 72),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1540,Z6113,Z1540,Z1540⟩,⟨Z2632,Z7031,Z2632,Z2632⟩,⟨Z3353,Z7488,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3746,Z7756,(R u65 Z31 65)⟩,⟨(R u85 Z1122 85),Z4919,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1787 u36 36),Z6333,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2832,Z7169,Z2832,Z2832⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z3984 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5183 u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u44 Z2239 44),Z6666,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7263 u10 10) u74 74),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4456 u120 120),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1430 91),(R Z5828 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2519 121),Z6941,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3210,Z7400,Z3210,Z3210⟩⟩,⟨⟨Z920,(R (R Z4766 u8 8) u72 72),Z920,Z920⟩,⟨(R u27 Z1560 27),(R (R Z6174 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2662,(R (R Z7050 u10 10) u74 74),Z2662,Z2662⟩,⟨Z3441,Z7526,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3787,Z7787,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1138,(R Z4975 u120 120),Z1138,Z1138⟩,⟨(R u101 Z1898 101),Z6384,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2872,(R (R Z7190 u10 10) u74 74),Z2872,Z2872⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R (R Z4048 u8 8) u72 72),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R Z1331 u10 10),(R Z5386 u120 120),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2320 101),Z6700,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3101 u108 108),(R (R Z7292 u10 10) u74 74),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z758,Z4592,Z758,Z758⟩,⟨Z1505,Z5894,Z1505,Z1505⟩,⟨Z2564,Z6976,Z2564,Z2564⟩,⟨Z3265,Z7434,Z3265,Z3265⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4801 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1606,(R (R Z6198 u10 10) u74 74),Z1606,Z1606⟩,⟨Z2700,Z7071,Z2700,Z2700⟩,⟨Z3509,Z7562,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u8 8) u36 36),Z3828,Z7841,(R (R (R u4 Z166 4) u8 8) u36 36)⟩,⟨Z1182,Z5042,Z1182,Z1182⟩,⟨(R u121 Z2100 121),Z6534,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2936 121),(R (R Z7211 u10 10) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z654,(R Z4176 u120 120),Z654,Z654⟩,⟨(R u91 Z1381 91),Z5443,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 Z2367 112),Z6898,(R u112 Z2367 112),(R u112 Z2367 112)⟩,⟨Z3155,Z7338,Z3155,Z3155⟩⟩,⟨⟨Z789,(R Z4715 u120 120),Z789,Z789⟩,⟨Z1524,Z6078,Z1524,Z1524⟩,⟨Z2588,Z7000,Z2588,Z2588⟩,⟨Z3297,Z7459,Z3297,Z3297⟩⟩,⟨⟨Z1022,(R (R Z4858 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1646,(R (R Z6228 u10 10) u74 74),Z1646,Z1646⟩,⟨Z2760,Z7093,Z2760,Z2760⟩,⟨Z3589,Z7657,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3649,Z7719,(R u1 Z10 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4902 u8 8) u72 72),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6309,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2811,Z7139,Z2811,Z2811⟩⟩,⟨⟨Z343,Z3879,Z343,Z343⟩,⟨(R Z1222 u8 8),Z5090,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2170,Z6589,Z2170,Z2170⟩,⟨(R u57 Z2956 57),(R (R Z7247 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z700,Z4360,Z700,Z700⟩,⟨(R u27 Z1402 27),(R Z5747 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2434 u103 103),Z6923,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3197,Z7385,Z3197,Z3197⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4746 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1544,Z6128,Z1544,Z1544⟩,⟨Z2644,Z7035,Z2644,Z2644⟩,⟨Z3372,Z7506,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3752,Z7760,Z35⟩,⟨(R u85 Z1126 85),(R Z4933 u120 120),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1811,Z6340,Z1811,Z1811⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7174 u10 10) u74 74),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3996 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5193,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2278 37),Z6677,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7280 u10 10) u74 74),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z728,Z4472,Z728,Z728⟩,⟨(R u85 Z1475 85),(R Z5853 u120 120),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2541,Z6945,Z2541,Z2541⟩,⟨Z3220,Z7406,Z3220,Z3220⟩⟩,⟨⟨Z927,(R (R Z4784 u8 8) u72 72),Z927,Z927⟩,⟨(R u27 Z1571 27),(R (R Z6178 u10 10) u74 74),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2671 u36 36),Z7054,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3463,Z7533,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3810,Z7793,(R u1 Z99 1)⟩,⟨Z1147,(R Z5008 u120 120),Z1147,Z1147⟩,⟨(R u37 Z1969 37),Z6400,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2884 u40 40),(R (R Z7196 u10 10) u74 74),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4092,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1351,Z5394,Z1351,Z1351⟩,⟨Z2336,Z6708,Z2336,Z2336⟩,⟨(R u57 Z3106 57),Z7301,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z765,(R Z4636 u120 120),Z765,Z765⟩,⟨Z1509,(R (R Z6036 u10 10) u74 74),Z1509,Z1509⟩,⟨Z2573,Z6980,Z2573,Z2573⟩,⟨Z3271,Z7442,Z3271,Z3271⟩⟩,⟨⟨(R u91 Z980 91),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1621,(R (R Z6212 u10 10) u74 74),Z1621,Z1621⟩,⟨(R u37 Z2712 37),Z7077,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3547,Z7633,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3835,Z7846,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1187 85),Z5048,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2112,Z6550,Z2112,Z2112⟩,⟨(R u121 Z2940 121),(R (R Z7227 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4204,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1385 91),Z5473,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2380 u102 102),(R (R Z6903 u10 10) u74 74),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3172,Z7343,Z3172,Z3172⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z4723,(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨Z1528,Z6083,Z1528,Z1528⟩,⟨Z2592,Z7006,Z2592,Z2592⟩,⟨(R u112 Z3306 112),Z7476,(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨Z1033,(R (R Z4873 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1650,Z6245,Z1650,Z1650⟩,⟨Z2768,Z7112,Z2768,Z2768⟩,⟨Z3613,Z7675,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,Z7730,(R u1 Z18 1)⟩,⟨Z1108,Z4907,Z1108,Z1108⟩,⟨(R (R Z1735 u36 36) u38 38),Z6314,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2819,Z7144,Z2819,Z2819⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3883,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1226 u8 8),Z5121,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2211,Z6596,Z2211,Z2211⟩,⟨(R u121 Z2976 121),(R (R Z7253 u10 10) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z707,Z4380,Z707,Z707⟩,⟨(R u91 Z1422 91),(R Z5792 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 (R u104 Z2470 104) 112),Z6930,(R u112 (R u104 Z2470 104) 112),(R u112 (R u104 Z2470 104) 112)⟩,⟨Z3202,Z7389,Z3202,Z3202⟩⟩,⟨⟨Z896,(R (R Z4750 u8 8) u72 72),Z896,Z896⟩,⟨Z1548,Z6149,Z1548,Z1548⟩,⟨Z2648,(R (R Z7039 u10 10) u74 74),Z2648,Z2648⟩,⟨Z3378,Z7512,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3757,Z7765,(R u1 Z41 1)⟩,⟨(R u85 Z1130 85),Z4947,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6353,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R Z2858 u103 103),(R (R Z7179 u10 10) u74 74),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4016 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5307 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),Z6686,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3052,(R (R Z7284 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨Z739,Z4520,Z739,Z739⟩,⟨(R u85 Z1487 85),(R Z5859 u120 120),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2553,Z6950,Z2553,Z2553⟩,⟨Z3251,Z7410,Z3251,Z3251⟩⟩,⟨⟨Z932,(R (R Z4791 u8 8) u72 72),Z932,Z932⟩,⟨(R u91 Z1585 91),(R (R Z6186 u10 10) u74 74),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2677,Z7059,Z2677,Z2677⟩,⟨Z3472,Z7538,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,Z7833,(R u65 Z127 65)⟩,⟨Z1158,Z5023,Z1158,Z1158⟩,⟨(R u37 Z1973 37),Z6460,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2923 57),(R (R Z7200 u10 10) u74 74),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z622,Z4124,Z622,Z622⟩,⟨(R Z1357 u74 74),Z5406,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R (R Z2351 u38 38) u48 48),Z6885,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R u121 Z3132 121),Z7310,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z773,Z4688,Z773,Z773⟩,⟨Z1513,Z6042,Z1513,Z1513⟩,⟨Z2579,Z6989,Z2579,Z2579⟩,⟨Z3279,Z7449,Z3279,Z3279⟩⟩,⟨⟨(R u4 Z1001 4),(R (R Z4815 u8 8) u72 72),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1627,(R (R Z6219 u10 10) u74 74),Z1627,Z1627⟩,⟨(R u101 Z2734 101),Z7083,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3566,Z7647,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3858,Z7851,(R (R Z271 u8 8) u38 38)⟩,⟨Z1194,Z5055,Z1194,Z1194⟩,⟨Z2122,Z6555,Z2122,Z2122⟩,⟨(R u121 Z2944 121),(R (R Z7233 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z673,Z4268,Z673,Z673⟩,⟨(R u91 Z1390 91),(R Z5505 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2403 u48 48),(R (R Z6908 u10 10) u74 74),(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3177,Z7356,Z3177,Z3177⟩⟩,⟨⟨(R u112 Z813 112),Z4731,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1532,Z6098,Z1532,Z1532⟩,⟨Z2600,Z7023,Z2600,Z2600⟩,⟨Z3321,Z7480,Z3321,Z3321⟩⟩,⟨⟨(R Z1039 u68 68),(R (R (R Z4879 u8 8) u72 72) u120 120),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1654,Z6256,Z1654,Z1654⟩,⟨(R Z2777 u38 38),Z7119,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3619,Z7680,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,Z7739,(R u65 Z23 65)⟩,⟨Z1112,Z4915,Z1112,Z1112⟩,⟨(R u100 Z1754 100),Z6327,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2828,Z7161,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z447 65),Z3892,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1232,(R Z5168 u120 120),Z1232,Z1232⟩,⟨(R Z2221 u108 108),Z6657,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2980 121),(R (R Z7259 u10 10) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4428,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1426 91),(R Z5812 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u112 (R Z2484 u108 108) 112),Z6935,(R u112 (R Z2484 u108 108) 112),(R u112 (R Z2484 u108 108) 112)⟩,⟨Z3206,Z7395,Z3206,Z3206⟩⟩,⟨⟨Z906,(R (R Z4759 u8 8) u72 72),Z906,Z906⟩,⟨Z1552,Z6167,Z1552,Z1552⟩,⟨Z2654,(R (R Z7044 u10 10) u74 74),Z2654,Z2654⟩,⟨Z3385,Z7519,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,Z7783,(R u65 Z68 65)⟩,⟨Z1134,Z4957,Z1134,Z1134⟩,⟨(R u37 Z1882 37),Z6364,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2864,(R (R Z7185 u10 10) u74 74),Z2864,Z2864⟩⟩,⟨⟨(R u4 Z570 4),(R (R (R Z4035 u8 8) u72 72) u120 120),(R u4 Z570 4),(R u4 Z570 4)⟩,⟨Z1307,(R Z5359 u120 120),Z1307,Z1307⟩,⟨(R u101 Z2311 101),Z6696,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3089,(R (R Z7288 u10 10) u74 74),Z3089,Z3089⟩⟩,⟨⟨Z751,(R Z4540 u120 120),Z751,Z751⟩,⟨Z1501,(R Z5869 u120 120),Z1501,Z1501⟩,⟨Z2559,Z6956,Z2559,Z2559⟩,⟨Z3260,Z7429,Z3260,Z3260⟩⟩,⟨⟨Z936,(R (R Z4797 u8 8) u72 72),Z936,Z936⟩,⟨(R u91 Z1592 91),(R (R Z6191 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2688,Z7065,Z2688,Z2688⟩,⟨Z3491,Z7556,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3821,Z7837,(R (R u4 Z162 4) u8 8)⟩,⟨(R u85 Z1176 85),Z5031,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u57 Z2070 57),Z6488,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2932 121),(R (R Z7205 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z643,Z4148,Z643,Z643⟩,⟨(R u27 Z1377 27),(R Z5414 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u112 Z2356 112),Z6891,(R u112 Z2356 112),(R u112 Z2356 112)⟩,⟨(R u121 Z3142 121),Z7318,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z777,Z4704,Z777,Z777⟩,⟨Z1517,Z6062,Z1517,Z1517⟩,⟨Z2584,Z6996,Z2584,Z2584⟩,⟨Z3291,Z7455,Z3291,Z3291⟩⟩,⟨⟨(R u4 Z1006 4),(R (R Z4851 u8 8) u72 72),(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨Z1640,(R (R Z6223 u10 10) u74 74),Z1640,Z1640⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7089,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3572,Z7651,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3862,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1203,(R Z5069 u120 120),Z1203,Z1203⟩,⟨Z2148,Z6564,Z2148,Z2148⟩,⟨(R u57 Z2948 57),(R (R Z7237 u10 10) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z680,(R Z4300 u120 120),Z680,Z680⟩,⟨Z1394,Z5622,Z1394,Z1394⟩,⟨(R u112 Z2409 112),(R (R Z6914 u10 10) u74 74),(R u112 Z2409 112),(R u112 Z2409 112)⟩,⟨Z3181,Z7360,Z3181,Z3181⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4735 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1536,(R (R Z6104 u10 10) u74 74),Z1536,Z1536⟩,⟨Z2618,Z7027,Z2618,Z2618⟩,⟨Z3339,Z7484,Z3339,Z3339⟩⟩,⟨⟨(R u85 Z1070 85),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1658,Z6284,Z1658,Z1658⟩,⟨Z2797,Z7125,Z2797,Z2797⟩,⟨Z3635,Z7691,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z7699,(R u1 Z5 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6304,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7133,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R Z322 u8 8),Z3874,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1214,(R Z5084 u120 120),Z1214,Z1214⟩,⟨(R (R Z2167 u74 74) u108 108),Z6582,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u57 Z2953 57),(R (R Z7244 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z691,Z4328,Z691,Z691⟩,⟨(R u27 Z1399 27),Z5724,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u112 Z2418 112),Z6920,(R u112 Z2418 112),(R u112 Z2418 112)⟩,⟨Z3193,Z7367,Z3193,Z3193⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4742 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1541,Z6115,Z1541,Z1541⟩,⟨Z2639,Z7032,Z2639,Z2639⟩,⟨Z3355,Z7501,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3747,Z7757,(R u65 Z32 65)⟩,⟨(R u85 Z1123 85),Z4920,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1788 u36 36),Z6335,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2845,Z7171,Z2845,Z2845⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z3988 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5186,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),Z6670,(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7264 u10 10) u74 74),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4460,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1447,Z5829,Z1447,Z1447⟩,⟨(R u121 Z2525 121),Z6942,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3211,Z7401,Z3211,Z3211⟩⟩,⟨⟨Z922,(R (R Z4767 u8 8) u72 72),Z922,Z922⟩,⟨(R u27 Z1565 27),(R (R Z6175 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2665,(R (R Z7051 u10 10) u74 74),Z2665,Z2665⟩,⟨Z3443,Z7528,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3789,Z7788,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1139,(R Z4987 u120 120),Z1139,Z1139⟩,⟨(R u101 Z1899 101),Z6394,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2874,(R (R Z7191 u10 10) u74 74),Z2874,Z2874⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),Z4052,(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨Z1344,Z5387,Z1344,Z1344⟩,⟨(R u101 Z2322 101),Z6702,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3102 u108 108),Z7293,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z759,(R Z4608 u120 120),Z759,Z759⟩,⟨Z1506,Z5910,Z1506,Z1506⟩,⟨Z2565,Z6977,Z2565,Z2565⟩,⟨Z3266,Z7435,Z3266,Z3266⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4802 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1614,(R (R Z6209 u10 10) u74 74),Z1614,Z1614⟩,⟨(R u37 Z2703 37),Z7072,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3512,Z7563,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u8 8) u36 36),Z3829,Z7843,(R (R (R u4 Z167 4) u8 8) u36 36)⟩,⟨Z1183,(R Z5043 u120 120),Z1183,Z1183⟩,⟨(R u121 Z2102 121),Z6536,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2937 121),(R (R Z7212 u10 10) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z660,Z4180,Z660,Z660⟩,⟨(R u91 Z1382 91),Z5452,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u112 Z2368 112),Z6900,(R u112 Z2368 112),(R u112 Z2368 112)⟩,⟨Z3158,Z7339,Z3158,Z3158⟩⟩,⟨⟨(R Z798 u8 8),(R Z4716 u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1525,Z6080,Z1525,Z1525⟩,⟨Z2589,Z7003,Z2589,Z2589⟩,⟨(R u112 Z3300 112),Z7460,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨Z1026,(R (R Z4868 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1647,(R (R Z6230 u10 10) u74 74),Z1647,Z1647⟩,⟨Z2762,Z7094,Z2762,Z2762⟩,⟨Z3591,Z7658,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,Z7720,(R u1 Z13 1)⟩,⟨Z1095,(R (R Z4903 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1712,Z6310,Z1712,Z1712⟩,⟨Z2813,Z7140,Z2813,Z2813⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3880,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1223,Z5091,Z1223,Z1223⟩,⟨(R u44 Z2172 44),Z6590,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2973 121),(R (R Z7248 u10 10) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z701,Z4364,Z701,Z701⟩,⟨(R u27 Z1403 27),(R Z5748 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u112 (R u104 Z2463 104) 112),Z6926,(R u112 (R u104 Z2463 104) 112),(R u112 (R u104 Z2463 104) 112)⟩,⟨Z3198,Z7386,Z3198,Z3198⟩⟩,⟨⟨Z883,(R (R (R Z4747 u8 8) u72 72) u120 120),Z883,Z883⟩,⟨Z1545,Z6132,Z1545,Z1545⟩,⟨Z2645,Z7036,Z2645,Z2645⟩,⟨Z3373,Z7507,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3753,Z7761,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u85 Z1127 85),Z4941,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1817 u103 103),Z6342,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7176 u10 10) u74 74),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4000 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5204 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2281 37),Z6678,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7281 u10 10) u74 74),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z729,(R Z4500 u120 120),Z729,Z729⟩,⟨(R u85 Z1481 85),Z5854,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2542,Z6947,Z2542,Z2542⟩,⟨Z3233,Z7407,Z3233,Z3233⟩⟩,⟨⟨Z929,(R (R Z4785 u8 8) u72 72),Z929,Z929⟩,⟨(R u27 Z1572 27),(R (R Z6179 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2672 u36 36),Z7056,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3469,Z7534,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,Z7794,(R u1 Z101 1)⟩,⟨Z1148,Z5009,Z1148,Z1148⟩,⟨(R u37 Z1970 37),Z6449,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2885 u40 40),(R (R Z7197 u10 10) u74 74),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),(R Z4108 u120 120),(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,⟨(R Z1354 u74 74),Z5403,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2339,Z6710,Z2339,Z2339⟩,⟨(R u57 Z3112 57),Z7303,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z768,Z4676,Z768,Z768⟩,⟨Z1510,Z6038,Z1510,Z1510⟩,⟨Z2574,Z6982,Z2574,Z2574⟩,⟨Z3273,Z7444,Z3273,Z3273⟩⟩,⟨⟨Z989,(R (R Z4810 u8 8) u72 72),Z989,Z989⟩,⟨Z1622,(R (R Z6214 u10 10) u74 74),Z1622,Z1622⟩,⟨(R u37 Z2714 37),Z7078,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3550,Z7640,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z247,Z3837,Z7847,Z247⟩,⟨(R u85 Z1188 85),(R Z5051 u120 120),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2117,Z6552,Z2117,Z2117⟩,⟨(R u121 Z2941 121),(R (R Z7228 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4220,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1387 91),Z5478,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2382,(R (R Z6905 u10 10) u74 74),Z2382,Z2382⟩,⟨Z3173,Z7347,Z3173,Z3173⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z4724,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨Z1529,Z6084,Z1529,Z1529⟩,⟨Z2593,Z7007,Z2593,Z2593⟩,⟨(R u112 Z3309 112),Z7477,(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩,⟨⟨(R Z1036 u68 68),(R (R Z4874 u8 8) u72 72),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1651,Z6249,Z1651,Z1651⟩,⟨Z2771,Z7113,Z2771,Z2771⟩,⟨Z3614,Z7676,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,Z7735,(R u65 Z19 65)⟩,⟨Z1109,Z4910,Z1109,Z1109⟩,⟨(R Z1737 u38 38),Z6316,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2821,Z7158,Z2821,Z2821⟩⟩,⟨⟨(R u1 Z421 1),Z3884,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1227 u8 8),Z5127,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2217 u108 108),Z6598,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2977 121),(R (R Z7254 u10 10) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z711,Z4400,Z711,Z711⟩,⟨(R u91 Z1423 91),Z5794,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 (R u104 Z2475 104) 112),Z6931,(R u112 (R u104 Z2475 104) 112),(R u112 (R u104 Z2475 104) 112)⟩,⟨Z3203,Z7390,Z3203,Z3203⟩⟩,⟨⟨Z898,(R (R Z4752 u8 8) u72 72),Z898,Z898⟩,⟨Z1549,Z6151,Z1549,Z1549⟩,⟨Z2649,(R (R Z7041 u10 10) u74 74),Z2649,Z2649⟩,⟨Z3380,Z7513,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,Z7767,(R u1 Z42 1)⟩,⟨(R u85 Z1131 85),(R Z4948 u120 120),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),Z6355,(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨Z2860,(R (R Z7182 u10 10) u74 74),Z2860,Z2860⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4020 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5323 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),Z6689,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u44 Z3066 44),(R (R Z7285 u10 10) u74 74),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z747,Z4524,Z747,Z747⟩,⟨(R u85 Z1493 85),(R Z5863 u120 120),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2554,Z6953,Z2554,Z2554⟩,⟨Z3252,Z7424,Z3252,Z3252⟩⟩,⟨⟨Z933,(R (R Z4793 u8 8) u72 72),Z933,Z933⟩,⟨(R u91 Z1586 91),(R (R Z6188 u10 10) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u100 Z2681 100),Z7062,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3475,Z7552,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,Z7834,(R u65 Z129 65)⟩,⟨Z1167,(R Z5025 u120 120),Z1167,Z1167⟩,⟨(R u37 Z1974 37),Z6469,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2929 57),(R (R Z7201 u10 10) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z639,Z4132,Z639,Z639⟩,⟨(R Z1358 u74 74),(R Z5408 u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R Z2353 u38 38) u48 48),Z6887,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R u121 Z3136 121),Z7311,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z774,Z4692,Z774,Z774⟩,⟨Z1514,Z6043,Z1514,Z1514⟩,⟨Z2580,Z6990,Z2580,Z2580⟩,⟨Z3282,Z7450,Z3282,Z3282⟩⟩,⟨⟨Z1002,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1002,Z1002⟩,⟨Z1628,(R (R Z6220 u10 10) u74 74),Z1628,Z1628⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7084,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3568,Z7648,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3859,Z7852,(R Z272 u38 38)⟩,⟨Z1199,Z5056,Z1199,Z1199⟩,⟨(R u44 Z2128 44),Z6556,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2945 121),(R (R Z7234 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z674,Z4272,Z674,Z674⟩,⟨(R u91 Z1391 91),Z5587,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2404 u48 48),(R (R Z6911 u10 10) u74 74),(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3178,Z7357,Z3178,Z3178⟩⟩,⟨⟨(R u112 Z816 112),Z4732,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨Z1533,Z6100,Z1533,Z1533⟩,⟨Z2606,Z7024,Z2606,Z2606⟩,⟨Z3322,Z7481,Z3322,Z3322⟩⟩,⟨⟨(R Z1040 u68 68),(R (R Z4880 u8 8) u72 72),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1655,Z6269,Z1655,Z1655⟩,⟨(R Z2778 u38 38),Z7122,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3620,Z7682,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,Z7740,(R u65 Z25 65)⟩,⟨Z1113,Z4916,Z1113,Z1113⟩,⟨(R Z1763 u102 102),Z6328,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2829,Z7162,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3975 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1248 u72 72),(R Z5179 u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2226 44),Z6659,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2981 121),(R (R Z7260 u10 10) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4436,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1427 91),(R Z5813 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2490 57),Z6936,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3207,Z7396,Z3207,Z3207⟩⟩,⟨⟨Z908,(R (R Z4760 u8 8) u72 72),Z908,Z908⟩,⟨(R u27 Z1554 27),(R (R Z6169 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2656,(R (R Z7047 u10 10) u74 74),Z2656,Z2656⟩,⟨Z3386,Z7520,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,Z7784,(R u65 Z71 65)⟩,⟨Z1135,Z4958,Z1135,Z1135⟩,⟨(R u37 Z1883 37),Z6377,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2866,(R (R Z7186 u10 10) u74 74),Z2866,Z2866⟩⟩,⟨⟨(R u44 (R u4 Z574 4) 44),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u44 (R u4 Z574 4) 44),(R u44 (R u4 Z574 4) 44)⟩,⟨(R Z1328 u10 10),Z5367,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u101 Z2313 101),Z6697,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3096,(R (R Z7289 u10 10) u74 74),Z3096,Z3096⟩⟩,⟨⟨Z752,Z4544,Z752,Z752⟩,⟨Z1502,(R Z5870 u120 120),Z1502,Z1502⟩,⟨Z2560,Z6958,Z2560,Z2560⟩,⟨Z3262,Z7430,Z3262,Z3262⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4798 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1596 91),(R (R Z6192 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u100 Z2689 100),Z7067,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3495,Z7557,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z163 4) u8 8) u36 36),Z3822,Z7838,(R (R (R u4 Z163 4) u8 8) u36 36)⟩,⟨(R u85 Z1177 85),(R Z5032 u120 120),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u57 Z2074 57),Z6496,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2933 121),(R (R Z7206 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z647,Z4156,Z647,Z647⟩,⟨(R u91 Z1378 91),Z5431,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u112 Z2358 112),Z6892,(R u112 Z2358 112),(R u112 Z2358 112)⟩,⟨(R u121 Z3143 121),Z7333,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z778,Z4708,Z778,Z778⟩,⟨Z1518,Z6064,Z1518,Z1518⟩,⟨Z2585,Z6997,Z2585,Z2585⟩,⟨(R u112 Z3293 112),Z7456,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u4 Z1008 4),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1641,(R (R Z6224 u10 10) u74 74),Z1641,Z1641⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7090,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3574,Z7654,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3864,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1205,Z5070,Z1205,Z1205⟩,⟨Z2160,Z6566,Z2160,Z2160⟩,⟨(R u57 Z2949 57),(R (R Z7238 u10 10) u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z681,Z4304,Z681,Z681⟩,⟨(R u27 Z1395 27),Z5661,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u112 Z2411 112),(R (R Z6915 u10 10) u74 74),(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨Z3186,Z7361,Z3186,Z3186⟩⟩,⟨⟨Z830,(R (R Z4736 u8 8) u72 72),Z830,Z830⟩,⟨Z1537,Z6105,Z1537,Z1537⟩,⟨Z2621,Z7028,Z2621,Z2621⟩,⟨Z3341,Z7485,Z3341,Z3341⟩⟩,⟨⟨(R u85 Z1072 85),(R (R Z4891 u8 8) u72 72),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6293,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7126,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3637,Z7693,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z7701,(R u1 Z7 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6305,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2806,Z7134,Z2806,Z2806⟩⟩,⟨⟨(R Z323 u8 8),Z3875,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1216,Z5085,Z1216,Z1216⟩,⟨(R Z2168 u74 74),Z6584,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 Z2954 57),(R (R Z7245 u10 10) u74 74),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4348,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1400 27),(R Z5728 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2421,Z6921,Z2421,Z2421⟩,⟨Z3194,Z7383,Z3194,Z3194⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4743 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1542,Z6125,Z1542,Z1542⟩,⟨Z2641,Z7033,Z2641,Z2641⟩,⟨Z3357,Z7502,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3749,Z7758,(R u65 Z33 65)⟩,⟨(R u85 Z1124 85),Z4926,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u100 Z1799 100),Z6336,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2847,Z7172,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3989 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5187 u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),Z6672,(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7278 u10 10) u74 74),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z724,Z4464,Z724,Z724⟩,⟨(R Z1469 u21 21),(R Z5832 u120 120),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u121 Z2529 121),Z6943,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3213,Z7402,Z3213,Z3213⟩⟩,⟨⟨Z924,(R (R (R Z4780 u8 8) u72 72) u120 120),Z924,Z924⟩,⟨(R u27 Z1566 27),(R (R Z6176 u10 10) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2668 u36 36),(R (R Z7052 u10 10) u74 74),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3446,Z7529,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3794,Z7791,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1140,Z4988,Z1140,Z1140⟩,⟨(R u101 Z1901 101),Z6396,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2877,(R (R Z7192 u10 10) u74 74),Z2877,Z2877⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4080,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1346,Z5392,Z1346,Z1346⟩,⟨Z2325,Z6704,Z2325,Z2325⟩,⟨(R Z3103 u108 108),Z7296,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z761,Z4616,Z761,Z761⟩,⟨Z1507,Z6032,Z1507,Z1507⟩,⟨Z2567,Z6978,Z2567,Z2567⟩,⟨Z3268,Z7438,Z3268,Z3268⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z4804 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1618,(R (R Z6210 u10 10) u74 74),Z1618,Z1618⟩,⟨(R u37 Z2706 37),Z7073,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3545,Z7564,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3830,Z7844,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1184,Z5044,Z1184,Z1184⟩,⟨(R u121 Z2106 121),Z6546,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2938 121),(R (R Z7213 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4184,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1383 91),(R Z5460 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u112 Z2371 112),(R (R Z6901 u10 10) u74 74),(R u112 Z2371 112),(R u112 Z2371 112)⟩,⟨Z3160,Z7340,Z3160,Z3160⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z4719 u120 120),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1526,Z6081,Z1526,Z1526⟩,⟨Z2590,Z7004,Z2590,Z2590⟩,⟨(R u112 Z3302 112),Z7474,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z1028,(R (R Z4871 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1648,Z6233,Z1648,Z1648⟩,⟨Z2764,Z7108,Z2764,Z2764⟩,⟨Z3602,Z7673,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,Z7721,(R u1 Z16 1)⟩,⟨Z1106,Z4904,Z1106,Z1106⟩,⟨(R (R Z1733 u36 36) u38 38),Z6311,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2815,Z7141,Z2815,Z2815⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3881,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R Z1224 u8 8),Z5115,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2175 44),Z6592,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2974 121),(R (R Z7251 u10 10) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z705,Z4368,Z705,Z705⟩,⟨(R u27 Z1404 27),Z5750,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u112 Z2465 112),Z6927,(R u112 Z2465 112),(R u112 Z2465 112)⟩,⟨Z3199,Z7387,Z3199,Z3199⟩⟩,⟨⟨Z887,(R (R Z4748 u8 8) u72 72),Z887,Z887⟩,⟨Z1546,Z6146,Z1546,Z1546⟩,⟨Z2646,(R (R Z7037 u10 10) u74 74),Z2646,Z2646⟩,⟨Z3375,Z7509,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3754,Z7762,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u85 Z1128 85),Z4943,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6344,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7177 u10 10) u74 74),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4004 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5211,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2284 37),Z6680,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7282 u10 10) u74 74),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z732,Z4504,Z732,Z732⟩,⟨(R u85 Z1482 85),(R Z5857 u120 120),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2547,Z6948,Z2547,Z2547⟩,⟨Z3234,Z7408,Z3234,Z3234⟩⟩,⟨⟨Z930,(R (R Z4788 u8 8) u72 72),Z930,Z930⟩,⟨(R u91 Z1580 91),(R (R Z6180 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2673 u36 36),Z7057,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3470,Z7535,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,Z7795,(R u65 Z125 65)⟩,⟨Z1155,Z5010,Z1155,Z1155⟩,⟨(R u37 Z1971 37),Z6454,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2915 57),(R (R Z7198 u10 10) u74 74),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z618,Z4112,Z618,Z618⟩,⟨Z1355,(R Z5404 u120 120),Z1355,Z1355⟩,⟨Z2348,Z6712,Z2348,Z2348⟩,⟨(R u57 Z3117 57),Z7304,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z770,(R Z4680 u120 120),Z770,Z770⟩,⟨Z1511,Z6040,Z1511,Z1511⟩,⟨Z2577,Z6983,Z2577,Z2577⟩,⟨Z3275,Z7447,Z3275,Z3275⟩⟩,⟨⟨(R u4 Z992 4),(R (R Z4811 u8 8) u72 72),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1623,(R (R Z6217 u10 10) u74 74),Z1623,Z1623⟩,⟨(R u101 Z2729 101),Z7080,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3563,Z7643,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3839,Z7848,(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1190 85),(R Z5053 u120 120),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 Z2118 44),Z6553,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2942 121),(R (R Z7229 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4240 u120 120),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1388 91),Z5485,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2398,(R (R Z6906 u10 10) u74 74),Z2398,Z2398⟩,⟨Z3174,Z7349,Z3174,Z3174⟩⟩,⟨⟨(R u112 Z807 112),Z4727,(R u112 Z807 112),(R u112 Z807 112)⟩,⟨Z1530,Z6090,Z1530,Z1530⟩,⟨Z2594,Z7008,Z2594,Z2594⟩,⟨(R Z3312 u120 120),Z7478,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z1037,(R (R Z4875 u8 8) u72 72),Z1037,Z1037⟩,⟨Z1652,Z6253,Z1652,Z1652⟩,⟨(R Z2774 u38 38),Z7114,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3615,Z7678,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,Z7736,(R u65 Z21 65)⟩,⟨Z1110,Z4912,Z1110,Z1110⟩,⟨(R u100 Z1752 100),Z6325,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2824,Z7159,Z2824,Z2824⟩⟩,⟨⟨(R u1 Z424 1),Z3888,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1228,Z5132,Z1228,Z1228⟩,⟨(R Z2219 u108 108),Z6600,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2978 121),(R (R Z7255 u10 10) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z712,(R Z4408 u120 120),Z712,Z712⟩,⟨(R u91 Z1424 91),(R Z5803 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 (R u104 Z2476 104) 112),Z6932,(R u112 (R u104 Z2476 104) 112),(R u112 (R u104 Z2476 104) 112)⟩,⟨Z3204,Z7392,Z3204,Z3204⟩⟩,⟨⟨Z901,(R (R Z4753 u8 8) u72 72),Z901,Z901⟩,⟨Z1550,Z6165,Z1550,Z1550⟩,⟨Z2651,(R (R Z7042 u10 10) u74 74),Z2651,Z2651⟩,⟨Z3382,Z7516,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,Z7768,(R u1 Z45 1)⟩,⟨Z1132,Z4949,Z1132,Z1132⟩,⟨(R u37 Z1879 37),Z6357,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2861,(R (R Z7183 u10 10) u74 74),Z2861,Z2861⟩⟩,⟨⟨Z560,(R (R Z4028 u8 8) u72 72),Z560,Z560⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5336 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),Z6691,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u44 Z3069 44),(R (R Z7286 u10 10) u74 74),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z749,Z4532,Z749,Z749⟩,⟨Z1496,(R Z5864 u120 120),Z1496,Z1496⟩,⟨Z2557,Z6954,Z2557,Z2557⟩,⟨Z3258,Z7425,Z3258,Z3258⟩⟩,⟨⟨Z934,(R (R (R Z4795 u8 8) u72 72) u120 120),Z934,Z934⟩,⟨(R u91 Z1590 91),(R (R Z6189 u10 10) u74 74),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u100 Z2683 100),Z7063,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3479,Z7554,Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,Z7835,(R u65 Z130 65)⟩,⟨Z1168,Z5027,Z1168,Z1168⟩,⟨Z2064,Z6476,Z2064,Z2064⟩,⟨(R u121 Z2930 121),(R (R Z7203 u10 10) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z640,Z4140,Z640,Z640⟩,⟨(R u27 Z1364 27),Z5409,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2354 u38 38),Z6889,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3137 121),Z7315,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z775,(R Z4696 u120 120),Z775,Z775⟩,⟨Z1515,Z6044,Z1515,Z1515⟩,⟨Z2582,Z6992,Z2582,Z2582⟩,⟨(R Z3285 u48 48),Z7451,(R Z3285 u48 48),(R Z3285 u48 48)⟩⟩,⟨⟨(R u4 Z1003 4),(R (R Z4838 u8 8) u72 72),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1629,(R (R Z6221 u10 10) u74 74),Z1629,Z1629⟩,⟨(R u101 Z2738 101),Z7085,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3569,Z7649,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3860,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1201,Z5064,Z1201,Z1201⟩,⟨(R u44 Z2129 44),Z6558,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2946,(R (R Z7235 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z675,Z4292,Z675,Z675⟩,⟨(R u91 Z1392 91),Z5596,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2406 u48 48),(R (R Z6912 u10 10) u74 74),(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3179,Z7358,Z3179,Z3179⟩⟩,⟨⟨(R u112 Z819 112),(R (R Z4733 u8 8) u72 72),(R u112 Z819 112),(R u112 Z819 112)⟩,⟨Z1534,(R (R Z6101 u10 10) u74 74),Z1534,Z1534⟩,⟨Z2613,Z7025,Z2613,Z2613⟩,⟨Z3326,Z7482,Z3326,Z3326⟩⟩,⟨⟨(R Z1041 u68 68),(R (R Z4881 u8 8) u72 72),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1656,Z6274,Z1656,Z1656⟩,⟨(R Z2779 u38 38),Z7123,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3632,Z7683,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3743,Z7754,(R u65 Z26 65)⟩,⟨Z1114,(R Z4917 u120 120),Z1114,Z1114⟩,⟨Z1765,Z6330,Z1765,Z1765⟩,⟨Z2830,Z7163,Z2830,Z2830⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3976 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1249 u120 120),Z5180,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u44 Z2227 44),Z6662,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2982 121),(R (R Z7261 u10 10) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4448,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1428 91),Z5814,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2497 57),Z6937,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3208,Z7397,Z3208,Z3208⟩⟩,⟨⟨Z913,(R (R (R Z4764 u8 8) u72 72) u120 120),Z913,Z913⟩,⟨(R u27 Z1558 27),(R (R Z6171 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2658,(R (R Z7048 u10 10) u74 74),Z2658,Z2658⟩,⟨Z3388,Z7522,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3784,Z7785,(R (R Z87 u68 68) u74 74)⟩,⟨Z1136,(R Z4962 u120 120),Z1136,Z1136⟩,⟨(R u37 Z1885 37),Z6381,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2868,(R (R Z7187 u10 10) u74 74),Z2868,Z2868⟩⟩,⟨⟨(R u44 (R u4 Z583 4) 44),(R (R Z4040 u8 8) u72 72),(R u44 (R u4 Z583 4) 44),(R u44 (R u4 Z583 4) 44)⟩,⟨Z1329,(R Z5369 u120 120),Z1329,Z1329⟩,⟨(R u101 Z2316 101),Z6698,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3099 u108 108),(R (R Z7290 u10 10) u74 74),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z754,Z4548,Z754,Z754⟩,⟨Z1503,(R Z5871 u120 120),Z1503,Z1503⟩,⟨Z2562,Z6972,Z2562,Z2562⟩,⟨Z3263,Z7431,Z3263,Z3263⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4799 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1597 91),(R (R Z6194 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u100 Z2693 100),Z7068,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3496,Z7558,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u36 36),Z3823,Z7839,(R (R (R u4 Z164 4) u8 8) u36 36)⟩,⟨(R u85 Z1178 85),Z5034,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2093 121),Z6509,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2934 121),(R (R Z7209 u10 10) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z648,Z4160,Z648,Z648⟩,⟨(R u91 Z1379 91),Z5432,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u112 Z2359 112),Z6896,(R u112 Z2359 112),(R u112 Z2359 112)⟩,⟨(R u121 Z3144 121),Z7334,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z780,(R Z4711 u120 120),Z780,Z780⟩,⟨Z1519,Z6068,Z1519,Z1519⟩,⟨Z2586,Z6998,Z2586,Z2586⟩,⟨Z3294,Z7457,Z3294,Z3294⟩⟩,⟨⟨Z1011,(R (R Z4856 u8 8) u72 72),Z1011,Z1011⟩,⟨Z1643,(R (R Z6225 u10 10) u74 74),Z1643,Z1643⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7091,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3575,Z7655,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z3866,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1206,Z5071,Z1206,Z1206⟩,⟨(R Z2164 u108 108),Z6568,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2950 57),(R (R Z7239 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z685,Z4308,Z685,Z685⟩,⟨(R u27 Z1396 27),Z5677,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u112 Z2412 112),(R (R Z6916 u10 10) u74 74),(R u112 Z2412 112),(R u112 Z2412 112)⟩,⟨Z3187,Z7364,Z3187,Z3187⟩⟩,⟨⟨(R u1 Z833 1),(R (R Z4738 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1538,Z6111,Z1538,Z1538⟩,⟨Z2626,Z7029,Z2626,Z2626⟩,⟨Z3351,Z7486,Z3351,Z3351⟩⟩,⟨⟨(R u85 Z1077 85),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6295,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7128,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3639,Z7694,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3647,Z7703,(R u1 Z9 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4901 u8 8) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6308,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2808,Z7136,Z2808,Z2808⟩⟩,⟨⟨(R Z324 u8 8),Z3876,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1219,Z5089,Z1219,Z1219⟩,⟨(R (R Z2169 u74 74) u108 108),Z6588,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u57 Z2955 57),(R (R Z7246 u10 10) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z699,(R Z4356 u120 120),Z699,Z699⟩,⟨(R u27 Z1401 27),Z5742,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2424,Z6922,Z2424,Z2424⟩,⟨Z3195,Z7384,Z3195,Z3195⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4745 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1543,Z6127,Z1543,Z1543⟩,⟨Z2642,Z7034,Z2642,Z2642⟩,⟨Z3359,Z7503,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3750,Z7759,(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1125 85),Z4931,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u100 Z1801 100),Z6338,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2850,(R (R Z7173 u10 10) u74 74),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3992 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1254,(R Z5189 u120 120),Z1254,Z1254⟩,⟨Z2276,Z6676,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7279 u10 10) u74 74),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z726,Z4468,Z726,Z726⟩,⟨Z1470,(R Z5834 u120 120),Z1470,Z1470⟩,⟨Z2537,Z6944,Z2537,Z2537⟩,⟨Z3219,Z7405,Z3219,Z3219⟩⟩,⟨⟨Z925,(R (R Z4781 u8 8) u72 72),Z925,Z925⟩,⟨(R u27 Z1570 27),(R (R Z6177 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2670 u36 36),Z7053,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3456,Z7530,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3799,Z7792,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1141,Z5006,Z1141,Z1141⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z6398,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R Z2880 u40 40),(R (R Z7193 u10 10) u74 74),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),Z4088,(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨Z1348,(R Z5393 u120 120),Z1348,Z1348⟩,⟨Z2329,Z6706,Z2329,Z2329⟩,⟨Z3105,Z7297,Z3105,Z3105⟩⟩,⟨⟨Z764,(R Z4633 u120 120),Z764,Z764⟩,⟨Z1508,(R (R Z6034 u10 10) u74 74),Z1508,Z1508⟩,⟨Z2568,Z6979,Z2568,Z2568⟩,⟨Z3269,Z7440,Z3269,Z3269⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4805 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1620,(R (R Z6211 u10 10) u74 74),Z1620,Z1620⟩,⟨(R u37 Z2708 37),Z7076,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3546,Z7565,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3833,Z7845,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1186 85),(R Z5047 u120 120),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2109 121),Z6548,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2939 121),(R (R Z7214 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4188,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1384 91),Z5462,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2374,(R (R Z6902 u10 10) u74 74),Z2374,Z2374⟩,⟨Z3166,Z7341,Z3166,Z3166⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R Z4720 u120 120),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨Z1527,Z6082,Z1527,Z1527⟩,⟨Z2591,Z7005,Z2591,Z2591⟩,⟨Z3303,Z7475,Z3303,Z3303⟩⟩,⟨⟨Z1030,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1030,Z1030⟩,⟨Z1649,Z6237,Z1649,Z1649⟩,⟨Z2766,Z7109,Z2766,Z2766⟩,⟨Z3603,Z7674,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,Z7723,(R u1 Z17 1)⟩,⟨Z1107,Z4906,Z1107,Z1107⟩,⟨(R (R Z1734 u36 36) u38 38),Z6312,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2817,Z7143,Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3882,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R Z1225 u8 8),Z5116,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2179 44),Z6594,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2975 121),(R (R Z7252 u10 10) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z706,Z4372,Z706,Z706⟩,⟨(R u91 Z1421 91),Z5790,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u112 (R u104 Z2469 104) 112),Z6928,(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,⟨Z3201,Z7388,Z3201,Z3201⟩⟩,⟨⟨Z894,(R (R Z4749 u8 8) u72 72),Z894,Z894⟩,⟨Z1547,Z6148,Z1547,Z1547⟩,⟨Z2647,(R (R Z7038 u10 10) u74 74),Z2647,Z2647⟩,⟨Z3376,Z7510,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3756,Z7763,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u85 Z1129 85),Z4946,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6346,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7178 u10 10) u74 74),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4008 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5299 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2285 37),Z6682,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7283 u10 10) u74 74),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z733,Z4512,Z733,Z733⟩,⟨Z1483,(R Z5858 u120 120),Z1483,Z1483⟩,⟨Z2548,Z6949,Z2548,Z2548⟩,⟨Z3245,Z7409,Z3245,Z3245⟩⟩,⟨⟨Z931,(R (R Z4790 u8 8) u72 72),Z931,Z931⟩,⟨(R u91 Z1584 91),(R (R Z6185 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u100 Z2676 100),Z7058,(R u100 Z2676 100),(R u100 Z2676 100)⟩,⟨Z3471,Z7537,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3814,Z7796,(R u65 Z126 65)⟩,⟨Z1157,Z5011,Z1157,Z1157⟩,⟨(R u37 Z1972 37),Z6456,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2916 57),(R (R Z7199 u10 10) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z621,Z4116,Z621,Z621⟩,⟨(R Z1356 u74 74),Z5405,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R Z2350 u38 38) u48 48),(R (R Z6884 u10 10) u74 74),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R u57 Z3118 57),Z7308,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z772,Z4684,Z772,Z772⟩,⟨Z1512,Z6041,Z1512,Z1512⟩,⟨Z2578,Z6986,Z2578,Z2578⟩,⟨Z3277,Z7448,Z3277,Z3277⟩⟩,⟨⟨(R u4 Z995 4),(R (R Z4812 u8 8) u72 72),(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1626,(R (R Z6218 u10 10) u74 74),Z1626,Z1626⟩,⟨(R u101 Z2732 101),Z7081,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3564,Z7646,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3854,Z7850,(R (R Z270 u8 8) u38 38)⟩,⟨Z1193,Z5054,Z1193,Z1193⟩,⟨(R u44 Z2119 44),Z6554,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2943 121),(R (R Z7232 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z671,Z4264,Z671,Z671⟩,⟨(R u91 Z1389 91),(R Z5503 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2399,(R (R Z6907 u10 10) u74 74),Z2399,Z2399⟩,⟨Z3175,Z7353,Z3175,Z3175⟩⟩,⟨⟨Z809,Z4728,Z809,Z809⟩,⟨Z1531,Z6096,Z1531,Z1531⟩,⟨Z2595,Z7022,Z2595,Z2595⟩,⟨Z3317,Z7479,Z3317,Z3317⟩⟩,⟨⟨(R Z1038 u68 68),(R (R Z4878 u8 8) u72 72),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1653,Z6255,Z1653,Z1653⟩,⟨(R Z2776 u38 38),Z7118,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3616,Z7679,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,Z7738,(R u65 Z22 65)⟩,⟨Z1111,Z4913,Z1111,Z1111⟩,⟨(R u100 Z1753 100),Z6326,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2827,Z7160,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z443 65),Z3891,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1229,(R Z5144 u120 120),Z1229,Z1229⟩,⟨(R Z2220 u108 108),Z6654,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2979 121),(R (R Z7256 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z717,Z4424,Z717,Z717⟩,⟨(R u91 Z1425 91),Z5805,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u112 (R u104 Z2481 104) 112),Z6934,(R u112 (R u104 Z2481 104) 112),(R u112 (R u104 Z2481 104) 112)⟩,⟨Z3205,Z7393,Z3205,Z3205⟩⟩,⟨⟨Z904,(R (R Z4757 u8 8) u72 72),Z904,Z904⟩,⟨Z1551,Z6166,Z1551,Z1551⟩,⟨Z2652,(R (R Z7043 u10 10) u74 74),Z2652,Z2652⟩,⟨Z3384,Z7518,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,Z7782,(R u65 Z67 65)⟩,⟨Z1133,Z4951,Z1133,Z1133⟩,⟨(R u37 Z1880 37),Z6362,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2863,(R (R Z7184 u10 10) u74 74),Z2863,Z2863⟩⟩,⟨⟨Z565,(R (R Z4032 u8 8) u72 72),Z565,Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5348 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z6694,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3074,(R (R Z7287 u10 10) u74 74),Z3074,Z3074⟩⟩,⟨⟨Z750,Z4536,Z750,Z750⟩,⟨Z1500,(R Z5865 u120 120),Z1500,Z1500⟩,⟨Z2558,Z6955,Z2558,Z2558⟩,⟨Z3259,Z7428,Z3259,Z3259⟩⟩,⟨⟨Z935,(R (R Z4796 u8 8) u72 72),Z935,Z935⟩,⟨(R u91 Z1591 91),(R (R Z6190 u10 10) u74 74),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u100 Z2687 100),Z7064,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3486,Z7555,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3820,Z7836,(R Z139 u68 68)⟩,⟨(R u85 Z1175 85),Z5028,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u57 Z2067 57),Z6477,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2931 121),(R (R Z7204 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z642,Z4144,Z642,Z642⟩,⟨(R u27 Z1371 27),(R Z5412 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2355 u38 38) u48 48),Z6890,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R u121 Z3138 121),Z7316,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z776,Z4700,Z776,Z776⟩,⟨Z1516,Z6060,Z1516,Z1516⟩,⟨Z2583,Z6995,Z2583,Z2583⟩,⟨(R Z3290 u48 48),Z7452,(R Z3290 u48 48),(R Z3290 u48 48)⟩⟩,⟨⟨(R u4 Z1005 4),(R (R Z4850 u8 8) u72 72),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1635,(R (R Z6222 u10 10) u74 74),Z1635,Z1635⟩,⟨(R u101 Z2740 101),Z7086,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3570,Z7650,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3861,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1202,Z5065,Z1202,Z1202⟩,⟨(R u44 Z2131 44),Z6560,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2947 57),(R (R Z7236 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z679,Z4296,Z679,Z679⟩,⟨(R u91 Z1393 91),Z5606,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2407 u48 48),(R (R Z6913 u10 10) u74 74),(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3180,Z7359,Z3180,Z3180⟩⟩,⟨⟨(R u112 Z822 112),(R (R Z4734 u8 8) u72 72),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1535,(R (R Z6102 u10 10) u74 74),Z1535,Z1535⟩,⟨Z2616,Z7026,Z2616,Z2616⟩,⟨Z3331,Z7483,Z3331,Z3331⟩⟩,⟨⟨(R u85 Z1069 85),(R (R Z4882 u8 8) u72 72),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1657,Z6280,Z1657,Z1657⟩,⟨Z2784,Z7124,Z2784,Z2784⟩,⟨Z3633,Z7685,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3745,Z7755,(R u65 Z27 65)⟩,⟨Z1115,Z4918,Z1115,Z1115⟩,⟨(R Z1786 u36 36),Z6332,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2831,Z7167,Z2831,Z2831⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z3980 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5181,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u44 Z2233 44),Z6664,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2998,(R (R Z7262 u10 10) u74 74),Z2998,Z2998⟩⟩,⟨⟨Z721,Z4452,Z721,Z721⟩,⟨(R u91 Z1429 91),Z5816,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2516 121),Z6940,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3209,Z7399,Z3209,Z3209⟩⟩,⟨⟨Z918,(R (R Z4765 u8 8) u72 72),Z918,Z918⟩,⟨(R u27 Z1559 27),(R (R Z6173 u10 10) u74 74),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2660,(R (R Z7049 u10 10) u74 74),Z2660,Z2660⟩,⟨Z3390,Z7525,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z88,Z3786,Z7786,Z88⟩,⟨Z1137,Z4963,Z1137,Z1137⟩,⟨(R (R u37 Z1888 37) u38 38),Z6382,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2870,(R (R Z7188 u10 10) u74 74),Z2870,Z2870⟩⟩,⟨⟨(R u44 (R u4 Z585 4) 44),(R (R Z4044 u8 8) u72 72),(R u44 (R u4 Z585 4) 44),(R u44 (R u4 Z585 4) 44)⟩,⟨(R Z1330 u10 10),Z5385,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2317 101),Z6699,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3100,(R (R Z7291 u10 10) u74 74),Z3100,Z3100⟩⟩,⟨⟨Z755,Z4552,Z755,Z755⟩,⟨Z1504,Z5890,Z1504,Z1504⟩,⟨Z2563,Z6973,Z2563,Z2563⟩,⟨Z3264,Z7432,Z3264,Z3264⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z4800 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1598 91),(R (R Z6196 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2695 u120 120),Z7070,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3508,Z7559,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R u4 Z165 4) u36 36),Z3824,Z7840,(R (R u4 Z165 4) u36 36)⟩,⟨Z1180,Z5035,Z1180,Z1180⟩,⟨(R u121 Z2096 121),Z6512,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2935 121),(R (R Z7210 u10 10) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z651,Z4168,Z651,Z651⟩,⟨(R u91 Z1380 91),Z5441,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2361,Z6897,Z2361,Z2361⟩,⟨(R u121 Z3150 121),Z7337,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z783,(R Z4712 u120 120),Z783,Z783⟩,⟨Z1521,Z6077,Z1521,Z1521⟩,⟨Z2587,Z6999,Z2587,Z2587⟩,⟨(R u112 Z3296 112),Z7458,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z1016,(R (R Z4857 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1644,(R (R Z6227 u10 10) u74 74),Z1644,Z1644⟩,⟨Z2753,Z7092,Z2753,Z2753⟩,⟨Z3577,Z7656,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z300,Z3868,Z300,Z300⟩,⟨Z1208,Z5072,Z1208,Z1208⟩,⟨(R (R Z2165 u74 74) u108 108),Z6578,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u57 Z2951 57),(R (R Z7242 u10 10) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z686,Z4312,Z686,Z686⟩,⟨(R u27 Z1397 27),(R Z5721 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u112 Z2414 112),Z6917,(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨Z3188,Z7365,Z3188,Z3188⟩⟩,⟨⟨(R u1 Z840 1),(R (R Z4739 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1539,Z6112,Z1539,Z1539⟩,⟨Z2627,Z7030,Z2627,Z2627⟩,⟨Z3352,Z7487,Z3352,Z3352⟩⟩,⟨⟨(R u85 Z1083 85),(R (R Z4895 u8 8) u72 72),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6296,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7131,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3641,Z7695,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35750 ok35750)
