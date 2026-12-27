import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s13953 : Store4 := (node (node (node (node (node (lf 57349) (lf 106114751766673) (lf 131407143297191) (lf 130851011411976)) (node (lf 113810124972175) (lf 35738221944865) (lf 1007699) (lf 1949806)) (node (lf 51131384569883) (lf 14966972615) (lf 3440927) (lf 51131384569883)) (node (lf 10773348927599370633220) (lf 1810525) (lf 3162479) (lf 10773348927599370633220))) (node (node (lf 1335431) (lf 4362543157) (lf 1080990369708572840) (lf 103364428267546)) (node (lf 1234031379621265427) (lf 11953940559313576148996) (lf 2039993) (lf 1234031379621265427)) (node (lf 34636831121423) (lf 1744981) (lf 3440955) (lf 34636831121423)) (node (lf 11879653513) (lf 53332690034719) (lf 107213659177000) (lf 11879653513))) (node (node (lf 1543626759) (lf 16845873339) (lf 1958123) (lf 120958090969136)) (node (lf 14429708439) (lf 4899528773) (lf 139104664527069) (lf 14429708439)) (node (lf 87421577519247) (lf 1761367) (lf 3211601) (lf 87421577519247)) (node (lf 15906349229) (lf 9371950412022486253726) (lf 1008905282241953844) (lf 15906349229))) (node (node (lf 9740205143286557491204) (lf 103915996946589) (lf 69826438324271) (lf 130855037943876)) (node (lf 10805780617) (lf 1486246157188874250) (lf 3178761) (lf 10805780617)) (node (lf 88521357631633) (lf 1117015867253129368) (lf 3211615) (lf 88521357631633)) (node (lf 131403519221903) (lf 6778806341) (lf 1080987067414741036) (lf 131403519221903)))) (node (node (node (lf 286727) (lf 8855301943827497320592) (lf 15504023721) (lf 87970459942926)) (node (lf 927837191354318991) (lf 106115557105825) (lf 2007267) (lf 108861986488346)) (node (lf 121506840682651) (lf 14966972559) (lf 3227941) (lf 121506840682651)) (node (lf 15503532199) (lf 68725987057693) (lf 3391859) (lf 15503532199))) (node (node (lf 1597603) (lf 8120639513) (lf 7449976939) (lf 122056126218266)) (node (lf 10403111059) (lf 8412670170696942895236) (lf 17114833147) (lf 10403111059)) (node (lf 52228882882575) (lf 14832804051) (lf 3547567) (lf 52228882882575)) (node (lf 102266259734690) (lf 69825364451359) (lf 109964250185800) (lf 102266259734690))) (node (node (lf 10134560903) (lf 1126004373065261210) (lf 1639378441399517284) (lf 1441840)) (node (lf 1261025489527685128) (lf 13490512069) (lf 1139548161054703804) (lf 1261025489527685128)) (node (lf 122606218043535) (lf 14430134471) (lf 3342673) (lf 122606218043535)) (node (lf 26941189316623) (lf 6510338081) (lf 131956428898400) (lf 26941189316623))) (node (node (lf 6198790635083801870468) (lf 8523341883) (lf 1648386740300070958) (lf 129755660517446)) (node (lf 85232590957989897477251082) (lf 1925325) (lf 3162383) (lf 85232590957989897477251082)) (node (lf 1335331) (lf 6241869907) (lf 3514795) (lf 1335331)) (node (lf 16040583343) (lf 15906676963) (lf 9298113886230101524552) (lf 16040583343)))) (node (node (node (lf 548883) (lf 12685090997) (lf 16711999657) (lf 108861181181966)) (node (lf 97317584773263) (lf 565315) (lf 7852564565) (lf 122060555403356)) (node (lf 12684894365) (lf 2752584) (lf 3244337) (lf 12684894365)) (node (lf 1384489) (lf 12839492374438441861148) (lf 3506553) (lf 1384489))) (node (node (lf 565253) (lf 12416524441) (lf 8255299691) (lf 103364830920736)) (node (lf 954862087519273106) (lf 12027736542807803314182) (lf 17114816731) (lf 954862087519273106)) (node (lf 88521357615247) (lf 14832804037) (lf 3162439) (lf 88521357615247)) (node (lf 128655344124066) (lf 140202833862871) (lf 136352529252472) (lf 128655344124066))) (node (node (lf 11208351879) (lf 35738221977629) (lf 9298240007368016167116) (lf 122058407919676)) (node (lf 10268893321) (lf 13490512009) (lf 1720444884832075838) (lf 10268893321)) (node (lf 8191210140627843104910) (lf 999917328870719638) (lf 3424599) (lf 8191210140627843104910)) (node (lf 61027123585039) (lf 15101321377) (lf 8265042150715703230492) (lf 61027123585039))) (node (node (lf 7379454317793767399558) (lf 12819325103) (lf 9372026984762365821102) (lf 129757136912476)) (node (lf 837756402579759250) (lf 1794243) (lf 3293455) (lf 837756402579759250)) (node (lf 6778363945) (lf 14967087323) (lf 3506535) (lf 6778363945)) (node (lf 8781505959783715618958) (lf 16443547845) (lf 87970057289736) (lf 8781505959783715618958)))) (node (node (node (lf 1204357) (lf 1564857) (lf 16712081577) (lf 130851414065166)) (node (lf 96767761850510) (lf 1728707) (lf 16443547861) (lf 96767761850510)) (node (lf 1302559) (lf 6107619411) (lf 3408183) (lf 1302559)) (node (lf 3825541129) (lf 9298167940976811278492) (lf 3383707) (lf 3825541129))) (node (node (lf 1105927) (lf 1414197357364871227) (lf 16846266603) (lf 1310752)) (node (lf 2080579607) (lf 8486430125394151096454) (lf 68726792364093) (lf 2080579607)) (node (lf 122606352326807) (lf 1745093) (lf 3162443) (lf 122606352326807)) (node (lf 59927477755949) (lf 8265145767599913156766) (lf 900812294115098664) (lf 59927477755949))) (node (node (lf 1122313) (lf 139100906021045) (lf 9298226494919463764140) (lf 108864805060676)) (node (lf 1319065) (lf 13490495625) (lf 140204511707326) (lf 1319065)) (node (lf 18144022470681) (lf 16711950537) (lf 3195229) (lf 18144022470681)) (node (lf 11879702671) (lf 7181492323) (lf 6641611587432091074604) (lf 11879702671))) (node (node (lf 1171471) (lf 17114325167) (lf 132507192107185) (lf 130856782774366)) (node (lf 981886983952621714) (lf 14832738501) (lf 3408153) (lf 981886983952621714)) (node (lf 10773348927599370633250) (lf 14967070931) (lf 3195245) (lf 10773348927599370633250)) (node (lf 1369129474381430824) (lf 15504007367) (lf 108860778528776) (lf 1369129474381430824))))) (node (node (node (node (lf 286725) (lf 132503030833297) (lf 1071983720075411622) (lf 1114120)) (node (lf 783713206245908614) (lf 11806208975238779568160) (lf 811091) (lf 8707754993589701623822)) (node (lf 51131384602653) (lf 16040714439) (lf 3178785) (lf 51131384602653)) (node (lf 6912548903) (lf 68725987057755) (lf 3285391) (lf 6912548903))) (node (node (lf 1597575) (lf 4362543145) (lf 1117024664419893416) (lf 107762474844186)) (node (lf 1237139) (lf 8412670172896167502018) (lf 8389615675) (lf 1237139)) (node (lf 52229017165839) (lf 51132995625029) (lf 3522875) (lf 52229017165839)) (node (lf 12416524425) (lf 53332690001951) (lf 107213927612460) (lf 12416524425))) (node (node (lf 2617368583) (lf 138001394393243) (lf 1925347) (lf 122057602613296)) (node (lf 7895918115861830975622) (lf 40136939708425) (lf 139104664527037) (lf 7895918115861830975622)) (node (lf 105014032031887) (lf 52232641470535) (lf 3244369) (lf 105014032031887)) (node (lf 130304812916909) (lf 1843297) (lf 131953878761530) (lf 130304812916909))) (node (node (lf 9740205152082650513412) (lf 139100905971885) (lf 1648386740300103782) (lf 1605700)) (node (lf 12416458905) (lf 1695949) (lf 3211529) (lf 12416458905)) (node (lf 106113677910161) (lf 1117015867118911640) (lf 3277151) (lf 106113677910161)) (node (lf 11745419407) (lf 7852630117) (lf 1135039059036438572) (lf 11745419407)))) (node (node (node (lf 548871) (lf 8855301943827497287824) (lf 16712081639) (lf 96766553096206)) (node (lf 927837191354310790) (lf 106115288670369) (lf 2056403) (lf 130852219371546)) (node (lf 12684861595) (lf 16040714383) (lf 3326245) (lf 12684861595)) (node (lf 15503515811) (lf 68725718556701) (lf 3424627) (lf 15503515811))) (node (node (lf 873787397950718084) (lf 12953526453) (lf 7315742819) (lf 129752707727386)) (node (lf 14161240211) (lf 8412670172895966150788) (lf 16980599019) (lf 14161240211)) (node (lf 52231030431759) (lf 14295916741) (lf 3178821) (lf 52231030431759)) (node (lf 128654538801314) (lf 12913288357932669026390) (lf 16107307019) (lf 128654538801314))) (node (node (lf 11208302727) (lf 1548349) (lf 1639370194860933164) (lf 107764756545596)) (node (lf 1261038684137005078) (lf 13490512069) (lf 1139548160517701820) (lf 1261038684137005078)) (node (lf 122608365592719) (lf 14967038151) (lf 3391829) (lf 122608365592719)) (node (lf 34637904994319) (lf 6510321697) (lf 1080958478769815576) (lf 34637904994319))) (node (node (lf 7379382255801213173892) (lf 4228243487) (lf 9372026984762366017742) (lf 130855172161606)) (node (lf 85232590957988797898440714) (lf 1695939) (lf 3211535) (lf 85232590957988797898440714)) (node (lf 1368227) (lf 8255152219) (lf 3408231) (lf 1368227)) (node (lf 16040452239) (lf 15369789637) (lf 9298167929425630068808) (lf 16040452239)))) (node (node (node (lf 548899) (lf 134153036562613) (lf 16712081637) (lf 120955809267726)) (node (lf 97317584773257) (lf 581699) (lf 16980582645) (lf 97317584773257)) (node (lf 14832378013) (lf 2752608) (lf 3309873) (lf 14832378013)) (node (lf 2751782921) (lf 9298167940976811344076) (lf 3187075) (lf 2751782921))) (node (node (lf 1122437) (lf 16711622825) (lf 13355992209000642732130) (lf 120957017227296)) (node (lf 954862087250788484) (lf 12027736550504384708614) (lf 17114816699) (lf 954862087250788484)) (node (lf 105014166282395) (lf 16443482325) (lf 3211591) (lf 105014166282395)) (node (lf 1417261) (lf 140202833862815) (lf 900827140743299136) (lf 1417261))) (node (node (lf 13355835527) (lf 68723839311901) (lf 9298240007368016167084) (lf 129754989428796)) (node (lf 1253527) (lf 13490512009) (lf 1720444884831944766) (lf 1253527)) (node (lf 8191210140627843072142) (lf 15101255893) (lf 3473751) (lf 8191210140627843072142)) (node (lf 11142328850567662002214) (lf 15101304993) (lf 9298059818845317169180) (lf 11142328850567662002214))) (node (node (lf 7379454317793767399556) (lf 12819325087) (lf 9372026984762097385646) (lf 130856648556636)) (node (lf 981871590655615122) (lf 1925315) (lf 3326223) (lf 981871590655615122)) (node (lf 6778429481) (lf 14832853203) (lf 3539303) (lf 6778429481)) (node (lf 1450033) (lf 1892455) (lf 96766150443016) (lf 1450033)))) (node (node (node (lf 1335429) (lf 1515671) (lf 16174882985) (lf 1163278)) (node (lf 96767761850504) (lf 1859779) (lf 16443416757) (lf 96767761850504)) (node (lf 18144022454287) (lf 5839151123) (lf 3424567) (lf 18144022454287)) (node (lf 11879653543) (lf 9298154428528259072156) (lf 3441023) (lf 11879653543))) (node (node (lf 1006706695) (lf 12819341499) (lf 1941739) (lf 103365904662576)) (node (lf 5838675991) (lf 8486466154191170060422) (lf 139105067180253) (lf 5838675991)) (node (lf 105014166282383) (lf 2007253) (lf 3195211) (lf 105014166282383)) (node (lf 7315365933) (lf 9371954918371161194654) (lf 1008900884195442732) (lf 7315365933))) (node (node (lf 40133852209159) (lf 103916399599773) (lf 9298240007367613317292) (lf 120959433146436)) (node (lf 12416393353) (lf 1646729) (lf 140204511576254) (lf 12416393353)) (node (lf 53330676293657) (lf 1008923978503880856) (lf 3277149) (lf 53330676293657)) (node (lf 16040468655) (lf 15504023779) (lf 1080962878158569516) (lf 16040468655))) (node (node (lf 1215988393071165446) (lf 17114325151) (lf 16175194289) (lf 1818718)) (node (lf 1286173) (lf 15906480325) (lf 3490073) (lf 1286173)) (node (lf 10773348923201055637508) (lf 16846151899) (lf 3244397) (lf 10773348923201055637508)) (node (lf 1369129474381414440) (lf 16040911047) (lf 120955406614536) (lf 1369129474381414440))))) (node (node (node (node (lf 90119) (lf 8855301943827497320616) (lf 16175128805) (lf 107761266884616)) (node (lf 927828394321764486) (lf 106115691421857) (lf 1666398940121808978) (lf 8781541969884674048014)) (node (lf 10805813403) (lf 13893165199) (lf 3326241) (lf 10805813403)) (node (lf 6912598055) (lf 68725987057749) (lf 3309935) (lf 6912598055))) (node (node (lf 1335443) (lf 4362543129) (lf 1117024664285675688) (lf 108861986488346)) (node (lf 1269907) (lf 7822338331541218279556) (lf 8523833435) (lf 1269907)) (node (lf 17044242358287) (lf 64327672045637) (lf 3350935) (lf 17044242358287)) (node (lf 828759099802173576) (lf 69825498701855) (lf 107215269789760) (lf 828759099802173576))) (node (node (lf 4764852231) (lf 12819325083) (lf 2056427) (lf 129754184122416)) (node (lf 1253401) (lf 4899528713) (lf 139104664395965) (lf 1253401)) (node (lf 122606218076303) (lf 1540282755446358038) (lf 3260753) (lf 122606218076303)) (node (lf 129754989985965) (lf 6510338141) (lf 1008916277358231624) (lf 129754989985965))) (node (node (lf 9740205152083657170950) (lf 4362592315) (lf 1648378493627318318) (lf 120959567364166)) (node (lf 12416393353) (lf 1679555) (lf 3227913) (lf 12416393353)) (node (lf 8265006124671624773784) (lf 1794139) (lf 3318163) (lf 8265006124671624773784)) (node (lf 16040452263) (lf 7315693637) (lf 1144046258291195948) (lf 16040452263)))) (node (node (node (lf 286731) (lf 1482805) (lf 16175128745) (lf 103363622961166)) (node (lf 88520417992841) (lf 869299194305052832) (lf 137455329886418) (lf 122056528871456)) (node (lf 14832345243) (lf 22549364808) (lf 3440943) (lf 14832345243)) (node (lf 15503581351) (lf 12839492374438441861204) (lf 3252619) (lf 15503581351))) (node (node (lf 73733) (lf 12416622761) (lf 8255283307) (lf 130852219371546)) (node (lf 810733705035399300) (lf 1630279) (lf 16980599003) (lf 810733705035399300)) (node (lf 86441664369572614550798358) (lf 1745107) (lf 3195205) (lf 86441664369572614550798358)) (node (lf 128655344124076) (lf 12913153249393756520478) (lf 16107307075) (lf 128655344124076))) (node (node (lf 13355786375) (lf 35738222026781) (lf 1639378441399517228) (lf 108864268189756)) (node (lf 1261038684137005064) (lf 110514274869385) (lf 1139544861982818492) (lf 1261038684137005064)) (node (lf 8191075032088930599054) (lf 14967038103) (lf 3490133) (lf 8191075032088930599054)) (node (lf 61026184060943) (lf 15101321437) (lf 1080958479038251036) (lf 61026184060943))) (node (node (lf 7379454313395251101828) (lf 12953575611) (lf 9372026984762366017710) (lf 1622086)) (node (lf 102815008792731) (lf 1794255) (lf 3244303) (lf 102815008792731)) (node (lf 1859747) (lf 6241869851) (lf 3424615) (lf 1859747)) (node (lf 131403384938639) (lf 16443613413) (lf 78074452492296) (lf 131403384938639)))) (node (node (node (lf 77978150488493595035746308) (lf 466967) (lf 16175112361) (lf 122055320911886)) (node (lf 87970662170760) (lf 1614019) (lf 16712114357) (lf 87970662170760)) (node (lf 14832607389) (lf 22549364808) (lf 3326257) (lf 14832607389)) (node (lf 3825606697) (lf 8265136760400524181660) (lf 3219847) (lf 3825606697))) (node (node (lf 13221568645) (lf 9150449853405299277976) (lf 16040960235) (lf 129753110380576)) (node (lf 954862087519223940) (lf 8486466157489772093634) (lf 9372081034554964132026) (lf 954862087519223940)) (node (lf 122606352326811) (lf 1810645) (lf 3227975) (lf 122606352326811)) (node (lf 4094042157) (lf 140202699579551) (lf 963877535526600768) (lf 4094042157))) (node (node (lf 13355901063) (lf 106115557187757) (lf 8855504637150434525356) (lf 130854501072956)) (node (lf 10805780617) (lf 1646789) (lf 140204578824415) (lf 10805780617)) (node (lf 8191210140077751713934) (lf 15101255833) (lf 3490135) (lf 8191210140077751713934)) (node (lf 11879702695) (lf 123709958095008) (lf 1080958479172468766) (lf 11879702695))) (node (node (lf 122891) (lf 17114325179) (lf 9372022478413690945710) (lf 1802332)) (node (lf 981886983952629915) (lf 1925339) (lf 3391763) (lf 981886983952629915)) (node (lf 6778429485) (lf 16846135515) (lf 3441003) (lf 6778429485)) (node (lf 1369121227842879528) (lf 1612349146651181094) (lf 103363220307976) (lf 1369121227842879528)))) (node (node (node (lf 1597573) (lf 1564823) (lf 1117024664420122824) (lf 87971265249306)) (node (lf 1204243) (lf 1613893) (lf 206716307144760) (lf 1204243)) (node (lf 52229017165851) (lf 14430150867) (lf 3522871) (lf 52229017165851)) (node (lf 11342766217) (lf 9298167940976408625308) (lf 3539327) (lf 11342766217))) (node (node (lf 1543577607) (lf 105016045559963) (lf 16040943843) (lf 107763951239216)) (node (lf 5838725143) (lf 8486466157489704943750) (lf 139105067180221) (lf 5838725143)) (node (lf 122606352326799) (lf 134705007206597) (lf 3293515) (lf 122606352326799)) (node (lf 12685025453) (lf 9371954918371161129118) (lf 131952939237420) (lf 12685025453))) (node (node (lf 40133852209157) (lf 139100906021021) (lf 1957999) (lf 122058944790596)) (node (lf 1253513) (lf 876611) (lf 3195139) (lf 1253513)) (node (lf 10625756950164884652056) (lf 1117015867253227672) (lf 3342685) (lf 10625756950164884652056)) (node (lf 97318524477583) (lf 8634112179769926238370) (lf 1080966176693501996) (lf 97318524477583))) (node (node (lf 1215997189164187654) (lf 1581121) (lf 16175177905) (lf 130857722298476)) (node (lf 33537319477275) (lf 15906611405) (lf 3195163) (lf 33537319477275)) (node (lf 10773348927599102148612) (lf 14967070875) (lf 3309933) (lf 10773348927599102148612)) (node (lf 106114751783057) (lf 16040911015) (lf 122054918258696) (lf 106114751783057))))) (node (node (node (node (lf 155655) (lf 8855234388183685070992) (lf 16711999717) (lf 108860778528776)) (node (lf 927837190414786694) (lf 106115557171361) (lf 2056437) (lf 8781713106670514438158)) (node (lf 103914654638235) (lf 16040845519) (lf 3195173) (lf 103914654638235)) (node (lf 11745435815) (lf 53332555767837) (lf 3482023) (lf 11745435815))) (node (node (lf 1597587) (lf 3825541145) (lf 1925227) (lf 120956614574106)) (node (lf 1728659) (lf 8412634141899923931268) (lf 8523833403) (lf 1728659)) (node (lf 52228882915343) (lf 1531287651155091538) (lf 3506497) (lf 52228882915343)) (node (lf 12550774947) (lf 52232909938719) (lf 109960827043851) (lf 12550774947))) (node (node (lf 9597689991) (lf 16845856923) (lf 1941613) (lf 130853695766576)) (node (lf 18143619768329) (lf 4899512329) (lf 139104127525053) (lf 18143619768329)) (node (lf 122608365592731) (lf 14967038163) (lf 3293521) (lf 122608365592731)) (node (lf 1433647) (lf 53332690051105) (lf 131954818285640) (lf 1433647))) (node (node (lf 9740205152083657170948) (lf 8523358271) (lf 1648386740300103726) (lf 122059079008326)) (node (lf 85232590831888008332066826) (lf 1794253) (lf 3326217) (lf 85232590831888008332066826)) (node (lf 8265006124671490523280) (lf 6376104027) (lf 3342687) (lf 8265006124671490523280)) (node (lf 12819226767) (lf 7852564549) (lf 8265096218100487585864) (lf 12819226767)))) (node (node (node (lf 286739) (lf 7852204085) (lf 16711999689) (lf 107761669537806)) (node (lf 97316511015049) (lf 869298094524989600) (lf 8121131093) (lf 108864805060676)) (node (lf 121508719730843) (lf 22549364808) (lf 3178801) (lf 121508719730843)) (node (lf 8486285992611741450374) (lf 12839366271999406669852) (lf 3449251) (lf 8486285992611741450374))) (node (node (lf 4630585349) (lf 16711622837) (lf 7449960547) (lf 1261594)) (node (lf 954848893111255172) (lf 12027664485213765386246) (lf 16980598971) (lf 954848893111255172)) (node (lf 88521357615255) (lf 121510330785989) (lf 3227973) (lf 88521357615255)) (node (lf 128655344107682) (lf 12913288357932669026334) (lf 16107724944) (lf 128655344107682))) (node (node (lf 10134610055) (lf 68723839311931) (lf 139104396091627) (lf 120958896275516)) (node (lf 10805780631) (lf 1646791) (lf 2089087) (lf 10805780631)) (node (lf 8191210140627843104918) (lf 14430036119) (lf 3408215) (lf 8191210140627843104918)) (node (lf 61026049777679) (lf 123710025212065) (lf 7822320292945868685340) (lf 61026049777679))) (node (node (lf 7379454317793297612932) (lf 12953575583) (lf 8855513644349823500462) (lf 122060555403356)) (node (lf 102815008776339) (lf 1925327) (lf 3260687) (lf 102815008776339)) (node (lf 6778331171) (lf 6376087579) (lf 3457383) (lf 6778331171)) (node (lf 131404458745999) (lf 15906676933) (lf 84671522357256) (lf 131404458745999)))) (node (node (node (lf 1106053) (lf 1396149973103722518) (lf 16711983273) (lf 129751902421006)) (node (lf 96766755192968) (lf 1630403) (lf 16980549813) (lf 96766755192968)) (node (lf 990895282853224602) (lf 5839167571) (lf 3359031) (lf 990895282853224602)) (node (lf 3288670217) (lf 9298167940976811344028) (lf 3416479) (lf 3288670217))) (node (node (lf 1613957) (lf 1531963) (lf 15906726115) (lf 130852622024736)) (node (lf 954862087519273092) (lf 7896134315035445444742) (lf 2072701) (lf 954862087519273092)) (node (lf 88521357582479) (lf 16443416773) (lf 3342663) (lf 88521357582479)) (node (lf 7315267629) (lf 9371954918371161194702) (lf 131951999713310) (lf 7315267629))) (node (node (lf 13356032135) (lf 103916399665309) (lf 9298240007368015970476) (lf 1540156)) (node (lf 12416458905) (lf 13490495625) (lf 140203773386943) (lf 12416458905)) (node (lf 1318945) (lf 15101239449) (lf 3539287) (lf 1318945)) (node (lf 12819243183) (lf 6913040483) (lf 1080973873006575656) (lf 12819243183))) (node (node (lf 221195) (lf 12819226783) (lf 16175194349) (lf 129757271130206)) (node (lf 981886983818403986) (lf 1053962173398220994) (lf 3375385) (lf 981886983818403986)) (node (lf 10773132750418941853700) (lf 14832853147) (lf 3178861) (lf 10773132750418941853700)) (node (lf 1369129474381430828) (lf 16040911075) (lf 107761266884616) (lf 1369129474381430828)))) (node (node (node (lf 1204359) (lf 104465954029718) (lf 1117024664420122792) (lf 96767358402586)) (node (lf 1812127763) (lf 11953868501719538221060) (lf 2040053) (lf 1812127763)) (node (lf 18144022421519) (lf 8043744303020015894674) (lf 3391803) (lf 18144022421519)) (node (lf 12416589993) (lf 1826911) (lf 107212585435160) (lf 12416589993))) (node (node (lf 4764803079) (lf 12685107355) (lf 16846282987) (lf 108863462883376)) (node (lf 10671546515) (lf 1646665) (lf 139105067049149) (lf 10671546515)) (node (lf 122608365609119) (lf 14832804037) (lf 3178833) (lf 122608365609119)) (node (lf 15906250925) (lf 9371954918370892693662) (lf 900818891184865332) (lf 15906250925))) (node (node (lf 40134926082057) (lf 139101174472885) (lf 61030076833839) (lf 129755526299716)) (node (lf 1515673) (lf 876635) (lf 3514795) (lf 1515673)) (node (lf 10625756967207516225564) (lf 1117010369560772760) (lf 3162463) (lf 10625756967207516225564)) (node (lf 105015240155279) (lf 1876069) (lf 1080969475228434476) (lf 105015240155279))) (node (node (lf 1215997190170861578) (lf 35738222010417) (lf 132507124990128) (lf 1933420)) (node (lf 51129505521691) (lf 129757137707204) (lf 3244315) (lf 51129505521691)) (node (lf 10773348927599370584068) (lf 16846119067) (lf 3342701) (lf 10773348927599370584068)) (node (lf 132503030849681) (lf 15503777959) (lf 129751499767816) (lf 132503030849681))))))
set_option maxRecDepth 524288 in
private def p13953 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b1e18586c68eb30cd4058443988721d5e21b848c8eab0ac40e383f308dd1d4e37d848d08720bda3a8c2e10ac11d3e0c880628e9b06fc22a4595886a0c0c23b85948e970d0415746b985621ae434d40b7841a02c605b801901611d2621d81bf03550a2e098808a841702442c981e10dfe04ec09b857d03360a2c105474785fa11443a2c4c10def12ec37d86f709191d0e1f982b08a970bf41f683e90df60e641ca84bb0a951d06093807a8b170c0c2c54735887606fc39a4733806a1cca0b0c08702c2022a2c8c3ed0b211cfe17182ef08a91cf621a847708a90cde1958337091903ae1b680ea8e770afc2c34739869e030a39bc27104911c8601a83390e411cd617d847d07de1152399c2cd009a01aa398c69900f51cbe00f806a8e5b09d423a42b587f60ad2395c17b0a1215ec2254499854e0a94195849907d61232354c3070d511ca603e872789e2144c0fa472586720a92391c1c700f91c8616b82a48e3f0d2c15a471d80761aaa38dc2db06c51c6623a83bb05670fcc1a082b28aeb0d9c2ba46e9838e022a2cec36d01d1148e291859c8da7113416f83908b1b04142c646c985aa0a8a362c36705c11aee1b384f485570be401b82aa8b2f0c0c2cac3fb08dd035e01d807a819f033c06b821e8b2702440f0830b0111163e18280530115163605280ae831f0ff40c74007800e01ea233c429039a119a2c5c3fb0311162602985248b030c1402980848aeb0a4c27a4569860215a22b7c30b0da515a61b8856e8abf00cc362406d808e01b22aac0330d750ae618082b8853f0a4414f42a185220a82159c293056503ae03b80ea81d301dc07442b185260ac2073c07701cd01fe03a807e80f701d403d42af85260aba294c30b0dd1149618186c88a4714a429144858b1e121210bc58f042d142e292850a89e7149427942e18b2a0b8200ac5950029141e2ca85068a9b15a42aa453d8ad2153229dc5970b1102862cb80a08a3f165c28f45358b1a14d227ac59309e914e62c985808a37164c2af44858b161212219c57508650b8629d82e08a3314f417044f58a720b8210bc51b042d137628c8216814313d4050401589ba005234dc0750d351b0e14a86c2857b0a5c15e42b5852e0ad218fc299063d0a9614a82a485770a5c15d42b7852e0ada1eec29b07b90a8e14a82a285530a5415442a7852a0a9a34ec3030d391bfe18586fe8b07024402983050d45158e2c18562834f00940d380f6867f0f4c19f471786060bda37dc3750df51ac614b82c90d610cfe17c833e8e2b0c042b7458583ba087a2b2c5650b091c4e1f583f109190aae14a833105551c460f0846e8e1f0a5416a86b08d9f0c2c367407381260b6c039470d895e06ba286c0490a191c2e198835a8a1b012c10f41d3842e146c2c7850d03a51c261838371079e0ee2273c52509cd1c1e14a86b0890f04242434705858a0c42039c0e1034201c6038801700e51c0e22081db03551c0625c83908dff01440f680868dfb050410f46fb86e61232370c2db00d514760d1821e89fb085c294851c884b165427e440388861b821edc42508460f6c20146f98c62188407f864e8def0a6417b44b18962136a37ac1e7043d1bce023803300d11876139824881fb187407e81030c4d1bc60f5819e8c3b18cc080861c8ddf083405946ed888a12322b6c58f0ad91b9e22081ac8a2b149428a45898b121212369c1eb08821b9a2bcc29505b21ac2288c5590a81019e0a286d280cb15e42ca85408003019c000806489cb13942c685108aa3163c2a846eb888a110c24646e983d61b72282c5250a0910f621f843d09191b9e0d8802101151b9614a803505ae0a9a371c37d01e91b860b681b08dbf0a6c24645598b2a156236ec44108e11b6e044808b0db3011c04d46d7808e023404246d5888206c2369c0a506fa03ca368c5130a8d1b3e0f080868d9b08fc07a46cb809a0b340c446c987f60b2c0c446c783d6021a289c5650a251b1635d819d043d1aee0d180db00dd1ac601b82f90d751a4e17e86b08afb04dc09d821e8307060c349431587960c521dfc5650af90eee1df82ed077512ce17782f5077109d613a84b2899312bc26446c3806a0b5c15444e9866a0e6a10dc4e90b2613820aac21b04320552360c52d0a811afe2c684e48d7b16542bc452d8b2a14b235dc33105491ae629a858d09d91ade06e806a8b230fa4246458781c201aa2b7c34b0771154e07081648a970ca4246427984f211ba10ec5970a95054626f8590829b053410e81508a2f154c2c3856e896712cc26d44f78196085c28b84f689f7038403744df89be13ea266c0dd00dd132e2fb82c10bf1059e1e980d90226059a243c37701e50a3e266848709950a36147821905190cfe19f83948a5f029407942b986960ada118c58d0a5d062614b82b880db0214043806d00d6030413b823103111ad60ed846e8ab7160c2ad46b385220f9401882a08d6310ec17b46af886a0bda11ec23d026603c2356c0450d57073403e46a986fa0bda353c031032e0b0c352c03f00c501f603a807c8d47076404346a18042006c0d0806c8b330d14242854f0b2e1622298c5930a61145e2cc85168d3f0d9c1d7469d805200841fd82b88d37011403e46998b2613a2284c58d0a111a5e18b83448313062410f469584ea12cc124419f8616022a0cdc19f0336087a349c3d707e9) (ReplayFast.packedGroup 6 0x20c6184808a902b102410247eb8a7214fa2bac5750a7d1b0615086c10aa1126625b845284530b5424c415382a605320a8c22902a10d56168835481b700cc06d479d838220c23b5c4430fd51c9601b87248433096410c437986f21daa3cac0370f39097e12f88148ec3110c3b0477185de115a35bc23d0621157e17e86b6847b1b041504213821a1dc2099c04d106904be18082970f29039e09980e6820b10a423240ad809a0b4426680dd00660294082849b015a1554109823d0abe0d3c09780c28abf01342af46e180661b8215cc297057120e60ed87fe906f00cc06a858c84f309e423543cf879e0e5241ac2d109991fb601f87ec90670b1410a479b836e1e6a3ccc3710f3108f6083823c906310ec11d81ac8b0f00cc2c3482f8ef201ba264c047011a161a09dc13b0a39125e24b84c8905b0b04359482b858e20a63ef86b2904f0b1c18785410a5a1aca3cbc43b0f2d20961a582cf0569208e02987a2904300ec3b9481f86ce0e4236fc2990dbd2076016881b832e201a40cc05301991fe6220847b0d691b261f7833905f61b2219fc37702120cfa2adc38f0ab61fe240bc43b03551e7e01a82cd05491c8e17c879e82fb05f418a452387920c3a268c0a501f1129e1a5835a88e71c8c0d5426984d2129c11c852309a111b623982ef08d91be605280f081fb03f437c481584561d7e24b8212808715243af40418082010c10b46b7898e115a279c0330d6d088e279856680d30384034406b83ea088c0fb406980d6106c034445b86ee116a366c4c50919039e1bb810f0d99027e04f80b901cd12b608584ac8ffb06d43fe47278e3a0734393472d8e5a1b52409c3cb0625201e01f82c5100e1c1238fc19710111446180871e876f0d2c1db43c186960df400f83c089bb14441c8430d89ba0c32408c041023e01ea407c0dd00e120360d4880b804a03da404c03b0622201e05080628b1703e401281a8815302a409780f288d3014c2c540678216019a1ddc13d0696022c15e83bb038e0fcc2678468900b0f141894803806a0aa2400c1230e611ffe11f81ac8b3710d417e87c509620bda269c59b09a51d5602286990a621d5403e47fd850207ea3f1c36d01fe039a380c103078e0d9c38047d580ca112a3bbc02f058e0a7a227c5310d320114157807b06821f521cdc2fd05ea113c1cd4215807e0ac2066c29705920ae2064c0cd042a03220a9c02501521f8c0a9449580aa1dda117c495045e084a1dbc37106020eda38dc0e10e351fee3df8060864f03741b14317862e0c9a3fcc545061d1c5e14b8716843700ec06b821b0fd91fde0298305056d0ad618182b48feb0b2415147f3858e0c3a100c20105191fc609380d68fdf0454058473180761cc403147ed858e00bc03047eb87d60fdc3b047e98a7e0c4a3f3c3e90df51f960b686fa8fc709dc13986d48fc30ccc37d47df8d820c423eec02d0fb700ec03147d98a1a01ba3ebc42909e91f5608c83b8873b01141584397872e0b9c1ce42af808a0aba036c035059a01b23e9c2c10629036e06d821101591f4601f82ae8f9f1b0414f44ad814a116e11f80f688a7114c174845a895712ac25682f68f9b00dc3c3c2c90f0d0b4e169804d0b151276160830e84db0a5417c82f6849309b4124448f80a60c140434355809a0adc1aa806a82a3123c06581510939086624b84af04920864109428384ce0a0a3e5c0ed0c391f26188854900f91f1e25484da8f8b0dc418382f68aa30f1418644d98f721c12241c56d0aa20fd42418344896712cc1db827b09b10da601f836706d1082e23d820a8f8704241bb83948f830ca419984388f7f028418747318e6213823dec36d071d1d5e22d845509561d5a3ddc3ef05551bbe398853e8a9313cc2a444dd89ea14fa0bec53f0d32035a050c4e70a91005600a80a109b90276283801502fa027437747b98a6a150a3dbc36d05c1164e09e85928efb1df41a2450f83ea01fc34c850e8f6b007c03747b3886a11c2040c2ed010214ba3d8c0df015d1d463a883ac8dc3037437047af836e10a43cd8519877e14623d6c37b05ed1eae022807a87af0d3c15b436986d60da401782c3055e018405d829f05420abc158832507ae16623d4c2db00e11c9616a87248f3b0ce43ce47a7839a01fa036c305009a062403682b68f4b013414b82d10571039607286f48f470b3c2c547a180a61e1614b82cf05710f0607c878507811576279855c89e31594278479f86621e7616482a489ff14d427f479b87ca1e323ccc3cd07251e5e17e84548a3b067428e477981ca1de23cac3710d2516160428585010d07b60f681ef043d1bd60f186f48f2705240a5821e8b0b09dc2c24791878e1e3e1b383ac8e971d2c1af478d8852112a3c5c36f01cd1d0e1ef874308411bf60278051043d153e0a186fc843b0c5c1a28327043a153a3c4c2fb0e411e1e17d87248aaf13f42ab83450d2e0da41c74785848a091c26c478388e2101423a478181be1dfe069821e8efb13f42ab477b87de0a8a266c03309991de6068821e8eef015c10f4775823201ea3b9c12300f51dc6052876f80660cd406e80ae8edb10ec0df847d08a91dae1a3831e8ed300ec030476788821aa2138c1ab035e061c13881f08ecb0fec2104763839a1d7a3b0c16d07b91d7e093807e893702b424d80ae8ebb12bc30e475b811a0c2c37f857d0dad)) (q (ReplayFast.packedGroup 6 0x1a440298305059606241f9853d08520c4c2a085470d7a15940828463038e133c2c780c107fe0fe401b84290f2a0ce41b4834905ce0ba41ef83f1080a1024224878d091a12dc0d984b5040a02fc139822b029e03b405a42438486023c3014005800a002c3eb42439056198a07bc0a5048603da0aec15d0f1e146c2814453843218e2221c171100d0d1e1ef8368828b05142f74219811e0864301425787da1f9a10cc219068e110c16283110a861afc01b803f0e4a0ce4174802d03b206f4430861d00c206b401280c504ae02ca221c2c5062214fc29887d10682150c35f803f006e0ce416a802d00c203141af822f016202cc052811686d300dc19c82d505510d1e38782198cc6114c1a382c3038600bc4228849108611f4012801b0fbe08621a3c02f058600fc2218347062a150429f85430a5a14c435f8777054220cc031832103b206f440f88290c5605c40b9807706d2109c22f81ad0c3a095c2ec44438526045425981d9107a0cd4315861d084e0ba422184c507860f343f985090ced18760de8861035a009400d816b047602d405782110efd114e16187df0eae00bc161877705420c841ef81d9108a21240df847d10aa0094010801b02d6114c04584af0f96203430e47578cfe12ce1618828868f20a433842ef85de0f341a384b2883f00fc16085410a7e150c29685310d7e0a84419806307be0fcc0c8841e88430b5421041a9847e1ffc0d482e9088a006c11443798f320de425f432b85f60fbc23e825d06561d5a12ec2fb05aa1dea10cc2a104320f7c12e845284330a8414f83df0642114c10c80b4901b1ec42a7410f86ee043c40644c9806a0b5c2644845837e2112431c2d709e5081e0df820680cb01943c6484983b21d223b7c3cb10911b3608a876e897f12fc366469187961a42430c1bd03551f8e08884c7090d098613080b2800f046c00387e2901b08fc40647378e1a1cda42fc1c3045d217616784a68eaf070c22984c30ead0f3e1b88113079d129e1e884a690b70f7c0694859807203ba42bc4c705fa116242ac47d0e7d0d76263835c907f048c3d5480f85b6203a047c08f0db514be085852e906b068409941458612051404246b588821ad222dc10f08b5202e11f87ff03520bd440546dd83b61b7240fc4ad05ea1ffa3f0c1d90b1d1f3e26b80a70fc1181e16082c70c0d1c5604881d9106904d609a87148577013415d43b9827e0ee212cc259035d1d861fc87608ecb044c243475f81b2044c19a875f090d1bb616785c68dc70b3c3b246d7826a041c11f86e28baf1f3c188454586060fec3fc453d80a60ada201c1b108061bb227cc3c7103d0e5e08a8396899710fc26d40f5821203d2243c3d3066a0e5a230c0d907a6044c1cb816504be02c2065c0d9066a032a208c54f0b1d08ae115821e8817084405842df8a8a154211ac34102321e3a038c211046900f616f803d058e0afc205830500a60adc1a78603011a038436b813b00e1102e14e82bf0b0e132a1ddc4870c4907e60f5846e807b00f441486448197044c057403d90aa0b7c20588290ce2104401781570522065c1dd8677078a0d9c2a885410a8e14fc2a1852d0a26146c35f877705421a9c031800109220c8c1f08669000a00f4167830510461b1415b867d08620d0429d83ab09f21184065822503f10eee0cb802f061204f41e8808b03d619f418888070a8e19a42b283ba8817215416f882908150c5e05d821c83070c5c29e81828817102c208c053107e19a2205c3d3062215042a1852d0d7e1ddc19081970d4e000433480c5059e0c140c483630822102c2eb485590aa20a42ff44878262121a42ac2df10a7023436d475f8ebe02c21b4c2910a620da427a485188520b822ccc325064616623f5c54d06890cb616787ea814f0cb4053484f832e018a426c5430e09212e1a3848c907f065c0178806814f029c1bc4529861607ac294883f0115211e37a81aa8da712e4214844c837306e425c810382061b4a29ec53d0ae120be26784748fd711fc2e346d186221b440fa40d18066034405180ae85bf0b7c33f47e1887a11c207bc10b01ed0b7e16f88288fab0b6c41740ef85b6133205fc0bf01dd1ebe060814e871f0db407f838e831f05ac0c7475185221eba3a6c07706da204c3eb853e85bf0b0416f866c8db7011c370450988d214fa1d6c11d02f70dbc1d6400d8a1200340bd40f586ee03d2268c367078e1d42234c077108d11961be84d085bf0c1415f805303120fcc23482c705be014c04d86010bfe17c424784290f0a071c23285fc85bf0afc324867f00a61e1433d82df0f360efc2a3883b0c710b7e1828053056e0d0423486790c6e0f241a7883b0a8214fc35e851b07ca06dc22582df075a046436d85550de91bce35e879a81df09cc077814e8b0b1f5441d446588ca1fac41d44c58b0a0e5426286fa8b0b0e643f0839687670b9c17a8456873702440298581026e16121aec2fd08a60e6c22c414981aa1bca069c43b0e99030e1d983b506b9013e0278149069a028c06980c290930f14346455f8386157a3a9c2fd0ea51dc61718770847b08f4291484786de13d2074c36f023a03a2422c43b03b206b2421c43b03b21ffa348c3c90d2121061608310907f046426783ae907b0ddc2564587808e02342c34737835e1cdc0d5483b87920c4a078c02501e120d6184813d0111) (ReplayFast.packedGroup 6 0x1b3200ec01d004e037408580f709361b7a011c0c10cea0a5c33680930c7202ec011801d004e031c3e982610a86031406e86bf0fda180a063c3210176030433a82970cda024c31c802307961f4c19d85410dbe156407b862f09b61ef2060c023022a008c14d8299097e0bc417284e880470a5c33680230116106c324802901760b04420861b0a7e090434c869b038e1d24416867e8117024c31c402381260bcc14a802305d60a5c33186390cda0b04222808f0432180c340802f0d9e0784100820301161c4423883f3018220cc29985370a6a14b427385430eee0a843f6849d062a148c24880c702b608742da4445852a198c14b866d0582024c31c86570c920a3414085a50b660b6c04d441b8cae024c0f98281051a02642d243ed8efe204a0fbc2db0b65027e22a84570e1a1642049c0bb013e0a5c1f681f70c360234301802f012619b440d864887db0b0433641f780f2024c05d809f05e60b94175829703ee19b404b8681048200c441482a1053e19fc1ef832108ee1d5423184510a7e12a424e86df0786124c38d41f78126192405d853902a307dc35640938176027c17282970126024430386030c36090401782a107be1acc3b6867e81b31afc42640bb852a198a04fc2950cc614ac2bf861b0062027c120829e813f106c32485a108fa0364190809f017619d206cc2f305ca070c22240bb85e60bc4172829b05d61d1c1f686f709e9027e190841b0c9214ac00e82970cda055c01380d90b1a01cc05980af0c5e180c11780fb06da16c42cf81510176027c27f87d08b4314ac2bf867f052e19b430d882d04830a5c33682f105d61abc120867a8aff106c324802305d61a8a20dc41b00461b843014539852e19b220dc52b0b52065c20d85a08a570a5414b852b0c0e1a3c16286048837106c2d7452b803a008c39d451585f20cc43fa44f587a60e4a18fc02f058e1b0215bc01700320d2418f82ed056d136e33a862f01fe18e2269c0b304c208ba0f4c1e9088206c40d5823b0389130e16582b4897b147416d87d8894b1bf4045446b804a1b52233c0310bad06360c6821e88cb10d423b846a86b70d8c1ad849f1095063e0c787d4869b0d3428e40438086201216fc3c506ce078418582df075e0464045803905621ee42a842df8ac60b7a09dc44f02f104de2328137027510f60e0881686eb1a6421484f500161aaa151c2f906e60dd438982a3067a0bb417a86fb07f20f740108188865f1bec197843d04d9098613080ae889f0dcc176822a888b115c25e84c30dbd078e0b581e3102d10fe1628314880306dc31d43a9836e0d460cb872680db0234036404180620102120c2c10a5608c42278543078612720b6c1ab035a05b4120833684cf1c1c0a7405780ae10040c441f78a9221020e9c8090f920c443978193033214fc34c807b04d602e40e9407f886a11e42af406b80ea13d2020c2c7101100162bb85390afe145434c81cd08ce1aac03f81f700d6099c00283a90082129426940c1876a09ec06084db09160d4218ec525002e0b2c15a82e9087e0a94153831d0e250e2e163872e84530ba42228228870f10d43a94385870e0e121c4c67107ca196a1c3c38907160e1c2f543898bd20e242f345cf8136140c04c44af836e19c21dec2e305ce0ef2137c26f029d0e162e785d3070a1742124c4af0491119607087a888c70114232411b8236118c03d46e782461e9a1b0c0c506c11abe29582310d3214c42a187ab055e0e8c187435d83b61b9a193c11506b9060619c832682f30c2c35740038302000c0bc43b98efe0c521bdc34b060203641e880a7059e1e1442e851106c20cec1fc84a1091a12541bd83b88fd31eac2a4849c879f0cd41e747d78fae1fa2406c1c7020904d61e8837d0269201e1ef806580ca0c4a243c03f090d1d6619987988297052c3ac47fb8362009407c47e78ef20f6c25087d88f5b0a543d682288a330ba428c41ef83de067a3efc22d043d100e12384028ee7148c2a487728d4b1dcc2a4883a88c300b40cb86a480df00d4166804d00dd08660ab821883cb0cd4230418f83ca063a0a4c08d029109de22082768e330c1c38c44a78592036419c84a68fbb118c35647cb806e036419c858c89e70b4427946ef824620ec2a487a68d7300ec37787f288cb11c423581c707e61ae2122c3df03221b8a0a3c147048a11923bfc5410efe14fa1f4c02d109d08ae1f4822a8e3f0b1c017871e8f0f065c3ee472f862202843b44519887e08a2258c525002e1e1a243c2c50ff50e5621485190f190dfe2358279096109de0de883884bf12e432b41f180321cba0b3c27703e104361bb810d072903de1bf80f68227059c089861d04be121a111c22307551f1601e80968eff109434c80068ef7033400b872283730f2c40985410ab21af40dc4759808e20c23a9c77108e110de21b83dc846708cc24a471d83d61652383c08704ee02121cdc3050735136626c88328db3014c18281888c3b044c06c875888470b3c1fd84228bb3065c368453d858e0c442a4871c8a1310d417e87c48a07023c01e442187de1082044c30b033e1b64044441f805e107a262c2fb07de1142259c2c1105112b608d80d708c71a6429f8812805700dc015444983c20c2c21a847908dd090e1ea835a84570fb43a940b5816a114c33640bf8e4a0b9c25640b580a61e1412182cb0e0e))) (q (q (ReplayFast.packedGroup 6 0x121c29882d5018a1f441a0833904860d7c250814a81130f2c0f981b90626026c0ff8541084a028422081eb0d8e02240108119036208dc11f85ef01fe16720cfc19f03ae02ec2fb41d786160a0421f41bb8176188a033c1bb00ce114c340406787960a4c0eb85f30c8e0b1421f802d0e9a150429f84870c3e1af429880c505aa03f43e8833900ce0d0412141d7879606dc05081870c0106ee0cf8453017619820cfc03d03ad063e02382e4830f0d1c0324179818619fa0a0c6f1028605040c741178ef21f5420b811682e706ec081c4b90796204c2a085590d7a040a05dc3e5017505c608c856e82b320fc2ae8700824310fc29f86990d3614c44198185058a1f442a186bf0a8215640be811f024201143b983cb005a1f6c3b4819902b2155a0adc1bb0da503f60c386d30c75030e07e82c30185037e00c87b4818703f433a86390186037c0bc843508fa0b1401f843f0a7e150c29886bf10660fcc016844900c60644210860f0ee608ba06fc17908fa0b1401f843f0a7e150c34c85310d7e20cc1f9802d00c60644210866108a60254307869b038e081a061c6390cea1f4c2a0852d0a7e0b0407e847d079602ec018829f06420c5c21a815b018617b402287730eaa0c1c2fe40c3858211f40f0830b08921ecc1f983fd099e057416f80390bfa067c13080c301be1e4a0adc0310a861afc160847d007e056c159806306b2103c0b8817308920b5a18bc6390fa6150429682c100620a7c05d83e10a7e14c434c8293062e180422985ed00ea01143b9869b10220e74157859908be0dac17043178c721f4c16080310176150c35f847d079600fc0ad82b300c60d640b881730d02114c16bc0950b76217c2e042b38a861afc01f802f0e9e0aca05dc2c101761f4a159c5410a7e14b42988743054102ee2a0852d01750a6e01782c10a8214fc2a1852d0a621afc3bb82a10fa21fb41f38316845f1d54183865c83ff17d4050863a83af08bc31e414587ee10da07ec0fd028a18e40ff81d6845707ac0d541d788ee026c11581d70d9208be05085f68457196c2fd82d5058a171a050c43f014208620a2c0fd028a07fe3c48662828b03f431c86751026026c33a814503af1b2431e4145828a0b140bcc6c90bed05162a186bf0a8215641e582190bee180416a82fb07de09743ee85c5054e0c842f683d5002e0e3c0a2414b809e05e20a3c5430d7e1a9c30140fd806218e40eb867505821f4c2a0852d053e0374190853f0a620b6c07e8099101e1b842e3803908321d2a07ec1d705b618e433a87d30a820b0429682a1053e0374019832107be156402380ef01fa029405980af021608bc1b183d5028e045a07ec43b008e03bc16d80dd079603f40e081e70c5e0db408b80ff0722106424c411785b60d8c1af834d07a903f60238555022e03f406885d10dea14740a583d483e30f542e241d783ae180c31c87d30a861afc353864883db01dc3db41d79082150c35f86410d4e17ea00fc03508f60b640d085190e420ce406e84cd05360b8c00f84d30d6a0acc1af41d588061c4a025c1a103fe07540eb87e6809300d416a872506720da406e8863101e0b8c17481f10092012c20a8409016609e43ef417983da05e20fcc2d7008e0c2c3908369099a0ba420a840903f1001e003822a8677001c2cd42f7800e1d9a179c00709550bc600386a885df001c34942eb800e0bda172c191033a068c0fa854f0dd10b7629f880483cf08ec0f381ac82f31e4c044413b800e11dc21a82fd02f204ec227848907ee1f941ee42c388fa10ec0df829a8563001c284429b83420b6c2668021009606ac38181d707b612842864299886a0b0442086b70a7e0f7c39f8754814700940518846852f07343e44005800a1e6a0c7c51d031d004e00982dd0e550a5616080310d6d059e0938166851b0b5438542818a7e14c441983f30ff109963b7863284c7009439b421780ea00b401f82c50526150429f85430d3214c435f869b0f5620cc3e88063030a09ac05e8199042e13f4280857307ea0f6417086c506da04b2130c30b093e12843e78793094904ee003843506160bf409d874683a700ec01681d284b30b1c35b424f90b61ada120c3070db900ae00380a5005508c613187ee843b15243734219858a1182101c23f0361080616687f683ef08fc08380f181e206c20c3c1bb0801060621480050895059e1e287e882bb12743dc82b082b7107c1874115805e0e2a07bc38305c1031e32981b50c8903062518265049e08e205ac18702cd00a61b98028813f0b5c0c04093879a15a202bc30300ad022e1e3815c8053122c177402782ae02d2011c29310a100761318258800f0a54331801d00460bcc1728029053219fc04f8539000e180c161802f003a19fc049802308fa026c2d184430d6d007614a866307ca0a543318539000e180c161802f054208c42a182950cc614e4003860305860c42003c2970cda024c14a80070cae022c33182c1003a023c324828d050207da00ec2950cc6022c01182f30052186c02280270cea00743e940278c360a5433182c1011601143b9867b000e008c17982e50052084c19a87370f31007629f869908e5001e04986390126008c17982e5052a198c16080270cea0f2c3e985410a7e00742ac84250a5a1a6431784db000e0db430d83910a0612dc22c83df017700c41504027804e) (ReplayFast.packedGroup 6 0x25c08940038c9219d40798003015503ae28e80de8157198c04fc7890cfd000e156801f01e6000c15f80ab088203ac331867b078600d43b580e1060e1eb40a384d5077a04e409f84bd0942027a075c045062614fc34c853100fa1eac0e381190cc619ec220876b01c20f4438c84d5028d02ae402853f0d321eac08c804500fa071c3a0829300ea150436284270ab20f141b382bf0cc618bc3b580ab01f6041c12f8390815703c41238337006a0a9440182e701561c4a001c3110a7e1a643d58531055e02f41ce81190a8e144c2a08425008a1f240e581c9055a007c0ab80f308ba0a4c0db800307860f1408d81ed085610b41fa856b0ae215cc28f854d068a0c6c27e819503f609f413f823901d603ec2a940038cc60c4429f86990f5614c415780bd073a15042ac80450f920724156801f02ae117414982d90006046c1b681ed08560fd42b8854d0d2e156c1c6867b01f612dc1e883390709000e188853f0d321eac29882af017a0e742a08507008a1f240e581c900ea11740448343085610b41fa856b0ae606dc29d84fd041e0f8c0ca8002823f0b1402282930f0e00b40cb821709c6138439885510d3214c4096807d042a1f4409281ed03920f6408f83f509021fac2b84147866e0d6a079c603103a1922055c0ab01e505061b383c509ba2012096c6990a62046a090c3cb0c71047e34c85310d360e740e483d907ea15b4219411b8f561a6c1ce82af04d6061405e812d0906140207cc3cf03ca02ee0aa875e8143076c1ae869508d9023e3ad81a3029102262ba855080971afc10c40498cfa02843004023805e08f200fc639003e008c02584b30091019e24e85410a5a20b2024c049079219ec158867e809311741c080bb0092019c30d813b0a05019e2ff813b0bd9008e00f80230966012e38786628047008c00f804b0e1e197a025c01f0046012a014c25705dd008e011801f0cfe1a0414a83df02a20bf43b68648804700a431c801f0046022433e86170cbe19dc2298579079219142ff82c500cd022600f804b866a012a033c03f00cd012e12e86628053186c0148639003e008c044804b011e1922025c01f070218e407c84530c8617cc1e4804a8113007c07e8047052a0f7c1608467064221042a385130111045e21d81c110ad022631c808901de06443fe865681fb051c42040f98c0219e41e4804881431e24330408983820c9a011c0a10046185c3dd860e80470c2404485790046197a044c309004619f42ff865f08a60b1401f82f906620b541558645054a0fac044801906f2194a050c61b0612008c014c0a10cf9008e1b882fd05d60bf401480228187201c37240bb858201143b980310fd212740ae811f0a8214fc29686990a620a7c150869b055e0f840c286970a2e0fd2050c453007902261f484e5032e1ff2040c7c10725019e3df83e8809712742a186bf04321922024c02d007e0b140ae849d0a8214fc2a1829b0a5a14c435f823d0eee1f4403183e7030500a62608758804700a421c401f8c72019c33a80c302f2008c09080bb008a046c024804b010218e405d82770112076c09080a101f220fc2768535003d03e631c827702e61942050c045023617f40ac81408113192c0ac865c8103110417882ff03b602840b981408097011408d86230bde02843528628809318e4061806702f219d40118121017601140258639008a02ec04080790132048404480490d4a17f2044c639008a02ec0408079013204841be8049079617cc0dc83130bea14fc11f86990111020617f82f70d4a1972025c079013218e408d8623009217ba011c0670c7205e433a80f9004618e4090804502360f2c16a804b01fa1a9418985fd0c52150401a82290d7a02040ad865081fb0b54022811b0c0218b433c8035045205640408654809718e4090804502360f2c07e83130a8214fc35e869902b61a6c0e38141009600d43108229037a21840d6816d004205ac11d81170d8505062f785f5037a06a207ec2d50c7218043168035045202040b986548047048440985410a7e1a643d5869b0232071c02286a50236008c0a0867880471af4022811b00ea1f74011861f0be603f41b28035047e08a43fd41418c0218b4323803506fa06e41148655047e1fea07cc0bb008a046c1e581bb0cc21f7435283130c7a19742a0853f06fa1af434c815b0f561a6c3258119038e029e0de823f0b15012e0d082d5006a203c1b484cd014e012c1f8802103a902fe259865b095e0d1c0c040a183b61dac01a851908f60b6412084d5066e1b0c183846f0f060ff420384d70ef20d7c1d8836281131eac34d8119038e11ac07c406780ce186a00fc1a110b2007a040c23f037a1ffc0d7804b0d41019e0338047011e022401a86390cea05e404080a1017e050432340bf811e0f2c18985410d7a02fc07e40a1811e18e4149861f0e9a07e4323408180ce011c04480350cea05e431c80a102820f2c18985470a2606e40db818701021952050c6390cea05e4033808903f20a4c317874d0d01022633a81790c72022405d860e8113030c03385030cc5020602386db01de042c040818e80cf18e433a83cb02f2019c04a85ed058a10fc05d802d0a7e183c243853105aa03143e8834106d20ce41af84130b8d019e31c867502f2030c033819f011202840eb860281430f2c04d85f30dfe0b1421f802d0a7e)) (q (ReplayFast.packedGroup 6 0x20ec16485c90a7e0f5434c87230662145441082b70c36034c1f8810c80370f24132400d8cf6180c0db80030cda0b2403586750e460cfc198851507a6005c00d862f07be0dbc00686810606015c0f48189019e101c1b1406b8c06065c0db80030cda0f141b388050a8e14fc289851b03ea071c09280970c3616b42d5811b00d61a042138596824b1fdc11a858e823f0d5c1aa82e30f3d00360cb802d0026003208dc4290b5a1aea006c78d072a00342bd40658366019208bc65d007a1852002c1b70009043e0e68104821b0c14375826c81fb00bc12c408185fa131c0e1855f0766020207dc0990b9103e600185f881ef04dc2c04029837e00a2079c2ed06fd008e163802280ab015439c40f1866a0e5a06fc2fd0e89036603a837481a70b2c151407f87aa01fc2e240d1809a0b4427d40c7878a19ea05ec49507ae087a043c14303dd01fe348826480c309ec3e3404f80a6123c145809a802b021c0018015018e17e200fc3d3003d005600a8003005a031c09d861100fe018431f81970f0e138434c82b10cce1fc44008625009e18e203fc2c70f761962030c0030c220ac4333807f00761dcc31c80bd00c1031e00a8303086a11dc1fd846504f20cea05fc3e900721e8a047c3b5057900560318087002a17ec016808f0c2600ec2ca84770962071c32d807d058e13ac276852d0d7e0a8412287da814304442054015802a023e38e8062802b018c1818435017e031c00a847709620fec0508279011e209430a408f87f60c7c1ef87a3059e1b8c119841c802b00ec00a84b10b2a11dc0e380a100fa0b1c27686bf104a0fa432140158962005423b80a0802b023c00a40c7810e018c18185ed0b2a0fec0e38465099e20943d182cf0bfa00e415a83c506ce01f41a08222817f1514031409f8f46015404f40a18c1e0284412865c814300ec1818435078a0d9c2cb83fb038e119403e84cf09de1a642b1853f075615441a082bf0569027e24a819b0942108a047c127078a1ae200ac2c7052200b401d8075078a154435c85410a8604a4095852d0d7e1ddc15087db064606640c9816f00290216133808481130134279408785a6018a041c50b0acd018e001866c80c311e40ed81bf01420d7434a86dd070e21541248814809f0ddc17e83d302121f0c2a5839906520ccc39e84bb091a069c0a2403f808e03bc027851c803f0bf419a810d01f1000e00f809f0005007e0018087010601d41cf802d007e0b1414980d900c2018c0cc81930e0a13642a0853f0d3214c434d87ab0fa2074422f80b905c20c643be4003810e000c156801f0e2a186a043c0870cf6020c0018089011d02f623e83d305fa04242a580d2813f020c001808f83e60b140e9408980ea0b1414984d90e0a14fc34c85310d361eac3e8845f07460e9c186408781060ab400f8003010e186c0228756810f000c04387350cc5021e33f8083058a000c156801f010e022430d80910b8e0b541058660811311ec340408781060ab400f8003010e0b1430d80910cf610a4331867505aa169c0444087855a007c041803f005a0b1418885430d7e0184062853f0a621f441a083d3051a198a022c47d037e0112041c2ad003e000c0398602808b0244422884903b20084104808701060a243b881310eb900a601487968063024408940038c9200c407e80028063000c04781b50366011416080310bae03c4156801f10a6034434084770531023e0228003108214fc29886990a8e144c2a08507058200c414a83e101e2023c34d87ab073a0abc0e381c9039602f41fa857309fa06540fd827f044205dc0b4843d0cad023e15680bf003d01160228003108214fc2988699058200c42eb8321052a0f840788829055a007c14e8389013e1a6c3d5839d055e07241fa80bd106e15c4315854d02ce1a5a022c003052a0f7c420853f01e20b0441482ad003e023c0d981b5008a0bf439e81170ca901160d985310d320b0433e80c7013e011434d87ab055e071c08c8341021e1c2431587410ced023e00188410a7e14c434c85470a260b0414a83e107be03c4414808f0d361eac1ce82af0392072c1fa80bd0ae613f40ca81fb04fe19fc08b8656811f000c156801f058220a4047809e81a30c84306843b01c20b6c0198111015e034401280df0a3a08ec0d740f1903a180c00182ad003e054405fc8530c35027e01e8616811f0b6c024400380061922025c6bb05b9012610982fd0fc6161c07c40038cc61c3c3318003103a0ab400f84c90c05000e001808f009219cc33886130d5a1e24276804b0bf50126156801f02ae000c04f8049103a17b2024c04500920a5c16286028093047c024408f888e023c33980bf0c25023e30d81b7052601d4022868108521aac27586990d7a14fc22680f70625014601a82d905f20c2c15282a7067a0fac1974003855a007c001808f0e1e0ab400f800300a2023e307863d011e20742fb4051855a007c16a80f30c16190418580510c8a10d423b825d05f60fbc26282f3054e03ec19b4051899217cc22380f10c860f4402840f1858a0d9c1e285510a7e14c428d821507e603c207dc01b0289014609e84410de215bc0108051045607a40e28255019e096c0b240f3855a007c40e86030992186a078c44103d60c2c1cf8475099e09d40b883ae815704640f24003800602ac2bc86628157000c156801f00f2) (q (ReplayFast.packedGroup 6 0xd241f886ea805704bc30b400b801600ac38780ba8057002c35886748037006c337401188820042005c00b0c9100461e2836705ba1a6428d807d001f0eac0e3882e8017003c07c8663001e00442c4800a8023198c007800b0b0618043e685ff004e17c2005c00b013e1802005c5ed00220cac2ff8429001617f401585ef07da129c2f8402b802217b419585ff0852002c2fe845d005617c4409853f0d32033405380390ee900ae19585ff0852002c36b85fc801701d40258805001614fc35286990be21d0403e85ef038e01ba008c0110bea17c43e681730bfd004600887cb0bea17bc25c81010282129c2fe40118f9a17fa007c663015e01ec031808f0672028416486d9006e0aa420483df0fee0d3c40c800f004e0244015808504de004420282050ede0192007c33901420b243e687f706822064041800f0c69004620481dd03be07f40c684070f0201c2007c3cb006e0aa41ef86770c5601dc07f811d075a022c05a8561018a0c3c212805d00be016c3c5800f00220272041c79505ce020c29740a18736038c050408f8166009c16488190db202442c182c90fee0d241a78819088e0e0401b879506720b9c047802b806e0b2419c82a907be1e5417486d9060a014c01580a50286062c05e878109421ec41b180ed0786076403281ac81230fcc2c0858f0122071c08285650a8e201434640b38b0602ca05ac53f0a36030433b40b385921fdc1a4834f10320e0401b879506721f3417387e10106023e0a7827304f6023a041c119006e0b2419c82a907be1e5417487cd0fee0d241a086d91032014c01580a5028605a40c587810e2602cc123820d03b206b40d98677005a05fc04180c0811f0a9415482e90e260a3c25a407b80c601ec064808f0c1218343e681730c2d023e05a803b08ba032c31884ad10261a94310853f011e1942065c2c901960334288801700420fcc11486390206204c0d985470356159440640cb8ede0c4c2a086bd02b502d601d845d0e6a02d2064c07b00c6032c253865702b60efc2a380c881971cd433f407b80f6186c31c803b102614fc34c807d038e12b40de881f0c5d02d631a83ed10261a94315853f0cee023e34c8775014d01ee031861b094e19ec01d88050a7e1a6403d807d0232071c04780b481830f143c740af815e198a05ac67b0fe218ba057c68100c6027e181847b07f60c7413c809e815b1a1400a8682810b0c14029834f06960212055c119014f0c041e08784811f029c17a81f680df041c0de880a80d307842c780530616012623d83fb011e11b2019c1d90249009611f80a502161be406d854e803b04741e3807705220c84192832304860d042688791085e10c42b08567090a156421285050a4213e407480c102bd0036324800d05b6007402480e0803b00cc006844107a603c4366861d004a0072019c00d002a071422080330426032c1318764801b0034034806e811b20141b380d90a7d01be056808d002a003401982db00c603440ce840d05760d3c28e806f01aa044401980b50aa60d4c0578025015502d605a879c81c311fc00640ad80060384046801500661994309864f0ce602b406887a5039a189c0c8866f024e06d428740e1811a00540198063015a03443d281910192151c29f85130d3203840da86550c1a18843b1865081c304340fa40c9900a19ea05dc0030cc90236006806305a611fa034c047011a00cc03440ab8876070413840a9800a19e2037c287050a087a006c00d00061e94336406d85a619f2030c0030cd50036006806305a20124031800d002a19ec34080610cea192430d81cd008602b43174061811a03da006c00d0c910166185805307f6163c15e846d04f61eba006c06d0cfe00f430d867b001a0164301863900761a9202cc03d001a000c33d86390cda186c1e480e500dd0036006803d0c3500d60018610801b19ec01e800d006a1f140894035815206dc05d824b00b2038405580e70b7a172c2ea81630bbe08940ab87650192018426f80350bc9039e05d80e10eca0cd411840bb838a06dc1e985e101ce02ec2ea40e7800601d409383a10d121d44169868a815303cc07080e702120ddc054845b10520afc07540f3821207140db85cd0b7a03cc2ea81630bbe195c129824d04a2178c2ee84970bb503ce08c80f504ea17941d283d30bc1039610e83128187000c334406b80721b82006c67f00c601ac006806d007a030c1c48613095e06041698672818701b4035867b100a150435e879b00df0b4c340406b8cf6003417f806d0f8a01ac1c480fd0bf501b6006866280d716ac148804b084e0f141b387d70d020fec079871680a31e5417183690266102436540358a4e0a0a006c67f0cf6003403580350c720f2441d80030a7e1a6428d81b700a2026430885bd02461b9c0e285b70cd6092c0a68153047e116c2e1866504d21a7a028c639000606dc1e4806d05f20144061866a80db011c31c8003036e20ec29f851b079219941b38529030e19aa01ac00d006a1c8c33a806b001a19ec1c0806f013201b4399406f8cf60f1400682cd100a151c29f85130a3604940db8201069e071c0fa819101ca01ba036c099006a006c08f80fa80d719ec006806300d606dc01a83130a8e144c068819100da07d4169810d8d02073430d406b8af2015e1e28674801b19ec0068003013618e4301866d0792) (ReplayFast.packedGroup 6 0x1700020b6c003801903e60034001804d0f4a004400286d90fee0ffc1a0834f00160c4c29f851b0aaa19ec1d686f5082218ba002c001001a0052001c001003207cc0068009000e0b6c002800f017618e40908313000615042a386590c221564289804701de03740c8819d08761ff43268025038218940f380ff071e00fc00e8666800f000416d800f00c6013400983050db21fdc1fc8349000e10ec3a3840d01dd005604c86e08027186c002c0050026002c0ab8079001e0054000809901120182002c00b00321bbc009800302ae01e40008099000a022433340198026192200bc031001d0046008801a8027000441a8062801f004c00080170a06185c00080190f4a003a00cc0130185003e00780190026000433b86ef00d9003e000801903e6003a00cc0130c8a004c00088350185005e00980090cbd004e00280090002005c2818013001a000c00c86090c16045c308883b05a6150437986188033001400b8013000200342e780190c7201ac352401980060004321866705a602a2009c0130032000400b8503003e0f2400081a100ce04cc308401f800206840098019000221643524019800a000400188350ccd004e0098638802f0024331401380e60002002c00500c5004600087a50edd00260048062801f003431c400b800218e4039800c8013014400040058f4a000630180230e1e000c33680130046149401c82d506061a741fd80090002002c00f84470032003c00884af063a0012008c4c30682149401c830307f60042007c02305aa004c34e83030032130c1a083fb002e0004005801f0c260c741e28367100a06dc0cb85470a7e144c28d800f03e9006600980230a4a00e418183fb0012005c000800b003e185418e81b7000b065c0028728802f000c00980230b1219b2009c06300461ac400f8001001600240098017088e1a0400c80230002002c00f83c5036e061a00cc4af06a2184a00bc615075219e2009c003002e19ac00f84290012000400580030cce008c0db802d032e008433282f905aa0aac19883df054a16143c68013003218e42bb846907750086000800b003e06dc00180090cce008c1e28186802f008c01b801700ae005c00480c70cdd005e01182cb0db20fcc3fb8341060a0004005801f03e60c4c2a3853f0a26159428d8017004204140e3858f009e049408c817b0c4d008633981b7032e009a00bc67b0013018c3d0802305960004005801f002e002430d4017803e00040058063104a1e8401182cb057200e401080170ef6186433984a7045206dc0cb86370e5212b40dc81c70c5a080c32a401f803e030c36480010006007c32c402783ea071c092401f803e19fa011c0010cc5007e00087cd0cc500060008602800b071c3964001803e1c7c4158001003e07cc01e8003058e001405686870622150c35f80be80130ae4288803907e61aac278810e800b0024000802703e600f400240098012117400082c7003e14f40f98003013600f401140058bfe00142f640098002009c0f987c502260022011c32d0c210026000802703e61f1401e8009005217fc2fd85ed004602342fe40298002009c0f987c50012000c2fc8027000207cc01e87c5001217b40e685fb0bde010c1bd85fc8013000c0f9803d0a7a184416381f308ba0cb2000c603000619b401880010052007a000c30501fa0f7c00482fd000206cc21d84590ec2037a004c01f001207cc04b80fd005606cc1638015032e05d4167843b0b7216fc138822d02d60692004c2c7003e00cc01581b303e60024163802f0bae0c84088843b03ce078c06780b10422028c2be8055043d00ce00f802b036a195a015c02b00630054340402b803e0004014c53d0c35002604d87a10051000600082c7003e07cc00481c70bb1002604d848e80030b1c017801f0bae0c442a085070a861afc1908053060a065c1f480010da2002406281c702ee058405b4029859e01fa011c0030045009e00f8602804704d42fc401f8c92007c019802300c60c140144023803e00cc005802b0062000c01386690006008c3334027801600cc00f802b006219fc2a280270cf2008e1f28022806300c431c402b801600ac001882b0cd100ae3d0801f8c3600ac005801f00760b1c33d87730c71007e019803508fa0f4c040801e806b002c415867e8057016c0198041005600d2020c05b0066002c02080c308fa0bf401782c7049d010602583cd01261e141a582cf04f6046424a821b09420d82019c00b0066010402280491046000c00a802f058e199c36083e50cd1012600181e104161994029847b07f601642cb846d010e132a022c0450006005403486690b260484413404580060c2c0f0866500a601242c74041800600cc22e800b058e15140e98610806701040058675008a000c33682cf0f421dbc3f9853f0a3600cc33d40458082002c02d8675008a000c163866900ba18d41e583150a7e146c0298785059e00cc33b405d8006160c33440418d02018c02d800b058e010404a805d00be185a02ec00b0cea010404a82c700ba002c02d867500820254163805f058e18d41dc817d015618aa020c61b02ae00ec16383110082045429f82270d32035c03e826b0172073c27b405f88fa1bb202ec2cf0ede07c202dc82b001500a623e80288017002c331404b879a0eda01bc30501a609b416587f70a2a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13953 : (runProg 6 (evenMask 217) (s13953,get4 s13953 0) p13953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h38 h39 h56 h64 h70 h74 h85 h104 h108 h116 h128
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u82 := (R u18 Z883 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6097 u6 6) u64 64) u70 70) u128 128)
  have u89 := (R (R (R (R Z6098 u6 6) u64 64) u70 70) u128 128)
  have u59 := (R (R (R (R Z6099 u6 6) u64 64) u70 70) u128 128)
  have u123 := (R (R (R (R Z6100 u6 6) u64 64) u70 70) u128 128)
  have u40 := (R (R (R (R (R Z7015 u6 6) u64 64) u70 70) u104 104) u128 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s13953 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1241,Z2639,(R (R Z6729 u6 6) u70 70)⟩,⟨Z335,Z1620,(R u57 Z2924 57),(R (R (R (R Z7036 u6 6) u64 64) u70 70) u128 128)⟩,⟨Z681,(R u101 Z1995 101),Z3463,Z681⟩,⟨(R u18 Z909 18),Z2329,Z3818,(R u18 Z909 18)⟩⟩,⟨⟨(R u65 Z26 65),(R u27 Z1395 27),(R u116 Z2696 116),(R (R Z6921 u6 6) u70 70)⟩,⟨(R (R Z429 u10 10) u25 25),(R Z1735 u38 38),(R u116 (R u108 Z3098 108) 116),(R (R Z429 u10 10) u25 25)⟩,⟨Z732,Z2117,Z3593,Z732⟩,⟨(R u116 Z1034 116),Z2386,(R Z3988 u8 8),(R u116 Z1034 116)⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1482 85),(R u101 (R u85 Z2742 85) 101),(R (R Z6976 u6 6) u70 70)⟩,⟨(R u91 Z557 91),(R u40 Z1819 40),Z3201,(R u91 Z557 91)⟩,⟨Z761,Z2170,Z3690,Z761⟩,⟨(R u85 Z1130 85),Z2434,(R Z4831 u8 8),(R u85 Z1130 85)⟩⟩,⟨⟨(R Z163 u8 8),Z1543,Z2821,(R (R Z6999 u6 6) u70 70)⟩,⟨(R u108 Z609 108),(R (R (R u37 Z1888 37) u38 38) u39 39),Z3351,(R u108 Z609 108)⟩,⟨Z805,(R u108 Z2274 108),Z3752,Z805⟩,⟨Z1184,(R u18 Z2551 18),(R Z5490 u56 56),Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z1251,(R u116 Z2677 116),(R (R Z6886 u6 6) u70 70)⟩,⟨(R Z350 u69 69),Z1646,(R u121 Z2932 121),(R (R Z7369 u64 64) u128 128)⟩,⟨Z701,(R u101 Z1999 101),Z3491,Z701⟩,⟨(R u91 Z971 91),Z2345,Z3835,(R u91 Z971 91)⟩⟩,⟨⟨(R u65 Z33 65),(R u27 Z1404 27),(R u37 Z2703 37),(R (R Z6927 u6 6) u70 70)⟩,⟨(R u65 Z443 65),Z1762,(R u121 Z3132 121),(R u65 Z443 65)⟩,⟨Z742,(R u108 Z2144 108),Z3620,Z742⟩,⟨(R u85 (R Z1089 u69 69) 85),Z2398,(R Z4012 u8 8),(R u85 (R Z1089 u69 69) 85)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1496 u89 89),(R (R Z2774 u38 38) u56 56),(R (R (R (R Z6981 u6 6) u64 64) u70 70) u128 128)⟩,⟨(R (R Z587 u10 10) u44 44),(R u108 Z1846 108),(R Z3206 u128 128),(R (R Z587 u10 10) u44 44)⟩,⟨Z768,(R u108 Z2198 108),Z3696,Z768⟩,⟨Z1154,(R u40 Z2444 40),(R (R Z4885 u8 8) u56 56),Z1154⟩⟩,⟨⟨Z188,(R u27 Z1566 27),(R (R Z2831 u39 39) u56 56),(R (R Z7006 u6 6) u70 70)⟩,⟨Z642,(R u101 Z1892 101),Z3382,Z642⟩,⟨Z830,(R u37 Z2281 37),Z3763,Z830⟩,⟨(R u85 Z1189 85),(R u116 Z2568 116),Z5759,(R u85 Z1189 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u74 Z1345 74),(R u116 Z2682 116),(R (R Z6892 u6 6) u70 70)⟩,⟨Z387,(R u37 (R u1 Z1666 1) 37),(R u57 Z2954 57),(R (R Z7836 u64 64) u128 128)⟩,⟨(R u74 Z709 74),(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56),Z3547,(R u74 Z709 74)⟩,⟨Z989,(R Z2353 u38 38),Z3863,Z989⟩⟩,⟨⟨(R u18 (R u1 Z45 1) 18),(R u91 Z1428 91),(R u37 Z2714 37),(R (R Z6935 u6 6) u70 70)⟩,⟨(R u74 Z508 74),(R Z1788 u39 39),(R u121 Z3143 121),(R u74 Z508 74)⟩,⟨Z752,(R u108 Z2154 108),Z3642,Z752⟩,⟨(R u85 (R Z1094 u69 69) 85),Z2414,(R Z4040 u8 8),(R u85 (R Z1094 u69 69) 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1512,Z2800,(R (R Z6987 u6 6) u70 70)⟩,⟨(R u74 Z593 74),(R u108 Z1853 108),(R (R Z3233 u59 59) u64 64),(R u74 Z593 74)⟩,⟨Z774,(R Z2222 u123 123),Z3719,Z774⟩,⟨Z1168,(R u108 Z2468 108),Z5150,Z1168⟩⟩,⟨⟨Z192,(R u91 Z1590 91),Z2856,(R (R Z7024 u6 6) u70 70)⟩,⟨(R Z665 u69 69),(R u101 Z1898 101),Z3388,(R Z665 u69 69)⟩,⟨(R u18 Z896 18),(R u101 Z2304 101),Z3791,(R u18 Z896 18)⟩,⟨Z1199,(R u116 Z2581 116),(R (R Z6716 u6 6) u70 70),Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u91 Z1379 91),(R u116 Z2691 116),(R (R Z6899 u6 6) u70 70)⟩,⟨(R (R Z403 u70 70) u104 104),(R u101 (R u65 Z1703 65) 101),(R u121 Z2980 121),(R (R Z403 u70 70) u104 104)⟩,⟨Z724,(R u57 Z2076 57),Z3574,Z724⟩,⟨(R u18 Z1003 18),Z2379,Z3881,(R u18 Z1003 18)⟩⟩,⟨⟨Z88,(R (R Z1469 u21 21) u25 25),(R u101 Z2734 101),(R (R (R (R Z6945 u6 6) u64 64) u70 70) u128 128)⟩,⟨(R u27 Z518 27),Z1814,Z3178,(R u27 Z518 27)⟩,⟨Z757,(R u108 (R u74 Z2158 74) 108),Z3661,Z757⟩,⟨Z1110,Z2430,(R Z4789 u8 8),Z1110⟩⟩,⟨⟨Z141,Z1533,Z2804,(R (R Z6992 u6 6) u70 70)⟩,⟨(R u108 (R u74 Z604 74) 108),(R u116 Z1860 116),(R (R Z3259 u123 123) u128 128),(R u108 (R u74 Z604 74) 108)⟩,⟨Z778,(R u108 Z2266 108),Z3743,Z778⟩,⟨(R u85 Z1177 85),(R u57 Z2499 57),Z5418,(R u85 Z1177 85)⟩⟩,⟨⟨Z300,(R u91 Z1597 91),Z2889,(R (R Z7029 u6 6) u70 70)⟩,⟨(R Z670 u69 69),(R u101 Z1936 101),Z3433,(R Z670 u69 69)⟩,⟨(R u18 Z905 18),(R u101 Z2313 101),Z3811,(R u18 Z905 18)⟩,⟨(R (R Z1226 u8 8) u56 56),(R u116 Z2623 116),(R (R Z6722 u6 6) u70 70),(R (R Z1226 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1243,(R Z2646 u123 123),(R (R (R (R Z6730 u6 6) u64 64) u70 70) u128 128)⟩,⟨(R Z347 u69 69),(R Z1629 u64 64),(R u57 Z2926 57),Z7142⟩,⟨Z687,(R u101 Z1996 101),Z3469,Z687⟩,⟨(R u27 Z945 27),Z2332,Z3823,(R u27 Z945 27)⟩⟩,⟨⟨(R u65 Z27 65),(R u27 Z1399 27),(R u116 Z2698 116),(R (R Z6922 u6 6) u70 70)⟩,⟨(R u74 (R u65 Z434 65) 74),Z1759,(R u57 Z3112 57),(R u74 (R u65 Z434 65) 74)⟩,⟨Z733,Z2122,Z3596,Z733⟩,⟨(R u116 Z1035 116),Z2389,(R Z3992 u8 8),(R u116 Z1035 116)⟩⟩,⟨⟨(R u1 Z100 1),Z1483,(R u101 (R u85 Z2745 85) 101),(R (R Z6977 u6 6) u70 70)⟩,⟨Z560,Z1822,Z3202,Z560⟩,⟨Z764,Z2181,Z3691,Z764⟩,⟨Z1136,Z2435,(R (R Z4845 u8 8) u56 56),Z1136⟩⟩,⟨⟨(R Z164 u8 8),Z1544,(R (R Z2827 u39 39) u56 56),(R (R (R (R Z7000 u6 6) u64 64) u70 70) u128 128)⟩,⟨(R u108 Z610 108),(R u101 Z1889 101),Z3352,(R u108 Z610 108)⟩,⟨Z811,(R u108 Z2275 108),Z3754,Z811⟩,⟨(R u85 Z1186 85),(R u18 Z2559 18),(R Z5504 u56 56),(R u85 Z1186 85)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1252,(R u116 Z2678 116),(R (R Z6889 u6 6) u70 70)⟩,⟨(R Z352 u69 69),Z1649,(R u121 Z2940 121),(R (R Z7397 u64 64) u128 128)⟩,⟨(R u74 Z703 74),(R u101 Z2000 101),Z3496,(R u74 Z703 74)⟩,⟨(R u91 Z977 91),Z2348,Z3837,(R u91 Z977 91)⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u91 Z1421 91),(R u37 Z2706 37),(R (R Z6929 u6 6) u70 70)⟩,⟨(R u65 Z450 65),Z1763,(R u121 Z3136 121),(R u65 Z450 65)⟩,⟨Z744,(R u108 Z2145 108),Z3632,Z744⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z2403 u39 39),(R (R Z4033 u8 8) u56 56),(R u85 (R Z1091 u69 69) 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1500,(R (R Z2776 u38 38) u56 56),(R (R Z6982 u6 6) u70 70)⟩,⟨(R (R Z588 u10 10) u44 44),(R u116 Z1847 116),(R Z3208 u128 128),(R (R Z588 u10 10) u44 44)⟩,⟨Z770,(R u108 Z2201 108),Z3708,Z770⟩,⟨Z1156,(R u40 Z2450 40),(R Z4962 u56 56),Z1156⟩⟩,⟨⟨Z189,(R u27 Z1570 27),Z2853,(R (R Z7007 u6 6) u70 70)⟩,⟨Z643,(R u101 Z1894 101),Z3384,Z643⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z2284 37),Z3786,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1190 85),(R u116 Z2570 116),Z5772,(R u85 Z1190 85)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R (R Z1355 u82 82) u89 89),(R u116 Z2684 116),(R (R Z6895 u6 6) u70 70)⟩,⟨Z396,(R u37 (R u1 Z1672 1) 37),(R u121 Z2973 121),Z396⟩,⟨(R u74 Z710 74),(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56),Z3550,(R u74 Z710 74)⟩,⟨(R u18 Z992 18),Z2376,Z3866,(R u18 Z992 18)⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R u91 Z1429 91),(R Z2722 u21 21),(R (R Z6940 u6 6) u70 70)⟩,⟨(R u74 Z509 74),(R Z1791 u39 39),(R u121 Z3144 121),(R u74 Z509 74)⟩,⟨Z753,(R u108 Z2155 108),Z3644,Z753⟩,⟨Z1095,Z2418,Z4516,Z1095⟩⟩,⟨⟨(R u65 Z127 65),Z1516,Z2801,(R (R Z6989 u6 6) u70 70)⟩,⟨(R u108 (R u74 Z595 74) 108),(R u116 Z1854 116),(R (R Z3234 u59 59) u64 64),(R u108 (R u74 Z595 74) 108)⟩,⟨Z775,(R u108 Z2250 108),Z3721,Z775⟩,⟨(R Z1170 u21 21),(R u108 Z2474 108),Z5155,(R Z1170 u21 21)⟩⟩,⟨⟨Z193,(R u91 Z1591 91),Z2857,(R (R Z7025 u6 6) u70 70)⟩,⟨(R Z666 u69 69),(R u101 Z1899 101),Z3390,(R Z666 u69 69)⟩,⟨(R u18 Z898 18),(R u101 Z2307 101),Z3792,(R u18 Z898 18)⟩,⟨Z1201,Z2594,(R (R Z6719 u6 6) u70 70),Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u91 Z1381 91),(R u116 Z2692 116),(R (R (R (R Z6900 u6 6) u64 64) u70 70) u128 128)⟩,⟨(R (R Z405 u70 70) u104 104),(R u101 (R u65 Z1704 65) 101),(R u121 Z2982 121),(R (R Z405 u70 70) u104 104)⟩,⟨Z726,(R u57 Z2080 57),Z3575,Z726⟩,⟨(R u116 Z1022 116),Z2380,Z3883,(R u116 Z1022 116)⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1475 85),(R u101 (R u85 Z2736 85) 101),(R (R Z6971 u6 6) u70 70)⟩,⟨(R u27 Z522 27),Z1815,Z3192,(R u27 Z522 27)⟩,⟨Z758,(R u108 (R u74 Z2159 74) 108),Z3663,Z758⟩,⟨(R u18 Z1113 18),Z2431,(R Z4806 u8 8),(R u18 Z1113 18)⟩⟩,⟨⟨Z150,Z1534,Z2805,(R (R Z6995 u6 6) u70 70)⟩,⟨(R u74 Z605 74),(R u116 (R u108 Z1864 108) 116),(R (R Z3260 u123 123) u128 128),(R u74 Z605 74)⟩,⟨Z796,(R u108 Z2271 108),Z3746,Z796⟩,⟨(R u85 Z1178 85),(R u121 Z2516 121),(R Z5439 u56 56),(R u85 Z1178 85)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R u91 Z1598 91),(R u116 Z2892 116),(R (R (R (R Z7030 u6 6) u64 64) u70 70) u128 128)⟩,⟨Z671,(R u101 Z1937 101),Z3437,Z671⟩,⟨(R u18 Z906 18),(R u101 Z2316 101),Z3813,(R u18 Z906 18)⟩,⟨(R (R Z1227 u8 8) u56 56),(R u116 Z2626 116),(R (R Z6725 u6 6) u70 70),(R (R Z1227 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z1249,(R u116 Z2674 116),(R (R Z6847 u64 64) u128 128)⟩,⟨(R Z348 u69 69),Z1635,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7143⟩,⟨(R u74 Z698 74),(R u101 Z1997 101),Z3475,(R u74 Z698 74)⟩,⟨(R u27 Z954 27),Z2341,Z3824,(R u27 Z954 27)⟩⟩,⟨⟨(R u65 Z31 65),(R u27 Z1400 27),(R u116 Z2699 116),(R (R Z6923 u6 6) u70 70)⟩,⟨(R u74 (R u65 Z437 65) 74),Z1760,(R u57 Z3117 57),(R u74 (R u65 Z437 65) 74)⟩,⟨Z735,Z2134,Z3613,Z735⟩,⟨(R Z1036 u82 82),Z2392,(R Z4008 u8 8),(R Z1036 u82 82)⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1487 85),(R u101 (R u85 Z2746 85) 101),(R (R Z6979 u6 6) u70 70)⟩,⟨Z565,(R u40 Z1825 40),Z3203,Z565⟩,⟨Z765,(R (R Z2193 u44 44) u59 59),Z3692,Z765⟩,⟨(R (R Z1147 u70 70) u82 82),(R u40 Z2437 40),(R Z4861 u8 8),(R (R Z1147 u70 70) u82 82)⟩⟩,⟨⟨(R Z166 u8 8),(R u27 Z1554 27),(R (R Z2829 u39 39) u56 56),(R (R Z7003 u6 6) u70 70)⟩,⟨(R u108 Z611 108),(R u101 Z1890 101),Z3353,(R u108 Z611 108)⟩,⟨Z826,Z2276,Z3756,Z826⟩,⟨(R u85 Z1187 85),(R u18 Z2560 18),(R Z5505 u56 56),(R u85 Z1187 85)⟩⟩⟩,⟨⟨⟨(R u1 Z13 1),Z1307,(R u116 Z2680 116),(R (R Z6890 u6 6) u70 70)⟩,⟨Z384,(R Z1656 u128 128),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7482 u64 64) u128 128)⟩,⟨(R u74 Z704 74),(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u56 56),Z3539,(R u74 Z704 74)⟩,⟨(R u91 Z980 91),(R Z2350 u38 38),Z3854,(R u91 Z980 91)⟩⟩,⟨⟨(R u18 (R u1 Z38 1) 18),(R u91 Z1422 91),(R u37 Z2708 37),(R (R Z6930 u6 6) u70 70)⟩,⟨(R u74 Z506 74),Z1765,(R u121 Z3137 121),(R u74 Z506 74)⟩,⟨Z747,(R u108 (R u74 Z2147 74) 108),Z3633,Z747⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z2404 u39 39),(R (R Z4035 u8 8) u56 56),(R u85 (R Z1092 u69 69) 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1503,(R (R Z2777 u38 38) u56 56),(R (R Z6983 u6 6) u70 70)⟩,⟨(R (R Z591 u10 10) u44 44),Z1848,(R Z3210 u128 128),(R (R Z591 u10 10) u44 44)⟩,⟨Z772,(R u108 Z2203 108),Z3713,Z772⟩,⟨Z1158,(R u108 Z2462 108),(R Z5098 u56 56),Z1158⟩⟩,⟨⟨Z190,(R u91 Z1580 91),Z2854,(R (R (R (R Z7008 u6 6) u64 64) u70 70) u128 128)⟩,⟨Z647,(R u101 Z1895 101),Z3385,Z647⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z2285 37),Z3787,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1193,(R u116 Z2578 116),(R (R Z6713 u6 6) u70 70),Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u27 Z1365 27),(R u116 Z2686 116),(R (R Z6896 u6 6) u70 70)⟩,⟨(R (R Z401 u70 70) u104 104),(R u101 (R u65 Z1692 65) 101),(R u121 Z2976 121),(R (R Z401 u70 70) u104 104)⟩,⟨(R u74 Z716 74),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),Z3551,(R u74 Z716 74)⟩,⟨(R u18 Z1000 18),Z2377,Z3868,(R u18 Z1000 18)⟩⟩,⟨⟨(R u65 Z65 65),Z1446,(R u101 Z2729 101),(R (R Z6943 u6 6) u70 70)⟩,⟨(R u74 Z510 74),Z1812,Z3155,(R u74 Z510 74)⟩,⟨Z754,(R u108 (R u74 Z2156 74) 108),Z3645,Z754⟩,⟨(R u18 Z1106 18),Z2427,Z4524,(R u18 Z1106 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1528,Z2802,(R (R Z6990 u6 6) u70 70)⟩,⟨(R u74 Z602 74),(R u116 (R u108 Z1858 108) 116),Z3251,(R u74 Z602 74)⟩,⟨Z776,(R u108 Z2256 108),Z3722,Z776⟩,⟨(R u85 Z1175 85),(R (R Z2485 u104 104) u128 128),(R Z5218 u56 56),(R u85 Z1175 85)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u91 Z1592 91),Z2858,(R (R (R (R Z7026 u6 6) u64 64) u70 70) u128 128)⟩,⟨(R Z668 u69 69),(R u101 Z1901 101),Z3403,(R Z668 u69 69)⟩,⟨(R u18 Z901 18),(R u101 Z2310 101),Z3805,(R u18 Z901 18)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z2616 u52 52) u59 59),(R (R Z6720 u6 6) u70 70),(R (R Z1224 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z1388 91),(R u116 Z2694 116),(R (R Z6917 u6 6) u70 70)⟩,⟨Z406,Z1712,(R (R (R Z3074 u52 52) u59 59) u64 64),Z406⟩,⟨Z728,(R u121 Z2093 121),Z3579,Z728⟩,⟨(R u116 Z1025 116),Z2381,Z3886,(R u116 Z1025 116)⟩⟩,⟨⟨(R u1 Z90 1),Z1476,(R u101 Z2738 101),(R (R Z6972 u6 6) u70 70)⟩,⟨(R u27 Z531 27),Z1817,Z3193,(R u27 Z531 27)⟩,⟨Z759,Z2160,Z3668,Z759⟩,⟨(R u85 Z1123 85),Z2432,(R (R Z4809 u8 8) u56 56),(R u85 Z1123 85)⟩⟩,⟨⟨Z156,Z1536,Z2806,(R (R Z6996 u6 6) u70 70)⟩,⟨(R u108 (R u74 Z606 74) 108),(R u37 Z1883 37),Z3319,(R u108 (R u74 Z606 74) 108)⟩,⟨(R Z799 u8 8),(R u108 Z2272 108),Z3749,(R Z799 u8 8)⟩,⟨Z1180,Z2537,(R Z5450 u56 56),Z1180⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z1606,(R u116 Z2898 116),(R (R Z7034 u6 6) u70 70)⟩,⟨Z674,(R u101 Z1939 101),Z3443,Z674⟩,⟨(R u18 Z907 18),(R u101 Z2317 101),Z3816,(R u18 Z907 18)⟩,⟨Z1235,(R u116 Z2627 116),(R (R Z6726 u6 6) u70 70),Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1250,(R u116 Z2675 116),(R (R Z6855 u64 64) u128 128)⟩,⟨(R Z349 u69 69),Z1644,(R u121 Z2931 121),Z7170⟩,⟨Z700,(R u101 Z1998 101),Z3489,Z700⟩,⟨(R u91 Z967 91),Z2342,Z3830,(R u91 Z967 91)⟩⟩,⟨⟨(R u65 Z32 65),(R u27 Z1402 27),Z2700,(R (R Z6926 u6 6) u70 70)⟩,⟨(R u74 (R u65 Z441 65) 74),Z1761,(R u57 Z3118 57),(R u74 (R u65 Z441 65) 74)⟩,⟨Z739,(R (R Z2140 u10 10) u44 44),Z3618,Z739⟩,⟨(R u85 Z1073 85),Z2395,(R Z4009 u8 8),(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1493 85),Z2753,(R (R Z6980 u6 6) u70 70)⟩,⟨Z570,(R u40 Z1831 40),Z3204,Z570⟩,⟨Z766,(R u108 Z2197 108),Z3694,Z766⟩,⟨Z1148,Z2439,(R (R Z4864 u8 8) u56 56),Z1148⟩⟩,⟨⟨(R Z167 u8 8),(R u27 Z1560 27),(R (R Z2830 u39 39) u56 56),(R (R Z7004 u6 6) u70 70)⟩,⟨Z640,(R u101 Z1891 101),Z3359,Z640⟩,⟨Z829,(R u37 Z2278 37),Z3757,Z829⟩,⟨(R u85 Z1188 85),(R u18 Z2561 18),Z5754,(R u85 Z1188 85)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u18 Z1322 18),(R u116 Z2681 116),(R (R Z6891 u6 6) u70 70)⟩,⟨Z385,(R Z1658 u128 128),(R u57 Z2949 57),(R (R Z7740 u64 64) u128 128)⟩,⟨Z707,(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40),Z3545,Z707⟩,⟨Z985,(R Z2351 u38 38),Z3861,Z985⟩⟩,⟨⟨(R u1 Z39 1),(R u91 Z1424 91),(R u37 Z2712 37),(R (R (R (R Z6931 u6 6) u64 64) u70 70) u128 128)⟩,⟨(R u74 Z507 74),(R Z1787 u39 39),(R u121 Z3138 121),(R u74 Z507 74)⟩,⟨Z751,Z2148,Z3635,Z751⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z2406 u39 39),(R (R Z4036 u8 8) u56 56),(R u85 (R Z1093 u69 69) 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1504,Z2781,(R (R Z6986 u6 6) u70 70)⟩,⟨(R u74 Z592 74),(R u116 (R u108 Z1852 108) 116),Z3211,(R u74 Z592 74)⟩,⟨Z773,(R u108 Z2205 108),Z3718,Z773⟩,⟨Z1167,Z2465,Z5148,Z1167⟩⟩,⟨⟨Z191,(R u91 Z1585 91),Z2855,(R (R Z7022 u6 6) u70 70)⟩,⟨Z656,(R u101 Z1896 101),Z3386,Z656⟩,⟨(R u18 Z887 18),(R u37 Z2291 37),Z3789,(R u18 Z887 18)⟩,⟨Z1194,(R u116 Z2579 116),(R (R Z6715 u6 6) u70 70),Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R u116 Z2688 116),(R (R Z6898 u6 6) u70 70)⟩,⟨(R (R Z402 u70 70) u104 104),(R u101 (R u65 Z1698 65) 101),(R u121 Z2979 121),(R (R Z402 u70 70) u104 104)⟩,⟨(R Z721 u70 70),(R u57 Z2067 57),Z3572,(R Z721 u70 70)⟩,⟨(R u18 Z1001 18),Z2378,Z3875,(R u18 Z1001 18)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1447,(R u101 Z2732 101),(R (R Z6944 u6 6) u70 70)⟩,⟨(R u74 Z511 74),Z1813,Z3158,(R u74 Z511 74)⟩,⟨Z755,(R u108 Z2157 108),Z3651,Z755⟩,⟨(R u18 Z1108 18),Z2429,(R (R Z4780 u8 8) u56 56),(R u18 Z1108 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1532,Z2803,(R (R (R (R Z6991 u6 6) u64 64) u70 70) u128 128)⟩,⟨(R u74 Z603 74),(R u108 Z1859 108),Z3257,(R u74 Z603 74)⟩,⟨Z777,(R u108 Z2262 108),Z3724,Z777⟩,⟨(R u85 Z1176 85),(R u57 Z2490 57),(R Z5378 u56 56),(R u85 Z1176 85)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u91 Z1596 91),(R u116 Z2886 116),(R (R Z7028 u6 6) u70 70)⟩,⟨(R Z669 u69 69),(R u101 (R Z1904 u69 69) 101),Z3432,(R Z669 u69 69)⟩,⟨(R u18 Z904 18),(R u101 Z2311 101),Z3810,(R u18 Z904 18)⟩,⟨(R (R Z1225 u8 8) u56 56),(R u116 Z2621 116),(R (R Z6721 u6 6) u70 70),(R (R Z1225 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u116 Z2695 116),(R (R Z6920 u6 6) u70 70)⟩,⟨(R u1 Z417 1),(R Z1734 u38 38),(R u116 (R u108 Z3092 108) 116),(R u1 Z417 1)⟩,⟨Z729,Z2112,Z3591,Z729⟩,⟨(R u116 Z1033 116),Z2382,(R Z3976 u8 8),(R u116 Z1033 116)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1481 85),(R u101 Z2740 101),(R (R Z6973 u6 6) u70 70)⟩,⟨(R u91 Z550 91),Z1818,Z3194,(R u91 Z550 91)⟩,⟨Z760,(R u74 Z2161 74),Z3689,Z760⟩,⟨(R u85 Z1125 85),Z2433,(R Z4828 u8 8),(R u85 Z1125 85)⟩⟩,⟨⟨Z161,Z1539,Z2819,(R (R Z6998 u6 6) u70 70)⟩,⟨(R u108 (R u74 Z607 74) 108),(R u37 Z1885 37),Z3337,(R u108 (R u74 Z607 74) 108)⟩,⟨(R Z801 u8 8),(R u108 Z2273 108),Z3750,(R Z801 u8 8)⟩,⟨Z1182,Z2541,(R Z5460 u56 56),Z1182⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z1617,(R (R Z2909 u104 104) u128 128),(R (R (R (R Z7035 u6 6) u64 64) u70 70) u128 128)⟩,⟨Z675,(R (R Z1957 u70 70) u104 104),Z3445,Z675⟩,⟨(R u18 Z908 18),(R u101 Z2322 101),Z3817,(R u18 Z908 18)⟩,⟨Z1237,(R u116 Z2630 116),(R (R Z6728 u6 6) u70 70),Z1237⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13953 ok13953)
