import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s31353 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 57349) (lf 57349)) (node (lf 59927477755949) (lf 1008923977362178134) (lf 59927477755949) (lf 59927477755949)) (node (lf 184724396580942) (lf 9372063005305799114848) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007267) (lf 738675006653104154) (lf 2007267) (lf 2007267))) (node (node (lf 1384601) (lf 98966516621364) (lf 1384601) (lf 1384601)) (node (lf 1532083) (lf 131951999811614) (lf 1532083) (lf 1532083)) (node (lf 1008923978503880856) (lf 16577691740) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16846119099) (lf 14764703804) (lf 16846119099) (lf 16846119099))) (node (node (lf 10671546515) (lf 1026927928699289640) (lf 10671546515) (lf 10671546515)) (node (lf 68723570860077) (lf 8265006123018195828766) (lf 68723570860077) (lf 68723570860077)) (node (lf 106993846205060452603936802) (lf 8707601870102859120652) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 141304358904033) (lf 8781641079862801956934) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 158336117375000) (lf 1008913531397734458) (lf 158336117375000) (lf 158336117375000)) (node (lf 8412670172895966150788) (lf 8265006131814288850990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846266603) (lf 120955809267726) (lf 16846266603) (lf 16846266603)) (lf 3375413))) (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 61027123601455) (lf 1035951072684589152) (lf 61027123601455) (lf 61027123601455)) (node (lf 51132995510293) (lf 16577036300) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566565) (lf 882790194729222170) (lf 8389566565) (lf 8389566565))) (node (node (lf 7527046286980775231620) (lf 16107405451) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515699) (lf 864786796436258862) (lf 1515699) (lf 1515699)) (node (lf 1126020867820241050) (lf 107764152664132) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 114852675792889672121417788) (lf 15838576720) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1515673) (lf 963877534184423468) (lf 1515673) (lf 1515673)) (node (lf 8523341871) (lf 8486403086197690269736) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681061) (lf 8781442889593360089100) (lf 130307497681061) (lf 130307497681061)) (lf 9482770506746634698944)) (node (node (lf 95119098552483) (lf 963877535526600768) (lf 95119098552483) (lf 95119098552483)) (node (lf 5436416069) (lf 1080969476167958586) (lf 5436416069) (lf 5436416069)) (node (lf 132507057823917) (lf 8707745986390446866446) (lf 132507057823917) (lf 132507057823917)) (lf 3309885))) (node (node (node (lf 4630814725) (lf 3309953) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 1135032459752079460) (lf 1450033) (lf 1450033)) (node (lf 16443416725) (lf 1062927585371848718) (lf 16443416725) (lf 16443416725)) (node (lf 9298276040562678857908) (lf 792723698397610020) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10134659219) (lf 963857191004717086) (lf 10134659219) (lf 10134659219)) (node (lf 3825639465) (lf 1026926278626541632) (lf 3825639465) (lf 3825639465)) (node (lf 139103053717661) (lf 1062970470351863900) (lf 139103053717661) (lf 139103053717661)) (node (lf 2089087) (lf 8707755012281399296048) (lf 2089087) (lf 2089087))) (node (node (lf 121506572230797) (lf 1026927929101942830) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362575921) (lf 8264925065921484406828) (lf 4362575921) (lf 4362575921)) (node (lf 7449927719) (lf 1062926485121794060) (lf 7449927719) (lf 7449927719)) (lf 3211535)) (node (node (lf 8412490009117514285188) (lf 963880284506996808) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794255) (lf 9371954901322555981888) (lf 1794255) (lf 1794255)) (node (lf 13503584176538450182222) (lf 738671708118220820) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3195211))) (node (node (node (lf 4765048839) (lf 1035911486507892760) (lf 4765048839) (lf 4765048839)) (node (lf 16174686383) (lf 139654083993726) (lf 16174686383) (lf 16174686383)) (node (lf 15101255881) (lf 12013830180) (lf 15101255881) (lf 15101255881)) (node (lf 1153058410315284664) (lf 891802891542118436) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516071190661) (lf 878296496611885096) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711622825) (lf 1117018062383415396) (lf 16711622825) (lf 16711622825)) (node (lf 12913288357932064948254) (lf 666609716033650700) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 70927023808609) (lf 8117459212916736180292) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 87421577519247) (lf 1008905281906409524) (lf 87421577519247) (lf 87421577519247)) (node (lf 581699) (lf 8265042159511796252716) (lf 581699) (lf 581699)) (node (lf 8121000009) (lf 693632413309550606) (lf 8121000009) (lf 8121000009)) (lf 3178785)) (node (node (lf 8486285992611741450374) (lf 963886881576763476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465223) (lf 9150611991234194735176) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762097385646) (lf 891794094777925652) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3490135)))) (node (node (node (node (lf 548869) (lf 3309933) (lf 548869) (lf 548869)) (node (lf 59926403915789) (lf 1035945575126450262) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 1117024664285020260) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 108861986488346) (lf 2056419) (lf 2056419))) (node (node (lf 106507) (lf 105563586388032) (lf 106507) (lf 106507)) (node (lf 33538661720085) (lf 1026913084487008296) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117015867118911640) (lf 891809487940640816) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889607261) (lf 108864805060676) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 14429642887) (lf 131954482937896) (lf 14429642887) (lf 14429642887)) (node (lf 68723570810925) (lf 9371954882630858309662) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504007331) (lf 107761535320076) (lf 15504007331) (lf 15504007331)) (node (lf 141304224751841) (lf 1062970465587003472) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1017911383462019235) (lf 131953878720570) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 98530627489893313900199942) (lf 7084387492795500675124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68726792478821) (lf 7305703364793423233038) (lf 68726792478821) (lf 68726792478821)) (lf 3359031))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 11142328850567662002214) (lf 1117015862219309152) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12544308438262509879316) (lf 98415686582284) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852564533) (lf 990876586591518746) (lf 7852564533) (lf 7852564533))) (node (node (lf 9961593105864873598986) (lf 138548935221372) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 2023609) (lf 864790094971142196) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441861204) (lf 1062957276212330564) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224768221) (lf 130856648556636) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 87421711769747) (lf 1035922481624170540) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114341567) (lf 1080987067146305576) (lf 17114341567) (lf 17114341567)) (node (lf 130307497435301) (lf 1071933684510588940) (lf 130307497435301) (lf 130307497435301)) (lf 3318163)) (node (node (lf 125905692565667) (lf 1026927930309902400) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646791) (lf 9298167921729048674362) (lf 1646791) (lf 1646791)) (node (lf 139104127590605) (lf 8707754993589701623822) (lf 139104127590605) (lf 139104127590605)) (lf 3522881))) (node (node (node (lf 1613957) (lf 878294296514854936) (lf 1613957) (lf 1613957)) (node (lf 35737416605737) (lf 131956831207435) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761367) (lf 98416223453204) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 8707655926492527198244) (lf 974935) (lf 974935))) (node (node (lf 14161207443) (lf 1026907585788018718) (lf 14161207443) (lf 14161207443)) (node (lf 4362543129) (lf 1144019868938387520) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811278492) (lf 6493893502061884063756) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304358985967) (lf 1071953475720052784) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 120956816408724) (lf 131954482987054) (lf 120956816408724) (lf 120956816408724)) (node (lf 8657575993) (lf 8412526040109193527340) (lf 8657575993) (lf 8657575993)) (node (lf 131407143297191) (lf 8781641047976964751372) (lf 131407143297191) (lf 131407143297191)) (lf 3195157)) (node (node (lf 1368103) (lf 1035937874786959432) (lf 1368103) (lf 1368103)) (node (lf 1925315) (lf 1144046259633373248) (lf 1925315) (lf 1925315)) (node (lf 132507192090855) (lf 9932603412) (lf 132507192090855) (lf 132507192090855)) (lf 3211601))) (node (node (node (lf 1630343) (lf 1116976279800709144) (lf 1630343) (lf 1630343)) (node (lf 12953460909) (lf 1144050654123114616) (lf 12953460909) (lf 12953460909)) (node (lf 16711868569) (lf 135800692539428) (lf 16711868569) (lf 16711868569)) (node (lf 8389615707) (lf 8707854084876131860516) (lf 8389615707) (lf 8389615707))) (node (node (lf 7822122132367603810436) (lf 837761898996252712) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11585104751533025091634) (lf 1135043456009207928) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 794717) (lf 84671790792716) (lf 794717) (lf 794717)) (node (lf 70926889590849) (lf 990899676335702084) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 104464276209814) (lf 1035926879670681652) (lf 104464276209814) (lf 104464276209814)) (node (lf 1728707) (lf 8486511174787770613804) (lf 1728707) (lf 1728707)) (node (lf 1621361843396968488) (lf 6493992582353198022670) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3326241)) (node (node (lf 3825606697) (lf 1026937276360065108) (lf 3825606697) (lf 3825606697)) (node (lf 647239) (lf 9371981927318366765128) (lf 647239) (lf 647239)) (node (lf 141303419363505) (lf 8117450179329202356244) (lf 141303419363505) (lf 141303419363505)) (lf 3277149)))) (node (node (node (node (lf 548871) (lf 3309935) (lf 548871) (lf 548871)) (node (lf 130303739076749) (lf 1117010368419266646) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 1144052859924365436) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 7231916395095520575514) (lf 1859763) (lf 1859763))) (node (node (lf 1171595) (lf 116558702665812) (lf 1171595) (lf 1171595)) (node (lf 101716973625493) (lf 810742501396086828) (lf 101716973625493) (lf 101716973625493)) (node (lf 745555) (lf 1062946276330856496) (lf 745555) (lf 745555)) (node (lf 70926889492573) (lf 130855037943876) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 3825410069) (lf 1135014319756378152) (lf 3825410069) (lf 3825410069)) (node (lf 4362592315) (lf 8264916056523206393896) (lf 4362592315) (lf 4362592315)) (node (lf 6778806341) (lf 129751768203276) (lf 6778806341) (lf 6778806341)) (lf 141304224555201)) (node (node (lf 55528894308389) (lf 1135009370007896122) (lf 55528894308389) (lf 55528894308389)) (node (lf 7896134315035445444742) (lf 7896071253637961613364) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1639370194860933164) (lf 8781442890692871716878) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3522871))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 131403519221903) (lf 1144037459983581280) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916741) (lf 806229005224329230) (lf 14295916741) (lf 14295916741)) (node (lf 16712114389) (lf 96768029491236) (lf 16712114389) (lf 16712114389))) (node (node (lf 1171597) (lf 756691608145297438) (lf 1171597) (lf 1171597)) (node (lf 1564839) (lf 1135006072613863476) (lf 1564839) (lf 1564839)) (node (lf 1567320846489067604) (lf 108863664291910) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 141304224653533) (lf 1062946276330930224) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 120409073901723) (lf 1116999921515298860) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819226783) (lf 1080989266169593896) (lf 12819226783) (lf 12819226783)) (node (lf 1062975421309026468) (lf 8707745985290935238668) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3383707)) (node (node (lf 125905692598437) (lf 131954483134528) (lf 125905692598437) (lf 125905692598437)) (node (lf 876635) (lf 1080980471687053376) (lf 876635) (lf 876635)) (node (lf 9298240007368016167084) (lf 1071934784022380558) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3227973))) (node (node (node (lf 11074183301) (lf 878307490654584856) (lf 11074183301) (lf 11074183301)) (node (lf 1369129474381430824) (lf 1135033559263707238) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430134471) (lf 1112518860265586708) (lf 14430134471) (lf 14430134471)) (node (lf 2023639) (lf 90165322678308) (lf 2023639) (lf 2023639))) (node (node (lf 46732801155093) (lf 131951999672350) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639513) (lf 1135017067730141256) (lf 8120639513) (lf 8120639513)) (node (lf 6510272543) (lf 639588118269378572) (lf 6510272543) (lf 6510272543)) (node (lf 9445881521099734106302) (lf 891820483057057852) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302559) (lf 1135014320159031342) (lf 1302559) (lf 1302559)) (node (lf 141300197695665) (lf 9297996777246626889772) (lf 141300197695665) (lf 141300197695665)) (node (lf 1108016365720617126) (lf 6493920524759159963662) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408153)) (node (node (lf 11342766243) (lf 1117002668079775816) (lf 11342766243) (lf 11342766243)) (node (lf 8634058124478226382986) (lf 9371900862525073948744) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 140203907735759) (lf 140747421515796) (lf 140203907735759) (lf 140203907735759)) (lf 3342673))) (node (node (node (lf 13355901063) (lf 1143997877564981272) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607913) (lf 810733705034629144) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711852233) (lf 1466428) (lf 16711852233) (lf 16711852233)) (node (lf 17114833147) (lf 11811815472) (lf 17114833147) (lf 17114833147))) (node (node (lf 7822230220957885309060) (lf 900827139132686376) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 137451705688242) (lf 7084324430306089467934) (lf 137451705688242) (lf 137451705688242)) (node (lf 70925010313297) (lf 8117261023746805940236) (lf 70925010313297) (lf 70925010313297)) (node (lf 14167680481138641207360) (lf 8707854102468317904964) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 4362330137) (lf 1116999922052169780) (lf 4362330137) (lf 4362330137)) (node (lf 11953940565910847266882) (lf 9371954890327439704108) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1925227) (lf 8117306060842591354894) (lf 1925227) (lf 1925227)) (lf 3375401)) (node (node (lf 12416524453) (lf 131955624009812) (lf 12416524453) (lf 12416524453)) (node (lf 647183) (lf 9372081006510169096264) (lf 647183) (lf 647183)) (node (lf 1153054011731837104) (lf 990873288056635412) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3211615)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 129754184654988) (lf 1144031966183538774) (lf 129754184654988) (lf 129754184654988)) (node (lf 51132995625029) (lf 1112479277309526028) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389599349) (lf 8781442897289941483546) (lf 8389599349) (lf 8389599349))) (node (node (lf 1206988890263601156) (lf 123158389817440) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1098979476296319124) (lf 1008900885000749100) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16846135515) (lf 135802839924796) (lf 16846135515) (lf 16846135515)) (node (lf 68726792364093) (lf 129755660517446) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1253527) (lf 878304193461829676) (lf 1253527) (lf 1253527)) (node (lf 4228341807) (lf 1080969474959999016) (lf 4228341807) (lf 4228341807)) (node (lf 6778560549) (lf 7305703363693911605260) (lf 6778560549) (lf 6778560549)) (lf 141303419248833)) (node (node (lf 88255274378863047984037892) (lf 900827140743299136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 9371810779537410097204) (lf 1646665) (lf 1646665)) (node (lf 139104396091627) (lf 1071934784022216718) (lf 139104396091627) (lf 139104396091627)) (lf 3473723))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176731410598) (lf 131956697292900) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16443482325) (lf 891811142040076302) (lf 16443482325) (lf 16443482325)) (node (lf 16980549813) (lf 11006509092) (lf 16980549813) (lf 16980549813))) (node (node (lf 11812323468) (lf 864777999202385950) (lf 11812323468) (lf 11812323468)) (node (lf 2023591) (lf 1135009371148746810) (lf 2023591) (lf 2023591)) (node (lf 139103322218709) (lf 1062958375723958342) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153060609606975708) (lf 8707746005082144538672) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8043618171440365453450) (lf 878307492130979886) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 1117024660258488360) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 8117459182130410602508) (lf 1892455) (lf 1892455)) (lf 3260685)) (node (node (lf 125906229502117) (lf 1135014321366990912) (lf 125906229502117) (lf 125906229502117)) (node (lf 1794253) (lf 8486511185782886891584) (lf 1794253) (lf 1794253)) (node (lf 9298240007367613317292) (lf 84672327663636) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3162439))) (node (node (node (lf 1543626759) (lf 963877532842246168) (lf 1543626759) (lf 1543626759)) (node (lf 11879702697) (lf 136355549110392) (lf 11879702697) (lf 11879702697)) (node (lf 15101255893) (lf 891811142845382682) (lf 15101255893) (lf 15101255893)) (node (lf 13872528070710259515448) (lf 7305793448880598712356) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 99516339626131) (lf 1134993976845107230) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622837) (lf 1135030261869674592) (lf 16711622837) (lf 16711622837)) (node (lf 8523538463) (lf 9445372553860781031436) (lf 8523538463) (lf 8523538463)) (node (lf 2105473) (lf 1153029265336860732) (lf 2105473) (lf 2105473))) (node (node (lf 253975) (lf 878307492533633076) (lf 253975) (lf 253975)) (node (lf 140750441922736) (lf 1080969475228434476) (lf 140750441922736) (lf 140750441922736)) (node (lf 6913040425) (lf 8707529813608332689422) (lf 6913040425) (lf 6913040425)) (lf 3162395)) (node (node (lf 11745419427) (lf 1144024264971190283) (lf 11745419427) (lf 11745419427)) (node (lf 15906611405) (lf 9298167929425630068808) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762366017742) (lf 8117360107336654782484) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3539285))) (node (node (node (lf 1646727) (lf 92369446854696) (lf 1646727) (lf 1646727)) (node (lf 1466419) (lf 9371846792941266337816) (lf 1466419) (lf 1466419)) (node (lf 15101141145) (lf 655411) (lf 15101141145) (lf 15101141145)) (node (lf 17114816747) (lf 140749300564016) (lf 17114816747) (lf 17114816747))) (node (node (lf 5838725143) (lf 963877533915988008) (lf 5838725143) (lf 5838725143)) (node (lf 35738222026797) (lf 1080959578684112926) (lf 35738222026797) (lf 35738222026797)) (node (lf 17248821469) (lf 7231862344203410636812) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002305) (lf 1062958370958999622) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 158333969612824) (lf 1144021519816441908) (lf 158333969612824) (lf 158333969612824)) (node (lf 125908377215173) (lf 9298276000423524368428) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449960547) (lf 9529950222) (lf 7449960547) (lf 7449960547)) (lf 3178801)) (node (node (lf 33538393350181) (lf 1135023667417153620) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714383) (lf 1117024664016584800) (lf 16040714383) (lf 16040714383)) (node (lf 1007699) (lf 8707854076080038838292) (lf 1007699) (lf 1007699)) (lf 3342687))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 90117) (lf 90117)) (node (lf 59926672416781) (lf 1026938372113596502) (lf 59926672416781) (lf 59926672416781)) (node (lf 184724396580936) (lf 9372081019704308629600) (lf 184724396580936) (lf 184724396580936)) (node (lf 2007251) (lf 8117306067439661121562) (lf 2007251) (lf 2007251))) (node (node (lf 1646745) (lf 107214464581684) (lf 1646745) (lf 1646745)) (node (lf 1466531) (lf 1144001177240715294) (lf 1466531) (lf 1466531)) (node (lf 1117015867253227672) (lf 15839158380) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9372081034554964132026) (lf 15838576700) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14429642899) (lf 1035920282600914984) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977645) (lf 1080969474288910366) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504023779) (lf 8781388846397831544844) (lf 15504023779) (lf 15504023779)) (node (lf 141304358904001) (lf 9445723866517553774662) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1335331) (lf 1026922978950807610) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 8265042160611307880494) (lf 1630279) (lf 1630279)) (node (lf 16040943843) (lf 129751902421006) (lf 16040943843) (lf 16040943843)) (lf 3391797))) (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 61026184060943) (lf 131956428505099) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327672045589) (lf 76969840893964) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389566549) (lf 8781532969282489057306) (lf 8389566549) (lf 8389566549))) (node (node (lf 1171471) (lf 16107724956) (lf 1171471) (lf 1171471)) (node (lf 1564857) (lf 1116988375569465390) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 135802840023108) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 15972810832) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269787) (lf 1008900883859898412) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 1080973873006575656) (lf 12953575611) (lf 12953575611)) (node (lf 125909316706469) (lf 882782497342455820) (lf 125909316706469) (lf 125909316706469)) (lf 9482770504547611443392)) (node (node (lf 99517145063587) (lf 1008911878976176192) (lf 99517145063587) (lf 99517145063587)) (node (lf 1477224663142154308) (lf 9298023806540972556346) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 139104396091597) (lf 8781532962685419290638) (lf 139104396091597) (lf 139104396091597)) (lf 3350935))) (node (node (node (lf 1155205) (lf 107212853936152) (lf 1155205) (lf 1155205)) (node (lf 26941189365801) (lf 1135032463510175844) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330671253) (lf 806234503185203220) (lf 121510330671253) (lf 121510330671253)) (node (lf 991351) (lf 7231916400593078714404) (lf 991351) (lf 991351))) (node (node (lf 10403094675) (lf 963877533244899358) (lf 10403094675) (lf 10403094675)) (node (lf 3825639449) (lf 131954281513024) (lf 3825639449) (lf 3825639449)) (node (lf 9298167940976811344076) (lf 5460875833932270125068) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8658083951) (lf 8781541988576371720240) (lf 8658083951) (lf 8658083951))) (node (node (lf 121506572181645) (lf 1035923581135798318) (lf 121506572181645) (lf 121506572181645)) (node (lf 70922862567473) (lf 6862999537914772619308) (lf 70922862567473) (lf 70922862567473)) (node (lf 6912794663) (lf 1071933684510752780) (lf 6912794663) (lf 6912794663)) (lf 3244303)) (node (node (lf 8412526037914533249156) (lf 1008916277022687304) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925327) (lf 1080989267780206656) (lf 1925327) (lf 1925327)) (node (lf 13503516619794991923246) (lf 8117306064141126238228) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3260747))) (node (node (node (lf 1171591) (lf 1035935126880305176) (lf 1171591) (lf 1171591)) (node (lf 106114751766697) (lf 139654084452478) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711950551) (lf 882803944261713956) (lf 16711950551) (lf 16711950551)) (node (lf 2056315) (lf 990882084149657636) (lf 2056315) (lf 2056315))) (node (node (lf 117110136316053) (lf 783718703467708456) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622809) (lf 131956831649894) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 8117234002149041668108) (lf 1843297) (lf 1843297)) (node (lf 70927023808577) (lf 8707755023276515573828) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 105014032031887) (lf 1008913530995081268) (lf 105014032031887) (lf 105014032031887)) (node (lf 811075) (lf 1080973873275011116) (lf 811075) (lf 811075)) (node (lf 8120999977) (lf 8707556835206096961550) (lf 8120999977) (lf 8120999977)) (lf 3211553)) (node (node (lf 1384489) (lf 1008922874092453972) (lf 1384489) (lf 1384489)) (node (lf 663631) (lf 9371972920119112007752) (lf 663631) (lf 663631)) (node (lf 9372022478413690945710) (lf 1071938082557100052) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3539287)))) (node (node (node (node (lf 90119) (lf 3342701) (lf 90119) (lf 90119)) (node (lf 59927477723149) (lf 131955757768790) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698586323) (lf 1117024664419237990) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 10335420442) (lf 2056403) (lf 2056403))) (node (node (lf 122891) (lf 107215269888064) (lf 122891) (lf 122891)) (node (lf 93091568025198314593337380) (lf 1035920283741765672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 891809491229130800) (lf 1794139) (lf 1794139)) (node (lf 68727732019293) (lf 13153992772) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 7895918115861830975622) (lf 1116985075893731368) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11658630518499585720364) (lf 1144046257351671838) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 15772442787) (lf 108861046964236) (lf 15772442787) (lf 15772442787)) (node (lf 141304224751809) (lf 1071977664975962192) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1351717) (lf 131954483085370) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 8264979113515059462196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68726792478765) (lf 792711605111881742) (lf 68726792478765) (lf 68726792478765)) (lf 3408183))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122137102) (lf 1117015865977405536) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544308434414017740820) (lf 135799081926668) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852433461) (lf 1062934181703188506) (lf 7852433461) (lf 7852433461))) (node (node (lf 11745353871) (lf 138551552606332) (lf 11745353871) (lf 11745353871)) (node (lf 1564851) (lf 900818891990171700) (lf 1564851) (lf 1564851)) (node (lf 1567305453124927572) (lf 1071964470836232243) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 139105067180253) (lf 140752253354076) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 102815008792731) (lf 1035935128222482476) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325103) (lf 9298167911833444024360) (lf 12819325103) (lf 12819325103)) (node (lf 134705543946405) (lf 7305793435686459179020) (lf 134705543946405) (lf 134705543946405)) (lf 3416479)) (node (node (lf 125906229436579) (lf 1035933476740448320) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646789) (lf 8265042170506912530496) (lf 1646789) (lf 1646789)) (node (lf 139104127590573) (lf 8781541969884674048014) (lf 139104127590573) (lf 139104127590573)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 878297595049787416) (lf 10000375941) (lf 10000375941)) (node (lf 11215908654132681343016) (lf 131956831969382) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5839151175) (lf 135799618797588) (lf 5839151175) (lf 5839151175)) (node (lf 2040055) (lf 8781442902787499622436) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 1026927928028200990) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 1026930676673052744) (lf 8120705081) (lf 8120705081)) (node (lf 9298154428528259072156) (lf 639588116927201292) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304358985919) (lf 8707854091473201627184) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 120956816408716) (lf 1116988374428614702) (lf 120956816408716) (lf 120956816408716)) (node (lf 8657575985) (lf 9297969755648862617644) (lf 8657575985) (lf 8657575985)) (node (lf 1108016365720846534) (lf 8781713105571002810380) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3227925)) (node (node (lf 3154452519) (lf 1035937878545055816) (lf 3154452519) (lf 3154452519)) (node (lf 1925339) (lf 9298276011418640646208) (lf 1925339) (lf 1925339)) (node (lf 140203907735787) (lf 107762072190996) (lf 140203907735787) (lf 140203907735787)) (lf 3244369))) (node (node (node (lf 10134610055) (lf 1116999920173121560) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607917) (lf 1144050657881211000) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101239497) (lf 990890335318802468) (lf 15101239497) (lf 15101239497)) (node (lf 8389615675) (lf 11811651632) (lf 8389615675) (lf 8389615675))) (node (node (lf 7822230220957885309074) (lf 864783496760524840) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 94905178124558541550665754) (lf 1144050655263965304) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838161) (lf 6493947545257412608012) (lf 8657838161) (lf 8657838161)) (node (lf 70926889394241) (lf 1062957271447371844) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 104464276209806) (lf 1035935128759353396) (lf 104464276209806) (lf 104464276209806)) (node (lf 1859779) (lf 1080987067414741036) (lf 1859779) (lf 1859779)) (node (lf 1621351947657871400) (lf 738668408241160206) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3195173)) (node (node (lf 10920724719606218145828) (lf 1035944471856726100) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7449731143) (lf 1117024662405972040) (lf 7449731143) (lf 7449731143)) (node (lf 141303419347121) (lf 8707745989688981749780) (lf 141303419347121) (lf 141303419347121)) (lf 3293533)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 96768634421388) (lf 1135024763170685014) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698569875) (lf 806222408020246540) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 7305703371390492999706) (lf 1728691) (lf 1728691))) (node (node (lf 1269899) (lf 116561320050772) (lf 1269899) (lf 1269899)) (node (lf 134702322458773) (lf 837764099160358956) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007707) (lf 1062946277069520944) (lf 1007707) (lf 1007707)) (node (lf 70926889492541) (lf 140750642741316) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1261038683667218452) (lf 1144006673658003496) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362592303) (lf 8412490009113151242280) (lf 4362592303) (lf 4362592303)) (node (lf 59930162520101) (lf 130851279847436) (lf 59930162520101) (lf 59930162520101)) (lf 141303956250849)) (node (node (lf 55528894341157) (lf 1135014320964337722) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 8265006135112823734324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639378441399517228) (lf 882783596854083598) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3359035))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 1144037463741677664) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916693) (lf 12013649934) (lf 14295916693) (lf 14295916693)) (node (lf 16712114357) (lf 11006345252) (lf 16712114357) (lf 16712114357))) (node (node (lf 11879440525) (lf 878294296917508126) (lf 11879440525) (lf 11879440525)) (node (lf 1564823) (lf 864793393506025530) (lf 1564823) (lf 1564823)) (node (lf 139103322218715) (lf 108859637760070) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 7305793455477668479024) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6862900449933387776138) (lf 1135014320024813612) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325167) (lf 9150611973642008690728) (lf 17114325167) (lf 17114325167)) (node (lf 1099004218327990436) (lf 8781532961585907662860) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178765)) (node (node (lf 125906229469349) (lf 1116998270033264704) (lf 125906229469349) (lf 125906229469349)) (node (lf 12175328519692063621130) (lf 9371900858127027437632) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8855504637150434525356) (lf 8707854072781503954958) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3260741))) (node (node (node (lf 13221666949) (lf 900827138058944536) (lf 13221666949) (lf 13221666949)) (node (lf 1369129474381414440) (lf 1135033563021803622) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14430134423) (lf 806234503587856410) (lf 14430134423) (lf 14430134423)) (node (lf 2039929) (lf 990882084149493796) (lf 2039929) (lf 2039929))) (node (node (lf 10182981044251920580612) (lf 131954482855966) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526453) (lf 1144024266984898632) (lf 12953526453) (lf 12953526453)) (node (lf 8523620383) (lf 8117206980551277395980) (lf 8523620383) (lf 8523620383)) (node (lf 1153061709118619838) (lf 990899676335603772) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 2080595983) (lf 1144021519413788718) (lf 2080595983) (lf 2080595983)) (node (lf 106115624272048) (lf 7379562415175108132908) (lf 106115624272048) (lf 106115624272048)) (node (lf 9076870067985174806694) (lf 7231790287708884205582) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424537)) (node (node (lf 11745435815) (lf 1117002671837872200) (lf 11745435815) (lf 11745435815)) (node (lf 14832738501) (lf 9371909869724328706120) (lf 14832738501) (lf 14832738501)) (node (lf 140203907735727) (lf 7231916391796985692180) (lf 140203907735727) (lf 140203907735727)) (lf 3375445))) (node (node (node (lf 13356032135) (lf 1144021517937393688) (lf 13356032135) (lf 13356032135)) (node (lf 16174686377) (lf 8412490000317058220056) (lf 16174686377) (lf 16174686377)) (node (lf 14295834777) (lf 13154803780) (lf 14295834777) (lf 14295834777)) (node (lf 16980599019) (lf 120958090969136) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 954855489308098600) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078618) (lf 8412490003615593103390) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321745) (lf 8781343810401557757964) (lf 6510321745) (lf 6510321745)) (node (lf 141304359002361) (lf 8781641078763290329156) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 6509813785) (lf 1135006071473012788) (lf 6509813785) (lf 6509813785)) (node (lf 11953868501719538221060) (lf 1080989266438029356) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449976939) (lf 8707601871202370748430) (lf 7449976939) (lf 7449976939)) (lf 3408175)) (node (node (lf 12416589993) (lf 1117009265149542484) (lf 12416589993) (lf 12416589993)) (node (lf 7449731087) (lf 1080987070099095636) (lf 7449731087) (lf 7449731087)) (node (lf 140753663541424) (lf 1062930883168305172) (lf 140753663541424) (lf 140753663541424)) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 129753983254668) (lf 1026943869671735392) (lf 129753983254668) (lf 129753983254668)) (node (lf 51132995624981) (lf 9395658764) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131109) (lf 882790193923850266) (lf 8121131109) (lf 8121131109))) (node (node (lf 147337511018506) (lf 125354795688036) (lf 147337511018506) (lf 147337511018506)) (node (lf 9002839869819446395028) (lf 1026915283510263852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853147) (lf 891820483057057843) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672658419804) (lf 130855172161606) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416393365) (lf 864785695783780396) (lf 12416393365) (lf 12416393365)) (node (lf 4228341791) (lf 9150449844055423057960) (lf 4228341791) (lf 4228341791)) (node (lf 59930162274341) (lf 792710505600253964) (lf 59930162274341) (lf 59930162274341)) (lf 9482770506747171700960)) (node (node (lf 88255274414891845003001860) (lf 954868683447631936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453701) (lf 9371846808334429126708) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127639781) (lf 7305793436785970806798) (lf 139104127639781) (lf 139104127639781)) (lf 3522875))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 1071953480082833550) (lf 131956697751652) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832803989) (lf 1112497969141694478) (lf 14832803989) (lf 14832803989)) (node (lf 16443547861) (lf 120957285662756) (lf 16443547861) (lf 16443547861))) (node (node (lf 1204243) (lf 878307491057238046) (lf 1204243) (lf 1204243)) (node (lf 2023575) (lf 900825489059938368) (lf 2023575) (lf 2023575)) (node (lf 123709890928797) (lf 120958292295760) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609606910172) (lf 8781532981377116962864) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8043618172539877081226) (lf 900827139535339566) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592305) (lf 9298275998224501112872) (lf 4362592305) (lf 4362592305)) (node (lf 7449927779) (lf 8781541968785162420236) (lf 7449927779) (lf 7449927779)) (lf 3293453)) (node (node (lf 125906229436549) (lf 1144019867797536832) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925325) (lf 1080987068756918336) (lf 1925325) (lf 1925325)) (node (lf 1957999) (lf 90169885884436) (lf 1957999) (lf 1957999)) (lf 3227975))) (node (node (node (lf 2617368583) (lf 1008889888743620632) (lf 2617368583) (lf 2617368583)) (node (lf 132503030849705) (lf 136355549569144) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430150857) (lf 98416626106394) (lf 14430150857) (lf 14430150857)) (node (lf 17249018101) (lf 882795692287361060) (lf 17249018101) (lf 17249018101))) (node (node (lf 117110136283283) (lf 1144001176099864606) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526441) (lf 1144037461124431968) (lf 12953526441) (lf 12953526441)) (node (lf 12913288357932333449294) (lf 6051198665889813790732) (lf 12913288357932333449294) (lf 12913288357932333449294)) (node (lf 70927023841401) (lf 990900775847247932) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 253967) (lf 900818890849321012) (lf 253967) (lf 253967)) (node (lf 1153027620231119024) (lf 9150449846254446313516) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8121016393) (lf 6051225688587089690638) (lf 8121016393) (lf 8121016393)) (lf 3195163)) (node (node (lf 15503515811) (lf 1144024265844047944) (lf 15503515811) (lf 15503515811)) (node (lf 14832738445) (lf 9371954905720602493000) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762366017710) (lf 8707655917696434176020) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3359063))) (node (node (node (lf 1253509) (lf 107213659275304) (lf 1253509) (lf 1253509)) (node (lf 434227) (lf 1080987066072563736) (lf 434227) (lf 434227)) (node (lf 16711950489) (lf 1466448) (lf 16711950489) (lf 16711950489)) (node (lf 17114816731) (lf 13153894460) (lf 17114816731) (lf 17114816731))) (node (node (lf 84023517438318590189256710) (lf 1008898684836642856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 68723839311931) (lf 7084360459103108497438) (lf 68723839311931) (lf 68723839311931)) (node (lf 17181712604) (lf 7305649320498383061004) (lf 17181712604) (lf 17181712604)) (node (lf 141304358969585) (lf 1071965570347958342) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 158336117096472) (lf 878307492936286266) (lf 158336117096472) (lf 158336117096472)) (node (lf 7822338331541218279556) (lf 9372062976718496792620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8255299691) (lf 107761669537806) (lf 8255299691) (lf 8255299691)) (lf 3211569)) (node (node (lf 26941055082509) (lf 1144030862913814612) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791076936) (lf 1135039062526099552) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 111830139851395718072385586) (lf 90170288537626) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (node (lf 33538124849165) (lf 1026938375871692886) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839167571) (lf 1080990369707769956) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 96767358402586) (lf 2007219) (lf 2007219))) (node (node (lf 1646761) (lf 102265051504698) (lf 1646761) (lf 1646761)) (node (lf 1466515) (lf 864783497901375528) (lf 1466515) (lf 1466515)) (node (lf 1117010369560772760) (lf 16577839214) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2072701) (lf 15972810812) (lf 2072701) (lf 2072701))) (node (node (lf 10671546503) (lf 1035935127954047016) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311925) (lf 9371846796239801221150) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772459235) (lf 96766418878476) (lf 15772459235) (lf 15772459235)) (node (lf 141304358772929) (lf 8781713137456840015942) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 11208532131) (lf 1035930178205564986) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 9371846805035894243374) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846282987) (lf 130851414065166) (lf 16846282987) (lf 16846282987)) (lf 3506485))) (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (node (lf 61027123585039) (lf 131956428857440) (lf 61027123585039) (lf 61027123585039)) (node (lf 64327135043605) (lf 882803942651101196) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566517) (lf 9445615755937240875034) (lf 8389566517) (lf 8389566517))) (node (node (lf 9961593097067773902854) (lf 136349911965816) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1515687) (lf 1135002774078980142) (lf 1515687) (lf 1515687)) (node (lf 68725718605909) (lf 990899676335603763) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792886373586534460) (lf 17180917840) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10404368998033136959498) (lf 1026915282369413164) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953575599) (lf 9150485872852442087464) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079493) (lf 891789696731414540) (lf 134706081079493) (lf 134706081079493)) (lf 9482761497348356702400)) (node (node (lf 125905424130211) (lf 1008913531800387648) (lf 125905424130211) (lf 125905424130211)) (node (lf 13490512069) (lf 9371846811632964010042) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091565) (lf 891790796914212878) (lf 139104396091565) (lf 139104396091565)) (lf 3375425))) (node (node (node (lf 1220741) (lf 878288798956634136) (lf 1220741) (lf 1220741)) (node (lf 35737416622125) (lf 1144039659006836836) (lf 35737416622125) (lf 35737416622125)) (node (lf 134705007206549) (lf 12013699092) (lf 134705007206549) (lf 134705007206549)) (node (lf 1040503) (lf 7305703376888051138596) (lf 1040503) (lf 1040503))) (node (node (lf 14161191059) (lf 1008893187278503966) (lf 14161191059) (lf 14161191059)) (node (lf 8120639541) (lf 1116998271174115392) (lf 8120639541) (lf 8120639541)) (node (lf 8265136760400524181660) (lf 6051171644292049518604) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8523735103) (lf 990888681219424304) (lf 8523735103) (lf 8523735103))) (node (node (lf 86321998758028) (lf 1035935128356700206) (lf 86321998758028) (lf 86321998758028)) (node (lf 8657575997) (lf 7084360466799689891884) (lf 8657575997) (lf 8657575997)) (node (lf 131407143526599) (lf 1152998479011381260) (lf 131407143526599) (lf 131407143526599)) (lf 3260687)) (node (node (lf 8412526040113556504708) (lf 1008916280780783688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695883) (lf 1117024661869101120) (lf 1695883) (lf 1695883)) (node (lf 13503584176538449985582) (lf 8781388850795878055956) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342667))) (node (node (node (lf 1237127) (lf 131951597019160) (lf 1237127) (lf 1237127)) (node (lf 11879686313) (lf 1135043454868357240) (lf 11879686313) (lf 11879686313)) (node (lf 15101255833) (lf 891811143516471332) (lf 15101255833) (lf 15101255833)) (node (lf 8523849851) (lf 1071946878650286116) (lf 8523849851) (lf 8523849851))) (node (node (lf 117110136348821) (lf 878297596123529256) (lf 117110136348821) (lf 117110136348821)) (node (lf 9150449853405299277976) (lf 1117019161895043174) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510321745) (lf 8781316788803793485836) (lf 6510321745) (lf 6510321745)) (node (lf 70927023611969) (lf 8781541999571487998020) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 855771350710796430) (lf 1026919680415924276) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1614019) (lf 9371846803936382615596) (lf 1614019) (lf 1614019)) (node (lf 6778593321) (lf 8781343811501069385742) (lf 6778593321) (lf 6778593321)) (lf 3277089)) (node (node (lf 3288670247) (lf 1008922877850550356) (lf 3288670247) (lf 3288670247)) (node (lf 7449747535) (lf 1080990367828721736) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363565) (lf 7305793440084505690132) (lf 141303419363565) (lf 141303419363565)) (lf 3178845)))) (node (node (node (node (lf 155655) (lf 3162479) (lf 155655) (lf 155655)) (node (lf 130304007577765) (lf 131955758227542) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 1135043461646352504) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 120956614574106) (lf 2056371) (lf 2056371))) (node (node (lf 221195) (lf 109961632899144) (lf 221195) (lf 221195)) (node (lf 93091568025198314593337364) (lf 131952670900264) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 761947) (lf 1112497971423395888) (lf 761947) (lf 761947)) (node (lf 68727731888189) (lf 120959433146436) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1253401) (lf 1116999921246863400) (lf 1253401) (lf 1253401)) (node (lf 11658900736126696718380) (lf 9372080983420424912926) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 8634112179769926238370) (lf 9395896332) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224686305) (lf 1153042459476590672) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 29140078370853) (lf 1116994971498381370) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 1080966177230372916) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792429613) (lf 8117360104038119899150) (lf 68726792429613) (lf 68726792429613)) (lf 3424567))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 131403519221927) (lf 1135030260728823904) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308438262509764628) (lf 990890333708189708) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980582645) (lf 1071941381092147226) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892837519) (lf 139648446849150) (lf 13892837519) (lf 13892837519)) (node (lf 1466535) (lf 1008905283047260212) (lf 1466535) (lf 1466535)) (node (lf 1567320846489067610) (lf 1112519962998456388) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141304224719085) (lf 140753327095916) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 120407194837147) (lf 131952939196460) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325087) (lf 9371954888128416448552) (lf 12819325087) (lf 12819325087)) (node (lf 1099008066820260036) (lf 882782498147827724) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3514795)) (node (node (lf 99517413531813) (lf 1035935129564659776) (lf 99517413531813) (lf 99517413531813)) (node (lf 745551) (lf 1080973874617188416) (lf 745551) (lf 745551)) (node (lf 130307497500845) (lf 9445624756539425865742) (lf 130307497500845) (lf 130307497500845)) (lf 3178821))) (node (node (node (lf 11074117765) (lf 878304192119652376) (lf 11074117765) (lf 11074117765)) (node (lf 1369121227842879528) (lf 1117019160754192486) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5839052823) (lf 990890334245060628) (lf 5839052823) (lf 5839052823)) (node (lf 2089207) (lf 882795691481989156) (lf 2089207) (lf 2089207))) (node (node (lf 7748434236364146507923) (lf 1035914785042776094) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825541145) (lf 131954818383944) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976408625308) (lf 7231763265011608305676) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358887615) (lf 8781641067768174051376) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 990878240020267148) (lf 1116999921649516590) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 96718788228421268288241712) (lf 7084387488397454164012) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1108016365720846502) (lf 6051198666989325418510) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3227927)) (node (node (lf 6912548903) (lf 131954818244680) (lf 6912548903) (lf 6912548903)) (node (lf 1794187) (lf 9372062987713613070400) (lf 1794187) (lf 1794187)) (node (lf 140203907735783) (lf 108861583835156) (lf 140203907735783) (lf 140203907735783)) (lf 3260753))) (node (node (node (lf 11208351879) (lf 1134990678310223896) (lf 11208351879) (lf 11208351879)) (node (lf 16174686381) (lf 1144052853146370172) (lf 16174686381) (lf 16174686381)) (node (lf 16711950549) (lf 1112510065246175268) (lf 16711950549) (lf 16711950549)) (node (lf 8523833451) (lf 107763951239216) (lf 8523833451) (lf 8523833451))) (node (node (lf 7822230218758660702340) (lf 878307491728326696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11585104751532957909018) (lf 1144052854287220860) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 794705) (lf 7231817308207136849932) (lf 794705) (lf 794705)) (node (lf 70926620958785) (lf 1071964470836330564) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 104464276177038) (lf 131953476067380) (lf 104464276177038) (lf 104464276177038)) (node (lf 1613893) (lf 9150593961442522431532) (lf 1613893) (lf 1613893)) (node (lf 1621361843396739112) (lf 7231862345302922264590) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3227941)) (node (node (lf 11342766245) (lf 1035944475614822484) (lf 11342766245) (lf 11342766245)) (node (lf 5302181903) (lf 1144046260170244168) (lf 5302181903) (lf 5302181903)) (node (lf 140753663541484) (lf 8781532965983954173972) (lf 140753663541484) (lf 140753663541484)) (lf 3342685)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 129754184655012) (lf 1135024766928781398) (lf 129754184655012) (lf 129754184655012)) (node (lf 8043744303020015894674) (lf 1112467182681440268) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056518695862450) (lf 792718202181648410) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1155085) (lf 117660831678550) (lf 1155085) (lf 1155085)) (node (lf 828761849185206420) (lf 864785696924631084) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 745499) (lf 1112518862144634928) (lf 745499) (lf 745499)) (node (lf 70926889361469) (lf 13288210502) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10268893333) (lf 1144021519011135528) (lf 10268893333) (lf 10268893333)) (node (lf 4362592287) (lf 8264925063722461151272) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 140746884644876) (lf 7315693637) (lf 7315693637)) (lf 141303956250817)) (node (node (lf 88253503491431971867082756) (lf 1144021520219095098) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 1080969475765305396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788191944845590572) (lf 891790796243042318) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391803))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 131404458745999) (lf 1035953267949748324) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510330785941) (lf 16577052686) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549861) (lf 107763145932836) (lf 16980549861) (lf 16980549861))) (node (node (lf 1450127) (lf 878297595452440606) (lf 1450127) (lf 1450127)) (node (lf 2023615) (lf 900822190525055034) (lf 2023615) (lf 2023615)) (node (lf 123709890977949) (lf 135802974240838) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345131228) (lf 882802289357127728) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8043492070650799079562) (lf 1144008872681259052) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325151) (lf 1080990365681238056) (lf 17114325151) (lf 17114325151)) (node (lf 9003074083391570215076) (lf 9445615748240659480588) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195149)) (node (node (lf 125905424130181) (lf 1116999922857476160) (lf 125905424130181) (lf 125905424130181)) (node (lf 1695949) (lf 1080981571198697536) (lf 1695949) (lf 1695949)) (node (lf 9298240007368015970476) (lf 8781713106670514438158) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3293509))) (node (node (node (lf 13221798021) (lf 954870333587488792) (lf 13221798021) (lf 13221798021)) (node (lf 97318524526761) (lf 1144040758518464614) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430036119) (lf 12013748250) (lf 14430036119) (lf 14430036119)) (node (lf 8658034805) (lf 1062939679261163556) (lf 8658034805) (lf 8658034805))) (node (node (lf 10182981059645083369476) (lf 1116979578335592478) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416622761) (lf 131956428996704) (lf 12416622761) (lf 12416622761)) (node (lf 8523571287) (lf 8707502790911056789516) (lf 8523571287) (lf 8523571287)) (node (lf 1153061708850118846) (lf 1062957271447273532) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 253979) (lf 878304193998700596) (lf 253979) (lf 253979)) (node (lf 1153027620231119024) (lf 8265006130714777223212) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8121016421) (lf 666610815545278478) (lf 8121016421) (lf 8121016421)) (lf 3490073)) (node (node (lf 11342766215) (lf 1135017066589290568) (lf 11342766215) (lf 11342766215)) (node (lf 15906480325) (lf 1080987069293789256) (lf 15906480325) (lf 15906480325)) (node (lf 132507191861423) (lf 7305703368091958116372) (lf 132507191861423) (lf 132507191861423)) (lf 3391829))) (node (node (node (lf 1253511) (lf 86871888715806) (lf 1253511) (lf 1253511)) (node (lf 16174817457) (lf 9150395792063801491480) (lf 16174817457) (lf 16174817457)) (node (lf 16711852185) (lf 13289021510) (lf 16711852185) (lf 16711852185)) (node (lf 16980599003) (lf 129754184122416) (lf 16980599003) (lf 16980599003))) (node (node (lf 2080579607) (lf 954870334661230632) (lf 2080579607) (lf 2080579607)) (node (lf 137451504287898) (lf 1080958479172468766) (lf 137451504287898) (lf 137451504287898)) (node (lf 8657838173) (lf 90169349013516) (lf 8657838173) (lf 8657838173)) (node (lf 141304359002353) (lf 8781713136357328388164) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 6510092319) (lf 1135014320561684532) (lf 6510092319) (lf 6510092319)) (node (lf 11953940559313576148996) (lf 1080990365949673516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742819) (lf 9445471634152094990350) (lf 7315742819) (lf 7315742819)) (lf 3440943)) (node (node (lf 828759099802173604) (lf 1117009268907638868) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16040714439) (lf 1080987070233313366) (lf 16040714439) (lf 16040714439)) (node (lf 140753663525040) (lf 1071938082557263892) (lf 140753663525040) (lf 140753663525040)) (lf 3293535)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 1062946280693858444) (lf 1026943873429831776) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 46734814781461) (lf 12013633548) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131093) (lf 1071941381091983386) (lf 8121131093) (lf 8121131093))) (node (node (lf 1206988890263601156) (lf 125357413072996) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1098977826827436180) (lf 1116987276057837612) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14698569883) (lf 891820490371940420) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792889672658419772) (lf 140750776959046) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1253525) (lf 878307491996762156) (lf 1253525) (lf 1253525)) (node (lf 8523341883) (lf 9371810772940340330536) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076771388835266596) (lf 8117360102938608271372) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 9482770506747171700928)) (node (node (lf 88255274414894044026257412) (lf 954870336271843392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899528773) (lf 9298167918430513791028) (lf 4899528773) (lf 4899528773)) (node (lf 139104396091621) (lf 882783597659455502) (lf 139104396091621) (lf 139104396091621)) (lf 3195197))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176731410574) (lf 1117018061242564708) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16443416773) (lf 990890333842407438) (lf 16443416773) (lf 16443416773)) (node (lf 16443547829) (lf 129753378816036) (lf 16443547829) (lf 16443547829))) (node (node (lf 1543675923) (lf 900827138461597726) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361316282518) (lf 963875883843240000) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218701) (lf 135804450734160) (lf 139103322218701) (lf 139103322218701)) (node (lf 1139548161054703836) (lf 891809488611885104) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 86322065875085) (lf 954870335063883822) (lf 86322065875085) (lf 86322065875085)) (node (lf 8657575999) (lf 9372080988917983051816) (lf 8657575999) (lf 8657575999)) (node (lf 6913024071) (lf 9445624755439914237964) (lf 6913024071) (lf 6913024071)) (lf 3326221)) (node (node (lf 6641602578041397330052) (lf 1144021520621748288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679499) (lf 9150593972437638709312) (lf 1679499) (lf 1679499)) (node (lf 69826438324271) (lf 738671706776043540) (lf 69826438324271) (lf 69826438324271)) (lf 3490121))) (node (node (node (lf 4764852231) (lf 1008913529116033048) (lf 4764852231) (lf 4764852231)) (node (lf 12953460911) (lf 138554572365948) (lf 12953460911) (lf 12953460911)) (node (lf 16711868629) (lf 135800021450778) (lf 16711868629) (lf 16711868629)) (node (lf 16712114361) (lf 8117450188125295378468) (lf 16712114361) (lf 16712114361))) (node (node (lf 99516339658901) (lf 1144021518340046878) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526425) (lf 1035953269090599012) (lf 12953526425) (lf 12953526425)) (node (lf 12913153246644708950046) (lf 81373255860236) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 70927023841377) (lf 1071965570347876412) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 516127) (lf 900827139937992756) (lf 516127) (lf 516127)) (node (lf 140750441873584) (lf 9298023798844391161900) (lf 140750441873584) (lf 140750441873584)) (node (lf 8121016361) (lf 84671925010446) (lf 8121016361) (lf 8121016361)) (lf 3277083)) (node (node (lf 15503581351) (lf 1144024264971190339) (lf 15503581351) (lf 15503581351)) (node (lf 15906480269) (lf 8486529204579442917448) (lf 15906480269) (lf 15906480269)) (node (lf 8855513644349823500462) (lf 8781442893991406600212) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408215))) (node (node (node (lf 1384581) (lf 94568470110252) (lf 1384581) (lf 1384581)) (node (lf 483379) (lf 783713207050420254) (lf 483379) (lf 483379)) (node (lf 16711753881) (lf 2023504) (lf 16711753881) (lf 16711753881)) (node (lf 17114816699) (lf 13288128572) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671562903) (lf 1008913530189774888) (lf 10671562903) (lf 10671562903)) (node (lf 33539064504365) (lf 7084387480700872769566) (lf 33539064504365) (lf 33539064504365)) (node (lf 6913040483) (lf 738667310071709708) (lf 6913040483) (lf 6913040483)) (node (lf 141304358969569) (lf 1153030364848586822) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 158336117375006) (lf 900827140340645946) (lf 158336117375006) (lf 158336117375006)) (node (lf 8412634141899923931268) (lf 9372080991117006307372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040960235) (lf 108861181181966) (lf 16040960235) (lf 16040960235)) (lf 3260721)) (node (node (lf 59926672416805) (lf 1144030866671910996) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513262256791076936) (lf 1144046261780856928) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023669) (lf 7231862351899992031258) (lf 2023669) (lf 2023669)) (lf 3162467))))) (node (node (node (node (node (lf 286725) (lf 3195245) (lf 286725) (lf 286725)) (node (lf 59927477723173) (lf 1035945571368353878) (lf 59927477723173) (lf 59927477723173)) (node (lf 6107603027) (lf 9150621013826612281444) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 107762474844186) (lf 2056439) (lf 2056439))) (node (node (lf 900812294652477572) (lf 107214867234874) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 1482805) (lf 900812294920405032) (lf 1482805) (lf 1482805)) (node (lf 1117015867253129368) (lf 17181892736) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889607277) (lf 17180917820) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 14429708439) (lf 131952670761000) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311917) (lf 1080987066475216926) (lf 68723839311917) (lf 68723839311917)) (node (lf 15369789603) (lf 9395732492) (lf 15369789603) (lf 15369789603)) (node (lf 141304224751857) (lf 9445804931310846591046) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15235063971) (lf 1035935129162006586) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848834) (lf 1080987067548958766) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941613) (lf 7231916388498450808846) (lf 1941613) (lf 1941613)) (lf 3522869))) (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 11142112670088899641358) (lf 131956429316192) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12544308438262509879364) (lf 1112497969007476748) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852564565) (lf 891797393983979546) (lf 7852564565) (lf 7852564565))) (node (node (lf 9961593105863866925062) (lf 136352529350776) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1515671) (lf 837768497206870068) (lf 1515671) (lf 1515671)) (node (lf 68725987057749) (lf 990899682174271556) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768237) (lf 129757136912476) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10404369013426501148682) (lf 1026927928967725100) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12953575583) (lf 9371846801737359360040) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079461) (lf 990868890009960460) (lf 134706081079461) (lf 134706081079461)) (lf 3252619)) (node (node (lf 99517413499043) (lf 1026926277485690944) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 1080987068354265146) (lf 13490512069) (lf 13490512069)) (node (lf 132507057627309) (lf 8117459183229922230286) (lf 132507057627309) (lf 132507057627309)) (lf 3440961))) (node (node (node (lf 1351813) (lf 756688309610414104) (lf 1351813) (lf 1351813)) (node (lf 35737416622121) (lf 1144039662764933220) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002017000365523092) (lf 882803943187972116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974951) (lf 792723699739787300) (lf 974951) (lf 974951))) (node (node (lf 10403111059) (lf 1008913529518686238) (lf 10403111059) (lf 10403111059)) (node (lf 4362543145) (lf 1135012669683630144) (lf 4362543145) (lf 4362543145)) (node (lf 9298167940976811344028) (lf 78074720927756) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 115457138711704186634747966) (lf 1062946276331094064) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 990878240020267148) (lf 131953073414190) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362543153) (lf 7379508371979579588652) (lf 4362543153) (lf 4362543153)) (node (lf 131407143526567) (lf 8707854071681992327180) (lf 131407143526567) (lf 131407143526567)) (lf 3326223)) (node (node (lf 8412526040113757855876) (lf 1026930679290298440) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794243) (lf 1135039060378615872) (lf 1794243) (lf 1794243)) (node (lf 13503584176538181550126) (lf 96766955749396) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3178833))) (node (node (node (lf 1368199) (lf 131954482806808) (lf 1368199) (lf 1368199)) (node (lf 132503030833321) (lf 1135043458626453624) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711868617) (lf 98417297195044) (lf 16711868617) (lf 16711868617)) (node (lf 8389615723) (lf 1153011673150914596) (lf 8389615723) (lf 8389615723))) (node (node (lf 6641530511650192507012) (lf 878300894658461736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1531963) (lf 136355549249656) (lf 1531963) (lf 1531963)) (node (lf 8657838173) (lf 6051225687487578062860) (lf 8657838173) (lf 8657838173)) (node (lf 70926889590881) (lf 9445624786226239815748) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 87421510402190) (lf 1026927929504596020) (lf 87421510402190) (lf 87421510402190)) (node (lf 1630403) (lf 8412724198492798189612) (lf 1630403) (lf 1630403)) (node (lf 8120770601) (lf 90169483231246) (lf 8120770601) (lf 8120770601)) (lf 3293473)) (node (node (lf 3288670245) (lf 1026937272601968724) (lf 3288670245) (lf 3288670245)) (node (lf 5436465167) (lf 9150620998433449492552) (lf 5436465167) (lf 5436465167)) (node (lf 132507192107185) (lf 882786896194338836) (lf 132507192107185) (lf 132507192107185)) (lf 3195229)))) (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (node (lf 130304007577741) (lf 1117010364661170262) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698602707) (lf 1144050660901109880) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 140747824168986) (lf 1859795) (lf 1859795))) (node (node (lf 1155211) (lf 109964250284104) (lf 1155211) (lf 1155211)) (node (lf 93091568007182266614972436) (lf 1116985077034582056) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6241869851) (lf 1112510066051481648) (lf 6241869851) (lf 6241869851)) (node (lf 70926889558125) (lf 129755526299716) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1677910037) (lf 1134999474403246120) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 7084324435803647606824) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 120955675049996) (lf 1876069) (lf 1876069)) (node (lf 141304224686273) (lf 8781713149551467921500) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 55528357437477) (lf 1116999922454822970) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489772093634) (lf 9297996781644673400884) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1639378441399517284) (lf 8707655914397899292686) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3506487))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 131404458762415) (lf 1135030264486920288) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832804051) (lf 806225706689396750) (lf 14832804051) (lf 14832804051)) (node (lf 16712114405) (lf 1153006175592775706) (lf 16712114405) (lf 16712114405))) (node (node (lf 7600842271574514024582) (lf 139651064234110) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466519) (lf 131953476206644) (lf 1466519) (lf 1466519)) (node (lf 1567320846287716436) (lf 108857020432435) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 141304224719069) (lf 882802288551755824) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 102815008776339) (lf 131954482970668) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325179) (lf 8486529186987256873000) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260004) (lf 8117450174931155845132) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3547567)) (node (node (lf 95119098552453) (lf 131954281373760) (lf 95119098552453) (lf 95119098552453)) (node (lf 876623) (lf 9371846814931498893376) (lf 876623) (lf 876623)) (node (lf 9298240007368016167116) (lf 990869989521752078) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3195205))) (node (node (node (lf 13221601413) (lf 864774700667502616) (lf 13221601413) (lf 13221601413)) (node (lf 1369129474381430828) (lf 1117019164512288870) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12618104419007622332438) (lf 1062947928283119636) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023655) (lf 891802890870947876) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 1035935127282958366) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 1117002669220626504) (lf 8120639529) (lf 8120639529)) (node (lf 8523620439) (lf 7305550241306580729868) (lf 8523620439) (lf 8523620439)) (node (lf 1153061709118619886) (lf 8781713125362212110384) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 120956816359564) (lf 1135002772938129454) (lf 120956816359564) (lf 120956816359564)) (node (lf 141300197744817) (lf 7379535393577343860780) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108012517094375590) (lf 81373390077966) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375385)) (node (node (lf 6912598055) (lf 131954818703432) (lf 6912598055) (lf 6912598055)) (node (lf 1925259) (lf 9372081002112122585152) (lf 1925259) (lf 1925259)) (node (lf 132507192058031) (lf 9932767252) (lf 132507192058031) (lf 132507192058031)) (lf 3293521))) (node (node (node (lf 13355835527) (lf 1135014318682636312) (lf 13355835527) (lf 13355835527)) (node (lf 12953460905) (lf 1144052856904466556) (lf 12953460905) (lf 12953460905)) (node (lf 15101239449) (lf 12013928496) (lf 15101239449) (lf 15101239449)) (node (lf 8523833403) (lf 108863462883376) (lf 8523833403) (lf 8523833403))) (node (node (lf 7822230220957683957892) (lf 900812293779554344) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 104466155454618) (lf 6420241643651337650206) (lf 104466155454618) (lf 104466155454618)) (node (lf 1056865) (lf 693631313797922828) (lf 1056865) (lf 1056865)) (node (lf 14167680482238421270592) (lf 1153029265336959044) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 855771350710796430) (lf 131954483036212) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 55531042054213) (lf 9298167914032467279916) (lf 55531042054213) (lf 55531042054213)) (node (lf 1621361843262521384) (lf 738668409583337486) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3309861)) (node (node (lf 11879653541) (lf 131955623551060) (lf 11879653541) (lf 11879653541)) (node (lf 909391) (lf 9372062992111659581512) (lf 909391) (lf 909391)) (node (lf 132507124990128) (lf 891794095449096212) (lf 132507124990128) (lf 132507124990128)) (lf 3162463)))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1138821) (lf 1138821)) (node (lf 1062946280693858444) (lf 1144031962425442390) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 806229005090111500) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 8707655920994969059354) (lf 2007157) (lf 2007157))) (node (node (lf 147335430619140) (lf 123155772432480) (lf 147335430619140) (lf 147335430619140)) (node (lf 1098979476296319140) (lf 900814493943660588) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853203) (lf 107764152565820) (lf 14832853203) (lf 14832853203)) (node (lf 68727329366109) (lf 120959567364166) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268893333) (lf 878300894926897196) (lf 10268893333) (lf 10268893333)) (node (lf 8523358271) (lf 8265006128515753967656) (lf 8523358271) (lf 8523358271)) (node (lf 7315693605) (lf 7231916387398939181068) (lf 7315693605) (lf 7315693605)) (lf 141303956119745)) (node (node (lf 88255274414894044227608610) (lf 900825487919087680) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466157489704943750) (lf 9298023803242437673012) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399468076) (lf 990869989521588238) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3440955))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 855780697969049742) (lf 1035953271707844708) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832804037) (lf 882803942785318926) (lf 14832804037) (lf 14832804037)) (node (lf 16980549845) (lf 108862657576996) (lf 16980549845) (lf 16980549845))) (node (node (lf 1450125) (lf 878300893987373086) (lf 1450125) (lf 1450125)) (node (lf 1368215) (lf 131953878859834) (lf 1368215) (lf 1368215)) (node (lf 139103053766813) (lf 1112510067527876678) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975724) (lf 8117450194722365145136) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8043618172539944263818) (lf 878300895061114926) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9371810785588751483038) (lf 9150620980841263448104) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1099008066820014244) (lf 891789697402585100) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3244301)) (node (node (lf 99517413499013) (lf 1135012668542779456) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679555) (lf 8412724209487914467392) (lf 1679555) (lf 1679555)) (node (lf 9298226494919463764140) (lf 6051225691885624573972) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342661))) (node (node (node (lf 1105927) (lf 963853892469833752) (lf 1105927) (lf 1105927)) (node (lf 106114751783081) (lf 1144040762276560998) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108003719927611542) (lf 882803943590625306) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8658034745) (lf 1071946878650122276) (lf 8658034745) (lf 8658034745))) (node (node (lf 99516071190675) (lf 1116999920575774750) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622745) (lf 1117015863360159840) (lf 12416622745) (lf 12416622745)) (node (lf 8523571231) (lf 8781289767206029213708) (lf 8523571231) (lf 8523571231)) (node (lf 1148555360443678910) (lf 1071964470836232252) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2080563215) (lf 864790093830291508) (lf 2080563215) (lf 2080563215)) (node (lf 140750441922744) (lf 8486367059599694495788) (lf 140750441922744) (lf 140750441922744)) (node (lf 6913040457) (lf 8117234003248553295886) (lf 6913040457) (lf 6913040457)) (lf 3522841)) (node (node (lf 15503532199) (lf 1135017070347386952) (lf 15503532199) (lf 15503532199)) (node (lf 13758931085) (lf 9150593976835685220424) (lf 13758931085) (lf 13758931085)) (node (lf 140203773452463) (lf 792714903646765076) (lf 140203773452463) (lf 140203773452463)) (lf 3490133))) (node (node (node (lf 1384583) (lf 107212988186654) (lf 1384583) (lf 1384583)) (node (lf 8855301943827497320616) (lf 9371810764144247308312) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711950537) (lf 16577511494) (lf 16711950537) (lf 16711950537)) (node (lf 16980598971) (lf 130853695766576) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 963862688562855976) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026805) (lf 9371720695450234617886) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838161) (lf 738667308729532428) (lf 8657838161) (lf 8657838161)) (node (lf 141304359002337) (lf 990900775847329862) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 6510092313) (lf 1144013270727770164) (lf 6510092313) (lf 6510092313)) (node (lf 11953940565910645915652) (lf 1117024660526923820) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255283307) (lf 96766553096206) (lf 8255283307) (lf 8255283307)) (lf 3457327)) (node (node (lf 1417261) (lf 1135023663659057236) (lf 1417261) (lf 1417261)) (node (lf 13893165199) (lf 9150621006130030886998) (lf 13893165199) (lf 13893165199)) (node (lf 1007733) (lf 1153002877057892372) (lf 1007733) (lf 1007733)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 1035951068926492768) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 9396215820) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131061) (lf 7305793443383040573466) (lf 8121131061) (lf 8121131061))) (node (node (lf 11611119757) (lf 126456924700774) (lf 11611119757) (lf 11611119757)) (node (lf 93696104730989123072213014) (lf 1144008873822109740) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846119067) (lf 1112497972765573188) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672658288700) (lf 14764703824) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416393365) (lf 900827139401121836) (lf 12416393365) (lf 12416393365)) (node (lf 4228243487) (lf 8412616109902717845544) (lf 4228243487) (lf 4228243487)) (node (lf 130307497681093) (lf 8707655913298387664908) (lf 130307497681093) (lf 130307497681093)) (lf 9482770506747171569856)) (node (node (lf 88255274414894044227608580) (lf 963875882702389312) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5436416071) (lf 8265006138411358617658) (lf 5436416071) (lf 5436416071)) (node (lf 132507057823949) (lf 8117450176030667472910) (lf 132507057823949) (lf 132507057823949)) (lf 3277117))) (node (node (node (lf 4630683653) (lf 3277185) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715618958) (lf 1117018065000661092) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295802005) (lf 1062927584633184270) (lf 14295802005) (lf 14295802005)) (node (lf 16443416757) (lf 140748495257636) (lf 16443416757) (lf 16443416757))) (node (node (lf 1812111379) (lf 954849991749959710) (lf 1812111379) (lf 1812111379)) (node (lf 4362543157) (lf 1008911880117026880) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218653) (lf 129754385449040) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609204256988) (lf 8117459201921619902512) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 121506572230805) (lf 1008913530592428078) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362575929) (lf 7084333445201925619756) (lf 4362575929) (lf 4362575929)) (node (lf 7449927751) (lf 990868890010124300) (lf 7449927751) (lf 7449927751)) (lf 3162383)) (node (node (lf 8412526040113757855906) (lf 954873085252239432) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1695939) (lf 9298167925027583557696) (lf 1695939) (lf 1695939)) (node (lf 69826438291503) (lf 7231862348601457147924) (lf 69826438291503) (lf 69826438291503)) (lf 3162443))) (node (node (node (lf 4764917767) (lf 1026927927625547800) (lf 4764917767) (lf 4764917767)) (node (lf 132504104607919) (lf 138554572824700) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150809) (lf 1062947928685772826) (lf 14430150809) (lf 14430150809)) (node (lf 17249018041) (lf 8781532974780047196196) (lf 17249018041) (lf 17249018041))) (node (node (lf 117108525703317) (lf 774711504212951080) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711688377) (lf 131956697432164) (lf 16711688377) (lf 16711688377)) (node (lf 12913288357932333383710) (lf 666609714691473420) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 70927023841345) (lf 891820483728162884) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 2080595983) (lf 954870335466537012) (lf 2080595983) (lf 2080595983)) (node (lf 565315) (lf 9371810775139363586092) (lf 565315) (lf 565315)) (node (lf 6912811049) (lf 7231817309306648477710) (lf 6912811049) (lf 6912811049)) (lf 3326235)) (node (node (lf 15503515783) (lf 1144024269602144328) (lf 15503515783) (lf 15503515783)) (node (lf 1695823) (lf 1080989268317077576) (lf 1695823) (lf 1695823)) (node (lf 9372026984762365821102) (lf 882786895388966932) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3424599))) (node (node (node (lf 1646725) (lf 107213927710764) (lf 1646725) (lf 1646725)) (node (lf 1482931) (lf 1026907586928869406) (lf 1482931) (lf 1482931)) (node (lf 1117015867253227720) (lf 14765416540) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16846250171) (lf 655420) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429659287) (lf 1026913083346157608) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860085) (lf 9371783745845017919518) (lf 68723570860085) (lf 68723570860085)) (node (lf 7181475939) (lf 8117306059743079727116) (lf 7181475939) (lf 7181475939)) (node (lf 141304358969537) (lf 8707854103567829532742) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1297089473536049176) (lf 1008908580441292858) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8412670170696942895236) (lf 9150422825756193669166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726115) (lf 9530114062) (lf 15906726115) (lf 15906726115)) (lf 3309873)) (node (node (lf 33538393350157) (lf 1008923973604081750) (lf 33538393350157) (lf 33538393350157)) (node (lf 184723389923400) (lf 9298276029010826690656) (lf 184723389923400) (lf 184723389923400)) (node (lf 2056437) (lf 7305649328194964455450) (lf 2056437) (lf 2056437)) (lf 3539301))))))
set_option maxRecDepth 524288 in
private def p31353 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x157c52c8a4d0b3a1dc6281852c8ea7005c1cc801f021a021a344c8230ea507ae2a8890b078a00ac00f868908d611644e883910abe29343b881ea92970c8c17747718c9e159451e8f8f05623d2a0f5c55112161a2422c8a0f08d627441e2801f00560e4423788690abe2934327864901ee18fc4d9895b14d21b7c18b8a5914ca3e3425c894b0396091c0f586b50b3a159451e41eb8c9e0b3430486770a9e2634152827d053e1e24398874f0ee2044c0f580cf03160a6a4adc5511216116423589d1078a007c01583910abe2934327895b12c2173436886090a9525862a88a5892b7193c1588f8914b123560b988d482df024c048810702dd255e169863f04fe00a400b895a8d13154452c8551145218fc13f890b0052005c34482d312ae29a436e8a6512b70a5c14c843b0d7e16742d281c092af0ca4169885784ea0d52344c9b310263ddc2e68a4d0d1221a4239855f13a11a260bb8a288aa3242c1e2802b003e192c42b84490d12266c4b984710c6211b41c8895b0cc2258415282df0abe255c4b486e50aa225b42e6897692e7266c34488570c96242c4f1896112e618bc33082a305be255c50186e51f0625da4b9c99b12c211240158027079a105432583cf005225944b9866105420a8c16f895714061b944b689770ce2185436885cd0a1925ce32585ff0c5a280c4b986dd12da25dc19486d10b9a15644b449e3933611241e2802b003e11dc1c8895b0abe25a44ea856512c92756325862f1f1e0a94330499b8c9618cc16c86608d13007c00b8f8b0d1122fe2f3854a8d1300a414380170c9622fc330862f038618c431686170bfe242c42b899b0d1227544fb89e70dba27bc4fd83290da217342ac89ea93ab242c42b864b117e198430b862f0c5a18c40148287002e070c344899b0bfe275452086dd1ea629124eac3bd079a130c325856513c611f44ea86dd1ea6276a4f1c191050e009c00b80ed13c627fc19486d110ca15642e6886093c703442738dc28d130ef41e684c30056005c1c082c1050e09ec324802713c6286c5168405032215944e1847d01da216c068828f1b8636fc3c086890a2220524cdc2c104f6266c7c889e3143628b40c8830505161e0c39587510aca270c23e8f6d01ee03440894f9193361bac52081771eda11f42b289d4941720c43a8499b877a0f34261802b002e0e0414380271336268c4d389b70322129c72e836f132e11f40768f6d01a2370a40ac731102a17ea4bfc7db0e9d22fe42b8a0b08e211dc17182df0546242c160864b1f2222fc7b6885b0dca3e0c43848bf85460b0445f80f704f6024c202862b01a2044c3a8872b0f061f54146842905ee139c58e897e9f23266c4d1884f080a18ac06880f702261d4439587d509ce10a27c7c5030a9d3e262e685509edf20c43c14a178cfa1b4a45fc2a70546024c048817102ca22fa4cfc7310f120a7a42bc64b003e005c4cf866105c63e24325899f0cc20b8c16f8a1708ce215a50bc64b133e1984505c2e3003e005c0434a0392e61bac4ab499f802e007c4cf846708d2021a4ffc8710dba21b24cfc62f0c5a17fc325890b1406284c7c789ff0dd61b744cf8a0b142e0ca42ac86d10b9a281a42bc99f10ae05dc4ff490b9216192c7c788fb1f2223ac7b7862d0cc20b8c0bb88469f233e3c47d864b05be19842ff862d121e1b747a989129f1f007c00b8f8a9f1b07742e785509f1711ec7c4c477010d3e1e31686609f0b0ca47c1c6710da53e0633886149eff18f414d4f7d82160af27bdc093011e009c00b8f79829603a23aac72d0ea93dde51489b310261bac3268f769e4f0a047934f7794ca3dd633886ce9ee70a04326867d0c293dc613f8296853709fc14d4f6f921e23ac37588fa9edb216c43686eb109d3dae08e80869ed338c473a82091a093d9e1058e6a9ecb0c647b1c66b05d309f41744f618122023c05c47db90721f6a11ec6710da108ee11d82b104793d7e0c281e09ebb126c09a429584fe0a5235fc6bf0bfe1aea7adc2810cee0bd2607c6090a5d2c7614082ee8a6f18dc35e45318c9e076c284854c86bb14c4300853686b30d74151835896372c7458b86e1163530365e28c0d0dbe303a7acc63b0a593d5e5aa86e316e13d563828f5386521b4a401c351069e0af23dac7b50ad61ca639488028f63206c3d84f21809e3c823bac22b053e1dd4411878c87270d9c1c9481394d228a437289b28eef204c3bb4f518ab6159c4814f4f83ba140c2a649c991de15744e449299252157446f477b8e6a20ac3bd472781321cdc39387b106e93d3628a85909e970b4c1ab4f498e723d1e40787e89e8b0d7c28d804106e907660ed81d90bb93d0e2be83d08edf1fdc3b74f418446029a04cc0890131029e04580a69e7f01040f3851903313cf616e835a8fbb17ec3ee8f3b9062205a3dcc8290f713ce614f878110721e2279bc05d014d1bde19a86710ded3cd6399873f90521cfa799c8290eb13cc63ad882b0e813cbe40487f70e753cb639b876d90361db2795c5170b211bde32686f70da53ca632781d705793c9e1978f258cfa0bca791c3f9015d06d60d281b500653c861eb837c9e3f07742a94f1d9816156459c4f1b8aae2faa78cc1d70a993c5e04f814e9e2b0994789c09f04392fde323864917ed2dfe188831316fd3c4615f82f7069906be0d081af006529d615f82c914e9) (ReplayFast.packedGroup 6 0x11ac369c56711191ad60b78093011e23cc25c814b10f10c6e3278f8e8397007c0b781eb03960c6c7bd846b0d6a1b8c489856713b51ad6475846b0ace265a18dc1cb0126023c0a38889011e024c0a386e31159072e0498091097e059c44486e310e205c446d401f82de07ac326801f0ce20c6c0e584bf11be3d5446886b51111072e0f5816f003e0c6c0e546b582e221920e5c6710c9a3d5436986cf061e0cbc19a83330b762344483886501ea0b4432180930f1e18d435a85ab04ee26bc4c4894704fa072c123877502be38123c7c56314711e262ce86be8e5b09b410b431b8f12237c338864d09f612fc36785cd0f1e1cb418d817111111e3e3c78846902f19c43f0c64d0da51e3e475817111611e26338864d1ea91cc612080b8803f19340b781eb10da0ca449188c50946237c7aa86d50c1a198c4548a350b9a268c4878619003e211c396c55d10c1007e00f88b106371574466401f803e23a42ae8984803f03d4168864304fa0c6c00f88e31206073c14f878b0f1e1cac39688170fc23d44477846b08c223cc47b84050bf614f4227401f85a2190c00f87310f120a7c0e681cb1285007e013801f0fa6159c2ae89c908d611844f5810b140e101421482bd01a20b4c4b448a983d6262452e827d120e0b3c3218091011e219446880f5063622a405c81cb04d20a7c496878b06021cac3ca82e890db07ac4368a5d0dd226ba436c92910da26dc0b888df11b124a60f586e911d619347a985670aba18244cb89ab0b9a0ea42a5490f921e157452848a98122023c45488bf128d22a6048825d1151248e0b7801f002e021c0498091011e11ac05c82751ef628c246fc0930122059a462c09305023c92460c0f701ea2302454c237071b0a941aa426b811e09ac1c682188ea7024c04786bb829622821c6c08f0052005c13585a10386084a0b7c1eb011e00a400b8753071a05bc491884f0d76154449a832904d6086410983550b420b4c0e146bb9246213c3388a250b4a1aea427ca2d04f228920b7c38d0ea607ac37386e1109e22a40b788b912da29a2454c90f11be241c13cc5a50d7d05be427832903d61b9c3a9864301260b3c462893510da28d44a781cb02de09e4454874f0e621e2414f8319163a2642454c093011e044c0678147115109e6049827904fa0bbc4c8416f81ee03d4509816f11b123163a98093011e24a44628a31829a2282494c84f0652193433886d10b9a0e343a981eb0d7e1694494484f83d61bb4370838d0ea6154448d89af1376169433886ba871b07ac4278a4d071a270e4dd86ed14610e360f5884f0aa21d4c3298f7711f628942b38563071a270c50d848306f2242a3d3c7a71043208c4104f7783d6154433886ed135e3db64758f538c9a15742b189ab134e39462e685030a9a0ac4368438d8c9a159c2ae85631386287c50d85cd0a060e342a54a2d94d228c436d8a2c94d31b9c3708a6c946b024412f8a28934700a400f85cd0ba6078249aca250dce2972427c1eb0ea6213a442c8970dc222b2427c093011e213c37386e1110a243c48988c5029a21e2442c1f7109e1b9c370888512e622b419488a90c9a1afc338859d0da217342ae85631469231601380170ce21ae431b863901d922161e783bd14c2297435f86710b66216e31a86b8909f23141ac475383d6194c0138017110a120c3a980ed109e0d6416983570652216c462c2751449216e370827514c1213e526884f149a216c4d18a3102de05c446248b98dc2298413589348ea722141de83cd0ea61312427c6ed109e26ec0b78173117129963aa8824853b09fc14e488583d610ec21b84391109293637086e3134528a62e9823a9297024c140894a941f19c435b496d811e29844b6893492ef09fc169829892db169410c4885879a0ef4049808f028a1324442897712da21f61ac88a104d621f24bbc093011e051444b496d8dc21bb44dd891b135e19c42d286b6910b024c1de83cd011e05142648029002e07dc442827f053a0a640e082d3112e1b8437689bb135e19c42ce86b6910b024c1de83cd011e0514264889703ee00a400b81bd0126023c0a286e10dda28a44b68885111125b63558a0e910b0d640498f5b011e051435b896d031a13dc72882fd110925b64b689770bce193419486d09453024c047814510f1283e2b1835d1135278e7b7881e8aa3154451686e91345154637386ed136d07ae049808f03d6278c2a88a0f145210ec0a24a298126023c013801701da05124f3c9e70f05283e2a88a038126023c08e814482d70c9c0b2416782ce0acc0b549ff84da17d22a8c551114927ee3268f8493ef0ca41ab49f382f6274639a89b390561d8a485c6350b3a14b430486b482df0cd40b741eb83d6154445287538126023c0a241eb8aa222943a989d103d627cc48580cf01ba21a416689e3094626cc23084bf141e299420280f70c4610a43ea89e78e561d4408949b3945223540bb89b291ab28a41698357064e23524f1c55112e622924c6c6390d7125ce049808f02951ea639787a892b7047407448bf84ea02e23a9c55103d6242c1de802b002e0e641bd875310d20b5c45f8a290aca296451e863d12b6299437586dd136629a413a896186520d6a45fc551121607ac3a988690732005c00f83bd00560dec1e2846507223d842af856514b2293451e864f0a0618f445f852c92b7)) (q (ReplayFast.packedGroup 6 0x1b5e32686d68da319343684135812604d220ac3690829028604780a086f70d941bd46d58c9a1b52066c28501990a6613f82988a9f193c2a74f1f8c9e3c7a2a9c64f0aa5152e327854a9e33193c78c454d8c9e15321cac36707290e461b383908a1b0dac286438186ca0e021bfc36506fd0df61b2837c83130a0c0c444578ca2115a46dc36511b53c86383884e803f1b6400f4bf78c862fda440c3651e411fce40787f2813b022405f888101393dd61fa83d094d3126453448118fee20427b6c3d306ca10dc1c04f558d8617127a9c2310bb93d4602483d306ca10dc1d5837a9e7701440e047278076082428d87269e4b019403382bc9db30e6c01d83ff0f921cd404b4e51873e0ffa59ec2091c652cee34c84ac838f0a7c2fd8f3b0f1506fe0e3801b037d29b60b082bc94d3125c30a497387d225ca3c8c29f0f561e423adc82b0eb5299616d8352936706043f3c9b30fcd29861018d068e6b20ac39a4a5d86d20f4252ac2031d05294676986911db129364d289bd0dc226d23f4c7e9101e1eca51ac67b0fc128c659d8b2b0dc22cf2516c6cd046a177a50fc327143e05b2179c281065a0bca2c2c6090b0a153c2f14a2585020bca50fc2a706a5285e21d84c294270a1c0764a0b8682093a503c4090c29280e01181c093f7008c0de493587d224d24f7c03b0a2a1c9a4f5c92d0f91201e403882b0f911d26415874893b70acc1a949c98e421c6c16f83528e97206c3a547df90461f7a4e1c1d304710bc614082f0937705e43acc75910521d824dbc4f9099126be3e887698f461da24d5c3d10b0716142c186149227024448949a3868205f24cbc2d306a526461b2804907560df24c4c1c3130b0a4415e497387c60fbc77d47d594161f524b6c10d01d125a633b82f092af0dac30a479d90561e7216ec2dd06a5253e27384ac928f0a44076494382360af249ac3e31d291e7e407879e8e7b1e8c39e4765901e1d92496c82b0fcd24a604980c31eb9248e1a5824e9227018c057490f8efe1f3a483c1f1010d1ed63da83749207236405f88808ebb203c3ae48fb8092021a47bc069074e0e4a479c2370bc523be1db83bd11d70a14141803291d304340bb808703c6094a3bfc7f70efd21e601d887891c7009c00c83dd0141236e02983d308860dea46cc089006e025a46ac4f30805234601b809d1e5e1642404c7f7101123361eb80a08b9717442e583d085df19341978a16852f0a0414c829705de01440d380c30065231602483ab06fd230613f80dd05ae0a62452c28111491f163e283b2917f1ebc3e448b9807622c604c88ad87fa22a639e87a30fa1229619682ee914320ac40341eb8db207aa44bc6310f112246194870306b50bae13e82ea90730a9c1518164906f20e441b4889892a057c092488590ea02623d7c82b0f5d2206092887d9e661cca43cc09706e621d639e87a30f6d21c63f788290f8d21b604880b890d30344146479390721e4a432c1d3046e0a8c0fa41eb803e07ac1398f6090c309cc05c475383ae153a0f5c1eb0ea612fc4504775864a1dd207cc0f9080a113a3bac1d304ae08da330c64b1f0d154613385f484d710bc30a41eb84d6266c00f826b04fe0b5431c82990aa219c40f586b90876204a2a8c775003e09ac13f82d50c720a5c0d981ad05320f3c1e683bd0b661afc35b843b0ce2131433080dd1336154446a886884d7007c135884f8c960b847c34847866617722a8ca2514b21bb44d7426b84d6007c5128a590dda19842a889ae84d7007c3ba827104d6225c44486ed114909ae1358093011e009c00b8145023a03b2409c085091109c616d832904e20d523bac01f0eea1e3e13883588eeb213c409426b8126023c13584c10295198651286e114c109ae31b801f04d61dd4452864d0cc11dd600f877510261e26325866185c219823bac01f05b62294369c64b0cc109ae1358885003e154616d832904de0d52135c8970dda22220f5c3cd077a09fc31c82d705321ae406e80e30989007e0f5826b0dda1b842a886d3003e1dd43c4878f1226159c2ae856313b6295452285030c6a16741d5852c8f1327ec530477590c2213a135c5510da607ac014801711f6219451287750aba158c50f8a1b0a0618d42ce852f04d606f23bac6d303d6007c2a8886513f6289416e83cd077a00a400b827f0c721dd44ab80dd06b20a5c26288470f120702432c1eb0da623ec2a8884f0ce22894326855d0ac6287c7288a1a90c326bc3388f6c909f29344e1484783ee22e4427478f86521e1a2a8c1eb0da615445168329003e1e1e16e83568da7007c50186d28e5f0cbc462472b8e5e1e1a146c27b05191b4e00f847903d61b4c43c46b58c9a3dd20b7c81f01e720c43ea401f83d6007c079816f14da1ba44dd816b14c1072e532811282df07ac07986e30db629744db816b84ea0d62079c1cb01e61e3c43240f383d60b440e5816f004e005c35a884701e6033c07380e902260b4c22c8357064e2302079c16f039607ac16886b5108e024c04887750e56044c07980f502d621d2395c16f108e1caa3c1c32706ad1cae44080d1112212e427d46b583d6072c0b787510e561e0c35a8417004e005c42380e90eea1874168888104f6034443c828f031a21f235ac1cb0d6a1e3c4f74847897e25ca3c7c091011e22fa3bac27f05a618e414c46b58d6a07ac0b784b912e6) (ReplayFast.packedGroup 6 0xe41048098a15b000404b50ab87ca0ffa854d091212d425627c9094a14f15c434285b4a0af415c46850a589361312851c04b02860282850c42f213f10e47f3509d827a23427f2c5b90b6619cc7f2509b84123a0a7cbcf970f8d42663a387d0a12f13cc1fe50958d62130a849c7bb0f9542464548096a11f27ac258508d8b223cbc04c508b903242264548098a10f123c3c65085849a02a4841c73f0ef1241e08d8906a1030fc40ad80a893570d9c4d5507f8e7e41b283ec021010d41ee0dc80eaa0f315f42ef40ad878202b446850678c7a419a83bc1f103da06bc83ac0c1057940c610f9030a0e70434076507187ae3e7a837c03301b20712836c05d07da0292835c455072141a62718488a0cf06e47b85065887e4132831c4dd08920e424d5c3f51355418611180a8a0bf04e480281349e830fcc7a0505d88423ee482dc7e91f4d3cde1118f370e861eec4814239856e08e282cc0bf2051415e19681389f7300fc7dc5055893e1274829c51f0a4a1852828cfa720221d1c3f6504f886e41361d2837aa097076c2848188a0730114221888901d203bc31e811b1ee1065614381949f5715cc2c84fa980920d941ea8f7706f6147c7d590391f51412609081190579411e247902909d23ccc7c2504582aa208a821c6350a5d410620a8614a07f0b5c14c503d91e2158c4e9503b846608d415e4435886a3f9a7d3c4e91f4d40e624f83d0a06f04fc81ac0c3027140ce1e881390cfe0bc2818c151015d40be0d58032a05b02ec092502b892a208a814c155204f1254092502589f2130a4a3c11f128d408e11a8912a0070f548014a6d82c629b2810c3d51f3d407e029901d87aa10fc1bd4f95891e054c7ca8124a037008c0e14ffb86ce3fea80cc7650e8920fe08e883e9ed701147b55017808e021c0f780b8a02b045415e501380e60af2808c3f1201d034e05f80d2a01f056c052500d8186402e022895b8876256a804c04512b540061ce9000a00f01741f681531e6b029479a8096888b0f6435984450995401619687a2a00714a47d65001807614547f5cfeb012d3ffe27384a89ffb0f74108804d01413fee2be8f749ff321d45164ff783f602627fac3f102be02a27f9c0930186039c0d180329fe3039c31f80e896eb14fc5ba43eb87d614fc1c34fef807607ec28c8fed81323fae43a83749fd31d0439a80989fcf16047f2c57f0c293f4e1ec8fd29fc7039c0748fe18c7e3dc27efc1bd0382149c14c4fdd8716087c29c85dc9fb729a430a858107a13f662b08a8e9faf1e343f84fd586ca0f541e84fd38b6616dc35885f29f430fac7d04fd188a210527dec3d51f793f261f88fc89f9f031420a4f3b805a0702078cf3b053103ae078801901d53f2e1ec85270a423f2a1bcc3d50a3e14941bc8a690996166c1e84fcd893a185252ec6b30d5629a452e86149f9729a426484c50d5609aa7d6c57d041a3eb2414c42110513f260af80a49edb01542948f6c9f8f0b840fa4fc5873a3eea7e1c6ad0c293f0635885ae9f7f0f541d38fbd8a523dda7ddc51906e93ee621083729f6f1ccc04c46d780aa14a41c0432f865e19f436b4fb58a0615327d9c6f30d71240e1f589029f630ed41e185b29f5f10fc1c0476d8eda1cdc04c4fad8bce16ca1d9c75d07653eae2c0857f1f5310c421e86149f4f123425547b78f6e3e9639e80969f4314641ce8fa09f4711540854fa186ea14fc3d687b907153e7e024843f1f193e7605f81249f371a041794f99820204140194f978e7e02927cac75d0e8a02927c9c6910b2d16262c484ae9f230dec7c7c63b0a5d3e361d5837a9f1701a40194f8988be0e427c3c50f03313e163f284aa9f070fdc037821f015d20f60c280328f371e6c41e4f1b806e0262788c5931ca30ec42564a618a4614ac30a4a2d88420dda4f7c62f0a0614ba4b4c29f1075240e29f838a91a3030c09a488987a6014c221838090f30fd41c8484187ee01bc057483f818603a2418c67d065e0bc2417c15f0cb220ae00680a48b8b15cc11185c48f6b0d7c3da45858c0e1612414c08910f1208e046890290370224468409d806e027240cc3e11ca1203e1008a60901b0d7c4f7472786be1c9a400c3f9145903e632480f88cb30234444437386be0dca1bbc35f06ed0dc61af837086eb0d7c1ba42ed84fa0bb2321c6430cb1113e324844e8d8f19143634127811a049a1c3c361070d0e2e1b0838a8ff7155478d4125811a0492054c08b01510a2e13d828a851f09ec14740a5811602921c4c36107111eae1888f10812f022404b409b8112026a3d1c28112d11e6e3d5879a8eaf1eac3ab429f90460a7a3afc7a30ebd1d1e3d187468f1b20ac3c6476b90561daa3ebc7fb0fad1ef63fd87bc8ffb20c4417479590621e523fbc7f710811e863fb87a08fdf203c41f40fb903603ea3e1c81b10011eee40d87ba8a0320a4280478b90521e2a3e0c82910191efe41487ee8bf720642fd45018ffa14021d9c7c307651e363e083b28f171efc1d9429f8f1a0a7a3a6c78b053d03ee3a680fa9e6f0fb40458f369eef01241be48c586ca2312466c08f11991d4e3278752847b193411e42718e0609c27aec0931eb93d3e3278f4e826f024c09b4133812604ca09cc093027104ee049813a872f0d9c1cb438f86ce0e3a791c0911e4502be04880ae8d9f19343674a75859629d217ac28105e9))) (q (q (ReplayFast.packedGroup 6 0x2054416869e947b080c4064a3987a2255e1b48956943708442db4a17875a0ff24d3c92d114212ac1d8859093070d8424683e90f1525960298fae929712ac1f18f47225d24961f890628daf0f5436b48ff8092413246fc3d3209d226e1ed90a4826304c47cd479b89da0ff23a3c15b07e213a424687468cdf0f9c84b45e1873e240a18ec31d0cde0ba43cd86c68bb717841e185da907b0f74050472f86ce01cc41e40e38c7e038c81f43cf860e163434e401f81260f3c520801f1eb6260c8d6892505f21cbc4d347a585a2445a00fcf610e5e269c04983cf14823d6c4c183110482226c3d28793003e291433782e8803f0f3c520801f0dea28e2464c43b0531226e04983cf14823d6c4c1801f0db20c441a682c7059623fc51e8f2114711cbe1e78a41003e1c4437c88df1436291426988c8879f226c342801f079a0ef4049808f0296051427c8a16803f38fc0f58a41003e0f3c1de872f1306252c4d386e9147228f47b0899b04ce16dc4b2494b9296291471f801f04e228e24a5ce3f03d6290400f86df14721e3c4d3472f83d62904397894b148a1b7c4d34e3f9c7e24948d6cf6104da28e271fc08f1a2a38fc8d3ce7903fe3a1a71fc1f7235a469c71f51ad811e34541028e86a357189414651a98c3e0a2a84dc6391ee125964b2808f0052005c49281c505fa38cc84d8d06a027187c80951a78052005c8d2c1ef0381468e19986d4a3430cac2ef519f8c861a7c3fe881e9e5b3cb40ce4b4d8bce2d3214dc2d50c7a06cc14d519d8a1e3faa8cdc05900b60a7a8ccc2d90531465e16c86331ee13f761f68fdc8f3f1e7c39c49778c7e03944bb519585be258637f8960a3270014092519184a61dec04d518f8c5e1e223a3c74709b941f60eb81f492b7011483e895aa31b02a4841824e9dab3b540ff8d30a31707e45055189828202828c3c1ff01353fde01c8ff6a2f31abc8bc518580de00ca8c1c4550a920af28c0c1f9229945fe841824ca2fb13cc200517b8792178a8bcc6a90c2945de1f184010f921cd43ad8097000a40a2483c047120d458603787cf22c220441d885c093d727ac2565175899611ac2644a0380b2055c0524015802a280a8b9c0230a620e4a8b8c069072545be281854a8e8f1fe43a380a4a2db0b5414a516b83da06140de51698182045407651679e92026a8b2c5270a4218528b1d0c711b145861fb87cf0f8e20443df84df09b6054422480af072e087c29c85c6a2bf13948aec3e30801456e024837ea2b30b14147515787f201bc2a28392a2ab0f9420051538a4e148453451518afa0f6451a83d0a29f0e8487f910a9fbb017439f87b91fba029a8a6c34104a5452e02183d71f194526274848d1675451e4038590a0c712343df873f09d240440ad805720c545161018098a2873ce45ee5141895a3e943f6513f8196105243ec87d012d437686e809aa12b0f6484a442d894e188c2165013858a190a038c071202544f61eb837aa14b0504852513b89ee100a89cc04f070144de08e8488803700b400d80eca26b027c10c5133880a10a23c3c3270f0d44c63b2912f8f9a0ff2456c8ad012d3dd61b38f74a25b09cc2fa512b80de0fdc1c85129802a406a893c9e3051d44961348358a24701440769121805a070a88fc049070144761d083fea2370f9c1fe5119840a026288bc61d0c8535ce19a86d496a32d446b685151ae52d4628c85171b41019e0c283c7079a011c033803295272a4c54882f715292d3610690b0969707fc7b38e7496872d0c5ae8b4b05ee2d425a1cb43169a0bfc5a24b4385f60c145a15115917e0ff2889c03b013120be799873f07e220ba888c75d0f99443e39a87c907fd44360f38289033d442e28a83a106e944262f290b09fd700ec7f55107820600ca758c3cb0782193c32685e29c83082c1048e409c93395475882051c9139560ff81fb1ca9441639585faa2070f9c054510187ce0ffa87fc8bf07fd43be1ff803f218143ae87790eaa1e7384487980bf1ba543f61e583b90bca16ba571c55d15c5221601d888506e543ee1f083fea1f30f9c6c450f78c9e19342ec50f580a2039a879cff51b0d43c605f8ff59fea19667988658a0eb014407580e904fe41d2877d0ef1672159460450ef8ace158459850ed9e4a021a875cb2317be158c5f550e98ae60f943c550e7880616441cc850f06fd43960a8844909c1438e4158124a1c3123c09250df91b243767a484aaa1b743141cd90d98f921ebc7dc50d7891e12b286ac4551e51434e24683e30f19434622e8390899b01741c544c7898e0ee426650cf8406026a861c7350e7e430c04b42f38cee0bca866c6c309bd3e762478f9c895f1fa425750cb86e643263f484aaa18f22a420050c58736425a861c0010149430645f8372a17f00ec04b458986be00ec21080970e661cdc39c878b0f623d1c2c48376a17b0ea404384690721279e4f3828e8b73266c0de45b18b620eec2dc50bb8b9e07742a6467583a607d2339c6730cea0f4280ec053074a407285cc0ab02d942de19086c6a11b0e6c1fe4be78072145c8464be18cca1b1a5eec62305920c14434423d8dea0ccc2e9823c964b173436a4b218c722302179c12b05e52c7e5ee8b251642155458f4bdd97c2158c2ae8bdc97c32f9c2ac8be0a16b0f8c1fd887109b542ce1f383ff2132029a858c57d0b69253e246894ea15f) (ReplayFast.packedGroup 6 0x1f4019812915352c4e7b58b1303ce37025a4c2a303ea3dac6e74a7382a24a3c90e83a901f64a5c101803b228a15a439b87b10a2a0ddc1b6835d0e721d9404a8ff9246a105c10b8e9f1d4a29cc27c80d10912465c5a445698076451439b87b10e661efc39d87291012080c1d483f700c60e4c29c8391089247fc023924b010e078c28a8f4d06ee15a41d78e0b082e194c834922ca53f0dac0c38032a53b13bc1a5817ea53709fc076521d81f64a5c9478203243a2032249c57b09261e2a56fc56315bd4a6624d813aa52f3a84947c3a1251d4a5631a8534a527047421d8488a113422487d528b87c64a2a948c735012d4a3e07d928d87c6470c1ff528b8076453a944c3e11db14a1e0a38a96a50b11240a891b8a507123c940c421095549fe14880eaa4fb1ebc1b85115a22a3ee2071c0e3053218e4263527b900e165a93cc32506a91d663ac879e936713a44d99148937705544dd9058a4ef1d943be527586521b524c2c051130943fe87f8f44a4e71f2446a467f8cfe0bd2938c0c302d149be100914ca4db061c286526b889248b24b6c13d018625b2934c4ed0f3d4976046925ca4cf1f243d7910aa4cb1f243d792528b2715cc2c94f1184021a64788526387b6050c2655035827a40d2930c3e1229d497e20281c6a0e705ec05d9072a433205440e40fb816203ea08dc11b243103ee07d8d0ca4bb123c8744239856608e292dc0c70065496613f82830385495e28a8a3aa2db06b48b65255807e453a07dc0b101f5494e0208fbaa4a3011408a80c101d1490640c88bf1051129619d815d02f9043e0f881ed057903ee2528d10817b02f402f810f089a03ea58ac249048a2c5290cc29121e9282e1008a0a894b129468252158106120a080c1012431129692084a51a1620643e7877f043e203c12783411a0d12969208063242a12944898f2307be0ffc8a787c700021ee468589031a251e7e0aa89a2894b13b428a9241242a0d7c20187c90f8e22843d787b90f7e442c1b88001000600fc68583e112060e241c58649080a14e429e879f0b1e1e343118669094a44cc3e98c1b10291e7e0a885710762344c1fc879f0bc5493e020924d8a3246fa4f1c9e32025490605892411a21492e1fb806307520e4c2a4839108aa0d9c90380472046021c0f88f2914da491a917c04703e248ba7c1c1511f05492601681bca48f08d44204985812204fc49480c301de05840b18984a483485492092458f9e1e6a920d2150e520ea41fb8063072614e4920524386660c9438f524187c614548a7856b007e078c7b58cdca3ff0fdc8ff523f87420e7465a52178742485a91ec48f095548ee1ce8cb0a473004c06a5223a44613e435486af04d6226a8c4c3db231148de11a8233209148d61a584ef02f93e1624684e908423e12919c1412463126c2655023824241245369022a45f0a440de522d82aa125426e43b3811a12541d99058a457030c09e80e8a45310847d352278282489624d8136a4470f6c0a0922189f2483290fc3a1243b0e7474a521b864e0d4a90cc32d025e05a290bc39d1a6d48561d0921381623432908c34b04a5451e8a3915c8fcf13a48a487e71345471e1ed91c6a41f48343578a68a41b1324263843914d140de24d9036a41713d4904c34502f9481e0488063008e23aa902cdf720b238ba817ce2920b237c20ddc1bb205d3cee00c8f3aa407081471c51db829e476c0a54f499e920262900c3b9079616d28ffc64f0ca201bc1cb50c9884243247dc51fda1120ffa08bc0c1022e042a8fdc64f072d3f6e1ec8fdaa3f30f642d783cb0985472e1da91caa3ef0f941fd51bfa37e1e6a8fad0591c15049e24a8155024d47ce27984f71d5547c61428281027147be08080fd21e947b61cd83fea3d70e6c87d51e98bbe1e7e36084de861702643cf830a8edb00ec0fd876d1e7d3f3624f8fcca3cf0e84201515d89da45728f2c3e522f90dce1b991e3917e100a8f0c7c922bd477e8638096a3bb007401881bca3b7030c09d51d9876a0f0c2db4f718c7a3dc28ebc5ff0c1214ca8eac651020e0af28e9c51923793d561f78f54a3a318d429951cf86ea22fc46a51b3875e46ca886c03d2219279e16189e69fe701447f943cf8c420f3a862c3e1218942f603490bc97cf08245f34fa180823e828e6c20b013539061018e409ecf080c7b34b3d84162cf285cc2e10ce93f1619890b8905301047e2450186be20a21b1c3630a0128b601f8a2ca2d301148b451a9858a46a28b5c04722d513361f684cca2b3187c8ac506580a64192851c3db214544f6027913ca2730f5c89c51cb878616d28e4d1bf07fd03c607881bea38f126c7ba51c5873a240a8e1c7c923831cd485f51bf917e0dd2806c13f201946f61d08375117e42aa8ddc3a1215546e624684dca36f02a42de84dea36b1efc26f51b3891a13942de915f10e2137a8d8c63d0a5946be85f8735235d20fe022883ea35f1f243374847908e17628d2c04723493c662818f18a35b0ea47b54ff980763fe446c512f89e2100288bc4f30955233602788cc925304fc4945111874e3dda86cd0d9212d429624690dea09f1464826c39d1fd53cde02e8f369f5f4124043495b823a256a7cdd17d1eb722a404d4e3f8a7e1ed2522c79b2222416218ec31d09bd035e06b8032896712cc1e8479b87c61e6a4c2c72f1309290624684ac905b)) (q (ReplayFast.packedGroup 6 0xa841a982ad18c231c40fc834103ea079c587809f1509184e02782111859005e63792f50c26005a60ec7c91031305e1d090e09827023c6124017802e30ca4c4c08f06ca013c4754035887e44f200bcc1d006a005a157c7c921861f1a00bc017182e307200bc2af002e017460e83e701361ccc39f900e8c230e6c870458998261cca157cc1d006b320c0fb82091312318200bcc1d002e1ccc1578093012e026c01a803903ee3e2c4c48c64855f317c8578c53131207dc04d40178e7e005c8088001055e16247a88c572182317a2c4c281050a4a62157c2ab055e05b200bc73f2022307415682ab05420abc02b8001185e005c6608c5f0126025c96992ef0e7232a4627851b9e8e48a200bc057002e4b4c0498c54802f30741f3801718ae329c04992ef25aa311a00bc3e701160a0c13f8611186e146c2c480170126314c0f781c28b134bbc7c5804718d6310c2468588986f007c97792ae8c231844302852c985f015c62c8cb901264b4c64e923b101930960218f8a983b02dc9784613a5ea31bc15682ab05420abc97b8613183a30cc61281f7182f305c04d4c259312318401c8097182f20bc3994613a5ee31bc97a8c170c26309462a813385560abc140828502da04ca612c0cf029d305e97a82ab055e0a041428c55093605b409d46138502184c622903718a9184e60b8613188a0e841cc8c2f203e3092617d2d918ae056c04992ef185e3274618d07f0e6530be1cc809b012e07dc01c8989203e318a309cc2f25b2184c61b4c1798fe30cc60b8c31194e40846264c318cde1f243e387350e7e025c0009010985b0a0c13f85290389305e60b8c2d184a024c33792d30f8e015c609c73f2021184e308860d0c0a184c6178c31187a304c0228093218a3e2c61c4c7f855a0aac15082af183a30cc8d78c7ea5ef02dc637498983de262297ac0b518dd4bce1ec8ffaa5e30ab415582a1055e3072456c03711593e2e141828506ce3e2a8f8c14123e14bbe1b38283050a01147c552ed80c64b4a975cac705fe2aca974d2d3227a018c05c52e7808a0474802407f80f201fc47551f1893647c2930c03f24c13cbe7978faaa1d3002c00890e88b27082c2c952e58c7a1852971c3a1101925962948964a5c31cf404d52df8d2a0d1437752dd8186052a96dc4491f9d4b661cc901ea5af14a41ea896481c70b5c07152b9a5721cda45fc4f3117e3ee28fcc5eb25ad42862f584f90d620f648fc90a10b5d4b5e35885b0a57b055482c849525792ab61448aaca5ab13cc8b149698d3212c219fc33f12d11d7e3af9058a5a70d9402488eaa5a31cd43e4915ca23300e488c52cfa12245723afd22d0ebe1fe2966c4f708014b2e87d909312054b2671a82091a114b1e48b8191124d4b1673d82051c693cb601c80371b7d201e1448f2d01311f0e4038faa8ad715ac3e187ca98a30e841ce8e60989f314462782bca5873d1c8a452c187420e7477c4c1d9842307415e52bf86d60edc1e485b523a216ca4c4c0471311474e02091d2a57b1d6c3f884de9c7f146471f52bb8762137a95cc7b106ed3f8e07e8fe2a56f194424152b5896e16da862d1c321894ace299863d0c76006a958c57310354abe63f8ff918892b6655f8ad90dbe2b6a7a4cf491cfd4a8e86380989eaf3d5c5b64beb898e130c24d814496472fac5f2855d16453e8602e8fa0a1c34a8c406803b012e1cd43e491011d4120ae0a9882b21c1066e143819aa407480c73f508d87c24232956cdc9040a36ea955cd79040a359a954c45308294a9e03483a9010e1e242444f4989ee3a1a61dc03b1e92253e34a894e987330e461d8614a54b047407351e3a3c60dd2951c80d1b0543361f9849502be4332950c15b20d9499e0f791ad80d246b2406c80d041639fc05a803b24ce082c8808d78a53b0ca42ef529b865a04d2802c2852535262613f8283037901ae0289259004601ac4c44f29925240dc8028f2890fb030c43e4dfb925237ea91dc3a124754a5e26086bca51f12841e845938d26164a43acf1b10ea28b2938c3f10f15492e4cd81c2a46f18f481f523180d20e5290ec5730b1d481624684a8a3ef082c6bc51f58c961934391518387ea1c94390865f0d9a01c41c891830725451639782bca1830f9c8a75073866a1c8a834d0c107fd047e08f8441091109ae21c826aa057055491a5023a05205548394f4d8c8a191c2e04f29827e48c245fc8bf23ed29062748a4096e707c47944b498ae63d3203dd28f00f639c2589c311038d29ce0609270928f0c8c3d1487d80a2251a07dca6d108101ee07d928f00f63a8401d91450e76202410185151f563a8a2b4ce0b00fb21f4814407b81f64874947803b012a0db403e8569040645143998f3314e60d7410b812107520fdc03183930a9207d428a91ff06ce0244589807b23ea23ac8114a738076451439c87650e663ccc39d880904060fdc1d4806307221194234811d024204341c9854908aa47fc1b3924b240e0af491b884102a20cd4193929d0a2a481438f86850b2d15a608e83a907ee018c1c9854923fe32fc6f99237204621047158151205501f607d921d07ee0ea40318393251e02541b69297040615a41ae851500fa21042e7821716e501f607d9297251e48742b4851506da0d7410183a907ee018c1c9854922ae0e4422a8095012229cc5a4816907520d9c10b81891626) (q (ReplayFast.packedGroup 6 0x471602e91c49ed33da40fe8cf4a61721b405c530980f63ae2788cf111a8e07f467f43cd879a0f1c01952c9a5923a3a72ace551ed14c1e021883c80eb02e403a80aea60b0f8c83f4ae1876e0f242db438187aa0e02547c40d088d2a2e44e801f00652236446888f00652a265448a8f15c12a2656e8a890aaa2a2a56ec55d0ac62b728bdc3bf22f54c0e30e862315d13f662b18b2697bf1b9c36e8aea950f2a1c5ef85651fb12f7e570856715112b2e24d84c2950f2a1c5654b3396662f7a980d15f253324943e34f1d8dc22bb2605c185038130261db83c70989301e918839107ea14c2602c64b0c9a1c6a528cc0514a23a0a602c6950d263bc259bc20b1d1d2cd61b2852c96472cdc591855b0ace2cd2571cae715c62a325f2c3650b3a14b259cc3670a9d2cde5918c0b0abe2ce2599c7fb15ca2f92597cf1d14b52b3e0a7929902892a1e5438563159d2c7e58f8b2f0aae15942b08b36965f2cbc2ad855f16652cbe5978567180d2f7e5ef8c050ab63022572c56118152a3e5728559151d3c762b1890896632cc478e8c08a5ff16d42964ed586460bc20eaced501c308041018d2281af038406b41d183aa074211fc1d3015608fa3b9c7950ee54bf61c8923107ea3c6297dc41722954af6000923a92db105c4b64ff58b9e21022f0cff5238d04461f3835f257a1b0c08845bd80ba0e7c2de85e09fd300ec7f49010a5f3056c7d452f79cf639fc97b880d1a0d4bde1cf83a11da11a960d686a483a30744019528f8cf21b3a89bc43f226d3fb601d8fec9e8702441fc8f429e5f1ac4263419f89e6423c84b41979e5e026a003c19f000e065a607c5ff181d2efe2838188973b2e7417b8bbe8c1f183c30484a08a1700c40c4860f0c12142c94752f582b605546ae52f181fa05a2598d2f11662155459a52f18ac6157460252ef87ce20ac3374a39a0da426484645998d5616643598a38a5db177c2ec81dd0a9d466e1ea88fea2031124831c3f120c53fd6000914e8f8700ec967475d905e1ccc85f437987820de2336c05d247516f6849910087671f0c8aa411182a60f9c05f84ed20b220bc1d992bd1fea1d743b0866d064216f43a2817b216e4044088919b10754ba61d0905ca57f13a486f52b9846a3c8a352c2d521351a8635085f70d494abe16c88c8a52f175c7a7526584fe0b5415e4c11864e05b25c8c1ad232d2bee5cc8b9109b22bea5c4c30906022e225c7c2f9060e0c0c5c74c0d9ca230346088bc8a4771e6c84c9010a38f404484c915ca19701241d38069010d2d2e5a590ca9ca31b047284cb98dc632e22bfc1fb0afd46161b292be823f197408f517f8126471a05ec159017917161f985c48a1b14842864c5585be315282bc0c320ad2ace3158ab29e5b00ec796411780ca045a7e2c0fd1f8932fe00b8cbea067024c819437986ca0de28b0c3ef22c141be028906ea15b19e41e849d193a242fa831d0630e8e1ccc85651398076401a873c3f101161cfc3c58011202143662b983ef0b85434686e873b0e6a105c40487c921cd432e7b38e82a1870e8473f4f89a222456c1da8f88a18304440e3482b8f9220ac3e350a587ce41fe1d09265223925961ee89648a1b061c2a2850ca0c302cc03d5039842216ca81bc847046d406e2ec88471469403e1a58e869f530fcc8304e55840639527d2c2031cdd3cc6708815f1b0d39262e983330da139067208e489e2307ec1018e6884b7096c4e14e51981a3044728423f866208fa608c6e31821394636d8bc698231ba46084cc18dba2ef265cc6db0dc22efa654c25705b649e2641c03b257202623dbc03b0f6e0dda63fc5150a323402053d17f014d19d612d867498eb057c7ce8f3120d931ce7d390510fda00047d24c7193e62362637c0c3027e40e24dbc6b1136d12ae272848d09563d1c3e6915e98d7115c2414c658a1e44e2466d139119a16ac2654c638446093a415c75b0e7e20aa630c0931f51317e279917d0f9224b44508f1098b344447c788fe8a13076c284854e98af054c836459581361cec39c88091e8e39442ca4c558e2a1b4a559c2c301a20a3a549ca9315662a9c17c8aa895670c0c17e8ab28aff0814735450d8afe1432629c47121a1313e37985d8989b3d0484c8402988f011c80d8086988b0f6435891089887104408180cc987b005c6504c39882e035261bc03904122f9c1d791fc986701bc1fb8392824b1d6c0924c2f887603aa616c20d0a650a0e141827f009a08440de4c2581220a0c1428367230921b605a807a80ff13948524017802e0904436807f00f631cc5a2c09125d901fe00b807f0e612a1605180b894fb018c7914923921e248a4c4c54f0bc504b6096814a90db005c638807f048221b410982ab05420d4c05c801706820a0413f920712b225ec17f89b90b4a26c2436c01700fe262412082ab05420d4c141827f050a31c41a0886d123a2d1405c8063240e00cc6308045051231124c4c07f002e4bc40ff8c70926b13cc01f90d908420eb4865407f982601fc6398c75126a02c4619493587c20174808873f0f8e47b2309c3e121b504ce04f8a7c80ff31c43098c831312018c60980170c26090402b8201126a01fc04f8133184a2a146194c258e7e1f1c1ff839f18e92a16052815318a901fe15582a106a60d94047860d0c0a0a0413f88cd168601fc94b92e88c27184c00b82410556) (ReplayFast.packedGroup 6 0x17d2460c64f056a0ae432688f28537090474383590682222c643901907c247b43e387b90f921ebc496824106b23a1c1a0839b07920edc04f891d1ba226e42db829b0612143c067895923920dc44cd863d1182000431189b510a2072c1c44dd18d0a374409e8eab23e6435c7074dd187c23aac86d8dd0990f40647eb839b04820d647438341002e0f1c1db802b077e423404f81430536321c2cc429b923a0f848f687c70f720e6c1e483b7137216dc184850f12b247244cd829b000226d4476855d071542361a08999078e0edc00e80a10b4a45d280cc3671d393f66279882a9faf09047438359068226c276cc3ed01123b627b4c7c922353c4e31a852c98ab080473841b7834e06dc01941cb81ee0b440e5864295734bac17b830515712fc6049849b25e50fa63d887cb211902961f4805d02b602945f7d01913452fb68c785b897d301a45f1c3a9202d2f4e14280cb22c92f46152829922d52ebe9a4831b0bb12e163278b84974b3da46d14b9b8c9611fa5c2c64b16452d96158854f108d2c9e8cb80ec94b30ac4366854c939b007c4e6856114b12c162c488d895a719c431686f30d6d29e638782d304bd2776192825d05b92766317852c906b2544374894c8fab48bc016811a80cb024c032925a8857101499087d508551e1e30c86e70c851a8e1928ad289ff1c2c992442985ae31545f6430f8256289216bc633173618c45e8862d17e2196c32e82d708522ebc18782ff174a0c8c1ab44298c662e6c16b8a79058618c45e880d104f618bc5f1862d17e205c41828bdd0f021e1439587db0fae13fc2318bdb094e1bac34f42d785ae2c1423d8bdb08d213445e942d78cb60b5c3c38bae85af18c45e882d70c5a2fc43198b9b0c5e2f8c15f85f90322020459342d788d22f4c202862d17e211ec5ed84a70c2e1e1439587d7106a109c32d862f17c618cc5cd862d17e21e1c5d7830505ae1454350430f861e2e143198b9b04f618bc5f18bf10c4629e406882c3051a1e043c2872b0fb61f5c41a8b6509fe118c5ed84a7085a10a428a86a289ff29e4311841713b227745e984810c92101407b844f2266138c27f83e9091a3f5c26f4b658fb618cc5cd82c304f618049a9817317d22f6c2318bd30c9203e418f83830392153a187c32505be4c94300862f061e2c9c569c25706b50c3e5f1855917da42ec5f442d785c611ec3308bdb0dd62fc20b2c4bf02c909e605580b882cb1c3413c40dd97de05945cd830f05ae3c4c5b2906717c62b4c06e916d1fb13c4e1878bef02ca2e6c5d78bdb0dda4d74789871f1d0d4d761838bf11e272c84569430f97b62ebc0bb8a7882cb2fbc5ed8baf0dda404c5d78bdb15a6209c3d48bef02ee29e49b286ed05963c4c9af8175069a1eac5c28b05061e2e9407e81649e272fbc165861f26ca207c7b7828b031605dc53c824101022c9c9ae818d17da2f8c5b285a11e25059609580ab02c94d9618282f715a62fc45d282f302ea2c129b1c4c10a6d098e16d826306a54d860a380b102c94d7e189834ca6bb158c5f7535b8c5e31529acc3ab11f5443e887809aa6af18c499253538c8e4d4a9aac27505be22429a9c1cf063d4d464109012a69f293c482934d8ac628da9a5c703224920e641c921aa69317640ee85dea68f0f5429485b2a68b0f541bd53438a12153c1b5803290570f9c4158400a1431ac41ec85eb041a42842da92010a4e3f9c2179094a3230d048c8534183f6342299fce6d1ed3088c7484e5596f639546884b7b9caa3da25bccb7916f5225e2408897090d4cf62be83d907f243dc4ab8a691e854a8e1f392a2a6772fe45fd86e917754ce61d4854522e1431e8638ff6a66f173438f531d882e4c723c5c73f0ae61e2c0088f409c7f079c71f438f8ca2193c1c74c0383f647f2600cc0118061ba45e053358bce42c25bec2a7054605b25bccb7916ba1b6c5ad4b798dc61b7c5bc4b7b96fa2d7c3748b7aa6670b4c16d81c2a66346f40008aeaa65f0e747f750a788f6021a7ffc6a70d5a255a2c7c3b10b1d285e24686911ffd1ece31c82988ccf0f6c05044ff8c42199c27f85fa89531ecc3d88f470f96285c254478d925a1e3485384aca65b083c41e5271891a49c27cbc0011f2d252e272848d12954cae2b98be6a4e71cd493952cb89be087c36085de95d70e7c9654adb83fa39aa56bd06d21322062514c0ab1451049609287408a9320bc3f24445888a2bac3728ad6888b1b8c3768ada886b0f2c222843480e701cc2a48392947b0e8451e5329873a2032938c08b24e112f613d83151e7217e2259c4bd09654c9e1688619233d4c9616f86d28bf31894182828a8bef1014068842a885317dc2fc8428a64712ec27d51998c664662883c12b114904260849106a64303dc089497f81ee1014068844f12fe044a34fc623051a1e1439587d7106a10a42fc869ea63f4a3c35a85b498cb105c6324c2d985a16ba98ec50f19051f162b983f30f894c6e20b88c4a21711c4235872496371cdc3d8910a94632c6c51886df0dd21bac600531989d246e263dc01718f54c5e2ad8a3ea62b21b45a28ca0a6270f8c275840110e21372305c335020e1f843058456863f0c7c07a899e8da3177436840e181c239b2988c36506d614ca987c03f23c52b36341895686332b9c54685671599097e192825f06b50ba618c82e8a61b343c73981fb1c75))))) (q (q (q (ReplayFast.packedGroup 6 0xa6c1b583670c0a152c3a9854f217617344ea82a50562198436982d706b626e447689a9137a159436e899908ee269216bc99b003a00c40e1829b06ca1b4416b8a4312a2091c721819112e90b5e14d86eb0dbe28cc52384770aca0b5a368c9110dbe2452351c36506ce3abc7688e4d1cfe079c1cf937911e118164cd82e104e20d94018801d12d618142d2859d109e18b40e0892b120a13fc0c6937b135918164cd827112d60a6c52986250c0a295c36e8a2108f611b4231886313da4e1c504460584e2294c170825507920edc30289ad26b64d2c2db4605933625ac14d8365003a00bc3758a2108f611b443180ed13da03441a58dd285c309c412a836b06ce292c3a9854f054a0ac43028b2f0d460d6c4d8427184e20b843ba87ff04e232a4170877510ca14e412a83651476296c4d882db0da230f461646d185360f241db8365077e16d452f81b10db6475c0fa8a630562074c3684ca987920efc87b9372985b0f241b283bf06ce4db46548baf14c63f944a44865985a296a3bac60505be26c2170c27105362194325899b05421814170865d0eea4dd451d89090b56157c52f89cf0dd611dc51353758ab22422432c2710d461ffe2aa8a5a8d471a8c52d42e185c21812351c33905360d941b486530dc645d451d8a630b5619343389185187a459228ec64d0ce2255a138c6a310ca09c4570884f26e913f64da8555135109c643286a30a72095414d85a509fa155452186e90be609c44d444fd90ca1a8c9ba939110ca4e340d685a50d460a6c1b2836709fa290c4b386eb060a28747688e7f08ee0e7c4e344fd90ca1e2430b9391271a06b42d2818b0d46161c2ab84fd0a3a1ffc3958085271e25742fcc2bf0bf14e4629c8865271a09542f98271035a062c35189b51352155c27e939084e332a4138917aa72309542c383c9077e1e2430b86310a3a1ffc3959391232a32a42f1539192b226644ce8ab308fa21429c7ca430aae275a9c6c8650d464e349bac085262d097e13882db04be178a98bd375262e271a9bac55726e94e3612a886505c207d415886750f1217fc29c85f30fc245ea9c5c9bf0aae27a29c4c96713d2217c502938785864daa432c6a310ca16949c385590aba157c5218a3f138e266c238896713d20b04312846708fa28149b5885ea70f00c400e89010aae1554478890d08e2266c0e1938591ce4de647a8911078e0edc1b2801d005e11dc23e84c311fa2c9c42484a701a237a2432c6a304aa0d94018801d15c20704432937912021554486899b0cc2239c16f819311da4dee1818e4ca6f30d942ac855d147e266c330896705be06344d482491c852196493855911c11a8e2d085390d464ddc9b4859d04aa0dac1b2801d005e17cc432853323ae18f431d93790aba49e44b889f50106063443580ed1b7f03446df537985362444486935f0db6245419487e0a6d7034421552798aba157c4e948658b4214e4351937726d2167412a829b06ca21948bd927926be4e049b2c2431cd949e68ee825505a6224272cc4a71131219635185a123ba4ddc2ce82550536174c43282d324f121969af855d14ce4d9453546a38b3a168429c829b07920efc8c7937910ca4dc472c86a30bc5396629c808526d609c472c91f28d470a6c04293850ab607c45338a6b0dbe1a8c4da537186ca0d9c744536ba6d6247a432c36506ce21947444e598ab60e7c9bd8e7e90cb09549bc918f0b3a168429c829b10ca4dc41cf808513a6275c3748271133121961e48365077e178c432867501620b6c5bc8085270a39641cf93411d694e164e989d70db6277a9c1c36506ce327c29f8caca70320d449c537f86ca0d9c75d853f1d654df69bd8930a6bf4d7c488537b94ce0c1c4da537986ca0d9c744853f1d214dde1b58365006200742dc93678c5e14ca12ac25526cd4dd62aa89d2a6e70d9c1b5854b06ca327c656853f14952fb6018801d17d94dbe8c781bc9fcb16fc7484f5394b6292c616c55d1211095612a83bf0792179c87b83b706d60d941b3899b0542181415282e10cba153c4ab87750bb219c46164775876e0dac1b2836923ba14cc7f2460587920edc33086d30c5e16ba150c2a10c0a1b4a12ac3bf0bce4dbc29c83c90bb220c47a985dd21ee0edc1b28a5b131615542ae8a3b121209543ba9335125e26c49b682f9192d4dbe63d936ea6e30d94745536f877e0f242f390f705360dac1b38a4b0ea6153c59782a505624d2451d936d06ae45d29b6c3c9076e0dac01583bf14ba19c442d535da6ba294a9b5c9310ab624aa72cc36506ce396c1cf8e58a6cf02d49b35369926224ac2ae88e0a6cf0d941b38d7b1d223a2c2de8e88a6cb1b7c4da535f91da1ba4486535d949e1ba44d6535394a6157c48852eb94a64a0e533855d1221496e2ae89caa3e726644e986e913ad47b65318a5b0dc626c28baca5f14b61ba44d84f9d92c61b944bc4f3594c61b7c52f48f382b63cd214dc3671d3a0a6c68a83651d2602249448ea481a74a0c06981731f3922ee47988c702ee22ea88dd0311345436e3a988eca1af075c2a9508d87423b9a80cc63903850a6e14d8ea49faf18fc14e4eab92b20bfc4bd4e0f8ab2272a56bc15315ad0a6e14d80b71cf137466e882f905f624ca6e8c91d060226e2643cc87123a0bf44ac4c8785f20bdc48b48f382e605c44d2429b86ca3a4c7eb82410536) (ReplayFast.packedGroup 6 0x1884203829b0dd612e4251823d04aa0d9474786870d7e239c47e827b0976118c47a88f90c92101421387d30fb2205439585130bf11afe12a912c8d1f101c25c823d04aa0a6c1b58365003a00bc1b386bf0d1e2fb47938a4312ce24043758a1d0ea612ec23b8463146e11ec4f489c7140a217c0768dbe97db0d941ae8a430dd228fa35fc36b06ca12fc35f929514f328743768a3e8d7f3c9c50e86e515a6291a347c4070972128c11e825505361a3c52189670dd21bac3128a3b147e287425d846313d2281420284270e5a1f640c7872b0bf11a3e12a836506b9101e12a8365080e0d7459b836b06ce26a49c6868f13721afc47687531e4213f44d646bf966e26a42038b370d1e26e411e84b9097e269435f895903222cd235fcb3704aa0a6c31c91970d6e26d433886e113791a3e12a83651d1e2cdc2c6891d0d1e26d48d48407047a095478a468f966e09541b2938d1d1e163448e829b0d26101c3478bed11d91a3e1b28e4d232e06444ac4407966e101c4d4825506ca1afc4dc8e8f0b1a247453c89b50d1e06b48d4c56311d91a3e4d4836b006200741b381c30ea61a3a53cc6bf080e12e41e383b70062007453c84c30c624abc3c481c294f30d9414d8b370d7e26e412a8e8f0d2612e411e801d005e12ec4ce899b08f6256442880ed14f1279e3eb84268d7f101c25c823d166e12fc4d289b1166e26a4018801d0d7e26d4427924a8d7f2cdc14d86e1137a19d4347c5551359101e25c825506d60d947898b3704aa0a6c1b58365080e27648ba4407966e062c12a829b13720d94747868f0d26128c1e383b706d614b47ac863d0c5e26742618959136a138c36d91a9137a1e1433a87d7135a109c73f855b080e101485a44b9966e09544f384b90d7e26e29c6cb371361279e25c89e6a70f0e1452549e784aa1afc4f3537b83fa2e9259ac3651c69279e4f3823d166e0a6c8ba8b351bd609b41b28354a6f3290c2aa935c9bd70a6c53386e314de0d9459b9175126637946f58835048a07bc7364deb8666174c12d4de584aa0dac1b28031003a07048d881bc966b0a6c53386e314de09541b28b3722ea2cd42f8c9330be220d412292c9174b02dc73645358c7a14d22f8c2550ba609842f84b3585362cdc8ba82550e5b027c3964b27a2ea0d2c1a2826d1cd5279e5d28b351fca465c7f2897513ce2c9c3c44dbf81a20e146f24b2784aa3c9c5218365003a00bc31889f926f221bc6df8b2701a2145c6f5537986d60d9c23e875313ae4dce2ab8a5293cf25d412a8f27148618a41b28911032239744f3829b08f613d451749e786ca0da44378dbf08ba18c42238a15019e03dc4f34dbf90de0d9400e802f13f22c9c6df4f2786d60d947934fe584aa0dac1b289d9006200744cd81c314be2fb61338fe4966b00c400e8b3517da266c0e24b3584aa0dac1b29197166a3c9e3178534966b2e945218933166a25d25d2c2550d7d2cd61b281931c6929461b58b34847b08f412a8a510d7e22aa528c23d0973095414d836514a108f659b888b05360f1c1b28025077e00bc9b984b9114e1bb43718899115e228c326823d0dee19c463d80af026a21dc4ab8f270c72221c44182f71c36054c6c944b9966e222c9b98255053612e444c86e515a622ba25ccb3711164dcc316864b06ca007401784b908f603a44498843187a255c8cc867711062e94443537385360f1c1db84c91156132c374846d114d4db652d8a630db6297a9b2c6e114b54066018801d0c6a40629adc3c9077e4a76192929ca6970c9411b492791c2158c493467586d60d9c33a4b37a24a05ac12a835906ca24bc05b8d09166e39ea99fc91113ae159452152c7925e28ec2c68a5e965f2cbc51d50db86d60d9c15282db0a9e3d4a7f2c2550be903860708e8e9e3f007401780ed06ca250449b884b127a06446df4eaf86d60d9c2e78f1e831f4b1c0c6818f12cd32a66168a6f0dca28ba616c6eb0dbe28ca170c2e114ce1bb45174ba585ee29e60688dde912329ac36f8a668cab0a6c37486df1ae629aa1add33f1af50d561a2834b1d5d0b8637486eb14550b5e43586e910a109c64828365004a0efc1928329064e239448a917b015e16fc5d2425584aa0dac1b3827105c20b5c1ad85a50b3a195c1aa86550ac615843ffc9cb0ea623c232bc36b06ca00c400e8367149e28fc498854b0ea6173c48681c1129a063c1218e428cab0b841ad827104aa0dac1b383550ac6195432b86758b9a152a32bc085120919562ce85a50536195437186050cae241433a917b0be519d616d8031003a29e40e286748caf0dac1b3838d0a9d19561b5836714ae1d4c48a460586d60d9c86d89ac86ab167414d836b06ce28dc2a5854f0b9a0a941588a4706aa1b8c4d4435b85ae0b84138825505360dac1b386050caa152c2a785cd0cae0d6c2b18a430db6291a1adc2b1054a0a6c5338a6b0dbe0d6c4da47758aca159c51f465786ce0dac12a827105c20b5c30286550a96173c2d0854f0b9a0a6c1b2838d27024d945bc438d85620e3232ac29b149e4d7452986570caa159c36d86e71396295c510832908f211ac230886313da2824215835b01a20b4c4b5460585ae0b84138825505361814527935d14a6241436d82db1122295a302c36b06ce18142a546d186d60d9c51b8753120118161b583670ea6173448689110db6245216bc2e104aa)) (q (ReplayFast.packedGroup 6 0x73e521823d07320dbc4fc86310f124cfa03ac29b0dd601d40e7822719520b8472485ff0f120a7a113c1cf00ea08f4236822704b611dc11583330ba61b5212dc227047a12ec12d422785360dac1b48367231e18bc4ea847b05ae3cd44f8890910ce292c2318f730c460b1c32381cd141a262c07b827d06220bec4cf878110d2266c4b741cf80ea0a6c11e8227039e11b417483131e6a11dc16b822a862708f41e483bf06ce35cc23b831313aa0b5c2ee43138626273c47889c70b9a383a189c4bb0b9a0c4c1b789010abe28da189d38b13d90ba611e918f08ee08ac2a885ff0f1108ae4ef8a4706de27f20e7c29b0dd608f41b58367195224fc305831314021924115918f13361e243a98a1d12c618c4510827b057e27940e7836f138a11f442e80f7228508ae14d82e1053e32a2113c07505361bac1138ca905c224fc463822b053f0a7c50e82d784520b5a14fc8fd0cea1564510422b86260a6c375823d06d60d9c8c7899b0f121d4c50e89630c62288413d82bf13ca191c0e7836f138a11f4174885c844f01d411e836b06ce0a7c23b822b03ee0b5c570846d044e266c3a9847b062a1634960893b117a272c4ae88530c8e073c15f819301ea12f218ac9e91282232c51b896710be0c4c32381cf04f60afc174cbdd01ea3ce2113c22700e90b5e8c79376853f01d4469847b02e2219a12dc477139d08ae03a823d00620074012802f08ee08ac43f888f04522a2c1b7846d112508ae03a8025077e02bc113918f10c209cc04f8ae10be908a62d08512844f11dc0e4c01d004a429a0abc36b06ce1ffa03ac29b0dd2229c03a898f1062095203ac22b05360ce4374866b05f6096c16b8349053608a419c82550c5201d414d833922ea09842f94075845209f446b8315067245d41b583bf06ce4e0403a8931048a0ba43cb87990eee055c0e481cf0aa64d720abc29f02ae089a114c8d7062a095419c9175077e16ec2e685d326ba4e040e78075126209141748773045101d6136809f00e9096e13e833905361ba412a86290456235c18a9175059203d4306829f04b617342e9935d039e4e0212dc1c9053645d41b583670aa64d740e781cd27024d7c199825a8c530a6c8ba836b06ce191c9ae85cd0aa60ac436a460d85361ba411588d705f60c543cb8f6284570a6c12a833922ea1ba41b383350caa0bbc3058b250b76174c4c78a1126ba2fdc9c08b7f04fa19ac17d81cf0c520a6c19c917504aa0cd4592935d039e183407e812302da0bac051879901021ddc9af8247045518a643582c901ee1d343ca8f648c1b0cd49784551866a1f8225dca3b06de27c225cc36506d218fc2234407995226f44dc86dd13490d5635b89b085430a8428e42e194be1bac51342678dca293212ac8910dd21b8c537423d86aa12ec170818b080e2cdc12a829b06d60d9411e852d0bfe18d48ba8e8f04ce25c453388910d261a1c2fc8e490f0220d43c982e91062263a133c25506ca0a6c25d8b37047a0dac296863522ea101c17086e913fe37aa11ec35509760b8420384b9047a2cdc14d836b006200741b381c30ea6099c37493790dda0dac1b38753097e1cac53c426786aa0b84018801d038a070c25d8407097208f414d83650aa212fc51582670fb11546170801d06aa00c40e184bb038a2cdc12a829b0aa245d22f8c36b06ca46c21aac29b09762cdc12a823d0972101c30685f122ea0b841b283551bc917c612a8365053612ec11e84b9080e183474782e1036606b46f586e9147e1634498435584da0d5225dc2e104aa00c400e84bb2496144e1b5836513b112ee4cd829b0be2101c0f186bf231e0b840c584b9094608f42898fe50dd612ea2f8c2e1080e0a6c1b2899b04ce144a25dc96f144e28ec31485f90976118c3c289f1141a1f5c20284268a2700c400e936f03890b86170919705c2101c25c823d166e095414d83650a261ba4371860d22ea2c9c2f88a6e8c1b183414d451385c2101c25c823d04aa0a6c289860d897e18e450786e48a270a6c12a83651d1e299c3498e7a85c308f459b825505360d9434785130c1a45d474782e114ce1634396893085c3144c347850f0c1a08f425c829b080e0b8425d8641166e45d41b583690dd21b8c4ba8a6f1ee6264c17b83651c9a06440c9891104ce24ca306c513080e12e411e829b097e18344f3ca270fb31bb452d460d8536101c289823d097212fc34783650fb21bb44b889e70322064c306893104cf099c1aa49e786ca0d1472647d994561f644cac56311f91f661b583670ea61cae2aa8a208dcb1b9451986e314551b9637686e514d5183647e86ed1219144e20384b9047a095414d8513097e18b43068ad30f1223f437289148d7f213c48446b794c61b94513460d8a2618b411e84b9097e1a3c203825505361afc30686b68d7f18b4325836512ae2b4c33b8f9d0322393417b89810dca2652289c68f0a1e144c35f933f0d7e275c1b583670ea64dca35fc4b9078e0edc23884770985144e3478407097208f414d83c7076e144c35f872b185a130c2ac85650cea11c44e5472b84aa0d94747868f0b1a08f423b872b0e5a247a395c5650d1d1afe31086eb094625bc5138463032212ec50685f913e210144f387848a271a3c310840705361bac25c84a3047a144c4b78a2708c612ec50689f1080a109c3ec872b17ba11ec43345138d1e) (ReplayFast.packedGroup 6 0x4c2a302c275139d0d364eb8193069a1c0c4e7434d82ae0b3e1a689df059e27121a6c9df138a134c08388bc859f133c4e0415782ae273a0e4c1b10b69055e0ab88f10392274c16786050db21c6438687011332275c4ef83170c32190c41387a9207a271c4ec834c8c0b055c47881c913a6064c4eb86050ac6271a0abc15713a61c4c790819313ad055e0f181570ca61b1c0c989d70c0a4c5a363c1e302ae1b6438c870d0e0226644eb89df0596186433283170c86207441b86c70d7e16ec49d823f117a13644e0846502e2214a4ecc60513ae064c38c8999048e24ec757925a869b0d341838305123e25742d085349353161c7ac460598f61c3431a829b0a3a277c371816b133113f64da84fd1352158c30249bf86d62f924c5c27f0c7218524afc3031231250632592b6920319c43168fb28aab27d44f6855513d116fe8bd836506ce4b2490f90e118fe291c51b89410b7e344a30ec9012026190c30e895e91a70394469497f93ce26c24b0c64b0c9a099a4a8c9a1099e26f2434c869122924fe15482b506a524769b28a26922f18b428e490181be23f631b88d291c318dc28e48d386ca0da42608446919b0dac1b48f53165e193c45f86351f0122fe1b583670ffe152a45aca630b7e292a434c86909a622ca448c2b9055a3ffa447ca3f0aba28da32ac8fd0ab22872145c8ed12220d94486874d059615543218901103e0d742f88f6f0316239c32a828a90d3133c08388f890af25447578a52906b24342aa89008a6b06e429a480787920edc2d790670b691dce30f87728cab195448847ff879200740158025077e00bc1b393492686176229ac36b06ca14d23ecc36b06d209fc97247d7923a0c1448b46938d263aaa3ccc64b0c9a1c723bbca5b141a219c4b7877713e11e5652d8a4b0aaa28ea3c9c36b1671057e70a8ec91b16057c45a878f9ce2088c6bf478186d60d9c86b477781a2072a3b9c2c5224e404a34fc1930db228ac4fa8971094e0afc182869e8e9b0dac1b286170c3218842968a3e8e5b0b44321472b85a20b244da46eb9dca0e7c77646e5a62e1b444e58561149d1afe2df90b6820f0da41b3810708ad01d603a81931371073e0c981cf14dd1ade1e483b706d60d94036862f03624bfa268c4d114311a4e18282fb12a91a3e17d89868d0f0c4417d834c8cab239c18288ec80db0dac1b29366807b00f4036408981124a22174c32905d118a61308a2885870b0c434462587ba286a306c069180d16361d591368aaf155c572455f860e2e222a8c03b06e914461fa93388a0f012c915423f84b208fa27fc62d09fd01ce1fa807283271a140c944bda3ea460a25dc3b9241d01b6102880680d701b40354493875631821e9c3d3119910a61f292cc880f0e8445f43138a0e4aca160c3ef092509f68f8922284b707e4886422786d60d9c3a94193844e05ac0e78a63044e0ca41ab819321b6089a115c55b1209064e13e84770455063e0c7890111ce064c470422b84fa11b411381cf047a0d9c203825b085208ac4fe8979231e2754231847b122a295c50c887305820c4a203c22704fa0b7c4b0826f039109f611382df039e09f44fb8a6284fb089c0e7829b26aa13bc5194227839e01d44de827d13620b5c33a89a9135a155c03a827d0536089c4d289b1080e214425d8959078e0edc00e802f133211c44ce84c301da129c06884f71be1089e13e8075136211b44ce8227047909f603a89b50536073c4de84bb12b218948ba82c50dce2694177897b05fe12f413e91f2897b118427d89a1094611e42358851133a034443491330fae1e1225dc99b00ea0a6c8ba81cf137a12ec31e867509fa4d7225dc64d04fe255c8ba89b50cea4d7427e836523ae06cc2ae935e84fb19d413e440785ae26a411e8475133a0dbc23e8998864721fc1808886862b168414fc1b106b9073e0e7807505360a7c36d89b50d8205ac9b642e987920f1c15a832315990a7e174829f14a6073c94142e980ea26e414d81cf0d821e3c9b6429f839e01d44dc829b0d824db41b583670a9e0ac4152885684ab158c52141cf8d8209540e7825b84fe0ba20e7c29b039e096c23689f1047a0d9c4b7846308ee11ec50689cf10ce12ec16189d50626292a12dca5f0dba289a0e7c25b039e11dc2338a2f099e28520e7c2d704b6073c4eb425b85ae31ec12a86c105361b7412d8a1d05d211ec16b896708ee11b44f4885f0586271c2318a05053e1b44189c38512fd0a7e00e802503c6021a12dc66505361b74322823d0c420a7c23e847708e22174233899b13ca280412d8962853f0a6c36e8255053e0c4c18a935713c90c56236836b06ce159447a87530aae27b2189c9c508da26fa14fc66505361b74322823d06de0a7c4e242e98c960f241e3863312ae1a0c1918f4a85c303a48cc429f847a0dbc310847b1336118c429895d1382096e202827b0a3214448828ab284ab1b0403a823d0536101c23689b1133a089e16b847713520dbc4cc4075847a0a6c19c80750d821b7c20382551e6a11dc23682d713ae27e41b78a4280eb01d41138a6705360ce412d91f3053e159c9af429f94ce0a6c8f9836b06ce1d4c13ec55b26b9096e03a822714ce0a6c19c917514de19d49ae855d010a4d7a113c075044e0b5c52f422780ea290c11e8227145e11dc4eb836f08da27e2113c075039e275c23e817710dd))) (q (q (ReplayFast.packedGroup 6 0x23f42f68167027a3a0c97b930a8bdb18dc46993630cee230c13691348b0b021463d8399006200743588fff0b4a167415481c10106426c4a0818f082e31b44a58c688a6f154c29b870f02d5154e042888c8a6f12e40b28175111a00c400e8c7b0a6e0d6449f870b1ffe4c2c04f855306a60b4c0de8887165d14de0b281750a6e0a6c27f87748a6f31ec05b80b50e160f2412e8947077e05d42ef84b9111a0f1c1b5802f06ce161409d8c11056e14da2c2c70b02961aa4357891d12ad154e04286d106d60d9c158935b0a6f154c7a944b99146186c0ba83bf06ce31ec25c862d0e0e242436985ed0bea0a9413085848973186c0b28175076e007425c829b04ce449413a89d889730594446801d005e1b6431580830a6e18e42ad89bf0d5212e4067819181d2116c0c844b986d20d9c25c87b309060a9c22b45378c5631ec0b2836b0a6e3024354826a8a6f223404180850e1e0b94017801d01ce14dc499801d02ea05940178369005600941b38457056e4d0c44c886915ba229a29bc88d010605940ba802f0c3621b41e384d102ce04e433b8537090518ae44685fd137e059430382a90c3605d435e8c0911920ad415d86510c5641840b684d08c5700c400e808503860e64985826d016a063c8708c188c3722341b58367114602142ce861b0c5617942a58a888c57186c451816502ea0a6c0b582668c37223445180850b4a0074018859d03820edc63d83990d0a0f1c01583bf005e192c38389090b3213fc238899b053619dc04180e9031e1e1c46189370952394a278cc7b1ffd064642188a7112a186c44e4165805e13c40c8888d08ee18ac31c846b08f2007407481650d4a1c3414e81b9165d05960c8888d08ee18ac235847902ea0074017829b0e221ecc0748165224a47b2388c29b0322223423b862b02ea0b4c46391ec8c5722340c884f1114600bc23c801d08d603a431c8031137e02140e0829c89e30644161870d0e1209fc446808511990b0e25f84fa857309241218938851f26d4124890c839b12fc78b4191911a021415c84bf08f205d400e802f08ee11ac23080ed18f606443888359016e053a0c8c19112b225e4161897083230b94017801d01da09ec147881d103e20947b7875503220734068887310d62144161c6e305361c3446641cd93fa21544ce88f513c224f432283170e5603dc14d899f0e1a073445f89ec832312fc0c8872b02260b0c07b89e0832321ac4249159032224cc42f42c38c561cac161932113423c5c1818920851f00bc00e80ed097e0dac1b289550c5613c439580d111c21d447b7828f03163c5c8e8818e89e321cc43584f110a125564fa893d2025238647089b510a22684162932091c329d43c2932110e613c4435478594322844278c6e320250ae6446847911c20ae433b846b1126220c44588430c5613c415f82c301a21e143aa932108c222523c3c8c31cfd0ae644682b908f211ac017801d01ce224c4418843002e034462442b991c205d448482b90f0e0a6a49ec9fd13ea1b8c4ce4937806200740e188c3031e36f215cc1750e1a1ffc48489370572255c31a870d111a0214597493786d60d9c2a9870d1212246444649338c6a0dac1b28031003a14b429985ab1fbd24763278919810a3d4a484c64b0c5a255a470c3c7005e23844a3813891c31c4489288e10e2244941ac827504de47748c248e189c622341cc83b7003a0284985826f23ba221c0c780b526160d9c8708cfd19f6331467381531471230e643897b12be2552443c36b06ca4a5237ac95911ce091c49b4555910613c617b8886895310847dc84f109510a8600b8c6682eb1934338855b111a0e641e383b7003a00bc0428083054231ec4ab88e102ea406407688c30dea19d4463818f26d2155446e86b31062242448c80a1029204ec19a881692334c3421092ad19b5242605b814f151123761b3886d0bea02dc8708d0119f6336c9308cfc918f16944ff48c3911a02141508c7b02ea2cba45ed3431ea50a8631686f305411f5e018801d1fbd18763eb89b90c3a25623ebc7d712ea0c0c49947d7860e1f5a457c36504da09cc2f5835d0be24772446c15710a70d9c90f482794ca1c72155c2ab05d118162f883650062007430247ab91ea2674123893c8f530d3452d47a78c6a26fa3c3c8af114e1b8c4454775923a298a30dc61b03951b464bf872305351a1e1b583670eea4c5c37286d10ea6158448644d18d0e28cc26888dc8d0f1a1c46384cf11851a1e26984d91401156e1b5836913150d361b583670ace156c1a689088c53108482d8a2c8c3b0a1c18487d68c0b06f41ae434d8ea6292a187c64d06ca1f6433e91d703722462179c17710d507860f0904882eb18d428e415782ae27141a68999139e18a430289d30dda0a6c17986f513ae26644e982cb0dda00c400e8025005e05d444688bd066a1e1c41387a90d0e25f433e830e85e726644e2860513a61bb414d82cb00620074012802f0e3e05d40bb888d117a214c59082f312ba18744be87a70f551816302891798f61bec48b80748c53055c1a689cf059e26644e289c102ea22f404088f1048e18a24e0c9c513822662314c629127527060bb88528c0b277c26984cf117a041c4e0434d82ae0d3430289e706521be479e8c7b0a3a18dc316848893cf0d340ab89c513be273c387829b0dc213fc4e949d98142) (ReplayFast.packedGroup 6 0xd940af85330c7618f400e888d010603b40b2819300ea0f1c1db835d204a168445783990952057c44683990a1e05940c9807506ca0d741b585330c76020c31e802f003a03b42d0861d0bca0f1c1db90251cfe12e40a7803f016247241f283e71b31057e0af8275111a05940c98075039e0f1c1db9025003a00bc3928479010a05cc0dc80ed04733c5c451417387920edc2da860482bf09d44468165032601d41b3808502e60bcc04f86050bca45bc187888d06ce05940c98075010a05cc179809f0c0a17948b785270162020c13a8399039e0d9c4b9809f02ca064c03a88af078e0edc812850f06d60da4017936906461c7c24182d71ee6112422b813b0472057c15c8f0b1b623bec02e874685730d9c8e483ff00021f1c3dc83891db9057e1b389730326057c8e4800115d63b6c3a38d9482bf057c3c782b911c90c8e0b2819300ea22bc28784e306ce25cc73f8e6b223a478c3e380010e7e0c8c8088d9886470d9c5758c4d1b290bce44683990a1e3fac1b3808502ca064c03a827505e617942d0916f1a0e0c3e9b4819302ca4df4187855d11da0c1c48842f382ca064c03a88af26150b864fa84a714cd05ce446808304ea073c0b9846105c205940c980750db2224c9818895114e210c21081ca85c305940c98075039e22341cc827506ca020c0b984e3005e007407483c7076e4094287836b233a0b840508ffd0a6a3a04296888b0bfe1554178929b05e90b8669f930f19c505ce16b817284eb22340e78031003a00bc23e808504ea08a40de82e102ca064c13a89170c9601d432d8c7b12ae22345288085045211dc233847d0cbe073c3eb82f30162141c0b384d0861f064c0b28a53060e26b2179c3c702ca064c03a83b7204a00740178f7902ca0f241e386830256134213ac88d08fa05940c980750cbe196c52881cf078e0edc81283c9003a00bc2da9067042203b40a788a2839f0d941b58f590b0e18ec20b850f02ca064c03a86d9006200741b48367111a11cc042846b08e21c7c3928c7b0c9a19d47b985e50b42255c0de866312e6073c0728447094609d4179830f12f621344c78307264d0bce0b2819300ea1b646e886a1106620841558a2b05e626d2155c165032601d436c86190e5a190c165885084eb059497541cf82ca22341cc819306e21ec43e583ff1cfe0c8c6e88992832705941b58365006200740e7875504ea223404281930c763d6429982ab0b42265c0de41938eaa1af40c98715111a02140e7845b0e061abc26885bf0d7a064c3aa836704ea0dac2a7854b056e179403d8c108f2b158c43d47878c32072a3aac88d0eaa099c0e786af111a059435e81930eaa1c6c19483670f0e09a41318353054a0c6c7a9478787920edc1b583650b6a3d623bac26922691d5623881ce8d7b073c0b286bd14ce1c46238888c8d7b05940e7888d0d7a0214488871104aa09d41b5836500620da47ac85a10c7614cc1558447245e0d4a388c1cf078e1abc0b283b7099225dc44686bd010a24441b583650872158c521852d0b42477429946bd82ca297a357c1cf08d622322f6c8931086034444142d7820e120a0e7c1cf05ae1abc38185ec8d5f073c35e82d70d5e09bc13486d18c0a099a35ec32905be1bfc1ab46af839e0ca400e802b004a00bc1b3919506a60a9416d88bc8c5722ac72c88928bdb09d42fa42d782ca0b5c2ccc3c9076e09d413485b485af223404281cf232a059416b87030cea064c97542d7839e4654194836b06ce3d4c2a782a506a5073e0b281cf05ae1c5c38c888d010a14de45f8f528a270074017899701d90b5e446808305ad12a60b283c9076e0074050930b095216da16bc165039e0b5c38d827506d20d9c2418457054e276a25cc3671cfe36f49208de08953143c0b2930b029e168442188931156220c43f8feb01a20c2466f43558472115a16bc165039e196c1cc8165039e1c54042829b05ae0b7c155835285af05941e483b70062007413480b7016a16d428981c5258e063c8708d008537073c38a919905be00c400e802f200a03b43198807232e2944174835304de09a4078426786d60d9c3ca8753165d0986068877282e721dc44c81731085086e1b583651e2505d60bb886282cb1a141e383b70062007401583bf005e22341cc817502ca14dc10d829b04ce0d544b08f2105ae11c42c28c7b1336231c0e18083031e230c07688dd0b32394c73f84a91b79086e29b84b902ca05d4446839904c21b448fa858504361ac43538fff0ab6005c73f8cbb118611c4973809f18921404614421b82ca05d429b82610da22234042862d09720e64018801d10da086c52881c10bda438489a45ed810a007401881c1013e495c688421b82ca05d429b82610da2161444680850972221c8cb821b1186063c719421b813e086a2c2c2810cee2422130c88d02ca1614383801d06d200ac012802f06ce17b422b8107054e0adc9a182608b7f16fc434861b911e158c2ac8a4e8b7f28744ca8a2a84c321b444687a7010a14dc25c816502ea0e64018801d0c360984985809f0382426c27e9369060625e44b184d3116d0986018801d04da098405b81c10b7e4da230dc86d06ca0d9c741861b016e4bda30dce831cfe0f8c1ff87c90f5e3d143e3873f006200741b3930b013e070472792a11ad517b6446886d010614dc25c816502ea0d941b3848309a2)) (q (ReplayFast.packedGroup 6 0x31ec04287a7115e1794488890d26fe4e0c041861910921cb4168881f1ede1ff410d85330c7618f447a88e701a20c248d5421b8b0e07dc03a823d0db20da48ee91650cc61a7418388ed04e2265a0f0c86503a7021409541c983ee06e609580850c09059632d89568257059403a823d0372074c0958713059d04ae0b2836b06ce04ac3a981e30dca1e9c09581650372274c03a823d0d8e06e44e9812b03c605941b583670ea61b941b2831503922574162891f13ae0c2430c81d313be199403a823d0db2190c40f87fd01021a744d4848883a706e40b2812b00ea08f43818701010227020dcc1b9073e01d49b841c98c7a06cc988412b82ca0074012812b03a61a1c0438f6b024224cc0f08675039107860e981e10ace49e452741e1845624320e4c36500ea0d9c11e816503a61a1c36c83c7076e0dac757916f0b76179430285f11eb240940e441d382ca01d411e86d906ce23c44e992790ac6272c4e38eaf0cea45bc49d89df0b761794190821b0be2275c4ae8be126a220ea095c16500ea08f438a89170e260b3c03a823d02ca1c4c38a89170e0e192c0dc8c7b07920f1c1db8365003a00941b3839f010e196c7b5811908ea11a44ab90250d063b8431584d102560cb49b041c9839224344738915122223948098665103a20dc85b41c98ace3c5c45341b986ca01d47454193921a253412389b482cb273c3d482ab02ca273c03a823d07920f1c00e8025005e192c32d865f08f6118c37e870912ae22fc3ff8683010e072412a81d3047e0cac7be416582ca01d411e82750556064c15c865b12ae06e436582e90e4106e61b5836702ca09d41df82ab032601d411e82b90cb6255c11c854b139e07241b2801d004a09640f08481010e041c35b81b9015e0b5c1ad894885af01d41b2836704ca07bc05b92c725922dd477141e18062009404081e084b3059413a82ab032601d411e82b90cb6255c11c82590e42277412e801d004a270c043425982ca09d41558075047a0ae432d89570472007401282d72092021c12c89c285af0edc155816504ea01d411e82b90cb6255c1b583691ee61bfc1b381930472152c4e783c7204a0074012802f03a6021c7b593531f8a04ec8cc807506ca1a4c0a4862b1da50ae63d489ce8557273c03a836506ce32741cf8ca084eb19445cd4193939e064c4ab89090c6a1a1a0c9c36900ea08f41b58fff139e05941b2801d004a0d9c2ff86710a5a1ffc45f81930902021c0e4825504b20d5212ac8b51291072603a836506ce1baa0c9c081039d05964e781c906ce01d41b28165193a064c1b5801d004a11b42378687010e18ec7ac81b912ad07261b3807506ca059476f84ed144d05961b5836702ca11d404081c90472152c59141c9832601d41b28165187a11d413a895682cb0e7c0b241b980ea08f41e483b706d60d9435385b50b5e06c42994165803a009404383b7032601d411e83c906d60d9465081b90882255c0b28f590a661a9c0e4416586ca01d46508193037211044ab801d004a021c11c878102ca28ec22e8556847301d412a823c837306e400e8025010e064c1b2807519420a5411e82390d6e18ec39282e905b609bc1a9423986ca01d4650829507920edc2d782391dd50a5603a823d06ca0da431b84470d52255a11cc58700ea0d94650823d076e0dac96382391dd248843ba872508ba089c0b24239a58e128c11c41b980ea08f41b2836908da13e40dc844704eb18ec34341b980ea0d9411e8c3d032611044ab81b904ab1b243ff41b988b211b40128f6b0f0206e41a68a1083730e141a68a4e832701d41b28367193e273c1cf8ca282cb4e1c506415f80ea0d9461e40758aa601d20abd093071501d60af81b910a6055c03a8477165d01d60b2819300ea06e43cc815f06d60d9c39287210cb6073c2a7854b055a1b244ab41cf94764dd452541b983721c440c981cf04aa09d40bb888a84eb05940c9807503721c4c44c825582ca0f241e381930372245c63d864b00ea196c4ab86830e260edc26181cf117604ac0b380b10295073e0b2819300ea06e43898917111a11f4233885d10e6133c42c41b982be22340428083039e064c0af84fd111a02140dc819302ca01d438f867502be05dc32a8a2083732234041808502be06e40e7c86b10be158c42441b9911a0594042815f0372244412a8a6683732234235808502be06e44f489f50ac623d20dcc1930e56223404283670106059403a870108c213e40dc815109c6057c36c83c9076e00c400e8275136a28fc5358a11114e0a5499080cf08423c5c2db81c110da14540e78efe852b199418b836b06ce1d3c3a888370ffa2f841e785bb1262152c136809f149e09e435f894c84eb057c0c984fd111a0214230815f04ea23e42b18a0484eb2234041846b0556207c7b78bdd103a1f6c3118165032601d4042815f0db2101407b81cb089e033c21082750f2a227213ac88d010a020c0b2819300ea1c0423084f903720544271815f07920edc018801d1e2e16dc0e0886d16fa073c14a8966839f0d945a8851514723c220dcc15f0372073c0b88274855705940c980750db21e9415589f884eb064c4d084d91379073e46588d70ac622ca0dcc87310b21364422417387fe3e5c834415f82ca064c03a86d906d60d940af806d0a66223430b863b0c7a05cc392847908c21dda0b9c02f06d6) (q (ReplayFast.packedGroup 6 0x3bc03a823d02ea1c74230836701e60edc1e4818d0b5e11ac0af864f22de1b244ab861708f21b643ec877682eb03cc0c68075047a0dac1b385e50a95041e079816f01de01d411e87250cea1c7a079c0ef020e04ac4d680f31442020c0ba40f3820e293c07789ad059605bc5298619031a161c0958075047a1b6423c886301e61c0427c846114ae190c5048665103e072c3fe889f019e1a74183819281e7041c52780ef135a0b2c0b78a530c3206342c38075047a1b641e483b70b5e1e6438e8643103e1ff407987d90cc619f4347869c81e7041c52780ef135a0b2c03a823d0db205bc5298619025611e443184611412190c40f80f312d617dc23589ec82df03bc0c68107045605bc4d6819104fe0a044b582f7130d0646083816f032228840c68075047a1ab47ff851d0ca2295c2678a088323041c0b78075047a1c34525416f831a01d411e88910f2503be0c68075047a0d9c077870f112205bc113831b165d05be03a823d01de1c3c0b7826f1ea505be03a823d01de063449f84f081df04ac03a823d02de1c0c48c816f076e0f240c68075047a1c0c0dc85b506521c14326859902560f1c1b58365003a00ac012802f06ce152c9a186c9055a255c13a84c3032218ac0778de9010617b20c8c2dd04e105be0958083031a01d411e836b06ce05bc2a585e5117d05be0c8816f019e06342c3810700ea08f436c8a4f14a6295c431896b0c321994396881f113e1ff434e869b0612128c0c9cf17125506461b3818d0b32041c03a823d06d60b4c0dc85e50e32152c52b8a2109a6486c467416f831a041c03a823d0db20dac1b381910372179438c854b0326293c529886313da288430c872d02de10b20dcc2d3100d06460c88193831a041c0958075047a1b641b5836708d6116c38d85e50a96293c52988630f0e28220c8c18d020e04ac03a823d07920edc1b5801d005e0d9c07681910b5e02142f2854b269d064603a812b047a02140c887190a6d06460c6810700ea08f41e383b706ca0d9c38d84c30bca37a46f3916f09e628820c6c12b00ea08f41e383b706d60d9400e802b004a00bc1b3818d0392152c9a185e90562020c0dc81910f4e14d47ac80ed204a064c38c8271043717b43158de883270d940c6812b039206441ae818b06d63d640dc85350f4e041c04280751d1e0d9c11e854b0bd2074c04185bb0cea3abc36c81930dea1eac8098773103a034441b886f043a212a0c8c1b9031a04ac03a8367039208f41b5854b0bd2020c00e802f004a00ac9a182b70c9e31ec1b4821b0e1a064489a80e7052a31aa0c8c18d039201d411e836b043606e4095836701060074017802500564d0c152854b0bd21b643d980cf226a064210dc107031a04ac042807506ca3a3c1b381c9047a0dac2a585e903a6086c12a825910ad09560c98107031a04ac042807506ca3a3c1b381c9047a0dac2a585e903a616ec33a8eaf0db21d3412a883b1042190c16584fc84ab01d411e86d9043a254c49c831717c1087603a823d0db2095433290b68327041c0c6812b010a01d41b28e8f06ce072411e836b0a9617a40e98eaf0325086e1b3818d03920074017802500564d0c15882a500ea08f41b5854b0bd20d4a0dcc18d039200740178025025600ac1b39343020e021403a83651d1e08f41b5854b0bd2074c10d81b9124e195a10dc07506ca3a3c0958085003a07dc0fe81b9181638d20e9c12b073201d41b283671d663ad41f083ff0f921f1c39a87b9099a361c0588d17239a39aa0e4c07506ca0634095810707320d9c0e4892b04da074c7598eb507c20ffc3e387b9099a0e2c6c380010162422468b41d3820e074c0c6821b113e01d411e870314ae1c6451081c9125609b4095836b06ca00c400e809f0106087426988cf064e486c1388f592665086e08381d3031a0724495826d0256021448289ad048e251410d85d30bdd086e08389ad00ea08f438f812b08f2218c495826d113e027c13c8171119d074e0c68107149e04ac04289050f4e4d320e4c12b010a01d41b28e8f006200740fb81b9043506360c681d30da106360c681c883c302d475941c98256020c0428075047a1b641b58365165e0d747ac8a5b12de219c4f8818b04c1063629a8266820f063403a8365020e3a3a0c6c1c9031a14e409581e1010a16849b440ef8256007401780ef08e6039a13ac3c9076e18dc31d85ae820f14e40c68275039204ac3d38075047a22bc2c381b906ca0dac7ac802f0be2007404180ed051e14b430b835d0316021436c828b0aba299c4da897113ea21ac16385f902e203447b788d70d3e10ac40f81070e021e12147c075047a0f1c1db836506ce40942c385ef07920efc19c87190e06178c10f8f170c563adc7708ee9049e243c40c42758392161c0c6892f10ca0d9414f4271878e0edc26185131e2d096648882471371095648a8247137906360c681c88437070410d423f84023932103c20715b5086e03a836525924dec59a41c98a7204ac30d8085106906360fb8075047a0f241e383b706d60d9410d81e3039208fc12a85b5221222bc9bf828f04861c644a68a2b24860964299863b0c7a42541708971031a397212cc3c9076e07dc2da8075047a22bc4cb91dc84ab086c0f187a710c908fe2ae821a845701d411e8365192e32647ff421b8a7204ac03a823d0db20dac1b281c903c2) (ReplayFast.packedGroup 6 0x1c2b782530c3e0b14146834b13c511b60588d7a88b71f3c3bf81e7230239ea220c1e723010dd68c0908318ad0236046831f8cda0c5e0588d8081eb0f8488e87c70e7e315c706408d816e19b422083e1011a19b484b87d10ed213cc4368d8f01ea04f46b1879f1d0503d6336808d10da363c6208c3f07c2425c3e8876909e603d41dc8e831b1e268c0a8909d0f3e358a07ac3e1212e1f443b487cf0efe13cc02580cf01423a0c0fb834113464534127818101ea07940f4831f062d02361f0866d08b60d8405890970f921ebc3ad84f3019e101404690290a1e00141ba445b87c2425c3e487af105219b40588d66889b49fc83a424384862e02220c0b11aee02c41f08c5f1af110b673d807b1af1109e1e88c6512d110167fe8d4f027a35721e9c86d1a610f4634c858f16750236496808d091e15c425686850c490f3e10b8b6a8453023c11443c98afa3f021e3c4ed080226bc3cf43bf842a46221dbc14308860f4a1c5d09918ad0e160a1895a869b0d3473c83451cd50de6287931a86d7053c556436982a247a218ecd6d016a390a093c36107c213cc20087c9091a1f443b487c70f7e1d6c62f925d02aa049c91a831c86cf08dc2ed43659d1e21b46c1435587c20e6c87f434d8682403a191d04b00650c5e3a78112811b0234843431587423eea0dbc03b074247f200ec01d036d019600e806486230074259430f803a3e62084c01d0211074600e81d081af007406b42f5803a3d0a0ddc01d03750bce00e920685d300747ed42e1803a454216ec01d11d50b5e00e867285a3007483742cf803a41da163c01d1fe50ae600e85ca836b00740da42ad803a0f420d7c01d035d00ce00e803285570eac7de429f81360a6e39a8c1c852f14648e44295895e0dc2147c6591f910a2e40c851724f509fe91084bb0d5209ac2624279844642ca13ac34316a909c601f83a120d109b608e850684cf20bc3e342618a2a49ec88e421d8a2e079c10e42598d020bd212ac0411c7d08f620991648473428c221814320f62222115c34304a508a646d8443028622241bc83d2844f0a2414e8aaa843b165c003830504a5086e30184a083bf12240c9848683b720c439141d383ae0c6a0e7c74b247107267c88f768373024c24f89aa832718ec5034191891e208a07ec1432146023c24d80fc831f105c8ad40fd803a030c0259035026a415c0b68b7d01fa04147f8829701cd06360c7818d1c71063e0a881531bf506362768a3902bd05d602e83ed1f2a0014803416fa1324be2056c01d027e126c061905712520f6c0259033015a2df47f1816c82cb0f64794415f9ea238d20abd091085104ae16a81b31ee1041e48980b881ef00740ed81df006503ce00e8a35215a1f82077c5170ad62062074c3e102ae206203ac62f087a456a036d0eb06362c8a018d04926b100be99b872480570e9c895402596d22d9c2ac8b10803b00740188075047a04ac077802b010a11dc38386fb08e20094114806d01d206f2012c025005e290c31389f8805f0094311862113d100ae012861701de192c0958075047a0d9461e8957005628ec52886a708e2297c31189f080570094077812b0c4e11c44f8402581de01d411e802500561c2c38389b080570094077812b00ea08f41e483c7076e0074017802b01ee041c38b86ff08e2130c14d80ed02de3c5c2da80f2820f00944dc80f701de192c0958075047a0f1c1db836b06ca0da41b3847108ee196c23384c3133a269439089a1080a129c7b98649084e3b846538ca512f61f4c4ab866b102a08e429e854b135903de077812b00ea08f423b87150df626942338950805703bc23e812a804b04ac01282c705920214077812b08fa2122012c025067201d411e80ef0e0e03dc379812b117e00aa07bc0ef0c5a16143258075047a2944353822b0b56156c461402581de04ac03a823d004a03dc23b86fb01d30f1c077812b08ce11c423e83c904fe192c31989570d060074017919901d2441c26840f7804a09fc077864b0c66255c3318339025601d411e836b06d211dc39082391ee604ac077847108ee119c083864906d60d9c2a583c7076e130c03a836501ee3bcc7728cab089611342748a211302150c29e8b1281ef04ac077847108ee119c083864906d60d9c2a583c7076e130c23e807506ca292c29f853b0a82326c77084e9130221744f2831101ee497a083c36b06ce152c1e383b7098601d41b28a1513c2280450484a71dc214fc77940258672041c012812b010a0592012c0ef02560094042826d08ce057c47c4025867203bc09580250c5e11c423b847d02e900960958085004a073a0bac3c9076e05d42da861d14a24b1c741417582de00bc00e80ed078e0edc2618f16820f112419c80ef025601d4018801d020e02142388165045209b40e1815f270905be017801d01da0f1c1db84c300ea0d9410d415f825603bc1b2836708e201d411e8083010a0ce41b58031003a0594114815f038614e485d854b1e3e179412381d31d1d0596077807506ca18748ee8e4d00da063a0afc12b01de11c403a8083010a00c400e822903864e242ac8a5312d60c14351410781de04ac238847d00ea219c4b7936b13e103ce01280ef025601d411e865b14a200ae04281ce804b03bc3258075047a0dac00e802b004a00bc1b388bf2686152c15686c902c903be095810702de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8cc055865f022e0af202fc08d20ba306c60f84ed00be044c3a7899f1a0e05744d1417f89da0e7c201808d02fe0a2c689417f811a072c27d8d0f011a0afc3e887690f9213b41cf8007011a0d842f98a2317aa434c0428d131a0a344460f8c1b0af215ec1558b2915d634240f4817e8397023415f81ca82ff4174276800100c2017c1b9841f083217ec3ab87910226057419d817e8397023468786d9011a1f443b487c70f721f3c39488110f9213b41cf800707c20d846898d051a22307c60d853f15d60fac11080010016018402f844b21a60b042bc82ab1a12101c1b9841f0bf620543c8881d03d2072a1e4c3d90bca0f221fec4e524090fa603d8d0885970064890422781ee4d0a003c007044e023467a422184421b142e341cb8ada072c32182cb03010ede0468d1286d30da42f283fd1a690da61fc9341049a087c1b48f22800f0edc00383e900920e7c1d59345082e252a1f4c3b709ca10b41f4882888e73d44684442d844e10160468d0887fb4d0490843b7844e023440c87c90f5e20a468483559ea2343a18bc3d51321001e003808d044e3442003c00708b60c5a077c0b519ad001e00380ef044e023468240ef873e03ba18bc227011a0afe05a8cc6800f089c04680071a8e49041db4007800e089c0468d0f06aa089c046845b1ea202d4666428b90321f1c3dc87cf10220e7c1f0853f0ae62bac1f585c109aa43a2003c227011a001c18b821d9a3a3d4468b4007844e02349208007076e351a003c1e7073e206428b81fd05161f243e788a10ed61dfc394821d0b22001c129856f0aee187c15f86e9233d0ede7a88d30844f10b41db8405044e0dd41cf83e1075601241fe81f708f20f5480f9345082e11cc99a8685033d11e61138e3d167a0ff61fe842c88e7371401b90a8885b089c1db8f511c7510161db840510321f2439a88d90756089c720901f1b7510161fe83b7053e02347a8930c87fb0f847cd43b78112089c71a429789f23cba113c45b052e0ff41db839f186e00e404683e1215202d41d580491b66407c9a28d57087a053c1138d96852f116c14b83fd876e0f841cf83fd186e00e420290a91d960f547cf8dd909da22b2202c3b7080a0f841cf8039011a42a4986440587c20e7c1fe8039013222c439b87b1105213cc75b43fd8072300a1dbcf51076d0f4619a92b8876f116c1db829780720e7c1f0829708f10ede7a883b703f6022473643b78072422a1bac39f21562bac3e4800125210c7e7088dd3201a3ada092c12520d903d634c896901ea165218bc08d06aa347a13dc0bf014d08fe86991e0831f1a9c38e418d818240ea07ac50f031d023605b839f031a19b407a8375028202341f080b11aa208fc6c3803f24aa0e2c7fe842c831b19b407a83750282126c1ed83e1047e0c5c7fe80b1031a0c7c6d08e8321de0d0420b827b09f2131218fc66d047e02c40c683e124aa35ea18bc23f0cda0eda13dc3590bea2b0a11fcf5101e908e602182150ccd03d622d8317016e0e7c13d823f011a0f8407a8123047202c484b89350f8e1cfc95084051ab108e611c83e1212e1f1c39f92a108d909ee11c808d07c20e7c40c87c9125a22841e88935063e09ea1e8c3e11cda317c73d431f89e6317c1e885151ba508e6239823f063e0aac11c431f873e0f84279831f07f911ce22d80b110321f2449688a108e635e222dc819063f1f1c184c73f254109ee0468dc8847f0e7c13d4207840e08fa162c48d09ca27ac8af428f816a360213dc31f016e09ec1f0828f212e1f243d788291cda1f243d7882908b50a3e04683e1212e1f243d78e351f720a3a13dc3e1212e1f24496914b082e3e9a06ac4b106120352077c51709e620643e787290efe1f243b588a1058a07f40f38f9305163cac0778253000e15bc4d386970d1615d4323834704f6106c90c864288fb392c75d91d31ced110e6b491d31b2110b6058924d1ad10e2e9848d8e858b0f841ff87cf0e521dfc3e4876b03fa0b121bac38b148a0dd21e3c57d256a0bd21dbc0b11ace49046bd437595ae0632147cdbb2482372a07ac28f01ea0e2c40c87c9125a0dd463a846c871702c43368d5c86eb13cc97d923c851f0e2c0c6c08d051d03d60c680f5062d063605b8613011a0edc1e3818d024e0dd20c6c08d031a184c1db80b11ab205247fe43c7816235421dbc613071702349778db8831b0edc04683e1031a00fc1c583b707c2472428c80b11ae10e2e1db83e12482380c1c5911c876f02341f090970c261f243d788291b6e4bbc0588d4c86eb02346dc428f8162353a146c699040209820c6d07f1b85029e02e828e811b0e7c05b80b1011a19b46bb408d814e0234336828d016206346bd428d87c20ffc3e787290efe1f243b5808d014e19b485181f7019e02c46bd88890a1e0a346b342398162360a114c77f2489063646d80830471029e053808d20c203f4053906106da09041f0866d085a0f1c6ae40a788fa029c046814300964cb400b8e6d02863ff446d8443111208a404180eb05523dc2053c0b1011a0634046847d002e029c6bd8c350451029e04681431ffa079c23e80ad002e428c0fb83e100ba3cdc053821f06ea0edc1148eb119090dd673d83751c0d11f60469241016206360a18ffd031a359a046c39f011911e605a8d7a88e713cc213408d811a19b4838846c858b145c146c1e7229a) (ReplayFast.packedGroup 6 0x36615580071d3e001c06c8d7e826320041fc809105150366003810502620884745809d0afa018c02388010122041400388851fd6105c2878e7f05a2047406c428b8bba02bc539822681b309048c8834103c6448c148835305162b0c06c801c85a3001c73f809504820e0c0a7919106822b0c0f1829e844304140038ea507f213d4031813101361cec39c877f0eca061e1a5824f206205f2098c1ff1cfd02760988105000e0e741f48d7f07321794003818704420fe42be80911faa122c80f85e518f601249a2841705a232f46f884931c52055404e42d185a2079c7fb873b0efe484475242d19cce0b446e04187873a001c7778e5b03f6079c0c38ff687d304c41cc80071f7a3a2a168c4f521bd04c60988105012a090405c82ab000e08841ea83f9062e16847cf83ab18f60b4463e849285a30254943422183f638e2098c3ff0bca041400383e905a235fc2f280950482001c1fc806305ea0fac11081f70b4a39fc1ac834d01361cec3bf824f04a6087c2b180af026204b4201cab9158a266c554422187f202442f282410afa001c2db86851cfe0d641a681ff04410fa61f48e3885a3169c1de83ff0bca041404a8241000e0e0c1f58d7f00c639fc1ac834d03fe2d4c54a8085029e0b4458785090ab22d5a1ffc50f020a001c1f5cfeb1d150fa60fd8fef1fee079c7778187830e1cea1e9c0850102225a1c4d1d707110ede5bc8249179633045e6439f89d202921cdc67b0c9a4594293840b081e1f8427d82a30da6485423f43898c1e12843018532870f024c35d43758126030c0194373a06e17721a3c1271469086e16b821b0d710cee6b6905d1a990b7e2f2821109f62d52160c09320aa0ab20c3c77f242101ae0c38051012201ac94f81c301ae036406d844c857f014407692dd08990a6e40083f921ee0144048806b0536069c148801d01ae036406280c101b6113430a903b0a8e3d7a14dc1c305361424627429f932e0d4c16f829b83861424598428b837e0a441a98b5884432d745a9890b0b460b5c4c68085037d07a6285803303cb104c066417f816a05fa0e5c0071a19071e1fc80910ba603cc19a810682ff001c6bf412785620c6c423411787ba15f47fe85e522121a9c87b85b322ca12740a44105800e484c6bf40f581623382074c20b1d0102262c0826a800f116c003400ba39a1cd43e487391e8e082c2799097073203d2003c089016a001c00583e1073e47dc8874089811239ac003800b05364732044c00707c2002c1cf8203221d00fe7af9048800f001c1ba800a800f001c7a88088800f0e7c01f80071d4e00fc00380b500160f8485480012476360a044c03f001602d400386111d1d001e00382ab016a03a404481050015022600580891b45041676c8e9081d3001c07483d91f5a143c22d80b500160e7c7f58d7a81d3116c05a8d81016a002c8628d7a807f00fc0748e75007e03a4741800b03fe0a7a074c2ab000d03862228abe811b038404d406183fe3a1201fc39f007e39b41cf90fb0f921cd4005809b03fe39ea01fc00b238643ea005c0e90b7a002c7a8808d198e0184082808d007e0a2c69941058b0e21b2030c405016a02341e9800b011a47ac3e8876900c240346828ce924d2341a030c0e9020a0f841cd800b07b200fc04681170d6213e403090ef082e2faa08bc4ed0be60d341ac8bbb175a2f0c04284771632158c5e241058a1e4cc2074c3b7007f116c0468cc7016a0234663803f1ea2002a01fc08d07d20e7c336800b07b2005c003808d07c20e7c07485e7200608347d68b4d188a143c29385210d564cf460a8ccd19b24594534913b09ee1f243e391e30f5e1ee4000803f06e20e24661841725b503a6003800b01d204140468d0509da0e7c1f083ff0fa21da40468ce90f3e341a082c57d07b2024c24d813f1252030c15682f520ae05b408291ef003a06ec82f91d881d30234005839f07c20ffc3e4875b01d2337482c8ce881d30f6424d82f5198d002e22d800a817b15f42f285d880c3023466e405f83d20d1c129400b873e1e6c04687c90f9e1f2c3e8877f0ed2017c687808d198e023405a8d05011a001c496858710da342460d812702fe018466e800b0d162902030c11d00c6024421f9359118a06d40618ce880170e7c276848d038e24b405e800b01d214f42a18116801724b41b0800b00c2434c2ba8116838f191432490b482ff07a41a3880f04a5017e046805f1a1d045e24684ed222e108c20d84a5038d017e04682bf011a05fc68887d10ed21f1c3dc87cf0fee13b41cf8007011a0f846828cc70556342402f8d150696045c1c481cb2416341a0e5c4d925be341a08bc08d073e417466e806307f21f1c3dc87cf0efe13b400b800707c200041b991e303ca105c0a881cb015e112410f83870ab2094202fc08d073e001c1558d0920ba337403183f9184215f424687d10ed21f1c3df87b909da005c1f085e51002017c11080e9071214e422485d90d82137c0a881cb022e11ac0878f6a844302341cf905d19ba1f1c3dc84ed002e001c1f0800106e6478c20b81e50396112423084630ff60e1a0f2c7d10ed2268c68341cb80c60fe4610815102aa045c0578ce910fa40ea02fc5e50afa2004046839f000e0aac684905d19ba04741fc8c2109da005c1f08bd514f6021459481e503d2017c07483890a72157422485dd17f2)) (q (ReplayFast.packedGroup 6 0x37f42208e1a86d7096c066801703d215f41ee808f1eea122c05b806906d60e6443c844907ce099c3fa87f30efe1f34254917d1da6110472e44a9a2be3ada1b5c0cd04b60f743cd87c70f7e15f40478f75091601a413dc3a910f21124133c3e702b613b426e41e98afa0f740478f7507ea072c2be83dd011e3dd402183f500d20e9c43c8073006a11540f441cba2220e9c1c79054819b033413381cb04f60daa239c3e309da1e6c9168399089221e213dc3a1217e3fac13d87350a321f2489d8d7486d7072c133836a8397072c13384731ada129e01c92ce84cf099c25384a587421292133c25b019a2fc425383a1260a339c133879a894f096c06681cb08e612941cc84a7258a026a253c3e70e661ce439a87650f924b344178bf1002e38940ad84ed0bca1ac427c817d067212f2252c3e702b60abc3cd44739ea203320e5c473019b03340e584a7007612a42528d70895342fc39a87c907422352253c1cb019a0dae9828cc4819b072c0668d7a8397072c1b587c3260a33fa252c519074246fa1b5c1cb06d6096a226c04506e90dae1fa83a907424a643374273808a09ca0e5c25b00d211341d48879039603347698e5d040a13b401c92a2819b096c1d483f5071e01cc00b83d509260334014850a839734bc67f8d2707aa23fc83284ed08b2072c1b58ce288f3025c854845b8e660e64492444d84b60fd41d4930084e7412c1ba40cd80d20ea443c845108aa0fd41c7801707aa012447f90650926117c06690cb006602e4139801707ea15f487b86bb08970f541609110888b2df43c1442d85122aa220fd2bd237d10660ad89a30ec220bc704440582b631c21f6c923225d096e002825b1d290c567a88e9684b7001471b80051afa001418a83e704b641fc74443eb89e620ac70f425b87560c5c80f8f510a1e39bc73e8e971b9a096c1f3876f0f9e45f218ac0051d2a001418a8e3687d300e4641819d082e284a18ac005016e342c73e803922321cdc39a87b10f920c543cd8e890732012418b901f268a143c6e68417030d0aa61548d0a861300ec7fb87370f620c221cfca2d0fd24a02184c51906ee3a7c2108dce85c34c340db42dd874222e215ac31b0bb50aa60fd8e6e8507139c24690c884f70f24622850f03ee3fb20f9c1f302563f841c041cf9e4a032401941cb87aa0a7431f8525223d061e1449119007a073c39b410583a207d2052c2d7131902761ec849b05e9001605280b7014a179c00383830afa00141068105030e3344048823107f241e404e83d9188a0b840938fac830f001c0528005020a083404e8c451cfe35141a2830902b613bc3b0817c820b001c0528005200602741ec8fad0a1e41347454005813a001c0028d0c814f13bc9044005800a0f6424d82f5000e480c0538f510831029e003810506121ccc04c8c6f014d041602e80070b120412002c0071cfe00146778e01040a00e405280990e660c2405a8d60820b444c04c80391cb5029e01c80371b8100160038d0d014a001c90183e9014e20bc0028fb6814b001c08281871ffa0f74108804d013a46246228e7f0506072c62e8e151c5e09ec27780a51ac1072e0828187050602740268211188a0d64003834d2146462415481ca85070134047828300ee0b72154ce7f0ca20aec15482b50bfa181c3268169053228940aa8afb15e20bf457e41cb820a061c7fe809d0422311400390a307ba072c6bf827b85ea454c1e341cb800e072c13d8dd68397001c62b8153073d061e0c381ca820b041404e436187b20a7431f86b3099504161b0818702090d860038e71030e0d8424d83d907da05044db83ea87db40347a8805d000e33f46968ce10a3240443a0876b04b639fa1f5c00702b641b41cfc7450eca48d47524361800e056c83687450eca0d840fb8c451cfe07e491a8e6686c3001c7a88e8b000e38e40ad80071c1641b43a0876b014e004c79f429587b216bc98e84c2830f061c04e800704433d447454187812a02e404e841f052a001c11083d900c60fe417a82f3093639fc85f873b0e721dfc3b2818705a30f6417a84990792179429085272679061e0ff82d11c5e13bc0c342d1a0563a92110c38318a2088214ad32f083d03d607a8d54813b0b4404e9021052905fe0038dce813b0a5404e817f06c2107c801805d07da001c5828dc1007223ca1b0c3eb000e02dc6864295852a0fac0bf80071d16179c02e857d073a42fc7f587330a1e3f747d881f71fd10a561f5817f000e02dc696839d0bce0fb4045836106121eb43f2882919fa083473f92a10e821d0c3a287bb0fe6133429c848d09d2056c4a7878d09be35141da86c101790a2e246829482ff05fc003809d0516375c8108404851710141ea809d000e362c17a848b020a0e0c1cf84f51cf21794145441f800e39c21cfc04921be105c1cf4405820a0fac20280b50833001c6ce904f1add101610685e7020a15f40038383016a07bc6ce839d1fd6143c7d885b1234a14242ec83ff92022cc21f5c007013a39c21f4c0b51afd0e7e1d593448443001c110409d813a0b460038e9e813b0274003839f1cfd03661a584f51775027604e80d9000e0e74745428b80920eac18b934508620a2a06cc0d9013b0274003838300920eac18b9345086235fc145c3d50afa0fe417a8b4521ee2ebc33d905509410366003810501b23a2c110cfef1c71) (ReplayFast.packedGroup 6 0x105c8cd8e2120b2379a110c1cb02be010401780b51d8a385475a83d511fe0e9c20b901f208e02fc6eb41cb82be0104017857d07f2072c7454147805e057c8ff804100c602d41fc80910afa30a469f8d2d07aa23fc88883a708963f54015845f18a610c422c905300e623ec80f82d70cf607d416d84e9028e1c7c1a68abe843b07ec28c88751b9d076605a8e7082bf001474a8041805e02c4020802f03b208840af83a1043a4a3404e815f0742339c1f1815509da12bc67b421d80820884017815f0742018c139821d03d2380c85f87330e6a1efc3e48472836f0f8c0db421d8742018c67f8ce709e623543e387bf0752087443c4273816a09cc1d081e907c60b82139c3a119fe24d466d825b80c611341d4851100e606220afc15f07f202442be825b04e6397467f8e0307aa23fc7ea843f091641146e1427384b609cc279819b22ee37f2139c19b19f1096e1fc857d039638d2110c005008238da10ec3e324d507a693990be83b302d47184041805e02c402040cd887215f42f2880109f205a40664041894e01020bcc4ed23bd03360318a7d257240ec824865d091101060ec802f02f203341d0925300821ec43e587ad0f7e018c05a847319d5076601780cd02f207640f48f5109da0f8c67680b5043a018c0f383a910f2112491687f50efe460469141e99a5e33c41f184ed074e00ac224901f0ebe338a0eccd0903370f5447f8199882e12aa020c0410a320e840f387b50a720ea46194179a60a001401780cd1a1605e46858039016a3acc1f18e1309da12540aa8823055222c496c8dd481eb3d4475f40cda60a00bc03180b507f215f406681cb1cda05e404e8e6d03ce15f469784f307c612348af87cf0f8e1dfc3df8368819b001406680f502f34b447fb40f5819a079c04e8017016a0fe4048857d184e34ac69c83d500923f54160915f07020aa43e487cf082e24b43bf83fd24221a1487e8d3c819b005c05a83f91d663234249402f819a38e40668d7f01ea146412d80cd005e2fc40bc808f1c16059c979804307ea01a40a983a922e221e40cc8c4320960f320ccc143023a46b453f812b185d05e60668d7f04b6033401780f517e234343ae8e0a81eb00bc0668220805f033412d81e906da066c05b80f51b5e398c7628519005e38a40a9857d011e0f747ba8167071239fc13d8a7e805f033407a8daf1cc607a4020825b0a32066c05b8ec503ce0f7473f81f90332056c1a0857d011e3dd424e849f197a304c02183f500d205f491a817909c63c3408683a90a22021c8b880730c2a07d432d86ad05b600ba0ccc7630ec21dac39f8199001e404207ac0f504b615f40cd808f07ba3dd424580b703d20db406683f500d20e2473f81d90a320ea443c840f09420b5c2db90fd013e0d341ac8ac083b338046b784ad1c8d03d60cd80b7019a096c1fa8e7f01ea35bc723815b09d212a207ac0cd033639fc1ee825b0afa023c7ba848b016e02540f483f500d214641d4917104e613a40ec839f01e907660ad84e9124a0e7c3b089a31bad066e0f480cd03b2066c6d78d3f0eba38a20cdc1d903d2033412d8313033638043ae8d6e8337146401d83f51ff23fac04b83990e761ccc39b87390ede3ccc3d8876506ee105c19d8d611aaa40a42748045235a004c81181e303350cee04b89250e650c4e0668d0c83b303340ec8e9e83e7062422641d983d2033412d83f503b233f46b7803b067507660f4836d019a096c03480410a32076466880971ff21234274873b1aaa45043b7804501861134342811d235a060c18983e910c207dc2d841d983d21464020825b07ea076404b845b1fd507660f48519019a096c1fa80690afa123427480b9073e179c670844d03b214440c441e9819a096c0f980b7182607a475a8e5b1b3a3ba40f3836a895b054c1f884e9095a1e7a1b5c0b71d6a39fc0fc834102b613a40be876704df1dfc12941f3819a096c25881f31a5a367472d8ee907ea0daa0f9c25b07aa23fc03483a710f2052c22f80cd1cfe096c1fa83a7071e01a443c83d52222147c47f8049219602e40f9826504de31ec99a8a930cee064a258c0cd04b60fd42be81cb1cb615f412d83f5039603346968ee91b3a0dae01c833b812e0dac39941cb812601a41ea92d303963f5213dc1f90453027c57940cd84b6033405b822904f60cec5f883a109624c146ad8d6b07c613b4259433b84b60334114827b0afa0f740478f75091602dc19d84b107424c146b58d711ab613cc1f184b382aa12ba19dc043016e12c41d0836d07c613b43cd907f0f921f446b58d71125a1da41a0833b222e25b40c044b18742493c6b444ad8ec612b43b044afa262268a254c9a3075224943b0427b87ce08a412d857d019a0f740478f75091601a488e87c70f7e09ea220c3a910f10dae1d4892484cf0ea48b8422984b6033405b822904ce2fc47a88d5f1b2635b46c381f909da05540f3914d24ee268a133c0b7002e07a46b68d9f1b0e079c05b8d871b264604487915e8453096c066836b0afa0f740478f751ea22fc424580b700d208a41cc8879089212a422084ed04ce1fe43b4879f1cf5110622082670f7e1de2254c3e71e62384427682670ebe1fc46e9875b028640b480542298afa0f740478f751ea22fc41f3848b095208a40a9879b0f921f1c256c75b0e7e438a114c229088112a67a88ba48883))) (q (q (ReplayFast.packedGroup 6 0x4a741a981f12359042e0858013005206cc8d64135808e0bf2085c013021601a4014814b089a06948d6410b802600a4293827b021617942d087d50da60386009850d0a4e0fd4034812d0b3e31ec09a85a10bca02e417a81a304b213ec54980e0821700a413d8013038a45ac3ea810b0502005c17fca931cfd042e009810b07ea01a4096857d057a076405c421b87ea01a409680931f1604d20e2c013036246b20d7c5e506b1057e00c9248826b024c0af40fb953e2a743708a98814b16942d180a5037d01465d08b9505fe2f1a014c02900a201a4041887908d202040a78a86805315f409a83090b46169400981af008e01440f887b3038a00a47ba83f50bca086c18483f5002606bc0f88069010a45c42e7812d03da31ec13d80fb01710c260d7827b017201a4042887907ea45c400981f10afa0bcc0ec90d485d32b0c55b82f7155d04d6028814f026909165d5824517050796621803282c7004c0d380b9020e024418781e4826b04d42f2827b06b201441849199026a17941fa827b035e45b404291710b9e17340b18b7906260ba4735830715d21b8c576431395922b1c36d8ac485d3091455186e91549058e743816315362a742b082e8861304d42f2827b07ea0d6418481af010a45c42e785cd020e13ec45282931cfe3a1c27b8ad8861302e463d83f500d204b400981af03e202140f68a6d1fea45c20d7c013008e01a409c41358b6201a4009804700a209ec0a780b9035e15f409a81d987ea045492341af835a04e61d48086826b004c2d8804700d216bc47783b9077a0fd4096850d026a0ea40348c472256310c0d74135827220c40ec85df0bb217fc05581350596031c5b94139826e04e40b0810f0595079604885a7003a079417a42fb95a22ad417f8aaa85272ae45538ab105f62aa2142c39708c20e4a139cb6f16da1ba45aa41a387ea17341334163a34e345206fcbdf1e3a2ba206dc1632571014600983090bca037c13d829300a246b40d1806901720204048803309f6036c9534177980232e45ff86df177904b632891fa81bf09ec06f831301be09ec096814b02c602e2096c0df04f60c248d6801300a21794196833506b202e40428081225643d407584fb08ba00b40e285a501c22ae41828aa902ee29c2070c0e11cfd037e2be827b00260144191806918f60a140a580930186113439782a901be04b48d68fa3021d04b61848c7b002615f413d805106460a140a5809301861cbc0968f750b4e06fc0f883a904e50c8e1fa91ff1181063e0c78fc30e390c26034827b0afa0fd4191811506110c8e009805107ea15f487b8069235a07b40f8808510f2115415e8f8b25ce11744e64305860a2e745d4430586460c1417f8b9e86472e2c17d8b92860716bc2d883bd00390be618182f917190a16028832303da07c408582bd050a4a92085c06902150c8e0289259038600b40c280e702364052189c06906134ae405c4115866a0cc42ef410b8182115408a91ef021504d67e6813485fb031421980ec85e32ff45fc86e317750b865468adf15cd038674384eb01c109ee00982f10a4e0b841fa80b504f615f42f390f7041a31ec5e8904917d10bc617080b50bce004c10685b103de00540df8639207e2f8a13dc013041a07bc13d42a185422d0c2af8b9705fa2e8a174cad1152e0c1c55d42e1a4ce004a13dc5e7045e09ea154c01b22d2250a150c339171e2d0a13dd079065209da139d1d500e221e2110c15b1afd08766ea8a451c2507ee2f2821a83b320c48d082f0839715f42f288011391051e0a38b16832b16cc42d92008307012c09e883c82bf3f347fd414796561b7c596411f82b6029a069c3e708f1033622484da80830f9c39f87bf2596440a017c3ff0179004e01780b1008200bc05a83f90122057c8ff80d3013a06540a3803b00260a84700807d017e047c6e04013832a060c0a3802f01a6057c0208ff70e663ccc39d876f0efe07ec04892f3092e02748ff806307f2079c7f792111e7e0e64009887900e6455c8148c5b1c5e0ba422a80cc830700bc02081d8828f0654069802f1ea2027402080b51c423ad472d8155007207ec0f380990e761ccc3bf876f1e6648448138eef00263e1c1e4411fa5e6125c1d48511235a047403982e903ea0b5408f84b5185d034e0af8041005e02d40a381950306034c0e58e631c0242fc39987391e663d1c11041cb828e0654017804102be060c10e81ca844309cc05d9028843b00ec3b680130ad1034e0ca802f0082057c0a38183039600ec85f87330e6e1ce4799874b1e8e08747318e0101a6370210ed0bf0e663ccc10e902e81a7108406941cb8076018c05a83f90122391c7628e150a323fe46eb8045075245c403e80bb0645060e0ca814702be010401780b50396088406181831cc642fc39c8f4704e5060e031844d03061db2139c0451f4e105c1d491ad023a03b4039825b85aa07d2110c1950396051c02083091cc6370485f851b0e71072e0a3819502be010401780b51c8e3b1428c8ff904b6375a0cac0411a19051e0af8041028e072c0ca8e631c02396c247919b203a105c95f8dc0832b051c11081cb02be0104139901d1dd201140fd8039012e1234274873b0e661ce486e876f1e661d9420b919b1c4240a481181e700260652139c147044207ec01c81cb02be010404c87330e723ccc7a3902f1f4e) (ReplayFast.packedGroup 6 0x7489140df828a037a0b5c3d905ea126429085270b424cf2033c00500520bdc0a381f7036e03cc009838900c605dc0f484e307b20bd424b8499013a0fe404880470afa192c4cd916502d6071c0ca82cb0386089c94f80670bc609ac9068235055205120f4c4eb1d7905de0028029036e02741ec82f504b209cc19b834302ee12d456181c70626194c201417797760c140e3899b02ed0656023807703421e241e986030c62115c08183cd098505ae7a4834307262f1c17786dd1791051e07983d90052004c002857d0b6e14842938339071103ce17b8029002600142be816b0c4a02c42878529028e0d64079414781c23bf47738dad06d2478c00091c681e705ac00980e10afa1894293852904220f7485884fb0162023c17b8029000a03cc0bb839b057103ce023899b231e1b4c8b585b902be0a8c1718023046e021c1cc847101da06540a385d101e5051e1f4839f028d065675f8eb3050637520b5c2f70052004c002857d02d60e2427d80e106b206541ea86d71f7a16bc0e3839908e205dc191419585ee06541c480e102d6001401481f7002606dc13984fb03d20d0c5dd822b0b4e071c0bb422b933608ac177830483d33b4473f8d251db60e040f442739d7a346475983e305b908ae1a1865304e6078c115877d0efe1fbc3e786f10d2a3bdc8f38ee084e7266c02381c30a1209cc0a38bb90ab22eda139c99b08f611dc623419585ee0d64002802905ee05ac2be85b707aa0e241c680e109f6004c03185b107fa174c79183350fc217fc0ca830904e50ff61c680e109f60c241f4cb7116aa1b7c5b743b789d63d2469b8edf18763bda1cfcb1504850c261848e7c84f700cc1b58a8f090905ae009852105ee00a42be816b04f616b42d080b901220fe45b280f287270d0c028427b82d60bbc00985270a52143c17b8029000a09ec1c484fb01c20e341c9835926750e4e2cf81c6871b0da41db42458636091219dc04721da021c16989fa86130c24737425f8c9a19ec30a840f08161212122c57d076a167c1b9416b802614a417b8029000a15f4122816b03ee16840db8baf181a0fe41c6831b2696176a0b5c24504be0214009852900520e6417b800509f605ac1db430983fe342a122c0130a4e0bdc014857d13aa1b4c15282a3048a168417ecbaf0bb60fe411b42458026149c992899b000a00a4287852904be0e6417c83570a420bdc2be824505fa02e212fc02906ae004c29482f7000a15f419d839321620e241fc84fb01c20c241b4839f02ee074c12f430986120ede77e8f031a7a07a4773439f802600a427d800505ee0cec1c9852906d205ae1ac816a872714a40fb85a1036206dc606838d00d90e2617b80b8864734f48d383228703430c768436b88220a021b4d08d1df90d5e2be83b50b3e2eba19dc527008e27544cd918f0da60a941518121010e008c03181bd0b420d9a0dbcefd1a7a06dc773433985ea31dc53443379cfe34940db8ed086473bf469e83e3221d0bf617a8fcd05f90c265ed8bd90db62f5a17ec3f905de1a0451282b1046a262217ccc27193e32d40b18cb6848b0a8412242f78052004c002857d0bce400c1068b4d239616c41ee83d90a1e149c0938baf05de13ec070827b05ee09742ee85210a9e0a941ab42f7a6763bf47818d3d1dce00ec1d091ce84f709ec15ece7f1a4a3b6c768803b2186473a140c10908ad09ee4cd93250541091673f8d251db63b440b1c03b239d00a663d8163048a00a4009835905a23114124c2110171058e1228f610afa004c1fa850d00522fc412283d900d204b452e8f750932125c8b283c90b5e09242db825903ee1894534848b1f7e0ea4135917110f2173c224884102a2058c0f181ad0c82118c13d830509de13b46a2834d1ce23a2c129877b222509ee73f93131d0d058e2be802907b216bc1fa83a922e2173c2db80130c4a01a40238bf1217a3dac0b1864084931264034812d092e459431280b8848b00a41ec801307ea15f42f38fad21ee004c29383d90a1a0fd42be8b4d18f61aac52e8a6922ca09ac0138fd081c313bc070423d82b605546af421b87ea01a409683a900e63eba0fdc069025a0ea403841c597762dac1248b28835f0a8c152804700d223bc1de83f5025a0ea414041ab87ea01cc1c7807083472b5457386ed158506564cd8789037d05ae5bc8177146205ac1db824919721b9c5e7416b89ce13ac762411797fa2fec36f8bba80e301c483582bc81c313b475240298052004c6098ffd07ba023c7fd804d042214341fa857d01c2045c0a484fb0436127c29381950c4a029431b862d026b020440940e1802602c460983dd011e3fec10883f5030609640b381af01c242c488481a302d60ea41fa8069025a45c403989070b9e0cdc80a81c481c30fd4034812d1ff60b5c0709165035604d4207808310f106be10883dd011e15f431281fb0b65063e2e9824482730be45d6410b96a62d1c17b8b4e805309ec01481af05f903861fa8069025a011c7c58033047a3fea014c10b00d2004c023802901c206cc91b8138829b032c5e986c9031d03860858013008e00a4293827b0a1a0fd417e85e50b3e086c0a680e1231e42f217ec3f500d204b4009802904f615f405c809105e607641d48073050341240e2c3f500d204b4023808710f20694084810e8217042c13d81af02160fd4009827b0afa)) (q (ReplayFast.packedGroup 6 0x5401280851f79009600980251ffa00140148065003a00544278067098212fc09a4067800a00a4032801d0d0a004c012857d01ae058c03383dd1f5a042c27d8211002a213c04280e101be037404e40df87020d0c5db8561177903760c78b6080cf3bf41628f02804b069c002802900ca007400a884f01ae15f401283d901ba02441fc82f506223a7425b80670b4a068a033c0050052019400e801307b23eb418480910afa0fe4188806681bb035c009802507b23eb405c406787b215f42d980131f5a00140148065003a0cdc03381e903520d0c32685d10b9a246c9368a5c80cf09d41394025800a00a4032801d002a035c012806703ee16940db8337109e0edc139834317862f142b080851759019e01280050052019400e8015109e019c74e830909f603840e58f56814b01dc042827a813b2f5c5d586e301b9019e05c8025802a07bc009401580260aac00280130052019400e80d7013a16940df899b01f6013479d8015011e089c7fe85a3027215f405290a3231212dc25f806705720ab42ea80df004a3d240d484ed1df906a61a18b5b0dc22d7a06fc0df0351029600980d7000a00a4032801d013a169407d8685011e04e427d80e1014a175408581a905be2c441238b4083532c541218b1682173af41628ebe81f7004c06b80050052019400e809d0b4a06fc4cd85a3027215f40d4809107f2071c18480a5036e0f1c18880fa813b04e406b80050052019400e80130afa058c0d381c501220fe487b810b061206dc0e5934920f217642a782350c02182403586b9013a0c440a281a28397205c19a833314f9042e1fc80910afa004c002802900ca00744cd8661059644a4151810a838b15f400980d702c606a609c80b8834f035c18b416387ba40e209cc0d7000a00a4032801d002615f42f3820d1f5a09dc7d88f3b002a0ef4117810b902e1764023822681af00140148065003a16a42ce8013008e042c0b18139109e06940d380b9011e3ff403b8085010206d406b836b097e121a0d3c1a5109e011c294839906d207ac05c8ffd00ee02040da836b0586121a0b5cc9f247e0be209cc029000a019400e859d0b52058c0858013008e16ac29385290afa04e40b580b91ffa428c8c484bf00ce037c0e2416b8d7213ec070867105e2071473c41638afa0fe417a8347175d04e633089d5054a0a8c40b82fc821700140148065003a167400980470b5614a4287857d016e02d40f78277045e08b440b831b175e0f041e2810b073201e404187a30272058c355818d02d612fc571418d993e32d4613803b237d05ae290826b22ca3f2c2418453082205b40dd80ed159d058e27d80e105e23bf47738d3d02c63c0a09cc529008e16ac293850f00ca192c4cd866102722df435591db15260af209cc99b08e2119c0af8244821716ac2ce81ef016a02dc0238065170a412480b8023037a266c03640d789f603845ea40bd8272042a032c0171961007601480130afa00742f2816b041a011c0d485af076a019494e8263053d01960328085003a17942be81a90b5e00a4032910b00260f240b5824900c60ed487b83bd21fa011c10680d70e3a1c943648461031a0c0c0d082910179068678b82e0831b0b2c320824481af17942be85af076a43dc1de90fd08ce196c32f847703961b2412282cb233202f60c6813080cb004c00e81a9079205ac12485e50afa20040318005005207dc10885af07aa0cdc1da90f7077a011c05e81a1035a043c16780651e2e2c7414940bd849200742f281a921d6018c0098047010e00742f2857d035216bc1de816b017a069c06b9198817b018c0098047010e11d400e85e50afa06a42d783b521ee0f240b58801000a00a40fb821107aa0cdc1de82cb0386089c0c282a9017a051c78b883105f5091694f90408353004c023816b003a1794014857d0a42149c0d485ad049202441fc806305a20bd401990f7048a2eba12cc2b106520c9415a4249802605ac1068248848b19ec7e68413094105ae00e85e50052004c2be8c450b62442490091cb077a0f741ab90f7024e1b248b2816b039e096437f8353054a0b4c18d815f048a177476a80ab032a476c08d4259802600742f285b122120ef42be91cb21ee00a409383570d9245940e783dd0a4e4804622825922160a0c39284611f9e2f4418d81948507073c0bb846702be1052122d16b0489073e02381f1034a073c08742598026011c0b5801d0bca15f48e590f70b6200a488483570d92459409383dd240202e4031808705061c94237846502420962141c0b900264594171847508d2096620a811917a640ec0b4810682d7004c00e85e50afa472c87b85b1005244241ab86c922ca049c1de804703de05ac1a8825d1e4a1774115c2270a1208760628fde82d7004c014801d0bca16c48848357106215f48e590f703de1b248b2812707ba0ef42879347188a001413b85d7057a0a840bb8195018a0a440b54195829e2b8a0bbd19905b203140b5cf250375051e1cc80f3a092197c876401d800a00a400e80df89da3a5200ec00500520bdc0798013003a08448518047231215f4312852900ce02c473e84191af9019e75e8eb30742087200ec0f300263db4002802905ee051c0fb81b701e60f642be8013071205ac2d782f5092e0274031809106b205dc0e3806709c6037c08e843b2526120c04284570206) (q (ReplayFast.packedGroup 6 0x13ac36c800509f6039407780fb86b20d345dd40ef89d61b6407d80b3014603ba07dc6c301f32ff405286d5065e49d436786b5068a0cf419a8ba70cc64cec07c8b0681cb13ac36c80fb01c903e60aa817105d6001c53d879708d211d43ef8bf501f22fca072c3e309d603847668d9102b610043e88769241639aa070c0b71a2503361f184eb01ca033206fc3f700de1b0c1f184eb01c1033606f83e309d6001405a8ebb0d86001c2008eb30f8e01bc1fb80cc81c31f1c066c0cd22c21efc10f8539108243941cb40df81be038401d815681ef0f8c27584010f8e1efc39f80070d861b648e3815b1406016c585910309be13845be8783044a1244324844f17921f8c1a4879081c3038406f83e309d610043e487c70fa21cd43df876911b203dc6c98d53014e0544494823c81ef433408f8e1b201a377a06fc4eb000a03dc1f18da301be1002085c9d1023d038627586d9000a13ec07080fb8d8603c65fe92750d6a020e041933a81c3001407080f101ef00ec1f180f389d6477a078c0b51d7503861f184eb000a0384072c03b23bd03861f18da31de6457c06fc15b055d037620b90ee81af1ad4151839320ce16ba066c3f700de13ac1f786c30f9e1f1c8b088110f7e14e47aa839707620332062c0071d1103060038eb2817b001475140a597fa49d45dd408b80ca4c92042cbc306de2ec2041c6d50d9e0a8c2ff86d280f30f0480d4077891e12b203ac241040d01b600c836a80d719440c9406787b226da032c3ab00e900be27681108053022c3c540258b0e2dea011c1ff232100768ff8984802b00147e9401381161f12002c02f002a00140148065003a008c37c80250bca004c2be83f910022ebc2ec8509008e4ccc1a9402f805e004c012857d002a1794036402f802a00a401180250bca09645328005002600a4032801d002a17943538025004613fc2be86f9175e0f1412c80470b561ab406b807906a6019c15283668047008c18b80150bca15f401783f921ee004c03581ed000a00a403288012092043c00e802300ee011c35686b1010a018c0488b330a12089c06080a48037006c075844d029501de009806b03da011c002802900ca007400a86ad0d6217942be864b0e121bcc155802f01220fe440080630bb2043c82482270a12032408480c1088e0214240406b804601ac0178013002a17942be80050052019400e86a70d5a1ac40238b310a12070414d81a080db058c05c406b804600140148065003a00542f280130afa192c3798047005e0fe440093490bb214242a781c300d64662017c0150afa004c2f2802302c600ba011c0050052019400e80150d4e1ac4342801300da023c7fe80230106037c03b81b50a4217948b2814d018a0522041c0290046004c00a800500ca007432580bc804701b4058801300da3ff40478029002a17940028065003a011c2d585210d4e1ab435886850046035c041807901be4594070814901ba12740a686cd0e461184235824481c3031421981bb01d9037600980050052019400e80150d4e1a1435880250bca01b47fe80df22ca1ab42d58047011e008c06b807900ce020c29483990a42143c5e8814901ba12740a683df0f4608dc0dd813b0bb60b940a886f723aa120c20b80e11dee3b840b98da681c3067c1458ede81bf32d41628cb680cf1484327854f044e45940628bd08047004c002802900ca007400a86a70c96459403380290afa00542f2800500ca00743798baf0782004c353864b22ca1c247fe808f008e16ac35880e101be0ac418d85db06620cac011919901ca3dac7e78bd500ae112407884ed1ded03c627987471b490386014857d002a17940028065003a1bcc5d783c100261a9c32591651ffa023c02385ab0a521ac406f82b10636176c198832b0046466407281831ed63f3c02b844901c236943a38e9e81c30e8477083eb1b35008e0de815f004604ec7b5814881bf192c079817722d503762be8372817b1a9c8b281a50afa179402387090de62ebc1e2808100ee02140da836b081a1202036c57d005200542f2800500ca00742d485ab002614a429080250d4e1ab4358802f01220fe440082f500c643dc18487a31f9a459419b814b082606ec5494067808e16ac2f2857d0de611c4233865f175e0f0420a8fcf005a3f7a017c0b9004b02dc009820d000a00a4032801d002a1ab42f2857d005e1be41a880251f62176483c850904ae03c2012c015005e00140148065003a1be427f8013041a400c35385e50afa143c0238baf004a0f1406b8399031a0054002802900ca007437c857d0bca2ebc1e280250026011c1a8834f041a1a9c8b2825d1e4a08ac2ed402f802a1794009820d00ce3ec4002802900ca007435881ef234a14240174067802600140148065003a011c287820d2006005435386b10bca15f40f78277045e08b43d1831b02d60af48b28067010601e40368195018a10cc15f8f7b037501b63798471175e0f041e2828280cf0e1c0368177028e02f200ac01500ce02dc1ac40d7970a01b45919165054a061410e80f680cf00140148065003a0054033835907f215f42f38231253a205c2ef406780ce02e204ecf3d0675019e00a80130afa179c10681ef00ce3ec40df929d1e95019e00981ef008e08342f38015000a00a4032801d04b2205c7a581bd0a1209742ed402583a6095c2ed40158026) (ReplayFast.packedGroup 6 0x3c2c2748ad481f3017c07c914a81f7056c3f340f981623d4420b8e9f023e35fa065d1890442059c57a407182ce2c1a02fc05f01963d4403880b91a7e10fc274802b08b2053c56a4071822202e406583a7009201a447f83b5072211241bf88f70a0614e428783bb00be3d4469f84e9091a351461480711a86029c0ec89ef2086086c0d582db0e3a175c42081510fce39fa038cfab0272201202fcf5100be105c10181291d3d017e06583a700d223fc1da839108aa01241bf88f70a060e3c47783bb0172017c8d6811d1e32075c0ec80a703ea3f1c932904305b6163407684fb14e61c7494b884080bf373c1d3806911fe0ed447b804906fe143c477820307060db478d881b0e7615cc3bf805f01f201c475140f98a0614bc4f7861701f60e8c07c40fb8f7a209432180fa8197032c20b8f5102223a7c6868129891a13a486e40cb819602e2078c05d1609032e1d5804906f60eec1de83b5118a3d4498a806301e214ac29181470262049c87b8baf019617741199049010e07c40da81a5039e01b430a84850d921b4a065c31b044e074c94b82b7054a29f40b481290196185436486d3063104c6287916f0261051e7b5811d0366006a098c1311d4604440a341319a7e37c47858203256103c60319315075601241bd83bb077a0ed44628c0f01e2049c87b8baf0fc2052453e85dd0a120c6c11389ef061e0a94036810102d211fc0948705042e0bfc0988f7e8293018c1199049177e021c01990b900da1212094c227252e04a453e40f1918a45bc078850f1ea2052475181478ae63eac402880b25c2051a0a4ce631a7e4cac78541479a6e14fc524898282770d044d9413987de1efc3e084dd1f06436209ac15b06822c0a08fce9500ba414208bc2011cfd04461018d0c81f7085c5bb40f9842e2d8a07bc02d00d903c60fe820319f903be440913d1866140c7c740e594c201a431d88790372035e034845f188606d486540a780d20eac43c845508a20fd41c78071087a117c2c190cb03b2043a038c3ab07ea0e3c03988ff118a0eec0d781d900e1022e16b84590e3619e412f82ac81071b645fd80a701061b6c0458bf8814f1b6407840838db2020c08b40a58db213ec07d4085a17e1cd43e491ba80a30e845ea401d8db2001400e80a507b2029c0288e7f06b20d34042849b02823ff405980ad06c2039436180d71c8e10b46eb40e59cca10b46fa40b382824c1a042c6d9069a39fc1ec8005010a3a8c36180d71ce102161ec86d9000a4c7c85180850d862f22042c4ef1d9238b46fa875920b1014604280a7014a0f64277801d0db2001407286c3016639fc1ac834d01de035c0288d1a81af1b6406b8bc880a339fc0fb86d9069a0d6424d83d9000a03dc07c86d5065e4a3c35a805081f31b641ac8ac9027e12fc9918dd7181a2ecc23d9199022229da07bc00501f103be1ec86d9000a4c7c5e440b3803a0294053808501ca0fbc3618e710166382a072c3d909de1b640028ec91a860d2c0728e2d093603bc07b81f722261ce473f83590eca05f40c08151125237d407c811f01af1b54197928f01ad047e36c8ac9039a4c8c6068bb3233204460688b9881f32f0494786b5052903de1ec8005263e39fc1ac81ff16bd03be0028ec901ca38b41a584ef0db203dc0fb91130e721d941ac817d02a2136449480ef15862ed40e684631ca103de1a586d91cfe0d640ff8b5881cb274481540b389de40ac24a8155236a1d82053c0a509de007436c80051cfe0d1407b8ea30d8602cc1ec8005041e4c7c053814111c63d745be87831591029e73f80050442059c07280a681ef02d400e80851cfe34340858d7e81cb0f6498f8af7150612fc2da8b0d0cfe0c0457f40bd889214e41ca40a78442059c05392751601029e11081671611029600e86d909f61b640028e7f068a13bc05e86c301490216745801d8db200140538241003a0d2c00380850d8603e427d80e506b22f2419791a31ae62104581922702aa3822072c4fb048200141ac8bc9065e35cc581922725e9021604280b100390216053834b003a090427586d9000a03ec27d835922ba1f443b4817d02aa056c6b2806182822b0a00ec0a70482039400380b9003a45743e4873500c2037c85f8d0a80c345743e887690f921cd4120834b0172024400383d909d61b6400280611a760fdc07783591a521e7c67983a9093644ac5d682ad08c61164042928f0b363032077c6d901f501860309112803b029c12080e5000a02e400b801d000e457406f8e88803b024400383d907c613ac6998ee5195a431c1fb915d1cbe1f243e887350ed223648158ded1c46126c09f801d086a0ab2072c6d9000a13ec8ae80f90f921b0c39a8e91217e344a053c0e5014e0f6436c80051cee1b0c7358359069a2f2436a832f251e1ad498f8051854616bc8338050814f02d405b80a6819b1f7422740a781ca0f6406686d9000a029c07b820d01de1b54197928f24ea1ad415185af1ee2341c028c34500a103be36180ef04d2332c1a28bc881f313ac36c80f881ef0f6436c86c309d6001498f83e308021f3c3fb80ef19960d1437786850b6a472c08840ef8d861b640ad80f701de0d1461141118ae22ff41f1800708021f3c40885c10a7204441338cce8223471c02b82851a15029e1f184eb19ae10040ad87d10ed2029c69440ef961611145e440e5819a))))) (q (q (q (ReplayFast.packedGroup 6 0x376a012cd1f000e3b041d480691d96123427683e3192a39e40128ddb11b200dc03f87332282105c3df868511fe0ed41dc80d30722363c224808b09b602ac36088f703ba00940a78137065607ec824865f104e432a012c069003710fc8d6811d118a04ac00d40218082008403880091cf2009406383d7074a0154077404180e23d4400480250082363400484ed004201c40038ebf074a2204287815b191e0394766915d07661f243e888a10ed24874735830702f903061d28199227901c60048e790042010473880c11d6e13b40588d8702b602c427c811700e1030603d80091cf2008402080c11ce20f8c08880f9027249546a8411b889203f208bc4f902822b52088c1391b1903e61d484f9028604748d690a325262e4461740c19ce2030407c8e70808300240208e70820f04e46bb40fd80d21102071c3f109d212348a480e30fca15cc87340c180f6030207cc0071d6604e46c440e382b612348a487e50fda1cfc3df90e70ed2404450180a909be15dc0be805b216e0c8419f40c7800e39ba001c4ed07c63e6c8ef82c50b16000a028c8a9215d00960048e708043002401080251ce239ac7a880511a2d01d63278394804b009403a8d1d0083010473540759cd6014696891cc80831a6416240259cd63b1468d848d1ece13a407c4021801239c49458d04801300240108e8f00ea02c4028802100120094276915d0fa21da473d879f1c0d00960288007004a01d400b83db004200240a084ed1d123a4c27c804104760d6c5c3407580ea01441f18021004a00240ea80b9018e13b420087c90fa21cd43b4809b1a461e7c67640c780c6024400b81d5000e011c1f1849b09da10043e487cf0fa21cd43bf8769018e47fc071813f1252030c82b816102364512071c007018e0fdc0718d232236282a071cf1b239a377a065c10f043501d603a80b100a2008400483e309da34248638e34818f34ac8e68ed080eb00840048075018e059c11e821515e9031e05c8043077e0092028c0091d160086028807b1b06009401080511d5a01ec27c8e8309da056c1a08b07143e2eea050c10d09da1012046c4ed02750146985805106b23a1c1a6820116b2027c5614051811a0084012807b09da001c27c8051075235f2046c139004102060038cce80433a8400480251d4a01ec0108d7e8053234482b925102d90086014930b022e011c03d80210102304c1ed84f9008208ec046816704423a8c1118af8811b39fc1ed849b01fa1324354905f018e02345be8c11025e1ecc174408d9cfe489476a81348043045c02380210103027c06540218042059c1108a8080430f6c02380a1011e13e424d80fd11361324354905f018e00842388081244e3044839816c81033b540ed40218936417c01684391cfe011c27c8021010206b4083870b026a04bc17440218042011c04380e308ea0b2c3b88b22805301ec1ae85152616045c0148238808301a427c851107ea04b413f40298282059c1108228804b002401280291dd601046d08eeb1de213941f184010f921cd4058808d1a6101060038ee31de213941f1848d02b604ec77a83f508021f1c02090e680530094753802500120d94014802509ca0f8c88e815b0fa21da4088413b82de4552088c9a31d0500a67508025801204ec746811102760024012846d22be1f1c003848d09ca0f8c0148e891d22056c87383f5008315c4020413b822201ec09d81391b0104ee088807b07c60a346bc813987c61782083c489020e121a088c0091d163a7c03d8d7f01f639fa083c4090501009698580091a120094004813b1d19017e0838028804b00249858e8a80130094004805f014f001c74c40258012017c012804f11be0f5c47f841709563a9a012cf510012017c01280b91a8e457c3e387bf0f9e1dfc27683a707c6022c0538e550299029e1d38c33197e029c7a781991189009602f8009197e0f8c01284ed22ba431c3e48e690e6a23646fc81110171009602f800922be1f2439a91871d0500267a88009004a017c8a58417000e12ac74b4009804a013c46f802500be13b41f183d72222143c47f84170012080462f83b319020394754400989563a02001c003001208fa083c5c509ae3ea2012c05f029204c405c804911be009409c814900be0f8c015844909da10043e387bf0f9e1dfc3e488a11e2233fc1fb814d020e054426e83b11e55009605c805f09ca04e41d383e322be1f3c3e3877f0f7e022c012814d8056087c12681e3219611941e741398292017c09c804911be343a09cc0b9091a13941d3802b1866112429c915f0f8e04e46898017014d052602f814784063d6c8ae413b84060f8c7cd4131800e342a045d12b250a210202ac091074a01541be837b0a56022a08fc069081a1024306803282230e9c61980691ed6029c21f8f191189017e02f8ea0811747fc612808a81f3459c59d408b87ee01bc8958c3318a6116422f85030116077a072c3d711fe10c41d380352222304c027808f0a2203940e4405f80be0f5c07c88ff074e00d4888863b00d2013c088811f2196117c91888790a063ed45e881c8823f017c1eb80f922220e9c03492fd00be0f5c07c88ff1ea2116473f82011d3e13a45b541119ea2027c08890cb021a39fc09d8e9e822307dc1d38f5107ae23fc88880b103c606c462c85110a0648c447b845907be35fc0ad90850446) (ReplayFast.packedGroup 6 0x20e037806b001616ec053812e80df01bc0a38082811705348af408380de000c02a8f511ce50146028915c80df020c0528069074e002c43c844900ea005c024808b01ae45743e387bf08aa032c03792b8811745743e387bf0f92015404180a50162035c27983a700160fd447b800507c6022c2e78e5501ca002206bc0a51ea202c468740a581ae020e07180f5014a020a07ac0f500aa038c0038fa5030d03d602a800701e9038e09880b1026a01ae051806b01af029c02a800b002e02e401ac3f511ee151403483a700ea21e4024803480d70154542806b001600140038f512296066477f406b8016035c1fa88f70a8a028c0538069074e01d443c80170092038c01ac08f07ae220489e852b023e01ac0dc803481c7028c02a80b881af001c1f3808301ae020c0038055191639ac64480e281af317c73e40d5812a02e201ac03501ad029e00583f511ee15141d38055000a01240e483d701710156005800500aa02d406a8d8280ab029c03483a7001621e422483f500aa418c07c40a78016001406a80a681f3035400580e9800a3d4475340d580aa000c06a80b51ea2360206ac0d51ea23a0206ac05507ce473439a87c909da1002041c0070629015605b80b5198e020c02a84f300160f8c1d583f525321002037c1510275015605b8354804301943c4400b9ea2001c0378e97000e002c05883e300de002c05a80551d8613cc01040a58406061a02ac00707ca01bc00580b500aa03a468540558162002e0378055001601bc09b400b801601bc052813507ca001c06a809501d30c247cd40d587ca001c8be87cf0efe3f6406a80e9026203e408882230682093c6e681f712ca060c6ff41119baa259472240f99c9e25946f040e9800e03a206ac3e5000e45f43e3873f0f9e1dfc3e48749125a13cc05c80f90556391472782231e820d048a58001001a093c20b80d481f30f94003917d0f9e1dfc074ce6f1cfa088c8c540a5801601bc00380a501f240846e640a580de020e05b8130801701bc0038e9b000e002c03780831d8202346d4408380de020c27991550f9222844968427000e39f2041c00b07ca001c03781311f4a3e6a005c08300de001c6d58f05001602dc69d400b80de001c1f3800b1db9020e05b806f07ca001c0988e99001639f2037c049002e044403780a5010605b405280e9011a3602074c0e9014a39ca088c0a501d2020c787814901d202940418f0f1d9636cc97c85ef0e7e00243e38428814b066c27980e90bde029400440e9822203a41f1828f027f056c157915c8223063c074c08301d2044405a813f2336105c6398d84827f01a41d38db518e6105c47f83b522020e42088c19b016a020c0708d8281d302dc04180e90336352a074c0b70106066c05a8cd501c305540884083827e0f8c041858701c213b420087c9125a02e42f7800901d21b647668d8d09f61b0c0ad8b071ae62ff2074c5870bde00241d3913d082e285a070c0e11d52038405b813f074e01a40c89017031a143c687857301d2451a0c8c19101c24cac71d419181c2063e05b8d0e81c3063c00180e0831f000c09f83e322fa1f1c05b8155198d063603483a71f11061e04d87350f9213cc20083ad075e063209fc0830b0e02d405883e30bde13b42008009027e061c0018ecc830f02d427684010f92161c00488a10b2639aa041c241030e02e4120818f07c6161c1d388810bde143c00486d909d613ec20087c9114248743428082831f061c12080b907c609042c383a7227a105c2f7800909d63aa4348908f225d061e1f183a70162061c10182410b0e063c0a4c0df0291063e1d380b1030e3e6c75441879a1e30cc29c84f308021f3c3e388110f7e344c2b981870b85063602490d1013505262f7800880bf1cfc02f406f874a44ac228901d07aa01bc1fb809102920df20c3c21f011506168519189188505ae1f1816a82ef0d6455440ad82823ff40564173800a3a6a0b8d1d31acd031e0028d8480f701ec0638007229e3b020b7c9351bb902262f586b123f213e42da9201180a130c282808882db3a9c0028ea882d7453c6ac4163a3a633d20b0d1d31989057e6e38a451c0905260a4802e82af0f940bc40758ca201d206fc0df085104fe06f8d2081c704fc07141558e7e056c08d91b3220505261c78148829b21c409d414987aa14947f382c0827f1a44162413b87c613948dc4137800e3a6a09ac0071af904be6d580051b51046e24690e6822f001474741118f8e479207cc3e525a9027e59f809f154103be274815b17de4be2072c92d1142285c1bc8f9281a700dc0c340c787c243e2060c005088502ae0ff8a5480ff17d400285f280e30e7412a4021800e008469d4055800e3a5a027c0071b1101061118ea8805f0e448b981e48053001c69d402188021f2439a8007230e3b7200dcc310135002601080091d8e006c0208029001239e4010801b00823b1c1c580071d823ae427683e31922324c07c8ddb009e385c017875f02363b3a027c0071d8203e46ed84f91d72226c20b827080833b1c0038ec11d960304763838b1d72001c76092e91bb6010470b83a125dd01060348043011e46b408e813d0186074407382c704b500a6027800711be3b0200dc0090042006c7a8930b1d71009609f8028803700240108ec71a3e001c76080691d9631ec9858eb9004a385c0aa81910036)) (q (ReplayFast.packedGroup 6 0x2e0038017018e000a003c029010a00a4003915d00821f22003c055009e02d4031802907ca000c002800b000e3acc1d483f7225645cc276915d08921f243e387350f7e23649168dd3089a3842027c029012a1cc40278055810a00a2027c0550052005c0058d8703de013c8d68d53006e055a02ac02907ca005c02a803b07424aac8fe405580520f9400b800b01ca0c72027c01701c500a604080b10052020403d804f002e000c02a8ffd23761f443b484ed010e04f46ae879f1af1021e00b91bb0f9224b405e8d8080ab015401440818102018c027802907ca000c00283a10112011c09883a907ee13b4895917307f611243e387bf02220dd49168ce881031cc403dc07b016201ec05b80171aed01ee043804f00520f9400b8cd319920e8403d81ef010246b42769115198501ee03d8028809f013c058804f00060f6401483e5074246ec3e387bf02620ea4895844909da037c9168d1519d21ac427c900d1596037466e408982c600a2043c0b51a09013e01480170006013c12080b9000e01547fe8143010e35f202ac01702e1013e0018029002e015405b80891ffa050c043804e8113000c05b80170181020600b808080ab005c6634029805202c402a407b802e0582020c735230e0272014c08b002f028c01480950e62005c03d84ed074201047b4407b8052023403d8003000a002c75d81ef0141005e0148007011a01ec1f38003002e00140058ee51d860e8401d91af041a3c041ec808901e63c1a020d1c1005300a403d80030156084402081830152023427683e70006001488e87c70fa2056c4178769014d01060558029048201ec05480c5010e0234276800307ce00141d0911d0f8e1f443b4804102b624d44d18de2810f01a41d48075000608440478047002e00148c4802f07820f0c00a85270a422f442a6923108a2061430a81b50d56021c8e5845f212a01fa062c003000e02340b940a98006023405440ab805209045424029811a01ec0238003000a002c01480b704223aec1d0879b0f8e20bc70c9189030605bc7664029811a01ec00180050016348469981ef041a0e8401483a9235a339420f89350a1e35248fc80f8811b028c05580d5018a46ec3e380e1011a02ac0aa8e7281c303148dd87c70e7e0e84055800700f6011c001800501c209e47d480570002054c8de850f020e023c10890a3231200541e18e09075200ba083c0ab1509038606283a1015601ec023800301c20844851918902bd03860558d04818b028c05580d50156031408380e10156002c0468eb6820f000c03d82110156041c02380a321464624046800b21e5041e0518003000a002c1ad40ab815602148ae80ab00f607bc003800b0f921cd446c8dcb235a3a22055c0ab020e01ec05b81ef000e04448d68d0a822333742038d0e820f02ac1d08003002e0f6403d820d011202dc09883a901f2143c20f40f9800608340f78005234a06fc298899b163d03d60998aee81d3000c054c00500163a42020c73f07ce000c002815b008202a2041c0a301a901ee03d90a50105029e4d18e1c810703d40418003000a13b40ad915d135e029a03dc0f5010601ec1f380a3000600140058e5f02b603a207ac08300f6000c002800b08f903a676b834103f20d6c8c640838106474c04680e8810701ec046808281d301ec71840c58016023468b407b818a129403d80c5000602dc00293051a0501ee06284a5018a474c03d40e5807205e2062c0c50155029695d80a481af0f6404440ab816e015203dc0b719e901ae04a930a800701ac43680031b06000c741807b09da45740ad89af134501ee0018e7500d621b460b80b700063442035c00b1d1e000e03d806b147a000a03dc06b000600ec43680d7012a01ec03480ab0752405c08e816b16362362055c003074201ac00180d7101a1c9c055407b80d6000c01d92e300f5000e968806b219e000a028c5650045000e06b806b0016014407283a901d202d489583e30006457422484ed0f921f1c39a87bf11b248b418f40e98016361c1f181ef235a354c276916280a3035c035800b00a20c72072c0d701c7001c00581e11b3503662f4880314b21c8a06bc06b018b0f9c09f40a180d2028c04a800b075246b480b80a11bd902f69148d4e809f02c4027406f87b601ba055c00b063a21b46b440a79346395a037c49b00dd02962e080bd09c101ae035886d014a02dc09c80a71af20e843cd87c9125a04e48a48d80814f04e40838d790a2a0e843cd87c907b61ebc1b884170fa21da409c84ed07c608043cf82610d0a48cc6ae40a580d621b409c8cc680d7029402a806b008602748ae87d10ed21f3c3bf84ed075201a41a0926f03c6021c0868180814b01540058ba4813b002c73d408b801635ea041c00b1cd901be0a084c880d7002c06240559a12002e005800500d601bc02a83e301563e6a037c00b00de03a202ac05500d601bc00580051ea20f8c7658b4b1f3501ae037806b00aa005c0058005014a128c053808300c60fe407183a710f201d447b80b10892022c1f1915d02a21f3c42092470efe087c2e780d700121b641a583ed09f609440fb80d903c6027206bcd0103ce39541264083800e035c04140a79a3e02c46c740a580de002c0028007014e029406bc06f00d6005c00580050b76335401a812e814f01bc0058005010602967a880b11a8d) (ReplayFast.packedGroup 6 0x15cc02d805707e61ccc39f8a030e721d943df8811006e3fe41bb8551083a10941cc921d1e9a19a4019815b2102089401680bd105900ce29d8362805b3d3436184ef0b8202940bd853b02ae430200fc0a10037006c155801e805313a4246815b236e046a00fc04f0756006c18b80490a1e4d1420b80d302d5006e0a6801900662364399857302350066000808a802305ac0a6820b000d0006008801f0052000400c8f51000a037c09c817500860552000c0191ea2056c067836d003613a46398043006a1ccc3b087e5012e05ec0be8a4100020b2434b802c806b1cfc41781868037056c06a8495105e006c3998081219e42bc8d6813b03de0102014c019002210fc46283ab023a007c0298005018603b40b5812b1ed6015c80887410e6a026c105814c802300d400f8005008600440148148802300f40084043803201241d58c73082e0dec1da910101f9004663984e9091a056c1f8808902be055c01b88d9160a108c20d91410e66004402c868b0f7e49c498c8575019900f602e8b05025d00d600c80339ea202a2016c42b0e8d007e00f80050032144400383d7006a316200fc01f000e00648a584170152414402e80a6803f3d4400c401ba0da1d043ad9193200d00660168117005a006c07e8449003246b41d48069023a0fd400f80a3006608f40b38587012a02e480b8055031e09941ae820915e500ce1d4900d20c604ca016c0190036007c01680fd08920ea41fa800520c61d7409c900d01bd00b600f8095014602e42c3801b075201cc2888069003246b400f81ef04ca0d7428a81f30146059c0ad8af30412009e3ae80dc8037001400d8083003d006e00d801f02d6009c09b8135041605e2013c0a300764384960820b01324ca439c92c30101006e00f8019201a05ac0ad8027026e04d4105801a804f056c051803b21c24b040b887330e7e41b43ae80c4803f0284002801f000e02dc013802d01be051c09c807702d500b6013816b015203ec8a485490181009e0a6801904da105c09e811d0096030c073808f02d6009c8d68069058e0b540824027804e03ec828805d00f5009e0408183073a1d0428a927c803f006421d801f000e050c05b811d2016009c1d4807f01ee13e426387070905009e21d8143023a03ac85183850d4a131c27c89fe804b21848d6401f8146006421d8025000e02dc004811d0db2007c1cc83a901c2002436c90a307b6050c05380eb050e07dc62b87410e861e743dd84cd0a7201b4265868502d60d34186401f8286047421d80eb21460e140d682d50d4a498c83e806c803300140508019003e05fc044401f803e0064013802981e20552013d001014d007e00c8191003e04bc00c80a700ba02a42109050803f04bc00380a7003e1b6427c8009004e056c07080bf092a0492013c16b07b6023c0a0849b00de0ae482f870f005a009c0558341157e2b242678abc803f028c03f8359069a01840ad81671605006600c80d9003e04c409b80550a2e2c14007803d02d5007e0a6801900d6036400c80fd08aa1144224851107520fd4034812d18f6010c01490af07e2056c8318733020e1efc01980f309de007c5f3404398f603f422a84510a220ea41fa8069025a010c01985151ff202a2021cf2d0a2a236439d87330f6e1dbc39f804f0412065480880d1001e0672019c0730bd213e440191790979007e1d884dc8033036405083f500d20ea428880fd00e6064400f81610292023c0218199003204e200fc19101fa0ea4288800700e601a4021801f07ea064c054401f86ba145400f8019831200cc10a801881b305b406c808282db03641fa816d075202840c9c193029206664928f848327064c097416d825e053407e844907ea0ea48b8851100d204b40238007015602a41f8816b02da0d040cc80e1105e26ec3af877911d106668bf9189028209f42e49125158503660c883f500d204b40f7804718f6025405183a9217a144407e821b00e645c480b845508ca043406c8195026203cc085816a832b027446c815b09de27ca0c9c5150c51064605b8006831f145428b8054831b08144178fb68127024c24d82ac830f41b406240f5868203d202fc7c100bd061680380e283074a84040417982b6006a03cc1372656015202fc3f300bd00d6609803480db0f2c03c401980320612013c02700d905ce24e913e81ef009c07b4171841602620a9c3db053a18e431f923281eb054c07a8839013d009624d80248007000c17f416f80061e3a0b6c00318a905ae0018e7e82c7000c6a14161800635020afc0031965055e0018cae82ab000c77c414d80063a820a4c0031be5051e0018ec6827f000c764413b80063b1209cc0031e1104de0018eea826b000c76f413380063ba2098c0031bcd04be0018dce8223000c6fa4107800637c207cc00319c103ce0018df681d3000c62540e5800631f2071c0031c4103860018e0a81bf000c71540dd8006380206ac0031c51031e0018e2e818b000c71340c18006385205ec00318f102ae0018e708153000c74f40a780063a52050c0031d1502760018ea4811b000c6bf408b80063a8a044c0031bdd021e0018e60810b000c69b408180063bda03dc0031d7901560018e5a809f000c71c40418006398a014c0031b81005e0018d1a8017000c61540079a1a000e00187c3000e03a2001c0070006001400580b11a25))) (q (q (ReplayFast.packedGroup 5 0x178c0e9822706364d641588027004a11a4383801a804f1194386801b820205a4341801a804b03dc23f4021968a018c11a8233021e00c200fc06307a21bec38085cd0ba6043c01f8488803705cc53040038032004c36b80111ea2012447f83a707720eec1bf852b000247fc01583f9168a012405a806301961144151924701b60c9c19a832d022a2984341807f0e0e1c3410c814b0b1a0a6400140198116000405a80130162231428780ab000e1b5c0a68203032d004e7a88049229623141d593450152013c00080b51caa001c01c80990e7620240a6850f0b2e1a640b5401180220adc1538001016a018c08c81f526b100460008b4500c602d404886d7002217bc1d5811926b2004c242802100131b64004401381fe040c15d82b3054e01241bf81b521d9004608c80110dae0a9c024800100c602d404888c5075601949ac86d3034a1b6408480090e261202008c011077200045a2809105760acc1538049118a0eac08c80130356121487681a5050100460248f8c80030004046400f816a02aa000c001011605ac0078011016e02aa008c011068208040088c6300be1de2008c00f0032053400880a9003e02dc000818b02d6006c24d80ad0166054c0fb8025027e04440338341051205da012c0a3000208ec0b7806706b20d3404f401b816e006c0b5401f82d6050405b801b8146000411d808b02de02ac07081f901e90066027814d001e0044054804d042246240708211214604bc05b80010146022c0b790f0802703249544011801e02dc0b580ab01de0062007c0070002022c00d80a9001e04bc0098095217e026c05090210021006e00d900d0106009400f803b03de46b40709007014d007e0b5808303de46b48068f51026a038c62b87410e6a007c01440258106006c7a88095014600cc8d6802504ca009c02a8079007200d2013c01b201a009c00d900d010600cc8d6803b04ca028c04a8025265600d43ae80de806b020c8068f5118f6007406b816b031a031a019cf51003640340198039006a061409a40359f42029a019c055010e44e406e402d83fe02aa014d1cd217e04da00fd2d7217e028200dc00f025d004e39987bf0e7e0fcc014400f8032003c46c87330e7e4be2007c0010116003c00f88d90e723d1c009802d003648a4054401b82d6236439b874b0e661cfc63d8037093602ac00d82890216404404e800d18724252016c75d01c1006e46c87391e8e01a41d4807524520254051804f0152405c850810d0329004e00f88d90e661ee48e280a6801f006c05088d90e7620240a6800f04162d22007c14d0a2a236439d88090e6e1ec4582800f00ba05341af873d0026) (ReplayFast.packedGroup 4 0x6c7b581e31f4e09bc3f54013800202d4001843f014202c400684170a32320a008c0010162053c00080b5001a062c109818b00063f5c5488289025d00362bf81f9002d000e001800100220024001800100c6003c009816b001a02a40a7814b023a011406180ed050e00740ff80a1007642fc1a0873b0e720c2c3bf87a10eca0c3434682e7068207fc0a58123029e033c27489a3030205440ae815923b60bb41e08797015e1a2410f8113059a092a006c16b001e002400180010142001c43690bf0e761ccc3bf8019025e059407087b9000202d41a0803b005a022c031807d04a600340f18f6b235a0e6448180a68033000405a80130012000c050886d019e051424d8019212a027200cc6d900310076004800680370ea4038808480270024003800f02d6004c00d800110da04bc011801d01523fe42b28500803b000c00080b5052e006404e401b8006028480480bb107e002400380e1007601f2007c00f0001006603f801c8027000c0504011800a21b4050400981620002001c00101620eac001800100320fe400986d700223d445a28049016a018c1bd837f077614ac291801b21ee4bb40938021021e3c8c9ac812100121b4c30584fb08fd006e024837b07760ee41bf800100320fe40098011168a02d4031809100fe039400f80211e46)) (q (ReplayFast.packedGroup 3 0x3ef4050800f002a000c20b8016800f00540018007003100560048001016a0052003c0090006105c4428006803721b400cc4370141005e0288c828023000405a80b10022005601680068023000405880070006105c09480a8801b004400680138876000a006cc7b000202c400080111ea202844368003087210bc00680e51fcd0036001800d0982000405a8f51014221b41ec818b082e084c2db850f0f6e001a006c001031602d41098001016a00347a880a110da062c0018fd7087210bc20b8a91051203a407c8fe71906143c00a4011815200440008003087e02844368005082e018c05a80b1001a004c00b81630682) (q (ReplayFast.packedGroup 1 0xc008801b009e0024023800105e6004c00383991f7a0284007800b07320f6400280010122018c001921707ee047c017909f0125003e02780070732) (ReplayFast.packedGroup 0 0xb5800d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31353 : (runProg 6 (evenMask 217) (s31353,get4 s31353 0) p31353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h14 h16 h21 h38 h47 h52 h56 h68 h72 h80 h85 h94 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31353 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1110,Z4624,Z1110,Z1110⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5851,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2932 121),(R Z7312 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u72 (R u68 Z184 68) 72),(R Z4138 u14 14),(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5069 u14 14) u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2271 108),(R (R Z6428 u21 21) u85 85),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3150 121),(R (R (R Z7582 u21 21) u85 85) u94 94),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4292,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1509,Z5261,Z1509,Z1509⟩,⟨Z2511,Z6956,Z2511,Z2511⟩,⟨Z3298,Z7785,Z3298,Z3298⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4488,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1763,Z5535,Z1763,Z1763⟩,⟨(R u101 Z2734 101),(R (R Z7101 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1157,Z4656,Z1157,Z1157⟩,⟨Z2135,(R (R Z6052 u21 21) u85 85),Z2135,Z2135⟩,⟨(R u57 Z2951 57),(R Z7354 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z298,(R (R Z4174 u14 14) u56 56),Z298,Z298⟩,⟨(R u91 Z1378 91),(R Z5104 u14 14),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2325 u111 111),(R Z6538 u104 104),(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨Z3182,(R (R (R Z7609 u21 21) u85 85) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4340,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u27 Z1571 27),Z5377,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2574,Z6980,Z2574,Z2574⟩,Z3314⟩,⟨⟨Z910,Z4524,Z910,Z910⟩,⟨(R u52 Z1830 52),(R Z5659 u56 56),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2792,Z7134,Z2792,Z2792⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3891,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1201,Z4686,Z1201,Z1201⟩,⟨(R u108 Z2159 108),Z6159,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2998,(R Z7501 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z434 65),Z4222,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1396 27),(R Z5142 u14 14),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2374,Z6662,Z2374,Z2374⟩,⟨Z3211,Z7657,Z3211,Z3211⟩⟩,⟨⟨Z706,Z4400,Z706,Z706⟩,⟨(R u16 Z1620 16),Z5424,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u52 Z2601 52),(R Z7013 u104 104),(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3384⟩,⟨⟨Z932,Z4560,Z932,Z932⟩,⟨(R u101 Z1895 101),Z5737,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2827 u56 56),(R Z7207 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4102,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u72 Z1237 72),(R Z4718 u56 56),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u108 Z2254 108),(R (R Z6350 u21 21) u85 85),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R Z3100 u116 116),(R Z7531 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z499,Z4256,Z499,Z499⟩,⟨(R u91 Z1429 91),(R Z5180 u14 14),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u47 Z2407 47),(R Z6909 u104 104),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3270,Z7735,Z3270,Z3270⟩⟩,⟨⟨Z761,Z4442,Z761,Z761⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5466,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2661 52),(R Z7060 u104 104),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3469⟩,⟨⟨Z985,Z4592,Z985,Z985⟩,⟨(R u37 Z1959 37),Z5776,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2857,(R Z7239 u94 94),Z2857,Z2857⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3816,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1114,Z4632,Z1114,Z1114⟩,⟨(R u121 Z2093 121),(R Z5857 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2939 121),(R (R Z7323 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4146 u14 14),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1324,(R Z5082 u14 14),Z1324,Z1324⟩,⟨(R u108 Z2275 108),Z6457,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3161,(R (R Z7588 u21 21) u85 85),Z3161,Z3161⟩⟩,⟨⟨(R u91 Z558 91),(R Z4300 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1518,Z5297,Z1518,Z1518⟩,⟨(R u121 Z2529 121),(R (R Z6961 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3302,(R Z7805 u104 104),Z3302,Z3302⟩⟩,⟨⟨(R Z878 u85 85),(R Z4498 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1787,Z5587,Z1787,Z1787⟩,⟨Z2758,Z7109,Z2758,Z2758⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1170 u21 21),Z4662,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2140 u44 44),(R Z6070 u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2955 57),(R Z7371 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4182 u14 14),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1382 91),(R Z5116 u14 14),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2350 u38 38),Z6558,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3187,(R (R Z7621 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨Z645,Z4350,Z645,Z645⟩,⟨(R u91 Z1586 91),(R Z5399 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2586,(R Z6990 u94 94),Z2586,Z2586⟩,Z3326⟩,⟨⟨Z916,Z4532,Z916,Z916⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5691,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2796,Z7142,Z2796,Z2796⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4060,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1212,(R Z4693 u56 56),Z1212,Z1212⟩,⟨Z2170,(R Z6202 u104 104),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7509,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4230,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1400 27),(R Z5147 u14 14),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2379,Z6889,Z2379,Z2379⟩,⟨Z3239,(R Z7665 u104 104),Z3239,Z3239⟩⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R Z4408 u56 56),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u16 Z1625 16),Z5437,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2639,Z7025,Z2639,Z2639⟩,Z3413⟩,⟨⟨Z936,Z4570,Z936,Z936⟩,⟨(R u101 Z1899 101),(R Z5749 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2833,(R (R (R Z7216 u21 21) u85 85) u94 94),Z2833,Z2833⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4110,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u72 Z1241 72),Z4726,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u108 Z2259 108),(R Z6372 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3111 57),Z7554,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z507,Z4266,Z507,Z507⟩,⟨(R Z1469 u21 21),(R Z5190 u14 14),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u47 (R u16 Z2439 16) 47),(R (R Z6919 u21 21) u85 85),(R u47 (R u16 Z2439 16) 47),(R u47 (R u16 Z2439 16) 47)⟩,⟨Z3277,(R Z7742 u104 104),Z3277,Z3277⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4450,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5489,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R u52 Z2669 52) u56 56),Z7083,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,Z3475⟩,⟨⟨(R u52 Z1007 52),Z4600,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u47 (R u37 Z1969 37) 47),Z5782,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨Z2894,Z7251,Z2894,Z2894⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3824,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1140,Z4640,Z1140,Z1140⟩,⟨(R u121 Z2106 121),(R Z5871 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2943 121),Z7333,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4154 u14 14),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1347,(R Z5089 u14 14),Z1347,Z1347⟩,⟨(R u47 (R u37 Z2287 37) 47),Z6481,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,⟨Z3172,(R (R Z7595 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨(R u16 Z577 16),Z4308,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u27 Z1554 27),Z5320,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2544 52),(R (R Z6968 u21 21) u85 85),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3306⟩,⟨⟨Z898,Z4506,Z898,Z898⟩,⟨Z1813,Z5600,Z1813,Z1813⟩,⟨(R (R Z2776 u38 38) u56 56),Z7116,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1184,Z4670,Z1184,Z1184⟩,⟨(R u108 Z2145 108),Z6106,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2975 121),(R (R Z7489 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z4190,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u91 Z1387 91),(R Z5125 u14 14),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2355 u14 14) u38 38),(R Z6570 u104 104),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨Z3198,(R Z7640 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z660,Z4360,Z660,Z660⟩,⟨(R u91 Z1596 91),(R Z5404 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2590 u116 116),Z6998,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3341⟩,⟨⟨Z922,(R Z4540 u56 56),Z922,Z922⟩,⟨(R u37 Z1885 37),(R Z5721 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2801,(R Z7150 u104 104),Z2801,Z2801⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4080,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4702,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2198 108),Z6224,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7514 u94 94) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z475,(R Z4238 u56 56),Z475,Z475⟩,⟨(R u27 Z1404 27),(R Z5155 u14 14),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u47 Z2389 47),(R Z6893 u104 104),(R u47 Z2389 47),(R u47 Z2389 47)⟩,⟨Z3259,(R Z7688 u94 94),Z3259,Z3259⟩⟩,⟨⟨Z724,Z4416,Z724,Z724⟩,⟨Z1650,Z5452,Z1650,Z1650⟩,⟨(R Z2645 u116 116),Z7041,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3433⟩,⟨⟨(R u91 Z964 91),Z4578,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1904 101),Z5760,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2840,(R (R Z7226 u21 21) u85 85),Z2840,Z2840⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4118,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1245,(R Z4908 u14 14),Z1245,Z1245⟩,⟨(R u108 Z2263 108),(R (R (R Z6406 u21 21) u85 85) u94 94),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3132 121),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z511,Z4276,Z511,Z511⟩,⟨(R (R Z1495 u85 85) u94 94),Z5211,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2449,Z6926,Z2449,Z2449⟩,⟨(R Z3290 u56 56),Z7756,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u16 Z783 16),Z4460,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1733 u38 38),Z5493,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2700,Z7089,Z2700,Z2700⟩,Z3508⟩,⟨⟨(R u68 Z1029 68),(R Z4608 u56 56),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z5788,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R Z2909 u104 104),(R Z7266 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1145 u85 85) u94 94),Z4648,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2122,Z6048,Z2122,Z2122⟩,⟨(R u57 Z2947 57),Z7341,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4164 u14 14),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1356 u94 94),(R Z5095 u14 14),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u101 Z2310 101),(R Z6496 u94 94),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3178,(R (R Z7602 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4324,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u27 Z1564 27),(R Z5369 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2557 52),Z6973,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3310⟩,⟨⟨Z906,Z4516,Z906,Z906⟩,⟨Z1818,Z5607,Z1818,Z1818⟩,⟨Z2781,(R Z7126 u94 94),Z2781,Z2781⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1196 u85 85),(R Z4678 u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2155 108),Z6134,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2979 121),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z4210,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u91 Z1391 91),(R Z5136 u14 14),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2367,Z6590,Z2367,Z2367⟩,⟨(R Z3207 u94 94),Z7649,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z669,Z4380,Z669,Z669⟩,⟨Z1606,(R Z5412 u56 56),Z1606,Z1606⟩,⟨Z2594,Z7003,Z2594,Z2594⟩,Z3376⟩,⟨⟨Z927,Z4548,Z927,Z927⟩,⟨(R u101 Z1891 101),Z5733,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2805,(R (R Z7175 u21 21) u85 85),Z2805,Z2805⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4092,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u72 Z1233 72),(R Z4710 u56 56),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u108 Z2250 108),Z6258,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R Z3075 u44 44),Z7522,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z491,Z4246,Z491,Z491⟩,⟨(R u91 Z1424 91),(R Z5176 u14 14),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u47 Z2401 47),Z6900,(R u47 Z2401 47),(R u47 Z2401 47)⟩,⟨Z3264,(R Z7696 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u47 (R u16 Z731 16) 47),Z4428,(R u47 (R u16 Z731 16) 47),(R u47 (R u16 Z731 16) 47)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5460 u56 56),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u52 Z2651 52),Z7050,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3441⟩,⟨⟨(R u91 Z973 91),Z4585,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1939 101),Z5772,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2853,Z7232,Z2853,Z2853⟩,Z3715⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),(R Z4126 u14 14),(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨Z1254,Z5020,Z1254,Z1254⟩,⟨(R u108 Z2267 108),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3142 121),(R (R Z7577 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4284,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1502,(R Z5231 u56 56),Z1502,Z1502⟩,⟨(R u108 Z2473 108),Z6949,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3294,(R Z7773 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4468,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1752,Z5506,Z1752,Z1752⟩,⟨(R u37 Z2712 37),(R (R (R Z7096 u21 21) u85 85) u94 94),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3545⟩,⟨⟨Z1106,Z4616,Z1106,Z1106⟩,⟨(R u101 Z2000 101),(R Z5847 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2924 57),Z7280,(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1111,Z4626,Z1111,Z1111⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5852,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2933 121),Z7314,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u72 (R u68 Z185 68) 72),(R Z4140 u14 14),(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5072 u14 14),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2272 108),(R (R Z6438 u21 21) u85 85),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3155,(R (R (R Z7585 u21 21) u85 85) u94 94),Z3155,Z3155⟩⟩,⟨⟨(R u91 Z554 91),Z4294,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1511,(R Z5264 u56 56),Z1511,Z1511⟩,⟨(R u121 Z2516 121),Z6957,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3299,Z7786,Z3299,Z3299⟩⟩,⟨⟨Z830,Z4490,Z830,Z830⟩,⟨Z1765,Z5544,Z1765,Z1765⟩,⟨(R u101 Z2738 101),(R (R Z7104 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1158,(R Z4657 u56 56),Z1158,Z1158⟩,⟨Z2136,(R Z6057 u94 94),Z2136,Z2136⟩,⟨(R u57 Z2952 57),Z7360,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z300,(R (R Z4176 u14 14) u56 56),Z300,Z300⟩,⟨(R u91 Z1379 91),(R Z5112 u14 14),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2329,(R Z6540 u104 104),Z2329,Z2329⟩,⟨Z3183,(R (R (R Z7610 u21 21) u85 85) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z618,Z4342,Z618,Z618⟩,⟨(R u91 Z1580 91),(R Z5378 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2577,(R Z6982 u94 94),Z2577,Z2577⟩,Z3315⟩,⟨⟨Z911,Z4526,Z911,Z911⟩,⟨(R (R Z1840 u4 4) u44 44),Z5661,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨Z2793,Z7135,Z2793,Z2793⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4052 u14 14),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1202,Z4688,Z1202,Z1202⟩,⟨Z2161,Z6178,Z2161,Z2161⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7502,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4224,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1397 27),(R (R Z5144 u14 14) u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2376,Z6884,Z2376,Z2376⟩,⟨(R u47 Z3219 47),Z7658,(R u47 Z3219 47),(R u47 Z3219 47)⟩⟩,⟨⟨Z715,Z4402,Z715,Z715⟩,⟨Z1621,Z5431,Z1621,Z1621⟩,⟨(R u52 Z2604 52),(R Z7014 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3385⟩,⟨⟨Z933,Z4562,Z933,Z933⟩,⟨(R u101 Z1896 101),(R Z5739 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2829 u56 56),Z7209,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3666⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4104,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1238,(R Z4720 u56 56),Z1238,Z1238⟩,⟨(R u108 Z2255 108),Z6362,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3105,(R Z7540 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z501,Z4258,Z501,Z501⟩,⟨(R u91 Z1430 91),(R (R Z5183 u14 14) u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,Z6911,Z2435,Z2435⟩,⟨Z3271,Z7738,Z3271,Z3271⟩⟩,⟨⟨Z764,Z4444,Z764,Z764⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5469 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2662 52),Z7065,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3470⟩,⟨⟨Z989,Z4594,Z989,Z989⟩,⟨(R u47 (R u37 Z1960 37) 47),Z5778,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨Z2858,(R Z7246 u94 94),Z2858,Z2858⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3817,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1115,(R Z4634 u56 56),Z1115,Z1115⟩,⟨(R u121 Z2096 121),(R Z5863 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2940 121),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4148 u14 14),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1329,(R Z5083 u14 14),Z1329,Z1329⟩,⟨Z2276,Z6459,Z2276,Z2276⟩,⟨Z3166,(R (R (R Z7589 u21 21) u85 85) u104 104),Z3166,Z3166⟩⟩,⟨⟨Z560,Z4302,Z560,Z560⟩,⟨(R Z1521 u14 14),(R Z5309 u56 56),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u121 Z2532 121),(R (R Z6962 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3303,(R Z7806 u104 104),Z3303,Z3303⟩⟩,⟨⟨Z883,(R Z4500 u56 56),Z883,Z883⟩,⟨Z1788,Z5591,Z1788,Z1788⟩,⟨Z2762,(R Z7110 u104 104),Z2762,Z2762⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1173,Z4664,Z1173,Z1173⟩,⟨(R Z2141 u44 44),(R Z6072 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2956 57),(R Z7374 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4184 u14 14),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1383 91),(R Z5117 u14 14),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2351 u14 14) u38 38),Z6561,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨Z3192,(R (R Z7622 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z647,Z4352,Z647,Z647⟩,⟨(R u91 Z1590 91),Z5401,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2587,Z6992,Z2587,Z2587⟩,Z3331⟩,⟨⟨Z918,Z4534,Z918,Z918⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5710,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2797,Z7143,Z2797,Z2797⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4068,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1222 u8 8),(R Z4696 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u47 Z2181 47),(R Z6204 u104 104),(R u47 Z2181 47),(R u47 Z2181 47)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7510,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4232,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1401 27),(R Z5151 u14 14),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2380,(R Z6890 u94 94),Z2380,Z2380⟩,⟨Z3241,Z7675,Z3241,Z3241⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4410,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u16 Z1626 16),Z5441,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2641 u116 116),Z7034,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3415⟩,⟨⟨(R u27 Z941 27),Z4572,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1901 101),Z5750,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2834,(R (R Z7217 u21 21) u85 85),Z2834,Z2834⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4112,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1242,Z4728,Z1242,Z1242⟩,⟨(R u108 Z2260 108),Z6378,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3112 57),(R (R (R Z7567 u21 21) u85 85) u94 94),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z508,Z4270,Z508,Z508⟩,⟨Z1470,(R Z5191 u14 14),Z1470,Z1470⟩,⟨(R u47 Z2443 47),Z6920,(R u47 Z2443 47),(R u47 Z2443 47)⟩,⟨Z3280,(R Z7745 u104 104),Z3280,Z3280⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4452,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5490 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z7084 u94 94),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3489⟩,⟨⟨(R Z1010 u4 4),Z4602,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u37 Z1970 37),(R Z5783 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2900,Z7254,Z2900,Z2900⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1142 u85 85) u94 94),Z4642,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u121 Z2109 121),Z6030,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2944 121),Z7334,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4156 u14 14),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1353,(R Z5090 u14 14),Z1353,Z1353⟩,⟨(R u47 (R u37 Z2290 37) 47),Z6483,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,⟨Z3173,(R (R Z7596 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4310,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1558 27),Z5321,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2548,(R (R Z6969 u21 21) u85 85),Z2548,Z2548⟩,Z3307⟩,⟨⟨Z901,Z4508,Z901,Z901⟩,⟨Z1814,Z5601,Z1814,Z1814⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7118 u94 94),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,Z4672,Z1193,Z1193⟩,⟨(R u108 Z2147 108),(R (R Z6118 u21 21) u85 85),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2976 121),(R (R (R Z7490 u21 21) u85 85) u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u72 Z382 72),Z4192,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u91 Z1388 91),(R Z5127 u14 14),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2358,(R Z6571 u104 104),Z2358,Z2358⟩,⟨Z3201,Z7643,Z3201,Z3201⟩⟩,⟨⟨Z665,Z4364,Z665,Z665⟩,⟨(R u91 Z1597 91),Z5405,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2591 u116 116),Z6999,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3372⟩,⟨⟨Z924,Z4542,Z924,Z924⟩,⟨(R (R u37 Z1888 37) u38 38),Z5724,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2802,Z7160,Z2802,Z2802⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4704,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2200 108),Z6238,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3052,(R Z7516 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R Z481 u14 14),(R Z4240 u56 56),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u91 Z1421 91),(R Z5156 u14 14),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u47 Z2392 47),Z6895,(R u47 Z2392 47),(R u47 Z2392 47)⟩,⟨(R Z3260 u111 111),(R Z7691 u94 94),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u16 Z726 16),Z4420,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5454,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2646,Z7043,Z2646,Z2646⟩,Z3434⟩,⟨⟨(R u91 Z967 91),Z4580,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1936 101),Z5767,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2841,Z7228,Z2841,Z2841⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u72 Z1246 72),Z4960,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u108 Z2264 108),(R (R Z6410 u21 21) u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3136 121),(R (R Z7572 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z512,Z4278,Z512,Z512⟩,⟨(R Z1496 u94 94),Z5216,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u16 Z2450 16),Z6930,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3291,Z7757,Z3291,Z3291⟩⟩,⟨⟨(R u16 Z784 16),Z4462,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1734 u38 38),(R Z5495 u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u37 Z2703 37),Z7092,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3538⟩,⟨⟨(R u68 Z1032 68),Z4610,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1974 37),(R Z5798 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7269 u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1146 u85 85) u94 94),Z4650,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2124,(R (R Z6049 u21 21) u85 85),Z2124,Z2124⟩,⟨(R u57 Z2948 57),(R Z7343 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),(R Z4166 u14 14),(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1357,(R Z5096 u14 14),Z1357,Z1357⟩,⟨(R u101 Z2311 101),Z6533,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3179,(R (R Z7603 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨(R u68 Z605 68),Z4326,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u27 Z1565 27),Z5370,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2560,(R Z6974 u104 104),Z2560,Z2560⟩,Z3311⟩,⟨⟨Z907,Z4518,Z907,Z907⟩,⟨Z1819,Z5616,Z1819,Z1819⟩,⟨Z2784,Z7128,Z2784,Z2784⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1197 u85 85),(R Z4680 u56 56),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2156 108),Z6136,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2980 121),(R (R Z7495 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z406,Z4212,Z406,Z406⟩,⟨(R u91 Z1392 91),(R Z5138 u14 14),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2368,(R Z6606 u104 104),Z2368,Z2368⟩,⟨(R Z3208 u94 94),Z7650,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z670,Z4384,Z670,Z670⟩,⟨(R u16 Z1614 16),Z5415,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u52 Z2595 52),Z7007,(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3378⟩,⟨⟨Z929,Z4550,Z929,Z929⟩,⟨(R u101 Z1892 101),(R Z5734 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2806,(R (R Z7202 u21 21) u85 85),Z2806,Z2806⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4094,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1234,(R Z4712 u56 56),Z1234,Z1234⟩,⟨(R u108 Z2251 108),(R Z6262 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u108 Z3090 108),(R Z7523 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z495,Z4250,Z495,Z495⟩,⟨(R u91 Z1425 91),(R Z5177 u14 14),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u47 Z2403 47),Z6903,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3265,(R Z7699 u94 94),Z3265,Z3265⟩⟩,⟨⟨(R u47 (R u16 Z733 16) 47),Z4430,(R u47 (R u16 Z733 16) 47),(R u47 (R u16 Z733 16) 47)⟩,⟨(R Z1657 u80 80),Z5461,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2655 52),Z7054,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3443⟩,⟨⟨(R u91 Z977 91),Z4586,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1940 101),Z5773,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2854,Z7235,Z2854,Z2854⟩,Z3716⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),(R Z4128 u14 14),(R u72 (R u68 Z178 68) 72),(R u72 (R u68 Z178 68) 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5038 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2268 108),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3143 121),(R (R (R Z7578 u21 21) u85 85) u94 94),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z534,Z4286,Z534,Z534⟩,⟨Z1504,Z5236,Z1504,Z1504⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z6950,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,⟨Z3295,(R Z7774 u104 104),Z3295,Z3295⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4472,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1760,Z5507,Z1760,Z1760⟩,⟨(R u37 Z2714 37),(R (R Z7097 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3546⟩,⟨⟨Z1107,Z4618,Z1107,Z1107⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5848 u56 56),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2929 57),(R (R Z7307 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1112,Z4628,Z1112,Z1112⟩,⟨(R u57 Z2067 57),(R Z5853 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2934 121),(R (R Z7320 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u72 (R u68 Z186 68) 72),(R Z4142 u14 14),(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5077 u14 14),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2273 108),(R (R Z6444 u21 21) u85 85),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3158,(R (R (R Z7586 u21 21) u85 85) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z555 91),Z4296,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1513,Z5276,Z1513,Z1513⟩,⟨(R u121 Z2519 121),(R (R Z6959 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3300,Z7794,Z3300,Z3300⟩⟩,⟨⟨(R u65 Z859 65),Z4494,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1773,Z5550,Z1773,Z1773⟩,⟨(R u101 Z2740 101),(R (R Z7105 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1168,(R Z4658 u56 56),Z1168,Z1168⟩,⟨Z2137,Z6062,Z2137,Z2137⟩,⟨(R u57 Z2953 57),Z7361,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4178 u14 14),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1380 91),(R Z5113 u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2335,Z6545,Z2335,Z2335⟩,⟨Z3184,(R (R (R Z7611 u21 21) u85 85) u104 104),Z3184,Z3184⟩⟩,⟨⟨(R Z640 u14 14),Z4346,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u91 Z1584 91),Z5379,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2584,(R Z6983 u94 94),Z2584,Z2584⟩,Z3316⟩,⟨⟨Z913,Z4528,Z913,Z913⟩,⟨(R u108 Z1846 108),Z5671,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2794,(R Z7137 u104 104),Z2794,Z2794⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4056,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1203,Z4690,Z1203,Z1203⟩,⟨Z2162,(R (R Z6182 u21 21) u85 85),Z2162,Z2162⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7503,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4226,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1398 27),(R Z5145 u14 14),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2377,Z6887,Z2377,Z2377⟩,⟨(R u47 Z3231 47),(R Z7661 u104 104),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z4404,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u16 Z1622 16),Z5432,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2632,(R Z7015 u104 104),Z2632,Z2632⟩,Z3386⟩,⟨⟨Z934,Z4564,Z934,Z934⟩,⟨(R u101 Z1897 101),(R Z5747 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2830 u56 56),Z7213,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3670⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4106 u56 56),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u72 Z1239 72),Z4722,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u108 Z2256 108),Z6366,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3106 57),(R Z7544 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z504,Z4260,Z504,Z504⟩,⟨Z1446,(R Z5184 u14 14),Z1446,Z1446⟩,⟨(R u47 Z2437 47),Z6915,(R u47 Z2437 47),(R u47 Z2437 47)⟩,⟨Z3274,Z7739,Z3274,Z3274⟩⟩,⟨⟨(R Z771 u80 80),Z4446,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5472,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2663 52),Z7066,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3472⟩,⟨⟨(R u52 Z996 52),Z4596,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u37 Z1961 37),(R Z5779 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2887,Z7248,Z2887,Z2887⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3818,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1134,(R Z4636 u56 56),Z1134,Z1134⟩,⟨(R u121 Z2100 121),(R Z5869 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2941 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4150 u14 14),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1330,(R (R Z5084 u14 14) u56 56),Z1330,Z1330⟩,⟨(R u47 (R u37 Z2278 37) 47),Z6460,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,⟨Z3168,(R (R Z7591 u21 21) u85 85),Z3168,Z3168⟩⟩,⟨⟨Z565,Z4304,Z565,Z565⟩,⟨(R Z1526 u14 14),Z5312,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2537,(R (R (R Z6963 u21 21) u85 85) u104 104),Z2537,Z2537⟩,⟨Z3304,(R Z7807 u104 104),Z3304,Z3304⟩⟩,⟨⟨Z894,Z4502,Z894,Z894⟩,⟨Z1799,(R Z5594 u56 56),Z1799,Z1799⟩,⟨Z2771,Z7112,Z2771,Z2771⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1181,Z4666,Z1181,Z1181⟩,⟨(R Z2143 u44 44),Z6078,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2973 121),(R Z7375 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u72 Z335 72),(R Z4186 u14 14),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1384 91),(R Z5120 u14 14),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2353 u14 14) u38 38),Z6564,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨Z3195,(R (R Z7631 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨Z648,(R Z4354 u56 56),Z648,Z648⟩,⟨(R u91 Z1591 91),Z5402,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2588 u116 116),(R Z6993 u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3337⟩,⟨⟨Z920,Z4536,Z920,Z920⟩,⟨(R u37 Z1879 37),(R Z5713 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2798,Z7144,Z2798,Z2798⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4076,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4698,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u47 Z2188 47),Z6210,(R u47 Z2188 47),(R u47 Z2188 47)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7512 u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z455,Z4234,Z455,Z455⟩,⟨(R u27 Z1402 27),(R (R Z5153 u14 14) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2381,Z6891,Z2381,Z2381⟩,⟨Z3246,Z7676,Z3246,Z3246⟩⟩,⟨⟨(R Z722 u94 94),Z4412,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1628,Z5443,Z1628,Z1628⟩,⟨(R Z2642 u116 116),Z7039,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3425⟩,⟨⟨(R u27 Z945 27),(R Z4574 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1902 101),Z5751,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2837,(R (R Z7218 u21 21) u85 85),Z2837,Z2837⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4114,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u72 Z1243 72),Z4730,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u108 Z2261 108),Z6380,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3116 57),(R (R Z7568 u21 21) u85 85),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z509,Z4272,Z509,Z509⟩,⟨(R Z1473 u21 21),(R Z5192 u14 14),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u47 (R u16 Z2444 16) 47),Z6922,(R u47 (R u16 Z2444 16) 47),(R u47 (R u16 Z2444 16) 47)⟩,⟨Z3283,(R Z7746 u104 104),Z3283,Z3283⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4454 u56 56),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1712,Z5491,Z1712,Z1712⟩,⟨(R (R u52 Z2672 52) u56 56),Z7085,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3491⟩,⟨⟨(R u68 Z1018 68),Z4604,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1971 37),(R Z5785 u56 56),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7255,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4644,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2112,Z6032,Z2112,Z2112⟩,⟨(R u121 Z2945 121),(R Z7335 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z247,(R Z4160 u14 14),Z247,Z247⟩,⟨(R Z1354 u94 94),(R Z5091 u14 14),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6484,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,⟨Z3174,(R (R (R Z7597 u21 21) u85 85) u104 104),Z3174,Z3174⟩⟩,⟨⟨(R u68 Z593 68),Z4312,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u27 Z1559 27),Z5333,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2553 52),(R (R Z6970 u21 21) u85 85),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3308⟩,⟨⟨Z904,Z4512,Z904,Z904⟩,⟨Z1815,(R Z5604 u56 56),Z1815,Z1815⟩,⟨(R Z2778 u38 38),(R Z7119 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3591⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨Z1194,Z4674,Z1194,Z1194⟩,⟨Z2150,(R (R Z6120 u21 21) u85 85),Z2150,Z2150⟩,⟨(R u121 Z2977 121),(R (R Z7491 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z4200,(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨(R u91 Z1389 91),(R Z5128 u14 14),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2359,(R Z6572 u104 104),Z2359,Z2359⟩,⟨Z3205,(R Z7644 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z666,Z4366,Z666,Z666⟩,⟨(R u91 Z1598 91),(R Z5408 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2592,Z7000,Z2592,Z2592⟩,Z3373⟩,⟨⟨Z925,Z4544,Z925,Z925⟩,⟨(R u101 Z1889 101),(R Z5728 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2803,Z7170,Z2803,Z2803⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1228,Z4706,Z1228,Z1228⟩,⟨(R u108 Z2205 108),(R (R Z6242 u21 21) u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u52 Z3063 52),(R Z7519 u94 94),(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨(R Z484 u14 14),Z4242,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1422 91),(R (R Z5174 u14 14) u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2394 47),Z6898,(R u47 Z2394 47),(R u47 Z2394 47)⟩,⟨(R Z3262 u111 111),(R Z7694 u94 94),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R u47 (R u16 Z728 16) 47),Z4424,(R u47 (R u16 Z728 16) 47),(R u47 (R u16 Z728 16) 47)⟩,⟨(R Z1654 u94 94),Z5457,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u52 Z2649 52),(R Z7045 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3437⟩,⟨⟨(R u91 Z970 91),Z4582,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1937 101),(R Z5770 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2842,Z7229,Z2842,Z2842⟩,Z3708⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),(R Z4122 u14 14),(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨(R u72 Z1247 72),Z4988,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u108 Z2265 108),(R (R Z6414 u21 21) u85 85),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3137 121),(R (R Z7575 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4280,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5218 u56 56),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u16 Z2451 16),(R (R Z6946 u21 21) u85 85),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3292,Z7766,Z3292,Z3292⟩⟩,⟨⟨(R u16 Z787 16),Z4464,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1735 u38 38),(R Z5499 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 Z2706 37),Z7094,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3539⟩,⟨⟨(R Z1037 u116 116),Z4612,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1996 101),(R Z5819 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7270 u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1147 u94 94),Z4652,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2126,(R (R Z6050 u21 21) u85 85),Z2126,Z2126⟩,⟨(R u57 Z2949 57),(R Z7351 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R Z4168 u14 14),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R Z1358 u94 94),(R Z5099 u14 14),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u101 Z2320 101),Z6534,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3180,(R (R Z7604 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4328,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u27 Z1566 27),Z5372,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2566,Z6976,Z2566,Z2566⟩,Z3312⟩,⟨⟨Z908,Z4520,Z908,Z908⟩,⟨(R u52 Z1821 52),Z5636,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2790,(R Z7129 u104 104),Z2790,Z2790⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1198 u85 85),Z4682,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2157 108),Z6146,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2981 121),(R (R Z7498 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z408 1),Z4216,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1393 91),(R Z5140 u14 14),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2369,(R Z6608 u104 104),Z2369,Z2369⟩,⟨(R Z3209 u94 94),(R Z7652 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z702,Z4388,Z702,Z702⟩,⟨(R u16 Z1616 16),Z5417,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u52 Z2597 52),Z7008,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3380⟩,⟨⟨Z930,Z4552,Z930,Z930⟩,⟨(R u101 Z1893 101),Z5735,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2821,(R Z7204 u94 94),Z2821,Z2821⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4096,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u72 Z1235 72),(R Z4714 u56 56),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u108 Z2252 108),(R Z6264 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u108 Z3094 108),Z7525,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z497,Z4252,Z497,Z497⟩,⟨(R u91 Z1426 91),(R Z5178 u14 14),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u47 Z2404 47),(R (R Z6904 u21 21) u85 85),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3267,(R Z7703 u94 94),Z3267,Z3267⟩⟩,⟨⟨(R u47 (R u16 Z734 16) 47),Z4432,(R u47 (R u16 Z734 16) 47),(R u47 (R u16 Z734 16) 47)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5462,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u52 Z2656 52),(R (R Z7055 u21 21) u85 85),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3446⟩,⟨⟨(R u91 Z980 91),Z4587,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1941 101),Z5774,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2855,Z7236,Z2855,Z2855⟩,Z3718⟩⟩,⟨⟨⟨(R u72 (R u68 Z179 68) 72),(R Z4130 u14 14),(R u72 (R u68 Z179 68) 72),(R u72 (R u68 Z179 68) 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5059 u14 14),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2269 108),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3144 121),(R (R (R Z7579 u21 21) u85 85) u94 94),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4288,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1505,Z5247,Z1505,Z1505⟩,⟨(R u57 Z2490 57),(R Z6951 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3296,(R Z7775 u104 104),Z3296,Z3296⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4476,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1761,Z5508,Z1761,Z1761⟩,⟨(R u101 Z2729 101),(R (R Z7098 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3548⟩,⟨⟨Z1108,Z4620,Z1108,Z1108⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5849 u56 56),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2930 121),Z7310,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3811,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1113,Z4630,Z1113,Z1113⟩,⟨(R u57 Z2070 57),Z5854,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2935 121),(R (R Z7322 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z191 68),(R Z4144 u14 14),(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1307,(R Z5078 u14 14),Z1307,Z1307⟩,⟨(R u108 Z2274 108),(R (R Z6448 u21 21) u85 85),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3160,(R (R (R Z7587 u21 21) u85 85) u94 94),Z3160,Z3160⟩⟩,⟨⟨(R u91 Z557 91),(R Z4298 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1515,(R Z5294 u56 56),Z1515,Z1515⟩,⟨(R u121 Z2523 121),(R (R (R Z6960 u21 21) u85 85) u94 94),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3301,Z7796,Z3301,Z3301⟩⟩,⟨⟨(R u65 Z866 65),Z4496,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1786,(R Z5568 u56 56),Z1786,Z1786⟩,⟨Z2753,Z7108,Z2753,Z2753⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1169 u21 21),(R Z4660 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2138 u44 44),Z6068,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2954 57),(R Z7362 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4180 u14 14),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1381 91),(R Z5115 u14 14),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2341,Z6546,Z2341,Z2341⟩,⟨Z3186,(R (R Z7620 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨(R Z642 u14 14),Z4348,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u91 Z1585 91),Z5381,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2585,(R Z6986 u94 94),Z2585,Z2585⟩,Z3322⟩,⟨⟨Z914,Z4530,Z914,Z914⟩,⟨(R u68 Z1848 68),(R Z5689 u56 56),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2795,Z7139,Z2795,Z2795⟩,Z3616⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4058,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1206,Z4692,Z1206,Z1206⟩,⟨Z2168,Z6194,Z2168,Z2168⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7504 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4228,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1399 27),(R Z5146 u14 14),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2378,(R (R Z6888 u21 21) u85 85),Z2378,Z2378⟩,⟨Z3233,(R Z7664 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R Z719 u80 80),(R Z4406 u56 56),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u16 Z1623 16),Z5433,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2633,Z7024,Z2633,Z2633⟩,Z3390⟩,⟨⟨Z935,Z4568,Z935,Z935⟩,⟨(R u101 Z1898 101),(R Z5748 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2831 u56 56),(R (R Z7215 u21 21) u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4108 u56 56),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1240,Z4724,Z1240,Z1240⟩,⟨(R u108 Z2257 108),(R Z6370 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3110 57),(R Z7545 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z506,Z4264,Z506,Z506⟩,⟨Z1447,(R (R Z5187 u14 14) u56 56),Z1447,Z1447⟩,⟨(R u47 Z2438 47),Z6918,(R u47 Z2438 47),(R u47 Z2438 47)⟩,⟨Z3276,Z7740,Z3276,Z3276⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4448,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5488,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2667 52),(R (R Z7082 u21 21) u85 85),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3473⟩,⟨⟨(R u52 Z1002 52),Z4598,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1962 37),Z5780,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2889,(R Z7249 u104 104),Z2889,Z2889⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1137,Z4638,Z1137,Z1137⟩,⟨(R u121 Z2102 121),(R Z5870 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2942 121),(R (R Z7331 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4152 u14 14),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1331,(R Z5085 u14 14),Z1331,Z1331⟩,⟨(R u37 Z2285 37),Z6472,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3169,(R (R Z7594 u21 21) u85 85),Z3169,Z3169⟩⟩,⟨⟨(R u16 Z566 16),Z4306,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1553,Z5316,Z1553,Z1553⟩,⟨Z2541,(R (R Z6965 u21 21) u85 85),Z2541,Z2541⟩,⟨Z3305,Z7840,Z3305,Z3305⟩⟩,⟨⟨Z896,Z4504,Z896,Z896⟩,⟨Z1812,Z5596,Z1812,Z1812⟩,⟨(R (R Z2774 u38 38) u56 56),Z7115,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1183,Z4668,Z1183,Z1183⟩,⟨(R u108 Z2144 108),Z6102,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2974 121),(R Z7376 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z352,(R Z4188 u14 14),Z352,Z352⟩,⟨(R u91 Z1385 91),(R (R Z5123 u14 14) u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2354 u14 14) u38 38),(R Z6569 u104 104),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨Z3196,(R Z7633 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z656,(R Z4356 u56 56),Z656,Z656⟩,⟨(R u91 Z1592 91),Z5403,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2589 u116 116),Z6995,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3339⟩,⟨⟨Z921,(R Z4538 u56 56),Z921,Z921⟩,⟨(R u37 Z1880 37),Z5716,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2800,(R Z7146 u104 104),Z2800,Z2800⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4700,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2194 u44 44),Z6222,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7513 u94 94),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z459,Z4236,Z459,Z459⟩,⟨(R u27 Z1403 27),(R Z5154 u14 14),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u47 Z2388 47),Z6892,(R u47 Z2388 47),(R u47 Z2388 47)⟩,⟨(R Z3258 u111 111),Z7685,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R Z723 u80 80) u94 94),Z4414,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨Z1641,Z5444,Z1641,Z1641⟩,⟨(R Z2644 u116 116),(R (R Z7040 u21 21) u85 85),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3432⟩,⟨⟨(R u27 Z954 27),(R Z4576 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1903 101),Z5752,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2839,(R (R (R Z7219 u21 21) u85 85) u104 104),Z2839,Z2839⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u72 Z1244 72),Z4732,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u108 Z2262 108),(R (R Z6402 u21 21) u85 85),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3118 57),(R (R Z7569 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z510,Z4274,Z510,Z510⟩,⟨(R (R Z1494 u85 85) u94 94),Z5208,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u47 (R u16 Z2445 16) 47),(R Z6924 u104 104),(R u47 (R u16 Z2445 16) 47),(R u47 (R u16 Z2445 16) 47)⟩,⟨(R Z3288 u56 56),(R Z7747 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4456 u56 56),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1726,Z5492,Z1726,Z1726⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z7087 u104 104),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3495⟩,⟨⟨(R u68 Z1027 68),(R Z4606 u56 56),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u47 (R u37 Z1972 37) 47),Z5787,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7257 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1144 u85 85),Z4646,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2117,Z6038,Z2117,Z2117⟩,⟨Z2946,Z7340,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z4162 u14 14),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R Z1355 u94 94),(R Z5092 u14 14),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u101 Z2307 101),(R Z6494 u94 94),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3175,(R (R Z7599 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨(R u108 Z595 108),Z4320,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1560 27),Z5366,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2554 52),Z6972,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3309⟩,⟨⟨Z905,Z4514,Z905,Z905⟩,⟨Z1817,Z5606,Z1817,Z1817⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7122 u94 94),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1195 u85 85),Z4676,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2154 108),Z6130,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2978 121),(R (R Z7492 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z4204,(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨(R u91 Z1390 91),(R (R Z5134 u14 14) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2365,Z6580,Z2365,Z2365⟩,⟨(R Z3206 u94 94),Z7646,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z668,Z4372,Z668,Z668⟩,⟨Z1603,Z5409,Z1603,Z1603⟩,⟨(R Z2593 u116 116),(R Z7001 u104 104),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3375⟩,⟨⟨Z926,Z4546,Z926,Z926⟩,⟨(R u101 Z1890 101),Z5732,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2804,Z7174,Z2804,Z2804⟩,Z3641⟩⟩,⟨⟨⟨Z88,Z4090,Z88,Z88⟩,⟨Z1232,Z4708,Z1232,Z1232⟩,⟨(R Z2222 u111 111),Z6254,(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨(R u52 Z3070 52),(R Z7520 u94 94),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z488,Z4244,Z488,Z488⟩,⟨(R u91 Z1423 91),(R Z5175 u14 14),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2398 47),Z6899,(R u47 Z2398 47),(R u47 Z2398 47)⟩,⟨(R Z3263 u111 111),(R Z7695 u94 94),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u16 Z729 16),Z4426,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5459,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u52 Z2650 52),Z7047,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3439⟩,⟨⟨(R u91 Z971 91),Z4584,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1938 101),Z5771,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2850,(R Z7230 u104 104),Z2850,Z2850⟩,Z3713⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),(R Z4124 u14 14),(R u72 (R u68 Z173 68) 72),(R u72 (R u68 Z173 68) 72)⟩,⟨Z1249,Z5011,Z1249,Z1249⟩,⟨(R u108 Z2266 108),(R (R Z6416 u21 21) u85 85),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3138 121),(R (R Z7576 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4282,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1501,Z5221,Z1501,Z1501⟩,⟨(R u16 Z2455 16),(R Z6948 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3293,(R Z7770 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u16 Z796 16),Z4466,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1737 u38 38),(R Z5503 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2708 37),(R (R Z7095 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3540⟩,⟨⟨Z1095,Z4614,Z1095,Z1095⟩,⟨(R u101 Z1997 101),Z5829,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2915 57),(R Z7271 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,Z4654,Z1148,Z1148⟩,⟨Z2134,(R (R Z6051 u21 21) u85 85),Z2134,Z2134⟩,⟨(R u57 Z2950 57),Z7353,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4172 u14 14),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u27 Z1377 27),(R Z5101 u14 14),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2322 101),Z6536,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3181,(R (R (R Z7606 u21 21) u85 85) u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u108 Z607 108),Z4332,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1570 27),Z5376,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2573,Z6979,Z2573,Z2573⟩,Z3313⟩,⟨⟨Z909,Z4522,Z909,Z909⟩,⟨(R u52 Z1824 52),Z5656,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2791,Z7131,Z2791,Z2791⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3890,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1199,Z4684,Z1199,Z1199⟩,⟨(R u108 Z2158 108),Z6157,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2982 121),(R (R Z7500 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4218,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1395 27),(R Z5141 u14 14),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2371,(R Z6618 u104 104),Z2371,Z2371⟩,⟨(R Z3210 u94 94),Z7654,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z704,Z4396,Z704,Z704⟩,⟨(R u16 Z1618 16),Z5420,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u52 Z2600 52),(R Z7010 u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3382⟩,⟨⟨Z931,Z4556,Z931,Z931⟩,⟨(R u101 Z1894 101),Z5736,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2824,Z7205,Z2824,Z2824⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4100,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1236,(R Z4716 u56 56),Z1236,Z1236⟩,⟨(R u108 Z2253 108),Z6282,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u108 Z3097 108),Z7529,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z498,Z4254,Z498,Z498⟩,⟨(R u91 Z1427 91),(R (R Z5179 u14 14) u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u47 Z2406 47),(R Z6906 u94 94),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3268,(R Z7733 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R u47 Z739 47),Z4436,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5463,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2657 52),Z7058,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3449⟩,⟨⟨(R u91 Z982 91),Z4588,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1958,(R Z5775 u56 56),Z1958,Z1958⟩,⟨Z2856,(R Z7238 u94 94),Z2856,Z2856⟩,Z3719⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),(R Z4132 u14 14),(R u72 (R u68 Z180 68) 72),(R u72 (R u68 Z180 68) 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5067 u14 14),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2270 108),(R (R Z6426 u21 21) u85 85),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3149 121),(R (R (R (R Z7580 u21 21) u85 85) u94 94) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4290,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1507,Z5257,Z1507,Z1507⟩,⟨(R u57 Z2493 57),Z6953,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3297,Z7784,Z3297,Z3297⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4486,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1762,Z5529,Z1762,Z1762⟩,⟨(R u101 Z2732 101),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3550⟩,⟨⟨Z1109,Z4622,Z1109,Z1109⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5850,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2931 121),Z7311,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31353 ok31353)
