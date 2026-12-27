import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s34889 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 1044919782925189146) (lf 57349)) (node (lf 122606352326811) (lf 1008913530995081268) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341807) (lf 864785697058848798) (lf 4228341807) (lf 4228341807)) (node (lf 7047274597) (lf 1044956066809086003) (lf 7047274597) (lf 7047274597))) (node (node (lf 1206980094170578948) (lf 3309885) (lf 999895880608301104) (lf 1206980094170578948)) (node (lf 1315106070263513092) (lf 94568470151196) (lf 1315106070263513092) (lf 1315106070263513092)) (node (lf 745539) (lf 131955758039126) (lf 745539) (lf 745539)) (node (lf 13503584176538450182222) (lf 9445732839631948070920) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 83418980840616371656237060) (lf 3309935) (lf 1071977664975962182) (lf 83418980840616371656237060)) (node (lf 16040468655) (lf 6641530511643681980440) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553951382) (lf 135798813409288) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 130851279847436) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008792731) (lf 878300893853155356) (lf 102815008792731) (lf 102815008792731)) (node (lf 319511) (lf 1116987276057837596) (lf 319511) (lf 319511)) (node (lf 140202699579551) (lf 7986528324) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153060609204256988) (lf 8117261028144852451348) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1597575) (lf 3277077) (lf 140747824168986) (lf 1597575)) (node (lf 8191210140077751713934) (lf 954870336271843392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 8486340030305348829214) (lf 1581121) (lf 1581121)) (node (lf 132506789388457) (lf 666607516339306504) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961448981879698046982) (lf 3195211) (lf 8560289146082511536176) (lf 9961448981879698046982)) (node (lf 1384489) (lf 1008893187614048286) (lf 1384489) (lf 1384489)) (node (lf 15906480269) (lf 9150422825756193669166) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762097385646) (lf 8117234002149041668108) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1237015) (lf 3219847) (lf 15972810832) (lf 1237015)) (node (lf 1369129474381430824) (lf 7896017195049270280216) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14967070931) (lf 135799081844748) (lf 14967070931) (lf 14967070931)) (node (lf 13872528070710259515448) (lf 720654010268516366) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51129237069845) (lf 878307491057238046) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362543157) (lf 9297969746852769595420) (lf 4362543157) (lf 4362543157)) (node (lf 70925010313249) (lf 12013142086) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445881518900173848766) (lf 999880487445495828) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 10000343173) (lf 3211553) (lf 10737991712) (lf 10000343173)) (node (lf 88521357598865) (lf 1144030866671910996) (lf 88521357598865) (lf 88521357598865)) (node (lf 141300197630113) (lf 6862999535715749363752) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906726115) (lf 8191147077034557440008) (lf 15906726115) (lf 15906726115))) (node (node (lf 88520417992841) (lf 3539291) (lf 14764703812) (lf 88520417992841)) (node (lf 1044936280432255142) (lf 136350985748600) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 130856783569038) (lf 9150620987438333214772) (lf 130856783569038) (lf 130856783569038)) (node (lf 1153054011597586608) (lf 792710504929165324) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14429642887) (lf 107213659177000) (lf 1153052355081388112) (lf 14429642887)) (node (lf 106114751766673) (lf 1144046256949018648) (lf 106114751766673) (lf 106114751766673)) (node (lf 139103053766869) (lf 12013649934) (lf 139103053766869) (lf 139103053766869)) (node (lf 8255266875) (lf 9530015758) (lf 8255266875) (lf 8255266875))) (node (node (lf 121506840682651) (lf 1026927928699289640) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711688377) (lf 9298023790048298139676) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 140749501890630) (lf 15504007331) (lf 15504007331)) (node (lf 141304359002353) (lf 1153002877057892372) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 747680011046158471) (lf 3211569) (lf 127554087092256) (lf 747680011046158471)) (node (lf 7084274890716363292816) (lf 1144039662764933220) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 98531217821735768159698950) (lf 837768498280611892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057823917) (lf 9127460872) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5570256915) (lf 3391845) (lf 655430) (lf 5570256915)) (node (lf 15906250925) (lf 131955623592020) (lf 15906250925) (lf 15906250925)) (node (lf 12544308438262509879316) (lf 1117024661869101120) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1859763) (lf 999876089399001100) (lf 1859763) (lf 1859763))) (node (node (lf 101715631349909) (lf 878287699444989976) (lf 8707908159957497610334) (lf 101715631349909)) (node (lf 1482931) (lf 6862945485923151052828) (lf 1482931) (lf 1482931)) (node (lf 53332690034775) (lf 98416626106394) (lf 53332690034775) (lf 53332690034775)) (node (lf 8658067549) (lf 1044913185855504398) (lf 8658067549) (lf 8658067549))) (node (node (lf 18144022421519) (lf 136352529481848) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389091381) (lf 9298185919634883772444) (lf 8389091381) (lf 8389091381)) (node (lf 134156258156770) (lf 129749620490291) (lf 134156258156770) (lf 134156258156770)) (node (lf 141303956250817) (lf 8707583863400931000346) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 155655) (lf 3260685) (lf 10335420442) (lf 155655)) (node (lf 122606352326799) (lf 1116999922052169780) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341871) (lf 1026915283644481566) (lf 8523341871) (lf 8523341871)) (node (lf 7047274537) (lf 630578719320277000) (lf 7047274537) (lf 7047274537))) (node (node (lf 86321394720901) (lf 3547567) (lf 11811815472) (lf 86321394720901)) (node (lf 6912548903) (lf 954848892573876252) (lf 6912548903) (lf 6912548903)) (node (lf 1679555) (lf 1035953270164340836) (lf 1679555) (lf 1679555)) (node (lf 132507192090855) (lf 639588117598289932) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 86321931657349) (lf 3391859) (lf 1071978764487606342) (lf 86321931657349)) (node (lf 131404458762415) (lf 8412417942723020161048) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794139) (lf 999897532694511624) (lf 1794139) (lf 1794139)) (node (lf 9298276040562678857908) (lf 9445777877827245113356) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 837756402579759250) (lf 963877533110681628) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515687) (lf 6862972507520915324956) (lf 1515687) (lf 1515687)) (node (lf 9371954918371161129118) (lf 7986610244) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634616894) (lf 8117288049742616723476) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 873787397950718084) (lf 3473689) (lf 8707908122574102265882) (lf 873787397950718084)) (node (lf 35736342749209) (lf 1035935129564659776) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362543137) (lf 8486529181489698734110) (lf 4362543137) (lf 4362543137)) (node (lf 9150666052579048063144) (lf 693629113969360904) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 81605370723245044522893318) (lf 3178833) (lf 122052099489860) (lf 81605370723245044522893318)) (node (lf 3288670217) (lf 1134993977180651550) (lf 3288670217) (lf 3288670217)) (node (lf 6376005711) (lf 9298194936729743179822) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107185) (lf 6493947545257412608012) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2080563219) (lf 3383707) (lf 1062970465587003472) (lf 2080563219)) (node (lf 167130062790696) (lf 7896044216647034552344) (lf 167130062790696) (lf 167130062790696)) (node (lf 16846119067) (lf 12013633548) (lf 16846119067) (lf 16846119067)) (node (lf 141303956185273) (lf 8117288046444081840142) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143888187405) (lf 1026927928028200990) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362543145) (lf 7896044218846057807900) (lf 4362543145) (lf 4362543145)) (node (lf 141302345490653) (lf 1466438) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841377) (lf 990873288056553492) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1006706695) (lf 3326241) (lf 1062937480237989920) (lf 1006706695)) (node (lf 123705863954577) (lf 1135024766928781398) (lf 123705863954577) (lf 123705863954577)) (node (lf 1153027620231053472) (lf 8264979106917989695528) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16846282987) (lf 9127362568) (lf 16846282987) (lf 16846282987))) (node (node (lf 97316510998665) (lf 3277149) (lf 15972810820) (lf 97316510998665)) (node (lf 11745468579) (lf 1135006071808557108) (lf 11745468579) (lf 11745468579)) (node (lf 5839167571) (lf 8486511182484352008250) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 8560081960708442816524) (lf 679987) (lf 679987))) (node (node (lf 18143619751945) (lf 107214867136570) (lf 130856648556636) (lf 18143619751945)) (node (lf 132504104607913) (lf 6862900449926877265948) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709890928797) (lf 806229005626982420) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980598971) (lf 1062927584633323534) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223348365) (lf 1135014319756378152) (lf 88521223348365) (lf 88521223348365)) (node (lf 1531963) (lf 9298113862040845713436) (lf 1531963) (lf 1531963)) (node (lf 59930430971973) (lf 1466448) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358969569) (lf 129752305074196) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 84122371432583) (lf 3326257) (lf 8707908125872637149216) (lf 84122371432583)) (node (lf 8265006124671624741008) (lf 1144040762276560998) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7047094343) (lf 131953476337716) (lf 7047094343) (lf 7047094343)) (node (lf 9298240007368016167116) (lf 1071931485487497224) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161191059) (lf 3424615) (lf 129749620490310) (lf 14161191059)) (node (lf 1433647) (lf 1026943870007279712) (lf 1433647) (lf 1433647)) (node (lf 134705007206549) (lf 1117024664016584800) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131109) (lf 1152998479011299340) (lf 8121131109) (lf 8121131109))) (node (node (lf 720660063086346376) (lf 878300893584719896) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1482805) (lf 9150341751067296202780) (lf 1482805) (lf 1482805)) (node (lf 69825498701855) (lf 1044933530176258074) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224768237) (lf 120955809267726) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 17044242358287) (lf 878307492130979886) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389140509) (lf 1117024659453181980) (lf 8389140509) (lf 8389140509)) (node (lf 108203214782563847118798886) (lf 130849266335795) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9482770506747171700928) (lf 8560081968405024210970) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 548883) (lf 3211535) (lf 1062934181703188506) (lf 548883)) (node (lf 122606218076303) (lf 954870335869190202) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575583) (lf 1080959578684112926) (lf 12953575583) (lf 12953575583)) (node (lf 8121032745) (lf 6493893499862860808200) (lf 8121032745) (lf 8121032745))) (node (node (lf 112711552966797) (lf 3260741) (lf 1062946276331094064) (lf 112711552966797)) (node (lf 11342766215) (lf 1116978479159509020) (lf 11342766215) (lf 11342766215)) (node (lf 1794255) (lf 136355549380728) (lf 1794255) (lf 1794255)) (node (lf 132507192058031) (lf 8781289767206029213708) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108257235077) (lf 3375481) (lf 1153049056546455622) (lf 117108257235077)) (node (lf 12819226767) (lf 774711505085333528) (lf 12819226767) (lf 12819226767)) (node (lf 6376087579) (lf 806225706555179020) (lf 6376087579) (lf 6376087579)) (node (lf 974935) (lf 81373390077966) (lf 974935) (lf 974935))) (node (node (lf 981886983952621714) (lf 131954482839580) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1466519) (lf 9297942725255005323292) (lf 1466519) (lf 1466519)) (node (lf 53332690051153) (lf 974916) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358887647) (lf 96766955749396) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 73733) (lf 3195163) (lf 8191147090228696973344) (lf 73733)) (node (lf 10625612834976808796184) (lf 1144021520621748288) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862469153) (lf 9298194927933650157598) (lf 70922862469153) (lf 70922862469153)) (node (lf 1117024664621449384) (lf 8559982879317617229832) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 783713206245908614) (lf 3375445) (lf 140746078863428) (lf 783713206245908614)) (node (lf 97318121824393) (lf 131952670801960) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449731143) (lf 8486340042399976734772) (lf 7449731143) (lf 7449731143)) (node (lf 141303419347177) (lf 8117261023746805940236) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268893331) (lf 3178881) (lf 1062971565098647632) (lf 10268893331)) (node (lf 97318524493969) (lf 9150422813661565763608) (lf 97318524493969) (lf 97318524493969)) (node (lf 68725987057749) (lf 806241099852414990) (lf 68725987057749) (lf 68725987057749)) (node (lf 1121531563521933496) (lf 96766553096206) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129505521677) (lf 1144021518340046878) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639529) (lf 1080966175619760156) (lf 8120639529) (lf 8120639529)) (node (lf 140752589668572) (lf 135804450734150) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023611969) (lf 1071938082557181972) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764852231) (lf 3260709) (lf 990879885126402080) (lf 4764852231)) (node (lf 123705863938201) (lf 131956429316192) (lf 123705863938201) (lf 123705863938201)) (node (lf 565315) (lf 9297996775047603634216) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 1071931485487398920) (lf 1941613) (lf 1941613))) (node (node (lf 792721505079378060) (lf 3318163) (lf 1062970465587003460) (lf 792721505079378060)) (node (lf 15772000419) (lf 131953878761530) (lf 15772000419) (lf 15772000419)) (node (lf 1744981) (lf 9150620990736868098106) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 990868890010025996) (lf 2007267) (lf 2007267))) (node (node (lf 10330428900450345598996) (lf 123158389719136) (lf 130856782774366) (lf 10330428900450345598996)) (node (lf 8855301943827497320616) (lf 8264852999531353325596) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103053717661) (lf 135799618797588) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846119099) (lf 999877188910628878) (lf 16846119099) (lf 16846119099))) (node (node (lf 720662262378037388) (lf 107215270019136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819325083) (lf 8412724189696705167388) (lf 12819325083) (lf 12819325083)) (node (lf 7315693637) (lf 120958292295760) (lf 7315693637) (lf 7315693637)) (node (lf 141304358772929) (lf 8560289130689348747284) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 756683911430455428) (lf 3473719) (lf 11811717168) (lf 756683911430455428)) (node (lf 1368227) (lf 1135043458626453624) (lf 1368227) (lf 1368227)) (node (lf 5436383241) (lf 1116994973712973882) (lf 5436383241) (lf 5436383241)) (node (lf 9298226494919463764140) (lf 129751499767816) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29139004497941) (lf 3195245) (lf 14898937926) (lf 29139004497941)) (node (lf 61027123601455) (lf 131956697333860) (lf 61027123601455) (lf 61027123601455)) (node (lf 1098999269653364884) (lf 1117024664285020260) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566549) (lf 1044912086343876620) (lf 8389566549) (lf 8389566549))) (node (node (lf 828750302635262088) (lf 963877532842246168) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 434197) (lf 837764099160358940) (lf 434197) (lf 434197)) (node (lf 105785658228184424664186958) (lf 98417028759584) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719069) (lf 130851414065166) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 52231030431759) (lf 1035935128356700206) (lf 52231030431759) (lf 52231030431759)) (node (lf 1423205656265441308) (lf 9372062967922403770396) (lf 1423205656265441308) (lf 1423205656265441308)) (node (lf 131407277777063) (lf 140746079264848) (lf 131407277777063) (lf 131407277777063)) (node (lf 9482761497348356702400) (lf 84667764604954) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 122056126218266) (lf 1335429)) (node (lf 8191075032088930599054) (lf 131954483085370) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325179) (lf 1080962877219045406) (lf 17114325179) (lf 17114325179)) (node (lf 136905372803303) (lf 8190993954647226564616) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918828892453732493) (lf 3227975) (lf 129754184122416) (lf 918828892453732493)) (node (lf 11745419399) (lf 837756401773658142) (lf 11745419399) (lf 11745419399)) (node (lf 1925339) (lf 1144050656337707128) (lf 1925339) (lf 1925339)) (node (lf 9372026984762366017742) (lf 666609715228344332) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7822122132367603810436) (lf 3473785) (lf 14764703824) (lf 7822122132367603810436)) (node (lf 131404458745999) (lf 1144008873553674264) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967087323) (lf 76970377764876) (lf 14967087323) (lf 14967087323)) (node (lf 2023639) (lf 693632413309550606) (lf 2023639) (lf 2023639))) (node (node (lf 2214830107) (lf 878294296917508126) (lf 2214830107) (lf 2214830107)) (node (lf 1368215) (lf 8412526031313100505116) (lf 1368215) (lf 1368215)) (node (lf 53332689952801) (lf 127551335628868) (lf 53332689952801) (lf 53332689952801)) (node (lf 140203773386943) (lf 81368558632980) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 172037) (lf 3359007) (lf 990879885126303776) (lf 172037)) (node (lf 10625756967207516209176) (lf 1035944475614822484) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197744801) (lf 1026915284315570216) (lf 141300197744801) (lf 141300197744801)) (node (lf 8255283307) (lf 792708305771692040) (lf 8255283307) (lf 8255283307))) (node (node (lf 927837191354310790) (lf 3408215) (lf 127550328799300) (lf 927837191354310790)) (node (lf 128105521225897) (lf 105564660170816) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449731087) (lf 1080969475765305396) (lf 7449731087) (lf 7449731087)) (node (lf 9445818464107210014896) (lf 720652910891106316) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671546515) (lf 125357412614155) (lf 1071984262045827152) (lf 10671546515)) (node (lf 132503030849681) (lf 8265105198911463276568) (lf 132503030849681) (lf 132503030849681)) (node (lf 12839492374438441861204) (lf 78070694699022) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615707) (lf 8707655914397899292686) (lf 8389615707) (lf 8389615707))) (node (node (lf 6241361941) (lf 878307491728326696) (lf 6241361941) (lf 6241361941)) (node (lf 12416622745) (lf 7822284264148849655836) (lf 12416622745) (lf 12416622745)) (node (lf 1859683) (lf 129754385449030) (lf 1859683) (lf 1859683)) (node (lf 70926620958785) (lf 999880487445594132) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 10134560903) (lf 3457321) (lf 1071944679627030560) (lf 10134560903)) (node (lf 106113677861009) (lf 1035953271707844708) (lf 106113677861009) (lf 106113677861009)) (node (lf 6778691653) (lf 1080990365681238056) (lf 6778691653) (lf 6778691653)) (node (lf 200119438647402) (lf 999873890375745544) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 1543675923) (lf 3490145) (lf 1071978764487606340) (lf 1543675923)) (node (lf 128655344124076) (lf 1008911879311720512) (lf 128655344124076) (lf 128655344124076)) (node (lf 51132995510293) (lf 9298122889031309770816) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023651) (lf 1071933684510654476) (lf 2023651) (lf 2023651))) (node (node (lf 88520954929301) (lf 16107724944) (lf 130857722298476) (lf 88520954929301)) (node (lf 434227) (lf 9297870667660967264284) (lf 434227) (lf 434227)) (node (lf 9298167940976811278492) (lf 1044933529773604884) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8389615725) (lf 1152999578522927118) (lf 8389615725) (lf 8389615725))) (node (node (lf 1302559) (lf 125357413204068) (lf 1302559) (lf 1302559)) (node (lf 4362559541) (lf 9371954881531346681884) (lf 4362559541) (lf 4362559541)) (node (lf 1099008067021611234) (lf 122057803939920) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304224686305) (lf 720660608143589402) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 106507) (lf 3391803) (lf 1071953475719954480) (lf 106507)) (node (lf 6778429481) (lf 94568201715736) (lf 6778429481) (lf 6778429481)) (node (lf 1477237857751449608) (lf 1135012670757371968) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 61030076833839) (lf 8781641045777941495816) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 83417800140907063963435012) (lf 3342701) (lf 17180917830) (lf 83417800140907063963435012)) (node (lf 11142328850567594819598) (lf 138554572406908) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248672278) (lf 806222407751811080) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114389) (lf 120955675049996) (lf 16712114389) (lf 16712114389))) (node (node (lf 85232590831888008332066826) (lf 1135014318682636312) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098979476296319124) (lf 1008900885000749084) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123710025162911) (lf 1112511164489383968) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153060609606975724) (lf 6493947549655459119124) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 86441664369572614550765582) (lf 1144021519413788718) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362592315) (lf 8412471989217083588638) (lf 4362592315) (lf 4362592315)) (node (lf 1108016365787996326) (lf 16577708126) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3514795) (lf 84667764621338) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 1062934181703106586) (lf 155653)) (node (lf 88521357582479) (lf 1026927929504596020) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341791) (lf 954857689606422558) (lf 4228341791) (lf 4228341791)) (node (lf 57731273498665) (lf 1044957171353976926) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 147335430619140) (lf 3326269) (lf 1044931877553094704) (lf 147335430619140)) (node (lf 1315106070263562244) (lf 810733704497758236) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 876635) (lf 1144031964640034902) (lf 876635) (lf 876635)) (node (lf 13503516619794991923246) (lf 9445777875628221857800) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 86321931657363) (lf 3342703) (lf 1153042459476590662) (lf 86321931657363)) (node (lf 97318524477583) (lf 6862891440528599253016) (lf 97318524477583) (lf 97318524477583)) (node (lf 135254360342678) (lf 98415418146824) (lf 135254360342678) (lf 135254360342678)) (node (lf 16443547861) (lf 140746884644876) (lf 16443547861) (lf 16443547861))) (node (node (lf 120407194837147) (lf 878304192388087836) (lf 120407194837147) (lf 120407194837147)) (node (lf 93696104730989123072213014) (lf 1135001674567352348) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9371954918371161194702) (lf 16576462916) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2089087) (lf 720657308803399700) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3227927) (lf 8191345245313766752282) (lf 1335443)) (node (lf 1318945) (lf 963877535526600768) (lf 1318945) (lf 1318945)) (node (lf 4362592305) (lf 1080966175753977886) (lf 4362592305) (lf 4362592305)) (node (lf 136904835899561) (lf 666607517010395144) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9961593097067773902854) (lf 3260747) (lf 5369282628) (lf 9961593097067773902854)) (node (lf 3288670247) (lf 1026907586123563038) (lf 3288670247) (lf 3288670247)) (node (lf 129757137707148) (lf 1080969475362652206) (lf 129757137707148) (lf 129757137707148)) (node (lf 9372022478413690945710) (lf 8191020978444014092300) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1677910035) (lf 3391869) (lf 17180917840) (lf 1677910035)) (node (lf 1369129474381430824) (lf 8412526029114077249560) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16846151899) (lf 98415686582284) (lf 16846151899) (lf 16846151899)) (node (lf 13872496543863466164280) (lf 720654010402734094) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1946378253) (lf 954870333990141982) (lf 1946378253) (lf 1946378253)) (node (lf 3825639465) (lf 9371756723147742019612) (lf 3825639465) (lf 3825639465)) (node (lf 70925010214945) (lf 7986610246) (lf 70925010214945) (lf 70925010214945)) (node (lf 9408965512754617893054) (lf 1044916484390289428) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000375941) (lf 3244321) (lf 990879885126320160) (lf 10000375941)) (node (lf 106113677910169) (lf 1008923977362178134) (lf 106113677910169) (lf 106113677910169)) (node (lf 869299194036617376) (lf 7084360464600666636328) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16846266603) (lf 8781442887394336833544) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316511015049) (lf 3178845) (lf 14898937924) (lf 97316511015049)) (node (lf 1044931881915957384) (lf 138550009004156) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6510223439) (lf 1144046258828066868) (lf 6510223439) (lf 6510223439)) (node (lf 958563) (lf 792710505600253964) (lf 958563) (lf 958563))) (node (node (lf 7895918115861830975622) (lf 13087637648) (lf 122060555403356) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 6198817663272125448220) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510733455517) (lf 16577052686) (lf 121510733455517) (lf 121510733455517)) (node (lf 17114833147) (lf 990869989521653774) (lf 17114833147) (lf 17114833147))) (node (node (lf 86322065875085) (lf 1035935127954047016) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416524441) (lf 8412670146501176623132) (lf 12416524441) (lf 12416524441)) (node (lf 8634112179769926238370) (lf 140746079264838) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304359002337) (lf 120956211920916) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1122313) (lf 3244337) (lf 8560280130087163756576) (lf 1122313)) (node (lf 8264866511433774596240) (lf 131956831969382) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5436399685) (lf 864790096044884020) (lf 5436399685) (lf 5436399685)) (node (lf 139104396091565) (lf 990866690986868744) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 82814444134824463330082835) (lf 3457381) (lf 120952453726278) (lf 82814444134824463330082835)) (node (lf 15906218125) (lf 1135023663994601556) (lf 15906218125) (lf 15906218125)) (node (lf 12544308434414017740820) (lf 1135039060378615872) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9224480056518695862450) (lf 1044912086343794700) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101715094446217) (lf 878288798956634136) (lf 101715094446217) (lf 101715094446217)) (node (lf 1532083) (lf 8412471988117571960860) (lf 1532083) (lf 1532083)) (node (lf 53332690034719) (lf 135800021450778) (lf 53332690034719) (lf 53332690034719)) (node (lf 8389566573) (lf 1062927584633421838) (lf 8389566573) (lf 8389566573))) (node (node (lf 52229017165847) (lf 138551552737404) (lf 52229017165847) (lf 52229017165847)) (node (lf 8389091357) (lf 9371972895929856196636) (lf 8389091357) (lf 8389091357)) (node (lf 134156258181349) (lf 129754385449040) (lf 134156258181349) (lf 134156258181349)) (node (lf 141303956119745) (lf 792718201376342042) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 286727) (lf 3293453) (lf 990876586591518746) (lf 286727)) (node (lf 87421577519247) (lf 1135014320561684532) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 131952939352094) (lf 8523341855) (lf 8523341855)) (node (lf 8121032805) (lf 630578719991365640) (lf 8121032805) (lf 8121032805))) (node (node (lf 95117487743109) (lf 3178821) (lf 990888681219424304) (lf 95117487743109)) (node (lf 6912598055) (lf 1008892088102420508) (lf 6912598055) (lf 6912598055)) (node (lf 1794253) (lf 131956697563236) (lf 1794253) (lf 1794253)) (node (lf 140203907735787) (lf 639588118269378572) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516339658901) (lf 3506547) (lf 1153043558988234822) (lf 99516339658901)) (node (lf 131403519221903) (lf 1080949682676662296) (lf 131403519221903) (lf 131403519221903)) (node (lf 6376104027) (lf 1112516660436992008) (lf 6376104027) (lf 6376104027)) (node (lf 991351) (lf 6493920524759159963662) (lf 991351) (lf 991351))) (node (node (lf 981871590655615122) (lf 1008913529384468508) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515671) (lf 7822203199355556839452) (lf 1515671) (lf 1515671)) (node (lf 9371954918370892693662) (lf 16576544836) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711701987074490430) (lf 8707583860102396117012) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1089541) (lf 3490073) (lf 792721499911225376) (lf 1089541)) (node (lf 53328528793625) (lf 131954483134528) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362477601) (lf 1080989265498505246) (lf 4362477601) (lf 4362477601)) (node (lf 1080992019110461608) (lf 693629114103578632) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 96217938927759) (lf 3211601) (lf 127550328717380) (lf 96217938927759)) (node (lf 7046832169) (lf 1144001176435408926) (lf 7046832169) (lf 7046832169)) (node (lf 7449747535) (lf 1144046258425413678) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363561) (lf 693631312992616460) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080563207) (lf 3408255) (lf 1071977664975962192) (lf 2080563207)) (node (lf 106114751783085) (lf 8264979098121896673304) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810525) (lf 16577036300) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284712) (lf 792711604306575374) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2214830101) (lf 1035935127282958366) (lf 2214830101) (lf 2214830101)) (node (lf 4362543129) (lf 8264979100320919928860) (lf 4362543129) (lf 4362543129)) (node (lf 123710025212065) (lf 974918) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023841345) (lf 999880487445512212) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 1071944679626948640) (lf 4764803079)) (node (lf 123708011454623) (lf 1144031966183538774) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933327044768) (lf 8412553059507934543912) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1958123) (lf 999873890375729160) (lf 1958123) (lf 1958123))) (node (node (lf 97317584773261) (lf 3293533) (lf 17180917828) (lf 97317584773261)) (node (lf 12550791341) (lf 1144013271063314484) (lf 12550791341) (lf 12550791341)) (node (lf 6107603027) (lf 8486529196882861523002) (lf 6107603027) (lf 6107603027)) (node (lf 111830139851395718072385586) (lf 76970512121868) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 31338296188949) (lf 107215269789760) (lf 140752253354076) (lf 31338296188949)) (node (lf 132503030800529) (lf 7084261378811794538524) (lf 132503030800529) (lf 132503030800529)) (node (lf 123709890863261) (lf 1112485874916261908) (lf 123709890863261) (lf 123709890863261)) (node (lf 17114816747) (lf 78070694854670) (lf 17114816747) (lf 17114816747))) (node (node (lf 121506840682645) (lf 1144021519011135528) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228341787) (lf 9371900838335818137628) (lf 4228341787) (lf 4228341787)) (node (lf 7315726437) (lf 974928) (lf 7315726437) (lf 7315726437)) (node (lf 141304358969537) (lf 130851816718356) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 92919001391241) (lf 3359031) (lf 9445777888822361391136) (lf 92919001391241)) (node (lf 8265006124671490523280) (lf 136355549569144) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 5436399625) (lf 1144013272942362676) (lf 5436399625) (lf 5436399625)) (node (lf 9298240007368016167084) (lf 1152996279988125704) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10403111059) (lf 3457383) (lf 130849266335814) (lf 10403111059)) (node (lf 26941189316623) (lf 131956428898400) (lf 26941189316623) (lf 26941189316623)) (node (lf 134155184283858) (lf 1144046261780856928) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131093) (lf 9395896332) (lf 8121131093) (lf 8121131093))) (node (node (lf 828750302635278484) (lf 878304192119652376) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 466997) (lf 9297915703657241051164) (lf 466997) (lf 466997)) (node (lf 69825364451415) (lf 1112516661644951578) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304224768221) (lf 122055320911886) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 52228882915351) (lf 954870335063883822) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389042205) (lf 1135039057962696732) (lf 8389042205) (lf 8389042205)) (node (lf 108203214755541699262988326) (lf 130853897093200) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 9482770506747171569856) (lf 8707655920994969059354) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 1071941381092147226) (lf 77978150488493595035746308)) (node (lf 122606218043535) (lf 963877535123947578) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114341567) (lf 6862999530218191224862) (lf 17114341567) (lf 17114341567)) (node (lf 132506789404901) (lf 639585918440816648) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 774704907479523460) (lf 3293509) (lf 1071953475720052784) (lf 774704907479523460)) (node (lf 15503532199) (lf 1134992877669023772) (lf 15503532199) (lf 15503532199)) (node (lf 1925327) (lf 138554572636284) (lf 1925327) (lf 1925327)) (node (lf 140203907735759) (lf 5682263784414951669772) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117110136316053) (lf 3408249) (lf 1071986461069115462) (lf 117110136316053)) (node (lf 16040583343) (lf 6641584554839210524696) (lf 16040583343) (lf 16040583343)) (node (lf 6107586587) (lf 666609718650896396) (lf 6107586587) (lf 6107586587)) (node (lf 2040055) (lf 8559955861018387841038) (lf 2040055) (lf 2040055))) (node (node (lf 1286173) (lf 1116999920441557020) (lf 1286173) (lf 1286173)) (node (lf 1564839) (lf 6862999529118679597084) (lf 1564839) (lf 1564839)) (node (lf 70925010329693) (lf 2023492) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358887615) (lf 8191147083631627206676) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1409392645) (lf 3244315) (lf 87965628399648) (lf 1409392645)) (node (lf 10625756950164884652056) (lf 963886881576763476) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 96718788228421268019740704) (lf 1135039058096914462) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925227) (lf 8707556831907562078216) (lf 1925227) (lf 1925227))) (node (node (lf 927828394321764486) (lf 3391829) (lf 655428) (lf 927828394321764486)) (node (lf 128104984289447) (lf 1116985076229275688) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302181903) (lf 9150422829054728552500) (lf 5302181903) (lf 5302181903)) (node (lf 132507057856689) (lf 8191048000041778364428) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671562903) (lf 3211649) (lf 1071978764487606352) (lf 10671562903)) (node (lf 132503030849705) (lf 9297996766251510611992) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332555767837) (lf 1112485874513608718) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410315186360) (lf 8117360104038119899150) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6241394717) (lf 107213927809064) (lf 6241394717) (lf 6241394717)) (node (lf 8120639513) (lf 9150422815860589019164) (lf 8120639513) (lf 8120639513)) (node (lf 123709958095008) (lf 122052099489843) (lf 123709958095008) (lf 123709958095008)) (node (lf 70926889590881) (lf 1153002877057810452) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4764917767) (lf 3309861) (lf 999887084515360800) (lf 4764917767)) (node (lf 106113677893777) (lf 1117015865977405536) (lf 106113677893777) (lf 106113677893777)) (node (lf 581699) (lf 8486529186987256873000) (lf 581699) (lf 581699)) (node (lf 68726792478821) (lf 74772159971336) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 792721505079378056) (lf 3342687) (lf 1071977664975962180) (lf 792721505079378056)) (node (lf 15772115117) (lf 1116994971833925690) (lf 15772115117) (lf 15772115117)) (node (lf 51132995625029) (lf 9298194943326812946490) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007251) (lf 999876089398984716) (lf 2007251) (lf 2007251))) (node (node (lf 10330428896601853558792) (lf 125357412974692) (lf 140752387571806) (lf 10330428896601853558792)) (node (lf 8855234388183685070992) (lf 8412426952121298173980) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9298167940976811344076) (lf 12013699092) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9372081034554964132026) (lf 1044913185855422478) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 990879889489084564) (lf 116561320181844) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16845889723) (lf 1080987066340999196) (lf 16845889723) (lf 16845889723)) (node (lf 107598678076773038304280644) (lf 120954265763920) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304224751857) (lf 8707908119275567382548) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 756688309476966532) (lf 3506487) (lf 990888681219326000) (lf 756688309476966532)) (node (lf 1859747) (lf 1144050657881211000) (lf 1859747) (lf 1859747)) (node (lf 7046995977) (lf 1008911881190768704) (lf 7046995977) (lf 7046995977)) (node (lf 9298240007367613317292) (lf 130851011411976) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46731190542357) (lf 3244397) (lf 15570108486) (lf 46731190542357)) (node (lf 61026184060943) (lf 1117019161089736806) (lf 61026184060943) (lf 61026184060943)) (node (lf 134155184283796) (lf 1135039062794535012) (lf 134155184283796) (lf 134155184283796)) (node (lf 7852564565) (lf 1062926485121794060) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269787) (lf 1008913529116033048) (lf 1269787) (lf 1269787)) (node (lf 958517) (lf 864785696924631068) (lf 958517) (lf 958517)) (node (lf 105784551419033653416149022) (lf 87968916832288) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224653533) (lf 140747018862606) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86440483642843358226989070) (lf 131954482987054) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1423205655862738972) (lf 9372080982320913285148) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 1108016365787996386) (lf 14765416540) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3162371) (lf 10335322138) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3391763) (lf 127553684439066) (lf 1597573)) (node (lf 8191210140627843104918) (lf 1116999922454822970) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 9150395795362336374814) (lf 12819226783) (lf 12819226783)) (node (lf 132506789404841) (lf 8559928836122088685576) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918828892453707908) (lf 3375433) (lf 140749300564016) (lf 918828892453707908)) (node (lf 15503581351) (lf 864777999537930270) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173398220994) (lf 1144052855360962684) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9372026984762366017710) (lf 666609715362562060) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7822230220957885309074) (lf 3506553) (lf 14898937936) (lf 7822230220957885309074)) (node (lf 8781505959783715618958) (lf 6862972505321892069400) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832853203) (lf 98415686483980) (lf 14832853203) (lf 14832853203)) (node (lf 2039929) (lf 84671925010446) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521691) (lf 94568603738142) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023575) (lf 8486313007608072929308) (lf 2023575) (lf 2023575)) (node (lf 70925010329633) (lf 135805256138820) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445881521099734106334) (lf 81369229721620) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 999887084515262496) (lf 4630683653)) (node (lf 88521357631641) (lf 131955624009812) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115288670369) (lf 1035922483570327592) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449960547) (lf 792708305905909768) (lf 7449960547) (lf 7449960547))) (node (node (lf 79724190736521) (lf 3490135) (lf 129749620490308) (lf 79724190736521)) (node (lf 128104984289417) (lf 125355869470820) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040845519) (lf 9298113875234985246772) (lf 16040845519) (lf 16040845519)) (node (lf 1085498367919587504) (lf 720652911562194956) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14429642899) (lf 107212585435160) (lf 1153049056546455632) (lf 14429642899)) (node (lf 106114751766697) (lf 8412679151501408124952) (lf 106114751766697) (lf 106114751766697)) (node (lf 12839366271999406669852) (lf 98415820800014) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389615675) (lf 8781442890692871716878) (lf 8389615675) (lf 8389615675))) (node (node (lf 6241361933) (lf 954870334661230632) (lf 6241361933) (lf 6241361933)) (node (lf 16711622837) (lf 7896071240443822080028) (lf 16711622837) (lf 16711622837)) (node (lf 6913040483) (lf 135805524607046) (lf 6913040483) (lf 6913040483)) (node (lf 14167680482238421467232) (lf 1044916484390387732) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 11208302727) (lf 3522857) (lf 1153009474127659040) (lf 11208302727)) (node (lf 123705863905425) (lf 131956697751652) (lf 123705863905425) (lf 123705863905425)) (node (lf 11953940565910645915652) (lf 9150620980841263448104) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639378441399517284) (lf 1062924286098456584) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1812111379) (lf 3514795) (lf 1071984262045827140) (lf 1812111379)) (node (lf 128655344107682) (lf 131954281414720) (lf 128655344107682) (lf 128655344107682)) (node (lf 64327135043605) (lf 1080987068756918336) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023635) (lf 76971183226892) (lf 2023635) (lf 2023635))) (node (node (lf 84122774184073) (lf 136352529252472) (lf 140753327095916) (lf 84122774184073)) (node (lf 483379) (lf 9371657643955939688476) (lf 483379) (lf 483379)) (node (lf 9298154428528259072156) (lf 1062947928283119636) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8389615709) (lf 9530114062) (lf 8389615709) (lf 8389615709))) (node (node (lf 18144022454295) (lf 126456924831846) (lf 18144022454295) (lf 18144022454295)) (node (lf 4362559517) (lf 8486529180390187106332) (lf 4362559517) (lf 4362559517)) (node (lf 1099008067021611234) (lf 122053777408080) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304224686273) (lf 87971265249306) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 122891) (lf 3440955) (lf 96762392526896) (lf 122891)) (node (lf 1315079681179140100) (lf 131951597060120) (lf 1315079681179140100) (lf 1315079681179140100)) (node (lf 745551) (lf 1144019870012129344) (lf 745551) (lf 745551)) (node (lf 69826438291535) (lf 9445723832432693313544) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 83418980732527781374738436) (lf 3162479) (lf 999920069864292422) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 139654084034686) (lf 11879702695) (lf 11879702695)) (node (lf 12618104419007622332438) (lf 806225706286743560) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114357) (lf 122055186694156) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590957989897477251082) (lf 1144021517937393688) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1098979476296319124) (lf 1026915283510263836) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 140202833862815) (lf 12013928496) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153060609606975708) (lf 693635711039127572) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 88521357615255) (lf 878304193998700596) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592303) (lf 8486258965512056012830) (lf 4362592303) (lf 4362592303)) (node (lf 1108016365720846502) (lf 16577790056) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3547567) (lf 10335338522) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 1071941381092065306) (lf 286725)) (node (lf 122606352326807) (lf 1035935128759353396) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341883) (lf 963864888861179934) (lf 8523341883) (lf 8523341883)) (node (lf 8121032807) (lf 1062971569863491678) (lf 8121032807) (lf 8121032807))) (node (node (lf 147336437276682) (lf 3350935) (lf 1062946276331012144) (lf 147336437276682)) (node (lf 1368103) (lf 837755302262030364) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063621130) (lf 131956429127776) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13503584176538449985582) (lf 6493893502061884063756) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 99516071190675) (lf 3482023) (lf 1044957166320730182) (lf 99516071190675)) (node (lf 131403519221927) (lf 7084252369413516525592) (lf 131403519221927) (lf 131403519221927)) (node (lf 135254830145686) (lf 74774777298952) (lf 135254830145686) (lf 135254830145686)) (node (lf 16443547829) (lf 8191345237617185357836) (lf 16443547829) (lf 16443547829))) (node (node (lf 102815008776339) (lf 878307490923020316) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515699) (lf 1144008873822109724) (lf 1515699) (lf 1515699)) (node (lf 8265145767599913156766) (lf 5369266227) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023726687) (lf 720657308937617428) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597587) (lf 3375385) (lf 8560280126788628873242) (lf 1597587)) (node (lf 18144022470681) (lf 1008913531800387648) (lf 18144022470681) (lf 18144022470681)) (node (lf 70922862583857) (lf 9297996769550045495326) (lf 70922862583857) (lf 70922862583857)) (node (lf 136905372803241) (lf 81372987424776) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9961593105863866925062) (lf 3293515) (lf 573508) (lf 9961593105863866925062)) (node (lf 26940786663433) (lf 131951999713310) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 8486529190285791756334) (lf 1695823) (lf 1695823)) (node (lf 132507192107241) (lf 8559955859918876213260) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080579607) (lf 3416479) (lf 999920069864292432) (lf 2080579607)) (node (lf 167129056133160) (lf 8486313005409049673752) (lf 167129056133160) (lf 167129056133160)) (node (lf 14967070875) (lf 76973800554508) (lf 14967070875) (lf 14967070875)) (node (lf 13872528070710259417144) (lf 720654011073822734) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 51129237069837) (lf 963877533244899358) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639449) (lf 7084387479601361141788) (lf 3825639449) (lf 3825639449)) (node (lf 12987084341976450695200) (lf 16576544838) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105473) (lf 81369229738004) (lf 2105473) (lf 2105473)))) (node (node (node (lf 81373256810629) (lf 3277089) (lf 999887084515278880) (lf 81373256810629)) (node (lf 123705863954585) (lf 1026938375871692886) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027620231119024) (lf 8486313014205142695976) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1941739) (lf 74771488866312) (lf 1941739) (lf 1941739))) (node (node (lf 97317584773263) (lf 3195229) (lf 15570108484) (lf 97317584773263)) (node (lf 8560118009301034123400) (lf 131953073455150) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 184724396580942) (lf 9298276004821570879540) (lf 184724396580942) (lf 184724396580942)) (node (lf 958547) (lf 96766418878476) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 107214061830190) (lf 127558113624156) (lf 1253401)) (node (lf 132503030833297) (lf 774706007795548188) (lf 132503030833297) (lf 132503030833297)) (node (lf 139103053766813) (lf 1044933529370951694) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599019) (lf 999877188910612494) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230805) (lf 131954482937896) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711622825) (lf 1080980469271134236) (lf 16711622825) (lf 16711622825)) (node (lf 1876069) (lf 140754065293382) (lf 1876069) (lf 1876069)) (node (lf 141304359002305) (lf 122055723565076) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2751668233) (lf 3260721) (lf 8707854082677108604960) (lf 2751668233)) (node (lf 8265006124671624773784) (lf 1117019164512288870) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7047012421) (lf 954862088592457780) (lf 7047012421) (lf 7047012421)) (node (lf 132507057627309) (lf 999873890375827464) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 3359079) (lf 122052099571782) (lf 10134659219)) (node (lf 130304007577741) (lf 1008923973939626070) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308438262509764628) (lf 1144046259633373248) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2007157) (lf 1062926485121712140) (lf 2007157) (lf 2007157))) (node (node (lf 101715631349897) (lf 107213927677976) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466531) (lf 8486258964412544385052) (lf 1466531) (lf 1466531)) (node (lf 69825498701911) (lf 12013748250) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389501021) (lf 1071934784022380558) (lf 8389501021) (lf 8389501021))) (node (node (lf 34636831121423) (lf 139651064365182) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362510365) (lf 9150620974244193681436) (lf 4362510365) (lf 4362510365)) (node (lf 1892455) (lf 129750358917200) (lf 1892455) (lf 1892455)) (node (lf 141303419248833) (lf 792718202181648410) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 548871) (lf 3326221) (lf 999883785980477466) (lf 548871)) (node (lf 122606218076311) (lf 1144021519816441908) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575611) (lf 1116987276192055326) (lf 12953575611) (lf 12953575611)) (node (lf 66527500738601) (lf 76974940848136) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 95118293082253) (lf 3195205) (lf 999895880608383024) (lf 95118293082253)) (node (lf 11342766243) (lf 1026906486611935260) (lf 11342766243) (lf 11342766243)) (node (lf 1925325) (lf 1117018063457157220) (lf 1925325) (lf 1925325)) (node (lf 132507192090799) (lf 78074720927756) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108525703317) (lf 3539315) (lf 1062977062656868422) (lf 117108525703317)) (node (lf 11745419407) (lf 9297861658262689251352) (lf 11745419407) (lf 11745419407)) (node (lf 6241869851) (lf 806222408020246540) (lf 6241869851) (lf 6241869851)) (node (lf 1040503) (lf 666610814874189838) (lf 1040503) (lf 1040503))) (node (node (lf 981886983952629915) (lf 1026927927893983260) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2023609) (lf 8412499009715336232988) (lf 2023609) (lf 2023609)) (node (lf 9371950412022486253726) (lf 557107) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358985967) (lf 792714902841458708) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 872488965) (lf 3522841) (lf 792721500716531744) (lf 872488965)) (node (lf 53330676293663) (lf 1116999922857476160) (lf 53330676293663) (lf 53330676293663)) (node (lf 8657575985) (lf 9150611968144450551838) (lf 8657575985) (lf 8657575985)) (node (lf 1117020816129425576) (lf 693629114774667272) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 113810124972175) (lf 3293521) (lf 129749620408388) (lf 113810124972175)) (node (lf 57727649128457) (lf 837761899331797032) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465167) (lf 8264979113515059462196) (lf 5436465167) (lf 5436465167)) (node (lf 132507192074417) (lf 693631313126834188) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5838725143) (lf 3441023) (lf 1153042459476590672) (lf 5838725143)) (node (lf 97318524526737) (lf 8412553050711841521688) (lf 97318524526737) (lf 97318524526737)) (node (lf 68725718605909) (lf 999897532962947084) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445854497302812360888) (lf 792711604440793102) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129505521685) (lf 131954482855966) (lf 51129505521685) (lf 51129505521685)) (node (lf 8120705081) (lf 8412553052910864777244) (lf 8120705081) (lf 8120705081)) (node (lf 141302345490593) (lf 2023494) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023808609) (lf 1044916484390305812) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1543626759) (lf 3195173) (lf 1153009474127577120) (lf 1543626759)) (node (lf 88521223381137) (lf 1026943873429831776) (lf 88521223381137) (lf 88521223381137)) (node (lf 1153027619828400288) (lf 8486340035802906968104) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1925347) (lf 1044909887320522760) (lf 1925347) (lf 1925347))) (node (node (lf 97317584773257) (lf 3342685) (lf 999920069864292420) (lf 97317584773257)) (node (lf 15772016813) (lf 954865385248292922) (lf 15772016813) (lf 15772016813)) (node (lf 14430150867) (lf 1080989267377553466) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 76971183210508) (lf 2023669) (lf 2023669))) (node (node (lf 84626873552489231146975240) (lf 116561319952468) (lf 127558247841886) (lf 84626873552489231146975240)) (node (lf 132504104607889) (lf 7822131141761518780444) (lf 132504104607889) (lf 132504104607889)) (node (lf 139103322218653) (lf 98416223354900) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816731) (lf 9530032142) (lf 17114816731) (lf 17114816731))) (node (node (lf 121506840682637) (lf 107214464712756) (lf 121506840682637) (lf 121506840682637)) (node (lf 8254873627) (lf 8265105201110486532124) (lf 8254873627) (lf 8254873627)) (node (lf 7047258181) (lf 2023504) (lf 7047258181) (lf 7047258181)) (node (lf 141304358904033) (lf 140747421515796) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 6198790635083801870468) (lf 3408183) (lf 96761721421872) (lf 6198790635083801870468)) (node (lf 1335331) (lf 138554572824700) (lf 1335331) (lf 1335331)) (node (lf 7047012361) (lf 864793394579767354) (lf 7047012361) (lf 7047012361)) (node (lf 8855504637150434525356) (lf 122054918258696) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161240211) (lf 3539303) (lf 140746078945350) (lf 14161240211)) (node (lf 61026184060967) (lf 1135030261064368224) (lf 61026184060967) (lf 61026184060967)) (node (lf 120960574963860) (lf 1080990369707769956) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121131061) (lf 990868890010124300) (lf 8121131061) (lf 8121131061))) (node (node (lf 828746454143238280) (lf 878307490654584856) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825639445) (lf 9371702679952213475356) (lf 3825639445) (lf 3825639445)) (node (lf 69825364451359) (lf 1062947928685772826) (lf 69825364451359) (lf 69825364451359)) (node (lf 139105067180253) (lf 127552879132686) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 52228882915343) (lf 1008913530592428078) (lf 52228882915343) (lf 52228882915343)) (node (lf 1423172670513905692) (lf 1144046257217454108) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 108203214782563847118569510) (lf 130849870561360) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 9482770506746634698944) (lf 8781442897289941483546) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1106053) (lf 3260687) (lf 1153006175592775706) (lf 1106053)) (node (lf 122608365592719) (lf 1008913531397734458) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325103) (lf 8412526032412612132894) (lf 12819325103) (lf 12819325103)) (node (lf 136904835916005) (lf 639585919246123016) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 918820095555379332) (lf 3342661) (lf 122057602613296) (lf 918820095555379332)) (node (lf 11745419427) (lf 1144000076923781148) (lf 11745419427) (lf 11745419427)) (node (lf 1794243) (lf 139654084264062) (lf 1794243) (lf 1794243)) (node (lf 140203907735727) (lf 5903624713299868942348) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136348821) (lf 3424633) (lf 1153051255569743942) (lf 117110136348821)) (node (lf 16040452239) (lf 6862945483724127797272) (lf 16040452239) (lf 16040452239)) (node (lf 8255135771) (lf 806229005090111500) (lf 8255135771) (lf 8255135771)) (node (lf 2089207) (lf 6493947546356924235790) (lf 2089207) (lf 2089207))) (node (node (lf 18143888236565) (lf 1135014318951071772) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564823) (lf 7084360458003596869660) (lf 1564823) (lf 1564823)) (node (lf 53332690051105) (lf 135804584968260) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358756543) (lf 8560081965106489327636) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 106501) (lf 3277083) (lf 87966299488288) (lf 106501)) (node (lf 10625756967207516225564) (lf 1008922877850550356) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691323553) (lf 810742502201393192) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449976939) (lf 720650711867850760) (lf 7449976939) (lf 7449976939))) (node (node (lf 927837190414786694) (lf 3490133) (lf 120952453726276) (lf 927837190414786694)) (node (lf 128104447402121) (lf 98967590404148) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449862223) (lf 9297996781644673400884) (lf 7449862223) (lf 7449862223)) (node (lf 141303419347121) (lf 8559982881516640485388) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268893319) (lf 3309953) (lf 1153043558988234832) (lf 10268893319)) (node (lf 106114751783057) (lf 7822284261949826400280) (lf 106114751783057) (lf 106114751783057)) (node (lf 68725987057693) (lf 98415820701710) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 8191147080333092323342) (lf 2056315) (lf 2056315))) (node (node (lf 1946329101) (lf 878300894658461736) (lf 1946329101) (lf 1946329101)) (node (lf 12953526453) (lf 9297996768450533867548) (lf 12953526453) (lf 12953526453)) (node (lf 140752589668512) (lf 122057803939910) (lf 140752589668512) (lf 140752589668512)) (node (lf 70926889590849) (lf 9932767252) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4765048839) (lf 3326245) (lf 1044923081460154400) (lf 4765048839)) (node (lf 123705863938193) (lf 1135030264486920288) (lf 123705863938193) (lf 123705863938193)) (node (lf 1728707) (lf 1080989266169593896) (lf 1728707) (lf 1728707)) (node (lf 1639378441399517284) (lf 9127378952) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 792721505079361672) (lf 3375457) (lf 1153042459476590660) (lf 792721505079361672)) (node (lf 102266259734690) (lf 1135009370343440442) (lf 102266259734690) (lf 102266259734690)) (node (lf 46734814781461) (lf 9298276008120105762874) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007219) (lf 1044912086343778316) (lf 2007219) (lf 2007219))) (node (node (lf 10330428900450345598984) (lf 126456924602470) (lf 129757942218856) (lf 10330428900450345598984)) (node (lf 8855301943827497320592) (lf 1080950782456741916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8265136760400524181660) (lf 16577101844) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2072701) (lf 1062927584633339918) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489084556) (lf 117660831809622) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16845856923) (lf 9150593952646429409308) (lf 16845856923) (lf 16845856923)) (node (lf 130307766132963) (lf 135804450734160) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304224751841) (lf 720660607338283034) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 756688309946753158) (lf 3522871) (lf 999895880608284720) (lf 756688309946753158)) (node (lf 3557105699) (lf 1144052856904466556) (lf 3557105699) (lf 3557105699)) (node (lf 7047094281) (lf 131954281644096) (lf 7047094281) (lf 7047094281)) (node (lf 1957999) (lf 8191345235418162102280) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 3260781) (lf 15838576710) (lf 46732801155093)) (node (lf 61026049777679) (lf 1135033559599251558) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 1117024664419237990) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 1071933684510752780) (lf 16980582645) (lf 16980582645))) (node (node (lf 32437673631771) (lf 1026927927625547800) (lf 32437673631771) (lf 32437673631771)) (node (lf 101167217918100) (lf 954857689472204828) (lf 101167217918100) (lf 101167217918100)) (node (lf 105785658228184424664121374) (lf 135800424103968) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104664527069) (lf 8560280120191559106574) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86441664369572614550798358) (lf 1116999921649516590) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1423205656265392156) (lf 6641584558137745408030) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 9076870068535266394278) (lf 14899634270) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195139) (lf 990876586591420442) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 129752707727386) (lf 1204359)) (node (lf 8191210140627843104910) (lf 1135014320964337722) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325167) (lf 9297969747952281223198) (lf 17114325167) (lf 17114325167)) (node (lf 136904835915945) (lf 6493920521460625080328) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171471) (lf 3457353) (lf 8191345257408394657840) (lf 1171471)) (node (lf 15503515783) (lf 954849992085504030) (lf 15503515783) (lf 15503515783)) (node (lf 15906611405) (lf 8486313017503677579310) (lf 15906611405) (lf 15906611405)) (node (lf 8855513644349823500462) (lf 666609716033650700) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7822230218758660702340) (lf 3539321) (lf 15570108496) (lf 7822230218758660702340)) (node (lf 1450033) (lf 6862999526919656341528) (lf 1450033) (lf 1450033)) (node (lf 16846135515) (lf 76973800456204) (lf 16846135515) (lf 16846135515)) (node (lf 13872528070710259515496) (lf 8559982882616152113166) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 15944730714125) (lf 107213927727134) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361316282518) (lf 1080962877084827676) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010313297) (lf 135805658841156) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445881521099734106302) (lf 9932668948) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 565253) (lf 3490079) (lf 1044923081460056096) (lf 565253)) (node (lf 88521357631633) (lf 1117009268907638868) (lf 88521357631633) (lf 88521357631633)) (node (lf 141300197695665) (lf 6641611585233067819048) (lf 141300197695665) (lf 141300197695665)) (node (lf 8255299691) (lf 792708306576998408) (lf 8255299691) (lf 8255299691))) (node (node (lf 88520417992845) (lf 3539287) (lf 130849266335812) (lf 88520417992845)) (node (lf 128105521160329) (lf 126455381098598) (lf 128105521160329) (lf 128105521160329)) (node (lf 14966972559) (lf 1080987067951611956) (lf 14966972559) (lf 14966972559)) (node (lf 1153054011731837104) (lf 8117288045344570212364) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10671546503) (lf 107212853870620) (lf 1071986461069115472) (lf 10671546503)) (node (lf 97318390276241) (lf 8486529178191163850776) (lf 97318390276241) (lf 97318390276241)) (node (lf 12839492374438441861148) (lf 78073312182286) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8523833435) (lf 78070023749646) (lf 8523833435) (lf 8523833435))) (node (node (lf 88521223397525) (lf 963877533915988008) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526441) (lf 8486367050803601473564) (lf 12953526441) (lf 12953526441)) (node (lf 7181492323) (lf 130853897093190) (lf 7181492323) (lf 7181492323)) (node (lf 14167680482238421270592) (lf 1062930883168305172) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 10134610055) (lf 3440943) (lf 120957017227296) (lf 10134610055)) (node (lf 123708011454617) (lf 1117018065000661092) (lf 123708011454617) (lf 123708011454617)) (node (lf 6912925767) (lf 1117024660258488360) (lf 6912925767) (lf 6912925767)) (node (lf 200119438647396) (lf 1071931485487415304) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 5570207763) (lf 3539297) (lf 1153049056546455620) (lf 5570207763)) (node (lf 128655344124066) (lf 1135012668878323776) (lf 128655344124066) (lf 128655344124066)) (node (lf 12544308438262509879364) (lf 9298194946625347829824) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056419) (lf 9395814412) (lf 2056419) (lf 2056419))) (node (node (lf 88520954929289) (lf 138551552508028) (lf 140753461313646) (lf 88520954929289)) (node (lf 417827) (lf 6420223628153316507676) (lf 417827) (lf 417827)) (node (lf 9298167940976408625308) (lf 98416626024474) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889492573) (lf 990869989521752078) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 18144022454287) (lf 16107536451) (lf 18144022454287) (lf 18144022454287)) (node (lf 8389140539) (lf 1080989265364287516) (lf 8389140539) (lf 8389140539)) (node (lf 129757943210210) (lf 135804584968272) (lf 129757943210210) (lf 129757943210210)) (node (lf 141304224555201) (lf 8117288053041151606810) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 221195) (lf 3195197) (lf 11811733552) (lf 221195)) (node (lf 1315106070263562274) (lf 711654512695427100) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 876623) (lf 131955623821396) (lf 876623) (lf 876623)) (node (lf 69826438291503) (lf 8560289124092278980616) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980840616371656237074) (lf 3211631) (lf 1044956066809086022) (lf 83418980840616371656237074)) (node (lf 12819243183) (lf 1144052853481914492) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248573974) (lf 806229004821676040) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549861) (lf 127552744914956) (lf 16980549861) (lf 16980549861))) (node (node (lf 85232590957988797898440714) (lf 878288799225069596) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 134152566751380) (lf 1035922482765021212) (lf 134152566751380) (lf 134152566751380)) (node (lf 140202699612375) (lf 1112511165563125808) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153060609606910172) (lf 693635711173345300) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 88521357615247) (lf 878307492533633076) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592287) (lf 1080956280149180446) (lf 4362592287) (lf 4362592287)) (node (lf 1908841) (lf 17180917879) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 990876586591436826) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90119) (lf 3244301) (lf 1153006175592693786) (lf 90119)) (node (lf 105014166282383) (lf 131954483036212) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228243487) (lf 1008900885134966814) (lf 4228243487) (lf 4228243487)) (node (lf 66527500754985) (lf 630578719186059272) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1206980094170578948) (lf 3522881) (lf 1071953475719970864) (lf 1206980094170578948)) (node (lf 3154452519) (lf 864776900026302492) (lf 3154452519) (lf 3154452519)) (node (lf 1695949) (lf 1144037462198173792) (lf 1695949) (lf 1695949)) (node (lf 13503584176538181550126) (lf 639588117464072204) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117108257235091) (lf 3359091) (lf 1062971565098647622) (lf 117108257235091)) (node (lf 105015240155279) (lf 7895909108658213191704) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108007568553951382) (lf 12013600776) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443416757) (lf 8560289126291302236172) (lf 16443416757) (lf 16443416757))) (node (node (lf 120409073901723) (lf 954870333855924252) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564857) (lf 6641611578635998052380) (lf 1564857) (lf 1564857)) (node (lf 9371954918371161194654) (lf 12013142084) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 115457138711704186634747966) (lf 720657309608706068) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1597603) (lf 3424537) (lf 8707854079378573721626) (lf 1597603)) (node (lf 53328528793629) (lf 1026927930309902400) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362543153) (lf 1080969474288910366) (lf 4362543153) (lf 4362543153)) (node (lf 1117024664621465828) (lf 6493947543058389352456) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9961593105864873598986) (lf 3342667) (lf 120952453644356) (lf 9961593105864873598986)) (node (lf 3825606697) (lf 1116979578671136798) (lf 3825606697) (lf 3825606697)) (node (lf 5436465223) (lf 1080989266572247086) (lf 5436465223) (lf 5436465223)) (node (lf 141303419363565) (lf 5903651734897633214476) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5838675991) (lf 3359103) (lf 1044956066809086032) (lf 5838675991)) (node (lf 167130062790702) (lf 9297969744653746339864) (lf 167130062790702) (lf 167130062790702)) (node (lf 14698569883) (lf 9395658764) (lf 14698569883) (lf 14698569883)) (node (lf 141303956283625) (lf 87970459942926) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6241361947) (lf 1008913529518686238) (lf 6241361947) (lf 6241361947)) (node (lf 8120639541) (lf 7822257242551085383708) (lf 8120639541) (lf 8120639541)) (node (lf 12987084341976450596896) (lf 573491) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 70927023841401) (lf 9932685332) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1105927) (lf 3293473) (lf 1044923081460072480) (lf 1105927)) (node (lf 106113677910161) (lf 131955758227542) (lf 106113677910161) (lf 106113677910161)) (node (lf 1153027620231119008) (lf 9150395800859894513704) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943843) (lf 74772159954952) (lf 16040943843) (lf 16040943843))) (node (node (lf 88520417976457) (lf 3244381) (lf 15838576708) (lf 88520417976457)) (node (lf 1044936280432255112) (lf 131953476108340) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1728595) (lf 1080969476167958586) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 8191147079233580695564) (lf 811091) (lf 811091))) (node (node (lf 18143619768341) (lf 107214464483380) (lf 129757136912476) (lf 18143619768341)) (node (lf 106114751733905) (lf 6641539521041959993372) (lf 106114751733905) (lf 106114751733905)) (node (lf 139103322218709) (lf 1062947927880466446) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599003) (lf 1044913185855406094) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230797) (lf 1116999921246863400) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622809) (lf 9150539909450900865052) (lf 16711622809) (lf 16711622809)) (node (lf 7315693667) (lf 655411) (lf 7315693667) (lf 7315693667)) (node (lf 141304358969585) (lf 127553281785876) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 9740061028098481635332) (lf 3309873) (lf 8781641058972081029152) (lf 9740061028098481635332)) (node (lf 8265006124671624773776) (lf 1135033563021803622) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4765294601) (lf 1026919682630516788) (lf 4765294601) (lf 4765294601)) (node (lf 139104127590573) (lf 1062924286098538504) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403094675) (lf 3408231) (lf 127550328799302) (lf 10403094675)) (node (lf 129754184654988) (lf 1144031962760986710) (lf 129754184654988) (lf 129754184654988)) (node (lf 121510330785941) (lf 1080989269927690336) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389599349) (lf 1071933684510670860) (lf 8389599349) (lf 8389599349))) (node (node (lf 6789122479188201341064) (lf 878297595049787416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466515) (lf 1080956280014962716) (lf 1466515) (lf 1466515)) (node (lf 53332690001951) (lf 16577151002) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658419804) (lf 1152999578523009038) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 52229017165839) (lf 878300895061114926) (lf 52229017165839) (lf 52229017165839)) (node (lf 8389140533) (lf 9298194926834138529820) (lf 8389140533) (lf 8389140533)) (node (lf 61029942616135) (lf 135805524607056) (lf 61029942616135) (lf 61029942616135)) (node (lf 9482770506747171700960) (lf 96767358402586) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 286739) (lf 3162383) (lf 1044919782925271066) (lf 286739)) (node (lf 105014032031887) (lf 878307492936286266) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575599) (lf 1144008873956327454) (lf 12953575599) (lf 12953575599)) (node (lf 7047258153) (lf 8781280757807751200776) (lf 7047258153) (lf 7047258153))) (node (node (lf 112711552868493) (lf 3227973) (lf 1044931877553176624) (lf 112711552868493)) (node (lf 11745435815) (lf 131951865495580) (lf 11745435815) (lf 11745435815)) (node (lf 1695939) (lf 1117019162968784998) (lf 1695939) (lf 1695939)) (node (lf 140203907735783) (lf 8559928838321111941132) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516071190661) (lf 3252619) (lf 1071984262045827142) (lf 99516071190661)) (node (lf 16040452263) (lf 774706007527112728) (lf 16040452263) (lf 16040452263)) (node (lf 8255168603) (lf 1112467182681440268) (lf 8255168603) (lf 8255168603)) (node (lf 974951) (lf 666610815545278478) (lf 974951) (lf 974951))) (node (node (lf 981886983818403986) (lf 1035935127148740636) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564851) (lf 1080959578549895196) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 1466436) (lf 1843297) (lf 1843297)) (node (lf 141304358985951) (lf 792714903646765076) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1409359877) (lf 3162395) (lf 8117360113933724549152) (lf 1409359877)) (node (lf 53330676293657) (lf 1135014321366990912) (lf 53330676293657) (lf 53330676293657)) (node (lf 8657575969) (lf 9298185920734395400222) (lf 8657575969) (lf 8657575969)) (node (lf 1117024664621465768) (lf 84671522357256) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 113811198828687) (lf 3342673) (lf 130849266253892) (lf 113811198828687)) (node (lf 89464347826477860678582280) (lf 1035920282936459304) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6375989319) (lf 8412553066105004310580) (lf 6375989319) (lf 6375989319)) (node (lf 141303419363505) (lf 693631313797922828) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 84023517438318590189256710) (lf 3539327) (lf 1044957166320730192) (lf 84023517438318590189256710)) (node (lf 106114751783081) (lf 8486340027006813945880) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725718605853) (lf 1112511163147206668) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315284664) (lf 792711605111881742) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214830093) (lf 1135014319085289502) (lf 2214830093) (lf 2214830093)) (node (lf 3825541145) (lf 8486340029205837201436) (lf 3825541145) (lf 3825541145)) (node (lf 141302345474209) (lf 120958292295750) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023808577) (lf 1062930883168223252) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 2617368583) (lf 3227941) (lf 10738073632) (lf 2617368583)) (node (lf 106113677893785) (lf 1035951072684589152) (lf 106113677893785) (lf 106113677893785)) (node (lf 1597507) (lf 9150422822457658785832) (lf 1597507) (lf 1597507)) (node (lf 2056427) (lf 1062924286098440200) (lf 2056427) (lf 2056427))) (node (node (lf 792713258540826760) (lf 3162463) (lf 1044956066809086020) (lf 792713258540826760)) (node (lf 12550774947) (lf 1008908580776837178) (lf 12550774947) (lf 12550774947)) (node (lf 14430134419) (lf 9150611983537613340730) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 9395798028) (lf 2056437) (lf 2056437))) (node (node (lf 10330320810210796666888) (lf 117660831580246) (lf 129757271130206) (lf 10330320810210796666888)) (node (lf 7084346957107568115856) (lf 7895918118056491204636) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 121510330736797) (lf 98416223371284) (lf 121510330736797) (lf 121510330736797)) (node (lf 17114816699) (lf 990869989521670158) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506572181645) (lf 107214867365946) (lf 121506572181645) (lf 121506572181645)) (node (lf 11585104751532957909018) (lf 9371909845535072895004) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852630117) (lf 120952453726259) (lf 7852630117) (lf 7852630117)) (node (lf 141304358904001) (lf 8560280123490093989908) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 684626317392527492) (lf 3424567) (lf 96762392510512) (lf 684626317392527492)) (node (lf 811043) (lf 139654084452478) (lf 811043) (lf 811043)) (node (lf 7047094341) (lf 131953878990906) (lf 7047094341) (lf 7047094341)) (node (lf 9298240007368015970476) (lf 127552476479496) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1220629) (lf 3178861) (lf 14764703814) (lf 1220629)) (node (lf 34637904994319) (lf 1144037460319125600) (lf 34637904994319) (lf 34637904994319)) (node (lf 134154714497172) (lf 9150621013826612281444) (lf 134154714497172) (lf 134154714497172)) (node (lf 8389566565) (lf 999876089399083020) (lf 8389566565) (lf 8389566565))) (node (node (lf 828750302635278472) (lf 954870333587488792) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 7852204085) (lf 810742501396086812) (lf 7852204085) (lf 7852204085)) (node (lf 69825364418591) (lf 87966299349024) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719085) (lf 129751902421006) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 52228882882575) (lf 1026927929101942830) (lf 52228882882575) (lf 52228882882575)) (node (lf 1423205656265441332) (lf 9298275991627431346204) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 131407277777123) (lf 140746078945331) (lf 131407277777123) (lf 131407277777123)) (node (lf 9482770504547611443392) (lf 84667093516314) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 120956614574106) (lf 1204357)) (node (lf 7010483411371519295630) (lf 1026927929907249210) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325087) (lf 8486313008707584557086) (lf 12819325087) (lf 12819325087)) (node (lf 128108608659625) (lf 78074452492296) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 918828891648401540) (lf 3162439) (lf 127555160834096) (lf 918828891648401540)) (node (lf 15503515811) (lf 94568604368926) (lf 15503515811) (lf 15503515811)) (node (lf 1925315) (lf 1135043457082949752) (lf 1925315) (lf 1925315)) (node (lf 140203773452463) (lf 6493920523659648335884) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6641530511650192507012) (lf 3449251) (lf 1153052355081388102) (lf 6641530511650192507012)) (node (lf 131403384938639) (lf 131952939302936) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357961242) (lf 1112485874379390988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023655) (lf 693632412638461966) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236557) (lf 1144021518205829148) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023615) (lf 7896017197248293535772) (lf 2023615) (lf 2023615)) (node (lf 70925010329681) (lf 127550328700979) (lf 70925010329681) (lf 70925010329681)) (node (lf 140204578824415) (lf 8781442893991406600212) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4630618117) (lf 3326235) (lf 10737975328) (lf 4630618117)) (node (lf 10625756967207516225560) (lf 1026937276360065108) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197744817) (lf 1008900885806055464) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315742819) (lf 720650712538939400) (lf 7315742819) (lf 7315742819))) (node (node (lf 927837191354318991) (lf 3359063) (lf 122052099571780) (lf 927837191354318991)) (node (lf 101716705222793) (lf 102266125287482) (lf 101716705222793) (lf 101716705222793)) (node (lf 6375989263) (lf 7822284277342989189172) (lf 6375989263) (lf 6375989263)) (node (lf 141303419314353) (lf 720652910756888588) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14429659287) (lf 123158389325835) (lf 1062977062656868432) (lf 14429659287)) (node (lf 132504104607919) (lf 7896161310237346398232) (lf 132504104607919) (lf 132504104607919)) (node (lf 68725718556701) (lf 135799216062478) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523849851) (lf 8560081961807954444302) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129237020685) (lf 878304193193394216) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416622761) (lf 9371783744745506291740) (lf 12416622761) (lf 12416622761)) (node (lf 140752589652128) (lf 135805256138822) (lf 140752589652128) (lf 140752589652128)) (node (lf 70926889394241) (lf 990873288056635412) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 9597689991) (lf 3375401) (lf 1062937480238071840) (lf 9597689991)) (node (lf 123708011454621) (lf 1144037463741677664) (lf 123708011454621) (lf 123708011454621)) (node (lf 1859779) (lf 9150611973642008690728) (lf 1859779) (lf 1859779)) (node (lf 200118431989860) (lf 990866690986786824) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 1204243) (lf 3440993) (lf 1044957166320730180) (lf 1204243)) (node (lf 128654538801314) (lf 1144016569598197818) (lf 128654538801314) (lf 128654538801314)) (node (lf 64327672045637) (lf 9298113881832055013440) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056439) (lf 1062926485121695756) (lf 2056439) (lf 2056439))) (node (node (lf 10330428900450345582600) (lf 16107307075) (lf 130857453863016) (lf 10330428900450345582600)) (node (lf 8855301943827497287824) (lf 9150296715071022415900) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9298167940976811344028) (lf 999897533499818004) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889607277) (lf 1071934784022298638) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 990879889489035404) (lf 123158389948512) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1126004372998078618) (lf 9298167905236374257692) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134706081112293) (lf 122052099571763) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224751809) (lf 720660607472500762) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 756688309946753156) (lf 3359035) (lf 1044931877553078320) (lf 756688309946753156)) (node (lf 6778429475) (lf 711652313672171544) (lf 6778429475) (lf 6778429475)) (node (lf 1477237857751449668) (lf 1116998272247857216) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 69826438324327) (lf 8707854069482969071624) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46732801187861) (lf 3309933) (lf 15972810822) (lf 46732801187861)) (node (lf 61027123585039) (lf 136355549151352) (lf 61027123585039) (lf 61027123585039)) (node (lf 52232641372183) (lf 1144050660901109880) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114405) (lf 1152998479011381260) (lf 16712114405) (lf 16712114405))) (node (node (lf 85231410240267290920763402) (lf 131954482806808) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 134152768102578) (lf 963864888726962204) (lf 134152768102578) (lf 134152768102578)) (node (lf 140202833862871) (lf 16577200160) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872513900345131228) (lf 8707908115977032499214) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86441664369572614550798350) (lf 1135014320159031342) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564735) (lf 6862945487022662680606) (lf 1564735) (lf 1564735)) (node (lf 1108013067185963174) (lf 14899142750) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3227907) (lf 1044919782925172762) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335431) (lf 3227925) (lf 130852219371546) (lf 1335431)) (node (lf 8191210140627843072142) (lf 1144021520219095098) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 8412553054010376405022) (lf 17114325151) (lf 17114325151)) (node (lf 136905372803301) (lf 666607516205088776) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 25840603750407) (lf 3162443) (lf 8781641067768174051376) (lf 25840603750407)) (node (lf 8486285992611741450374) (lf 963857191340261406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832738445) (lf 8412553062806469427246) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762365821102) (lf 81373255860236) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7822230220957683957892) (lf 3187075) (lf 15838576720) (lf 7822230220957683957892)) (node (lf 35737416622121) (lf 7084360455804573614104) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832853147) (lf 98415686500364) (lf 14832853147) (lf 14832853147)) (node (lf 113643749955258445950943288) (lf 8707556835206096961550) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1946378261) (lf 878300893987373086) (lf 1946378261) (lf 1946378261)) (node (lf 1515577) (lf 9150395794262824747036) (lf 1515577) (lf 1515577)) (node (lf 53332555735073) (lf 5369282611) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445881521099733975230) (lf 990873288056537108) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9463472261) (lf 3178785) (lf 87966299504672) (lf 9463472261)) (node (lf 106113677910173) (lf 1135023667417153620) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197695649) (lf 6862972514117985091624) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040960235) (lf 8117360100739585015816) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015053) (lf 3490139) (lf 140746078945348) (lf 97316511015053)) (node (lf 828759099802173576) (lf 16107536528) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 16040714383) (lf 1080989266974900276) (lf 16040714383) (lf 16040714383)) (node (lf 1153054011731804336) (lf 8560009903114404757516) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14429708439) (lf 107212988088350) (lf 1153051255569743952) (lf 14429708439)) (node (lf 132503030833321) (lf 9298194924635115274264) (lf 132503030833321) (lf 132503030833321)) (node (lf 12839492372788973043740) (lf 135799216144398) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8523833403) (lf 78070694838286) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521223397517) (lf 1008913530189774888) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526425) (lf 1080969474154692636) (lf 12953526425) (lf 12953526425)) (node (lf 15504023779) (lf 135805658841158) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002361) (lf 1071938082557263892) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11208351879) (lf 3178801) (lf 122056528871456) (lf 11208351879)) (node (lf 123708011454609) (lf 1135032463510175844) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687948871) (lf 1144046258022760488) (lf 56630687948871) (lf 56630687948871)) (node (lf 139104396091621) (lf 1152996279988043784) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1812127763) (lf 3375461) (lf 1153051255569743940) (lf 1812127763)) (node (lf 11879686285) (lf 1008922874427998292) (lf 11879686285) (lf 11879686285)) (node (lf 12544200348022960848916) (lf 9371981922920320254016) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2056403) (lf 990868890010042380) (lf 2056403) (lf 2056403))) (node (node (lf 88520954912905) (lf 139651064135806) (lf 9445777921807710224476) (lf 88520954912905)) (node (lf 417811) (lf 6641584557038233780252) (lf 417811) (lf 417811)) (node (lf 1826911) (lf 135800021368858) (lf 1826911) (lf 1826911)) (node (lf 8658067565) (lf 999877188910710798) (lf 8658067565) (lf 8658067565))) (node (node (lf 52229017165851) (lf 16107724972) (lf 52229017165851) (lf 52229017165851)) (node (lf 3959857181) (lf 9150611967044938924060) (lf 3959857181) (lf 3959857181)) (node (lf 134155989721314) (lf 135805256138832) (lf 134155989721314) (lf 134155989721314)) (node (lf 141303956250849) (lf 8560009910810986151962) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1155085) (lf 3277117) (lf 990888681219342384) (lf 1155085)) (node (lf 1315106069458206724) (lf 756690508969213980) (lf 1315106069458206724) (lf 1315106069458206724)) (node (lf 647179) (lf 1008923975818674262) (lf 647179) (lf 647179)) (node (lf 69826438094895) (lf 8781650052977196253192) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 83418980840616371454885892) (lf 3285391) (lf 1062970465587003462) (lf 83418980840616371454885892)) (node (lf 11879702671) (lf 6198808653873847435288) (lf 11879702671) (lf 11879702671)) (node (lf 135254830145746) (lf 74771488727048) (lf 135254830145746) (lf 135254830145746)) (node (lf 16980549845) (lf 129751768203276) (lf 16980549845) (lf 16980549845))) (node (node (lf 85232590957989897410068490) (lf 107213927710748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 466967) (lf 131952939335708) (lf 466967) (lf 466967)) (node (lf 140202699612319) (lf 4698177587) (lf 140202699612319) (lf 140202699612319)) (node (lf 1139548161054703836) (lf 693635711844433940) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 105014166282395) (lf 954870335466537012) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523358271) (lf 810742501530304542) (lf 8523358271) (lf 8523358271)) (node (lf 66527500755045) (lf 1112511168515915868) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211529) (lf 999883785980395546) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p34889 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2184252842d064e0ba405b80bb25254b160d9853ca5274a4c72252c188fa43d432c88f11242218421692bb85520ca2948d0ef03664102710c47d21ea196447b88d1101612b423f8e211d124a440429279034600cc0c98f4f1e2e4b0c7864e2188fa43d432c88f711a2202c478892110c2129423f92c125764af47049291010a49e40d180330326395c7158e212587039c3c052bd80ae030405952bba57a015c95d80b8a58343d476e92bf805a4a4295ec31d01aa02dc95dc2e9257310b419352b787e20f2495ac64b05b94ace77284a508fe201494b808500ae06bc05980c120914ac60d78084a55712a488392ab0326069c0dc90031f5e4abe07392ad8a4a062a955d1b31dca12b47aa84a508f614f446588c511a2248447b886710820c9c19482e9016e02ec05e8e5b253a019411c51b388fe11ec0dd91b2a553196487a52a78a9a4a9663c808d15b94a8e23e8659220d4a8624f80bd253f073404a529d88fa1964824529b8b12336c94cd2470d794a5e40288f108fa196472d8ee5005a020a94ad25b11594a4e2388e54a52311f493d528f8e321c542c6528d8916121c945c7190e2a160a944c0c5250f0c2c05a5285a09249e475c5283841208447eb483591fe20d2940cecb091a121c0428803123e20bc0bd83c9062a0b6434f86af05cd471e357869e83f305ec0be8129238e07e293fc7910b1149f615591bca43b23bc47b891f11a220bc405921ca4f749bc04152798eca06ec93bc6592302021293ac439087e0e72939c48924e30d9c1b28028a4df460432c526da49a45da935d1430b3e417a934c4a921e1499e18a80b8a4cb0514117926380e60a8419452618eaa196292fc7f10d2a1faa92ec3150169496e4688866a4b3118c87c5257802e4956250809aa4a7494415a839ca4a30af40b18072a35b12748d6408180f200cc0d48080a49f01c403783c302d5493610182070739492e1449164a49300cc04391810cad162e46888f68b0f162c2488586a48f1a4c345849aa48b04ec28051df8e2a10648ef479f8e2a1e7a921c7490ef10de61b0810b07720de2920c38b070e088291fc5ab0ab1229e4538484a47b203444288aea477104c2224801921e2002399c7130e6548e61de8072a3f347e44935237902248d649088f0a3331c4c8cc5233878e4662918c625245548be20987cf089548b64948926a4571c4c1e2872ca45314440f68178a44f0e54225522584ae1122911c2530891488606d8178a43f4854041521d8102000c0bc488d9242223290dc179230a200a90cc13f242f13342815215901a221444a4877925221da909c34b01a13dee0d28f7aa11f186c9085077a11e420c2319076a4230a4c2fb520f8baa1b8a27dc12d099213ea283c7150aee1e7c1ca8506a41b1c4c311872c90571c4c415520386b6100c0ba870b07660494901520b8e260f1437a86250e59087637e821ca4130ef420983490889481e0898554a40b1c2c37587c30e4622de8fc88b6a40707d48e3c383238e20ea900c1b91d6147fe38a87430f3522ce49288b2a3fb47b40a951fb86c20ed43808378a3f324a4488485987621c2c42c51f78cc61df28fac0f70a6605d47c051f3922e24528f8c6fd0ef547be0aa91ed8ff2246a1bec36106f947ae3a1877890b30abc3918859120a24628f4c361076a0de210ec65f0ef1086610c83950439479e4028887924221023fdc7fb110d209e48b882691d7241447551e58e261bdc8f083890e59478e38986fb07761cb2483c82502a11ff63fe89070d9547862df85f6a3bf1d3c3cf486b8ffa21ac1c148e592522392415c6f50e5920a61d782af02aa21644828828860b0c141ce47f98ff220aa8eec3630e2a1d3c371437786c20dda1bdc36106f5476e49488b6a38b1d0c3ce4c43826205b2410c8ff10411e0628f818a86eb0d841ba477d8f021b3c3be45f5875a0e9c62145e38e261bdc8e245dd8dfe1dfa226c717052e17042fa41718bba1b442f1416982e20e2c0b44449889a0e1c22451d98402475e073818a858b0f0c16251d58392474e0218094a3a323cc447c90f111d473e1c9844489fb1c4427e51cd893e010c0e78094a3970f0439951c990ba471e48b886e89e71c4c1e2873289db13b436984f2858f1b3c36f84ea85870b0c1c482c6a38b0f1439851c3822613ba8e0c3c70e6546fe37b872aa37b00d40418325237720144908860a373064c2ad51b786021a728dac5c90cad46ce042853d236320248d7c8ff119146b6322849aa35718fc24d51a985c619b2429c8d110a5469e29086e2a34b0bcc05251a38c8a4686171866ea33f149424d519d851a0b028bfc03522fe020a8cdc7650cb5020e03c8082a3331bd439740a580f602928cbc03d0556173413f519585fe02d28c9c01f0032464615d8070a31f13e436588b9231b24944844897923e225a8c5c0510149042620f874302114626401880f923e203a8c3c15d0739461648f882ea30720c44908810a30323dc468880aa2ff09fc8bec80722f7243c42748d991b623623e1c4c909f1042638a857b0f861e7a081c103021200a28bcc4190e9e0f5a8bbc4bf017145d61df824f02d510ce1fe822d086545ce1df825902dd45c638a869722df0a6c2fd516d99ea180c62e516b867a45a604682e6a2cf04dc28042b385720acc1ce51658b7617a238ec70b0e39458e385870f191d) (ReplayFast.packedGroup 6 0x4c76405880511a224844338841064e0ba405c931b83b2130c11a5281a1f21e44940869f1fde1aac8da9000a50311f432b847f08f61e442e89280a633129423e9033209a46d43c89047262f1aac34f5267894a499a98ac47f08fa12ac989cedb21464c469858084a61f11f48258ee7215e4c3657a930b9016234447b93098ba2195a983c519259a47ac2c453058a46192424d530387920b6a980c52503194bfe13982dca4ff16b493f52fda20e49e487d4e5788fe11f4774911524f2440a704c47f08fa382472d92791cad4bee3c8869ea5f31bd43bf52f788ae1b8a97ac14500cd4bce1548e5aa5e320bc91052e7837e4b9c04a487d924221f2977c3bf08854bb62c9853ca5d70ef422252e988fe11ec90e52e78916062a910c47f08f64882715c91f105e38ac0bd52e182be01ba964c2e908420c9a958c01f25693ab623f88f725b22344756880b01094aa623f847d22263b9c93c9100a547005492e4827904e43827ffcff91f4a4b0c8714fd789a214fa7c2c21125853a6e74d821125c23f5c0d18eb89d37064c7c28eb925c206ac29291d71d353e160c981af0376068c0da90431fae4b0c7c24fab91fe21fa406c8851019209e41392c89a0311fc0d1808495eb11fc958482795ea076425484ab08fe11ec413820903fa44249518fff11de247c4178fab1a023b827d5c4a508fe11ec05e8e2b02f6069c0cf90fb239a3eaa715c3c9062a192c16e801f0169388623f847b032e4872432c7910a32127c0e785a90aaa4a442c14827a4d22bd40ec847d0422209c4329041085638840cc9003200e19642d188f112422104430823700ca0ca2422c8ff10893886215847d25ae10ac88a85a3046a211c6dec8d110ce4aea413caf503b208446de8e2108564aa47158199104d38ae252847d200638ac32c8057017623c405a892105d24b964308326904f129423e88270cb2396c971c0570176497242ec91f10bd209e21584ab095a11fc23d88ef11e223d448f892111fe20bc420886110fe05ec0bc8231064e0ca41fa83cb01b6037c14383a305f2054c413885ca5532bd40ec831d25524b860d781991d594aa623f847d25523ab493b9002a55311f495492d988fe11ec47792cb923e20bc0bd8315253b0f2494bc64b1c6b0b9c16c4e2195ea07646de84a508fe11ec94e8e352506015c18a80b501763ae4680c1a3243921966de879110ca388421584a508fa4a5c32c90ff2566340443092c59242231294bc64b25c9388657a847b253a4a0c82192d911e9219657a82111c4207646de8791094a11fc23e847b252e196494e900308560664959886110ca248447f883110fa21140bc83f50462035c06d8369028a3ebc0e78043022d4ace193832905d20ab488686ab2557192c34f5297893e1e4425285190b52160c47788f1123e2484430817f08564aea0bfc82f0e32146410981d9094a11fc23d9283062a46cc0bf817b01b6064c7c285552523139c28151b38792396632582dd004e126a710c0631b7a0c74252847f252e035449088611c424124772842b035e0c9c04282e9101602d4468801f11024ada710c4a508fa196495f88f51d723ab447f842b033221fc18a80b51b87007c95b4dbd895643da57ac4ad15ea3d32680c47b25892bd62558e210952129423f847d25224af457a8e5b1cb239746808e5f25a216b43c88e570b12161c93c85211c1202f4059805d0a052bd694884ab0952129457a8dbd220e442495f8ee1017a36fe18a80b695eb12ac2548e2125560c74252847d222e44546e1877d2596196405e88f1016e2be449082e90d821a4434a88610bfa2bd457e8327064a0a242f683ff0f1623a64748917125936f625584a91c424a4495584a50b5a46cc05e80b3016e017c02e82e9062a11fc23e847b1b7e444c6de92750cb209a413388ef11e223cc0a28193039206fc48f8921121e3ec4802882f10c2207c06d802f01f20c9c1ec817ca36712ac25292b30f22162429292e11dca43fc26191b2a5c311f423d8659257e23d476f8ead25b323fc0d388c9098614f2955c4a525564acc96592cd220e4afc77052cba22a4afc77452b3a2264afc77352ab817a4a8400a80b2a52312b42558e210952129423e847b256601fc96392912596396c968865925c2395a948d269208210ac710847d08f64b64955865911ea23fc4649291258a440a948c47d08564aac32c92e3094a4a443c8858909324b92955d0ff0b3e4aaa972c42b094a11ec47888f5124223fc43088c9064e0ca417482ad0d3e1aac87e92c58b3e4b12948c42b08fa163c955865911e224844208861065201949488238a5574aac87f52e3895611f423d911322021964970c59f03664b7e47a91af0a794b66820842b0956388495984a508fa127c28c92d9222e445432c88f11242218419382e925bb02e401092db8c96126a96cc4a5085611f4967879122264b5e32c88f11242218495d52b3863a1294822842b25662484430832705d24b5605b80b925a7015c06a52b388fa23c432c92b2a5a3396472e8e5f259b14643c892cca08b12a425584a508fe11f4826904520964a143c89043259f1464966c5a90b114b2e7918eb9258e38d2710c4ad1c423d32960c5ab25814b262568f4ca583127c0e685190b1215542ac879725271bfc3bc4e219c4211f487a865911e224849609292a58f015c05d80b2a527)) (q (ReplayFast.packedGroup 6 0x153e28c849f063a12944218dbf089241346e08dc5200e10ac0cc854f1f66073c2ad898509d2139c704c6470935153e910882f123e217c41f832904620a840a281490a9e397a6dfc5190b521e442a985831b3f1c6490b46478c92191c37148438a32127c88b904b200a16a421581990ab2073c7d89221105e247c42f883f065208c41508145029239742a7c057007e02ec03644c3904e1d540bf84ab09861d7c88985190a9d130e28c84c30a9f127c252831525b9130e25284ab09524b1c9688519093e445c82585a9085615642a98193039e071c2688fb1200a052406d802f01f6207c4878843098608e20bfc827094a11fc23e817f1b3e36fc25684ab0952153c6d192a91d36395c75c82090f223ab495e84991c123b9493c83150d3e1aac23a910c9dcb129418a869f0d5611d487e4eb988fe11f497e4ead841249fa74dc75f0ec243fa6dfd0e90eca438a2a7c82702fe367c18e84a508fe11ec25684ab2552153c21581af15ea202c401880511a2247c4908867105e210419382e91b4649a496a81d9042208142cf8ffd253a05ea6d1cf550eca3d3a6cfcee50eca3b7a2a7c47f08fa4a148214205885608d20bfc82702fe08142a7932324d243a476d90e5096e3d2c3af90ed0b5e368c24c8d9f2145368e3aa847f08f615642a98193039607042688da29b4b0b7400f80b88a9f1d5423f847b0a3216ac2ac85530326072c0e084d10a9e3b6c6d1cfa51b463fe22a7c519094a11fc25684ab0a9e3d547448f571e2e3c343af80851eb2200c93f891f03b24bc22a7c4ab08fe11ec2a7875f1dca3ebc8018da3810a00cc06d8803100e247c487882f103e368a2a7c4a504124af428c855f08fe11ec2a792d1010a00b44018807123e243c417881f1b7e4b347d98da5200d36fe23f847b1f6240146d2c0db1b4705f41f080fe840b05fc413848d040a4c8c93490e91db64394851875f096e43b47a585af1b3f1d7c87680371b4236943aa84a508fa020c40588d111ee46d487386ab062a1a7c34e87930be2152c1c5805d24d9152e93a839d0e521fc2102c48b02fe209c252847d040a43a476d90a30ebe00dc8768d9f0a963d2c25c808321d6202c401927f11a2247c0ec820111ee20bc7fc91b5034648848738fa50d563a6a2a5d0a3006e36842d5928d0abe129404e8209257a02cc05b8e5300be0174174808324ea202c401880704ce234448f890f0326219c417881f0a95367e3af90ed214600dc2d5848b0eaa129423e80831016200c40388d1123e243c47b8867105e207c8da90e71b3e3d2c25c90eb24fe1e4435582470fd9367e2d5855f0916129404e8209018216247298d9f064e0fa42a54d9f9b42123424582e90172007400f82dd22f207040c5454b9b46367c24582230a561d5423f847b064e0c9421383dd08460f9c15281f91ff207042ab8fff0316134406b80fe840b129425684ab040a152c7aa9113041236fa2a5c205095612b42458827094a11fc23e847b0ebe152c7448f571eb23cf493f803703b208040418f171006068c90e891f236a20bc7a992210d563c3474dc1cb151d152e2528209257a152a102c4ab095a12941028f551dca444c8568209018200dc9668e5b01064454405842d1b79081625584ad0b564a3424588270eaa12943af8e9b1eae3d6493f8791047a08142c192170aad3a6e060854a8a9f3ba493f8ee68a971294255855f104e1d7c10492d1094a0824413875f0a964b3423890b08a9712ac23890ae82ff4c9487090f5095a12ac28c854b104e1d54252875f0a9e05fc69b8f571a433d642d48d01a59a1e442a992190b0505fe2568e9b0956209c3aa84a502fe34042158af510162014468892110ce210419382e9263602da2a7c8270ebe12ac2a58755063a129406880d500ae05fc2a78d018a3234847748ee70b524b343c885590aa608441098583252207422a7c42b095a3a6c252931d15e905fe2558519094a411475c904d20964a0c68085a90f22200c2c1891f02fd152e41384a508fa12342a584ad097212dc8748edb207e428c87590e50ebe2bd421590ed10161e4446888f710ce46d4193854f21cd152e23e854b24d243a476d903f261a428a2a5d26708fe11f474d854b262643a22a5ce9b091a129423f847b0956152c7aa8ee5222602146df880303b2084448f9003105e0c540bd80b50792007c16e4e9b9d363c8c0d78e888a97209c3af848d063a152c5478ead25b23c8a756c31d08562a1c22487e509862a2a2a5c8270ebe12ac24684a508fe11f42a58f231d123cf47ab8f59085602143c8880b11a223dc43391b5064e3d4c2a7c2e9262d152e2a5928d0a9e209c3af84ab091a0c74252847f08fa4b64215930f1b7e076410a8211042607447568657062a02d400e801500be4c4408e8145046221044908805010a1744765531186c20e741da82e715714c3e23f847d1dce4c4485752d989564114825928303b24b6418a9318a4cf4c9418e80d1091a209c252847f08fa3a6c93390e91db6428c3af9315261e0214876880b0f224b3446880ab11ee1a7c8da86ab21cd499e18e80d11d36035402b84a508fe499c98f5281864e08d417481d90171499e255831d01a23a6c06a8057104e1d7c987926703b202ac1088ead091a129423e9280a64b49a48705323a64243ac25a90e4a64312ac2549108a63f4124772842b010a) (ReplayFast.packedGroup 6 0x64c2ac85550dfe4c1a6f8c49f0792192c72c849b0d2a28aa113c401093e0c7422484af094e129423e8227226a44c4829875f085a196447788f111ea247c49088ff105e218443f904903b237c40c981990356410c8068fb90a3e039c2aa818f0dfe490a6f8c4af0962129c89984a508fe11ec1f883f506d237c428f900d244205e47dc80d70086073c08f8541178137c61e4849f215935d60e38bc1130a063c2aa849b01da1bfc32342278802089c6ba4def879242b26bac4a7096244f425290bb08ce4b8c73342278a32100424f831d0892129c252847d1aea10ac6f7865911e223d449088ff10c221fc11382111be2066482691cd01763fc42338e2c9be3129c6f84e098962129c80992211f7d37c6215849f063a12946f886bd2096073c5e089850aaa126c37f86490ef137c66f88ada844f0c7475c8589016e02e4010929b2532089a6f8ce2118e937be25884a7094a1d7c8a090bf08ce4b8c7354d758802129c23e905b0ebe10b432c88f11242218425384a5064e0ba472f8e3708ce40d2200c4b3094e11f46ba84011d163d8c7928f670ebe49bc57a4d75895e129c23e913522621d7c9378dae880312c425984a7063a129428c8d0108561004692cde11bca3bcc57a880b11a2219c19382e925aa076410888652021100621584b10966129c23e8d7503b208446df875f0cb223bc47888f511ee247c49088ff11a220bc430887f10162bd419483271a4a3abc0cc82f9850e12c4259847f08f60fc41fa835b074610040bc80df05f136fe77b8df11bde219480a4d7588560c7425884a7094a11f496a858905d235d43af865911e224849724d758892450434a8e9a9a0311f482b905b1d761d7c32c88f711a2202c6808193034606d47ec8f851f0d340623f808490bb05fc25884b3095e129c252885d1bc2378c8988de51ec644f482b8519259a076410a821120222194779849f1b7e1dac1eb90ac90cb0664215847f08f62bd44058803100a234448f892110ce20bc4208327065205e40bd8231050e100406f83af05f30e0c8e482f890bb05fc25884b3095e129c252847d10ba196447788f5123e23fc417887f1a02127c6ba8d3f1a763d7c7b28f250a321e44966842b0b06076409f88651e1e06ac91083f11e320f240e3818f0ab2009407687711c1135d66ba9044a09310ac96392bb1cc935d624f847d0cb223d447f887f11e2248443088ef123e20bc25884a7094a14646ba90490f224b342c1821104261c64432904aa15b0c5472c504ba09a10ac19382e9209541360cc81ab1efd412e25291b307e1412621584a5064e0ca41748e5f055239a2113cc2718ea089c710c08d177d35d625884a7094a35d482c92cd03b208441098fd910ca3e1c0cf92209a0311f442e865911ee2344405817f0966129c6d78d011d162bd47924daf895e129c7778af520a534060bf847d10ba196447b88d1101636bc478892110c2129c18e84a51a024b343b581d9042a0844710842b15ea0c9c69182e907ae4a5a08dc47f08f62bd47578199244205e41fa82311d3a035c1b481450235388675d8fd903464ba26d7c4b1094e416457a8ef49a0338840bf485d82fe12c425984af094e12943aa8daf093e34046d7875502fe21748225043832606642ac851f2019217624f84b1094e129428c8dbf0ab241640c981cf038e10ac7df90130962129c42e8e6908ce42f242ec4a5258e397c0ec82e924420c9c42e882e9b5f1d540bf84b1096612bc25384a51b5e410c680cd3f1ebe3d9428c8d00a087410c0bf5045895e129c88d4daf8eaa12c425984af094e129423f848d20863d7c7458f651e4a3cfc3c881af010a36bc4058f6111a21aac4338ee4a0871d5425784a72236388625884a7063a12947108ef51d9a3c8c35584651de1388625884a7063a129482192cd1e46076410886ab094e11f482290351fe242e42158af51c42202c32b88d110ce183c194504588fa00dc98580829e471e44791504388fa416498690bca00f04cc9275005a58a22aa7ffc1d301293ff6478892111553c8e3f687e70782110c10a83190b12126434f4ee58fda4b2434f4eb985d20c9a6dfd2cd042636fa74dc2e718e92076490881c9cb70e542214e578ebe43e26e0d0f1096e3d326ddc809108a08e26d7c47f08fa00dc8da9181010d368e38c813f0a05211e487881e904f47cc46b44c388ae193424d417f82fe438216ac01f05a905fe0bf8827094a12b425584a90986368c6e088471d361d5405e8209016e02cc02f805d1b5e1d946dd8db92226395c88a4daf841236bc6d891012206395e93a83190b5a1e443f58269078e0e726e0d0fb0eca441a423c827095a130c6d18e9b095605fc2528e5703b2370482490ff22264454215859f03661e4418a82051cbe211c72d88d110ce4aca72fc057017602d272bc827095a130c6d18e9b095605fc25292c71b82444c88a8e5b0f2211d488686ab094a371618a92aa9b831d9487744c3895212b40bf88270eaa129424f84c3039a34849918f511a6f4a8405e92a29a43146491f44c3898649a2424c0bb2399210e02b803f017601c22a7c8851091130e0bf849f095612b44138755094a14642618f551a6e3d5c3af8d20898712ac0bf88270eaa130c0ec82110426153c3af842d2092400c2d18199040a2104423892111a220c4433922106523ebc8e680bb25e5))) (q (q (ReplayFast.packedGroup 6 0x219621684a7094a4b34344c467217d0fce25884af094e11fc23e913d1dea44cc104927922560fcc0c981a3036a1a221f9c47d094e12c489e8ef5094a12bc8998209257a39a4016808310162344403890f103e201449087ff1006247c4178867257e11fc93c912b257612bc25884a7226616ac0258de91bda088c259847f08f6108421383dd08460f9c1f981f902fa0a9406d80671f7e10060a281cb04c90fce80981c10f02099434480d7028a03e217cd2df0cb1046e48486ca81db05fc25884b3095e129c252847d08f603b408d83f3224a44cc8988f5f20a61d940d9842b0cb223bc47888f5123e248447f882f1082218443f88c907ea0fc429f836909a21e2c0ec82f911aa23dc7dc42f9895e129c25982f91ebd0fce0bf83f3080121769528bc08803129c88f43f3823603b40bf84b10966129c23e847b07e610ac20081d910ba3d747b287650366196447788f111ea247c49088ff105e210443f88c907ea0fc429f853d06d213442d08f670f22219446a8f0f11ef03d411848d58086070c073811e90cb0f2425884b3094e3d9469f81d9094a11fc23d8f1902f2488406b8f0f0086192c08e88650266106c10b485d8802129c108885d033206cc805485d880208440ec84a708fa217446a865911de23c447a891f124223fc417886110fe0be621584a7094a0c9c19482e91cbe0aa468282f91c592356215831d094a11fc23d87550ebe1d94896900b0f2223dc0bd882f123e217c41f88d5224e1aac791858f0469235625288d491ef37541e483150c96219246ac32706520ba41568e5f1cc5217621584b1094e11fc23e847b2256404c3b2865911de23c447a891f124223fc417884110fe2324704817907ea14fc02180d706d2134408e81450461100621584b10966129c252847d08f621742008d3f1eba3d943b2865911e223d449088ff10c221fc46483f10a7a0f242c785a11ece1e442c484991d722196351869f05ba1aac13982710bed21760c98199035606cc427d00b255e3eda200c4a5085612c4253847d08021294963842b08fa44ac734876525ad1006200865911ea23fc43f885c88031d94253911887e7046c076817f096212cc25384a508fe11f423d90511e4a41643b2865911de23c447988f5123e248448788ff105e1ffc427887f11920fcc0ec82111fb2069c910817b02f214fc7c383c901ae003c00184d100860c5432582d905ba397c00f8e37016a0aa4046827b06d2047a1f9c17f094e12c482c84b31e4a03b482884a508020fcc42ec3f10f170f2422fc3150c963692200c193034e06e47ec92af1f0d0fce0bf84a709624164216905b0f22108c2138d7301da414408d84af094a11ec29f853d09a2163c2c484990a4a148c1f985a711ae235448b8929122a249c3c58bf317da1f4c3bf8bf10dca1c821f9c4a71fb2108c21384a509663c949638e37009612c482c8d6f1ae612bc23f847b03a6010c20083f303f205f41b482a501ae000c97a811c88030f2418a82d9011a02da08dc0ed02fe12bc253847f08fa046c113d1251dde49e4898411b81da05fc25984a708fe11f408d8e8b1eba49e47b1411b82fe129c25980ed044e10ac258831d094a34940bf84a701da12cc113845f085612c423e847b0802076410881d510ba1d9432c88ef11e223d447b891f124223fc468882f108221fc464880b1fae046a42ecdd31b9e3bb4432900a880305fc25384b101da100418e84a5062a4b5241ec8db1079117e0d781b31dd9100623f847d225649e477a422788fe11f482b905124f23aea076c22710ba16d40bf84a7223e05fc25984a71eb605fc113840110ba2b742c784a708be06640768211201103b60d58199032610ac28c817f0962129c252847d251e1a24346875f0cb223c447a892111fe2184499887f0f7a1e0c2c68a87209a1e0407680eb0a052a1e24f8a8706d237bc1f7468d9f824b0c80a4689a0264b0c7df445f82fe089c200885d063a112456e842b0a32127c25884a7094a35d4346857915ea26145df8bbb0936117c3448bbc95eb127c25384a50a9a448c3af8ce3145e336424d845f0d123372346c42b0a320c74224849f251e2bd44c28bbf09364a6434686490b1a02e402e85030da613343bc855a95eb10ac891875f254d2b76253904e950f010c19382e90172007402e9291023d21760bf8227095e129c2d4911a8803163c25984a7063a21742d4844908023a2c7b18f2501a23d9c0d7842b150e1d7c2a68adc8803163c42e85a9094e0c742528d01085636bc77981af08022bd26d7c4a70962163c42e85a91a0210ac259831d094a11f46d781d9042236fc3af865911e223dc49088d11082202c57a820503323aba6d7c44925aa36bc0c981af033206ac75792c31d3936be18a8d75a2821af43af8bbf0a9a338a42ec4b3095e129c18e84a51dde3d7c82981af085636bc200c80b100a2344490886710820c9c11a82e903b24b52113c17f096212cc25784a7063a129423e885d0892100424f82271ebe3d947b18f251ece1464215875f0cb223bc47a891f11fe20bc43f8df103b235d40c98199035615642aa8f191e1e1bfc07387790e92063a6bac4af094e12cc7af851909623d9469d8d3f093e12941f883c91c4235d478c4e21895e129c2598f5f0a3212c47b2849f094a4884787864b039e261424d4df18a32127c2c48df107e2) (ReplayFast.packedGroup 6 0x20e2452c8d1126922064688880825f243c09747f7921e1fda44cc90f113121b648f886c8fe7247c3f948a3923e23ea450c91f119d1b2e48686ca913f242c36545179182145a439c8bf0a2d1216451848490e32284242486f914a1212436c89f09090e0e4398382904721c41c1481b90de0e0a3fac86d070504be411812e81c7206c07140138fea004a3fbc7f700251fce3f980129fbb12cc03d918a9fb31c4c9194fd78e2e48427c2c717211d3d9e26792449e471c548e24f05878a4832779c61523c93bc638b91e09d731f3c90445f5876217d2759c71323813ac638991be9d5b1c4c8e5479b8e2a1e6a3d1c7150f451e7638a879c8e631c4c398472d8e261cb2395c7130e551e8638a87a08e5f1c4c39745f78e2e17da753c71722dd17ee38b85fa8be71c5c2f945f98e2e17e22e1c4570b853a6e38c916689ff1c6427f45018e321402282c7190a090c5e25f83169ccf1f4c90545e38c46178a72dc079033a036c90d80869c57008c167818e9a6f147469b4de9818a057c3c582b7056249346f482609c43121c24885549c130c0c1ce490191a224026f8c7850d0937be13a80f89bdb12fc9434de9a49a031421a832f073a01740584de7887637826f2c74905b5378602c8de0861310d418483569bc7032c24f81cd05be02626e9c0c71ba5378602d839c9bbb127c94f4dd7897614642d585849ba7127c0e68dcf807e02526e1c1c10f0101de15d807580ea005403b4dbf8c960c0416b4dbd8eca14f26d7c3830d964634436431780be0c5c05a4da58dfa1dfa6bac443076a0efc08b4d73876e045a6b7c20b073934de28d86e29a4b45e46e24d05a64612bc25891329a030af41ce4cdd86e203fa43ac383111221d266cc7ed25f21fba418c92110612ef65de81a703663f625ded0510332402a5ddc3bd0885231632692fe910f221c4624af58c6218bc2df85fa95bb1c9c3f8480592422012543c4550935249e16e891586c645e2484c2e7192523fe5128a310f5a28b2464c8c911fe224247bc8f71e0a069c75948f7834606ec81148f183fa4b0a43fc74d0f3d21a63b2865890cf0b9c55f484f870e05b2166c2cd093520be8dd8326903f0c441ce478b80ae010403643198f260c6434f44a58822129410f4167877e396c0b3468d91a20ba4433832687af0d8c20b83d68c8f191c0d7819903663ac2344c31522ed191e32381bb034e3a9a323cebd03463f7217cc47d08f61d9417c454b8b4214f2281c36307ad12961c5844288ff1c6428143f38dc6191c22b849a82ff10ac19340ed82fe12cc25380ed1eb50a9621683f083f34b3496040ed81da05fc25884af094e12940fc83f3054a08240fe9133201a34dc0d3912487e703b40fc80bd02fe12c425784a7094a11fc23e847b054a076410481fd226644c48068d37224a1d9432c8e2b11dd0a9607681f9017a05fc25884a7094a02dc18a912083f303b40bf84af094e0fcc0fc81d9041207f48068eef03460c7423f847b010a4b2c40142278c960b620fcc17f01da0fcc25784a7094a4af40fc8193054a089c70581a3036a38b49618e22854b0a9489281bb1ddd0a960c982a51dda069c0dc8eaf255e3a72152c193034606d40dd884e844f089c0c982a51dde068c0da900d25863ee2152c689094a4b342a582a48d13064c77981a3036a40449618fbc8a9711f43af92d68803221443442a583263bdc0d181b50d19089e25292bd085a089c7058e651cd606ec9668e62844f0fa421684a5054a089c20092bf037644a2200ceed1dee069c75685251d5d0a9677792bf2261089e25292cd1dee4afc89f41f9894a03b495e817f094e0fcc257847f08fa07e47058e651cce089c93c8e62844f129495e847f08fa4b34735875f24ed07e60fc817f094e03b42578227054a449477791310eca4afa152c17f01da07e411384a707e6129423f82a51bc6379c8948ef3010a202c468886711020c9c17480b9003e017c02e92b70ec244fc93a881e854b05fc07681f9044e0fcc252847d054a129c252875f0eca207c6e8912d08723ab4292852307ae117a113c4a707e612bc252847f044e3bbc6ec8ddd22624afc04287550ebe202c89a88d10b5e219c193832905d20ab405c912f00be017435592750fda1e4c2a54227894e0fcc252847f259a089c77980851b7a202a113c4a508fa089c152c65911e223d449088ff10c221fc19382e91b8602e2113c4a70ebe1a220fcc4a501da4af40bf84a707e611fc23e840103f2382c73192791ccd07e60bf80ed07e6129c25292bd080212bc23f847d044e05fc07683f3094e129495e84010846109c2168421044612cc257847f08f6207c47b8de11bca3bcc89f87911d5a021424c85251016200c80888d1123e1e2c433882f03f20a94192846d05d24c5c89b48f781da05fc25384a5257e3bdc2d687911d5a148c484877f0dea23dc3f749098fda23de355886588da3bc240fc4a70eaa207c3b2913f0b5a1e443f686ab08da44da40fc4a7225a16b43c887ed0d5611b48934401885a12bc25384a5080239949668e6a8803108c213842d084212bc253847f10ca3bbc8989135257e00b42d780850eaa0f744018805100e247c490890f105e1ffc40f8401201a070428f85570f02099426880d701ce051407d8fb88803129c2578ddb1bae012c11184b308fe11ec0fc817d054a036c03384011f71)) (q (ReplayFast.packedGroup 6 0x4e963b985af0ab2126433453a3903222ba9d0c1dd0145215642a88f881c7038c3fa539fa47a021a9cec65723034604041539b8a1a21c29ccc03301054e5e407885ea72b203c9bd5393803a01ca9c8c525043d4e3e31f869e815b124405691d6a1db1c141bb486fa1da21ba9c6c4a125394e2e31a938126b94e1605f82df27094e267049387842602ca9c2c2ff012e02d4246801f05ad4e0e2df86e28c9f148c32753818b1621ba9bfc87512394df601e85d108b54dee02884b301454de622d84d101ad4dde17980a6a6bf00fc9af51a5897246929bac49f038e02529b9c0db26794dc63a784190f394dbe20b818ea6db03249b5c2e5012d4da60f3859526514d9e924932110322332327c64f09354d9616f80d2a00f401c037536383ba412a9b0c2df01354d7e06482df012d4d762e8934ca6a3015c0618e0912464d429adc5ef254d4d6624e866ca6af17148bf53558416083c4919353873a4d460b1878aa69f04fc282534d8c6a195a8cac0572329340615a8d00a697030c9a551c58a1a4cf42ca918523894d2e17f9298a69314648d65347896a21b2704c0b31c1202d29a2c3b906f54d0e22c8a26903f0c3440f5341842608541ce4e0988363822267c4cf08fd49262ca9248a32b030c8ca533f838a039c0c740d781ae003c08f836905014cf60ef933b8a2205e299cc42106a137be6f787f29adf083c6b748b5916a227a45cc4c909f2138445988b8a66b01bc99a8072a66f14340ee921102f14cd615d80d0a667058c6f0533190d6215c157532f8d3e184c351532d90ea22f2995c1d901454ca69908233264f211440a532582b60e72990c4b726414c8e06d80faa643079c051531f80a212cc0ee819724ef49dc05148338c7e20ca98ec3b902dd4c6e3258832a6330b5c16d828f082a0c6a98ac4a126294c5e01f80c701294c56171809aa627128406582e501314c4690a9126a61f2084404530d84e6170a13bc27701fd4abe37d92aea61707b44875307a5ba3f7203bc0cd00ed4c0e17d82d6a5ff12dc0f680a6a5fb045c3838118a5f31d241eb52f590d620940aa52f3841212f495e52f1818212fc18b924d25794ba606092e580ae497625f925ca5c716bc2ac52df84e200a2944c4bf25114b7640888050105190632186410dc54b6608b811925af1c1c1bb52d58e0a0df2968c0db033a2412966c6b525971dcc33752c9901a229a960cd370dc6190c24d52bf8c162da295bc52907aa063a959c2e10cd94a8e25b92a2a55f0eec39752a98c8a0b8416b52a7893a19a4543c7750eda34dc54386e2a54b067490652a383da028a94fc4a1007e031c94ec2e3012d4a6e25f92c6a5330b8415d86b306a54a464028086a51b030402b823b040e080c943c92300d94a1624e87730cd14a0e408927f900a0212922d2450cd149de8c48086a4db02d411e80b8a4d310643a787a2a41f175c9075267890e124c336525391d6208a928c0b300ba0e72922c7550a7d46fe922866e906b12e48df4485906a1212925c63f0d4a19b2922c6b324894926285853aa30f05948c352458bbe19c291fc89524672034043417780f20ba416c82d7079209b40bb92299006021a0bbd1850fe6027c0bb5221882a140a90ec6ff0ef5486e06d81a102f148663a883d6a42f04e409e8028a42320d440a80a2a41b036c0bc520b89de156a904c75d0cb9467e06582df233e006404952038e061782329c6530a7d479600e806ea33f0b7c6df48338976467a3fbc0db0a1a01ec3fb82e9014a20444188013211e09b498147f785ae0b6413683c90fee20cc0be51e18e0a472e1dc837683f312ec0fc51c9890e02528e2c8c30a75470e6f0806ca3830b7c04951bf809246928d9c30106ad46360de91d6a3170bf41ce5179819a0aec1ab516f8d46161c8b3c5e509ea11828b2c50d02f545060db8033010d44fe32c913d890614f2811c1bd204544d600c82d6a25b1494485512789b2116a88bc7910fd944360ae8922a203179423050ed92021a0a856d1850a1a42b40bc50e7903624b2856c01110d9423e286905981b605f26f3c4351bcd4136288890ea0970124051504982b205841ce430b818a0c2c25f80b684ef09dc3f9504580920292821c49305ad408e07381189cb717c414f4dc5810600040524d0585e63f7249ac1ed120a24a600480a2924b18d4179868492470ac415b839c92430f2425f845e923f0104929491780f24922487c0331cb508961129202863312fc18c490d80824942485c4bb24fd13ee38884fa920b01f491448fb8e1e492a478c7072385238e38791648bd71c3c2f545ed8e1e17b22f4c70f0bd1116e228845a879f0d6c1e744f98e2213e23e1c7110f851c8638587208e4b1c2c392471f8e161c7a391c70b0e451e2638687888f0f1c343c3446188a611820bbc07d02ed05f603e817c82f701f40bd417980fa05e2053c07b014d028603d80a0815301ec05440a380f6028a042c0790109021e03c808691c306f447848db91123412468c4bf1b8922262539320910b12ec966485b9112216a416c8891059206e48b881a910722144414855910a215241bc885106d2066442881890e3248443840139242004a426c921109921ce46d88729177236c45d48b591b622d2467c90511c52276482889c8237249408d40e3924a038a460c925124522fe49288e090f3249443c48399252) (q (ReplayFast.packedGroup 6 0x110421c843f185932fe24c84910d3a0ba428f8cbf1e3d351e7c68fe301b63b1a616c49909221a74a03826484c7126424586a70cd10286a0982650a3e14749e78441087210fc131848b01421a9c9e282e3052a36d41878c2c9a8b3aa47428e9701b635b269acd2f08b6222c44a880f101a020c69a8fdd1dc534be7fb8f471daa435c9858fa2999b3a9475a8e8f199a3c1a616c0cf0d4e0a5424584990cd2155c28d8c2d0baa34dc1b384ef00824b62616c0cf0a360b046164d0b9ff23b6c7d290e526163d2a616c4ef0bbe01043709410852b126424881418e2e1c5434c40a1a826099428f851d279e110421f82630932122c24880a11ab6050435587cf0d460ba41878295185a4c5c0208d0a9a1f11a423290b29a170b9c9f292d8985b110421f80cf00864b641b380e524ea2fe62368db71a16119c6cd429584ca147c28e93cf08420a545fc8c2d1a1e11b268bc4990916026c00c82da9a1f122c98b85190a1212646878d3704e6506a687cd17064e218442f8805101e34cc68792ff1a5d34ce0d180849a2f35f46a58d332616345a616c5190a12122c6169317183330641938f3721423e549858ec89833218442f8805101e34d47ee8c189a6b3a3c9cc8f12985b14648979097064e217c7b1880f1ea6306697f910497f3147c24c85db1ad63fa48078f1d1a6e12b4139832705b6217c173880f1ba602940248e308bb7147c702429584ca147c28e93cf0a3212641b286e11a8e351416d82e71ba6176c16082951ac211d467e42958b960a545fc81ed19f234ec2388d3497f3376423a8d08852b2fe43088c2c828309940508d5b2826147c28e93cf087210fc131849909221f9c34e871505d20c3c0a0829518320b6a6a2cd691a8a380ca108d589d8f3e340ce941e9adb3b1c6668e9698331f9c38a8265088210e421f826305ce374c0458c189a8f351c6b64c199832509624a839100c249c260cc2bf06ee099428f851d279e0e74a1292d9183150960728c198c5e3062a0fd075283a3caa60cc519283e11b48978f6318323d4a7b1c46b1cdd11b67b1942508da3982a12d0e11ec711a423a8e54997f147c28c8f63197d507e28f8e05200738c4800846b201d381680484691ff505066ad87e70e2a147c28e93cf0882146c28c8499092a3d9c2808391028234dc13982db0052359604582e69ab7126424887cb0fc21a62050c51b0a3213fc38b826304ca108421f84410a3e14749e79413093210e46da829505b6400c69b82e90142356c6b240a186c20d9c28f8519022e02840458d289ab7146438b8d371a82354c0cf8d5a9beb036ca0e4d5b86c2508c0f68df49a8f0d846a38e051ab6441e0f6819f2845400e38b8db51aba3fae2f787309ec73d8c40b925b064e421423490909ec7441c2348fdd1ec53c7e7f58f1f283e400aa11cb59168e0f845a44cbf9fa64584a108f769867147c28c8c33197d44be7b08fbb225e508606d8ccd833e507265fccbf199a3fa4800941f864e4e5c7ee4ccda0ee0c9c42f8c19101e3f7260cd10503da306265fcf471ea6118c7b04c338b96308e6798ccd07c232fa60ccc3318320f84611541da5fe24168c189049b6b4ad446283651a6d357634b86910fcd353e7ee8d4f1b6a4b446ae541384ca10fc21c87db093212443e286990e2e1a7c3b9941300fe1104a03c51f0a3a4f3ca03829528370b9c16d4295892a008c00f801902860a5280ecf6f229e3f24985901c9af711bc23490a4814335ec6fa8d651a8207b40505419a23a43cc23190c4a82709943eb84410ee61dc43ed849909221f1434c869f061e1c5c21f9413058217bc69b94179b9236a66d484631b1d504ea0985fd1de25056a0a8c5d0c1e33c2a0ac6110c163152a09c7170916504c98b8efd1a5217bc69b5413a81a18c42f785e0a8233784039540f9ba65036862940b9cde502623390f2a80f146c28c84fea20f441c80192ff1ea9501628e851f0916125424883150616500c90c9297256a0064950540384ca4f3c22f54018c6a12ac43651c78f22471a9ffc92902f14ff60db91410abb46c429d45578aae122c2ae40a1864e218442f8805101e020c00080a0a7f70f441ea879ca7f304f4099806ea75b00dc9d6536d807e4db29fbc7850ae949be9378086a7eb03fc1f0853ea437143490d53f385c64fc632282daa7df12fc95e53ed919214fa441c88311994fae41b88cca50f057c020843508764b646f080e5250d4fa625091d2a7cf48f42625287819a4a1a9f2c02305b54f8e01b8086a39300fc8e48e5ea6db12849b653e1897e397a9efc6cf0e5d19ce374871c8cd719ac2468672a7bb118c2338e60a7b70194308885891bb20b446e4295805249c414a839c8e8f049411581548e8b1d143a3849aa7b30904055821e8f0f10243c353d78bfe238a9eac49f039a15529e9c0350b964e729e8c6ed0e454f3e2068502a79b1f0420e86951e454f2e375815123da1c8236dc6cd0db613ba9e4c0f502a14f1e0c083d6a78b18fc33753c38e861e7a976c50b25d94f0628c84bb09354efe01a8082a513172c8bf430b85fe192c25f92890616126c00f81fd277b486495a53bb8aaa15742848755277321b44778658a76f4dbc8eb46c98d9213e29dac043039e026a9d9c5252763070c8eb53af805a4eb60d88086a757073498953a98a3e063a8ecc1bd23b14e9e25e82090165) (ReplayFast.packedGroup 6 0x36c952817d095219741f084c50ad22b2a1e5cfdd20f905de48a93cf0fd5048e28f851909323c2c7c98f791d2e1bdc38281ed05ce350c01a8b0f13360f2c091817697ff110435787f095ef0dcc01585450a86088c3d286a704c61c1437b87f104a608fc2ed4a7b85560dc414145db958e29ec5708aa515ee0e9407a8125279516e62378f6c879b1a9c9e243cb97fe30346018b0f076603d49e543a3847e4f1c92f929686e7124424a848b0932147c01581cb039a0c2c28c85db0d2e0c046958d690a8a072c0e6819304c6146428f8d2b05d232fc0708d0d1d1634dc2ea83731d0d038628c851f1a62038468a8d370baa3aac1b9c46f1ac9038628c851f1a8a17140708d2d1d4634dc06d85d51da611bc66640e18a124bfc0f6941d1022003c001835f01b6038406f8831109a3444689817b1a6e0a0413f83cb079a16e41d18373054636ba698ceef1d5e37d474e4cbf84c60ba428f85191a8234c465f8f8f211a37d47f24cbf8a3e14646a38d31010a200c4078fdd230a14642378cbf1a864202698c51f0a3234c47978d370baa351c2378f369a83098c1748d4f1aaa17546a08d369aab17146aa8f611e1e00d41558371010e45f41414d559aaa3d1c2318f529aab0214405925b1acd353e1318d5505d20214405880324b6203c8c28d6b197f147c28c8d4f197e35b62ea8d369ad70ba46b34d5584c60ba46a18d550066098c1748d431aaa171428c80871016200c429880f1ad637641b88d3705061754155912e9ad70ba425680a50016355a6b3c2ab0649355e1b882809aab14646ab8fb91a6e17547d0846f1fa1350e97f941d1022000c9484d2b8a12359c6a18d2b1aaa4c2c6fc4d698056176c34b83010932073469a941a9a97352c01b80331a99352e0438803101e46146a78d409a6b0d941398d369a4b47a41bd83bb24bd32fe78e8fdd20011a5e09e8db48bb7147c28e802b0a8a245428193cf0fda1fac1c386ab0e610c2e18a926d0616007c16b92b506c6349435382e68057147428f849100560c5409e940528061dcc13192191ac236d2167c49909221aac2f7869c827b126424887170e2a1a8a050c3150a3e126416b82d9003e48648bb402b8a3e028490c813d0056146428f80a12482126416d82d906ca09c4139830106260b0411086ab073634dc3b8872724be091c55f413d8056146428f80a124824864167813d0ee2155c69a86f904d6497c3f8833d256a1aac8ce42cf8a32147c050802b2432490424580191ab24ad4110830f06020e441cd82c1057e4c5c173877304c617546b08d368057028428f8519092a00ac65f85db082e0b3c90b82208bb732fc01580a1027a1dc42ed8556827b147c28c84950d2e08841cd813d027236d416480288bb702840158cbf0a8234d42ed8d610df2098c3f886af0d56503c1734d358a3e14642458495048e10e4220809504420e6c09e813900520b241738db51ac2098a65fc02b0bb6028428f85190932486416d82d9003e0d94139831304420e6c69b87711ac2155c37c8d5d24be091c036862d281900ae28f80a109320064015921905b500ae00c80a10a3e00ac18093bc805732fc015848b1a964e941734cbf805632fc050851f0032176c6e9808b04d648646a587c50f964ad46ae87938c525032015c0a10a32147c00c8d5904420e6c1c884990922358469b85bf00561aac2ea869d06020b9c045826b1ab618ba015c5190142147c00c8d5904420e6c1c88d611a6e16fc24885c50bb612646b4869d05d20c040b8877305c6155c26885090f2600ac5f08d349ad31a9c0b84cbf8a32028428f80191ab208841cd83910932124465f8d611a6e16fc34c86a70d5605c26b0c7710e06155a65fc0a10a32147c00c8d5904420e6c1c885db0932122c2488d4b0d3e1a649d283011ac21dc469b85ef197d359675a8ccd01b63a926b0c49909221a6428c851f2482155c3f386f91fd634da6acc41b082e4ad26a5c6ab0d5e1a9c2ed8cbf9aca1e4e03a940c8bb7146428f80a12482126424a85fd0bb6155c3b9877124321a5c110839107320e6c09e81391a6e36d4139830100520b6c16085fd093212446b2873104d61f143ed86990b7e505234bc397083636d22edc0a10a3e14642ed869704420e5c20d84171b691a5e05085fd0bb61a5c13585410a32147c65f87929a1712b40534cbf892a04e409e839b072234dc13980290a361abc5f084ee985f11bc2328d0a97c3010402180ce8f271fc43f687310f260e2c11046978142146428f86968bb71504050851f0a321c0c37c85db0d2f091c21f8439088208841cc85fd058201d423645db8a3e486413187eb0fe21a5435792970b93374c23640a18a32504c2ab80a109d21c0c38382630d2e1aac65f85db17c23f247e28f111f3a17240f68b53185e0fac60a4be184ca32fc2ed851f0a3a4f3c28c8be12186441c7a04be1833e508c6a585c917c22e641f08bac9a97453c0f68f6e997f099428f851d279e14648a6901b197e067c7e34cbfa84607b47b64c2d9fa640a48b091071eed1a5ea09855701421be436a86cd04ca147c28e93cf087210fc28d85190fce30b434b92b50046007c138839d09fe050a616d4130aae028438182630e0e1be427482650a3e14749e78441087e108424c84910d3a0ba41878c2d1ba60afc3148c33197d30b6a09855701421c0c13186cd04ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2dce29e8b35a4662332362c50305b915762ae808489cb12ac7e544df89ca1b1426f437f874a4f220abc12d0f85053e0ab837f029d2c7e1d38720961f008c0758b059ab2087a57bc6fb07760dda56ec93510052af648e8722956f0dc45b748b9868e4baa427c1a312691a5e11c85dba4fe21022e4c60b0e4515161a684488a871324270451d866a0b5a164c2c90a3a03cc0788cb68a3b1474582454186e22c0228ecb1f01ee2cd222fc19727c50e8e1df8446873704dc23f4373872a0e1c0b7430f8e4622fc48942cf86821122164cb05172a03d45dc42c583da412a131ca8908b22a320bbc49f039a02620b6c6eb0e4105862bd841f0f4105660ac816116de0f645b9416182b20f6c1ef8c6282b32dc463083e518d904f687a90c708c6447a088c77115b9038605090e108e24292050c46708d642ca030d0c721ea119c73840458ace22e2015c0450ee2038401585450a821dcc28e851f0a32142424c82e70142018401180191a6a0e3414a83770d56047c0888d9b0247377c2318db68223343c6178d8281c3147c24c849106021abc34b808b922a1a7a030cab705ad00ae0228dd30ee20444015806102b2058404583a3052a1aac5fc408b827a34dc1678aca80c3374c015851d0a3e01842818395109d01860228545233e374c3b8811100c21a5c04587170d2234dc2f785bf05865054a06408b8a32147c01580450ee21a5c18a83130246151468b82c900c21dcc6e98111093212440708d37261a05c435586990f8a099c0458abd07460f0c317412382660882070c39b071a05b2022c02b0a36122c2ed8045024609648ea84ef091601142ed85430056048c12c809500c2147c28e8af702ee006495a8bff1ba60c3c15f870308da0384a06412380c201146e987f10d561724a06404595ee176c0308bff022200ac28e851f02ee048c21c82c50d4e098c14a87031b6a34d4187837307462af48248044858b00ac0308bff0a3e14740bb81230922090c22f8439084214642ed85430222146c94b82e9061e35745f08b0f052a0dcc82484ef0e06189c1629415186630b25f0c1130e0e3492587c6ab00c2147c28e817717fe00ac0918243087210842ed8111252e0c3c587815f0db6461a587c46d0922146494b830f0a3e14245878dfb20912c3e94b82e908be30648014af7805601841df87f10d560594565c46d28192b0622e90f28bb7155c0e685da957b125409a813100512ade180831305ce140c16d45db80c200ac28e851f0aae2ffc0bb824f02471fc492f86a7252d04460888dc908e2363a088c6d506c61a5c18a82e90056147c28c81110246374c55e8acb156e176c55e8ac11a192ade68d8ab71a992b2e55e8d2d1583068c6a54abd9a2a352455bc1b51a95176e97f8811100a34a418cc0370105048e6848cf919fa508467d411182be341a083c4ad01490386355863080c300ac28f8519092a1c4c1e381231a6a03840e5815f02b21cc435585db0aae04440838029156e018424c8315063236d41b1839c956f126424885f1061e1a722edc6ab0e26126424887d70f7e234434f830f06020c4c1d18221284a2f8413343a3861e0c4c1ce430b85563152070c12300560f1c39887131a6a147428f849501c207346e9816d18860e441ca8133026a34dc28180290bde345c6ad808b04cd03861e387310d561c4c69a851f0932124418586150d3a1a64180891505b60e8c18a80e11a6d0e8e2ea82e681c31aac24c84910c2a1a643df869d05d21c4c173851b0a3e146427785570326352c0708d0c861734d424c830b1a6e0d8c34b82db06020b9c131c77304c50c2e2f7930c8247147c28c84990916125424887710df21c9c2ab81930396073418585090246300a1b9c30f0626461a091cacb02463e747f98f412616430a091c085100611bc80d914d126a3db2015c3730da2124424c851f0a3a00ac0e6854515ee048c18e8c0d0056147c28e83130a06064c2ed8123010a202c92d831d15ee0dcc37286d50d9a124424a848b09320734185854505ce0b6c13683a30e4e2c3a1d1c30f05d20c743d283a324be3574210825324ea458c55e8321152e2adc53c8ac102420a241d7835b08064dfc3904c0da52e245428181770d460e4c39385f68bb7048c57b83730a3a00ac0e581cd0a8a150c601831d04461e9435587270fe20e8c129843f06ea176a601cecf13373bac1e5c46f1df9048e57b83730922125424584990a3e00ac0e581cd0616151428c850902460f2c39386fb1336110418086af0fda245495a826d161e3bfc61185d10b963b52587c1cb0a3e1464284901d0396064c28f8519010a202c4018853230a2b2c5878c0308de3fcc86192d11f39300e0e681cb0a3e14642848d2f006a174414083711f8d2c3e7b6846f1e812b2e7ad80851006402488d8935a30a203c25b893493373cc476290951f224c2c7f343cb82462bdc1b9851f0a3a00ac0e581cd0a8a150c3848bff02ee4a5c92f843f06e9048e57b83730922125424584990a3e147401581cb039a0c2c2a281930a321bdc5ff8177252e0ba46a281231e5e42346a18fe48247146428f8491092a122c24c851d0056072c0e6830b0a8a0dcc37b8bff15ee05dc94b82e91a8a497c12983a30e0a17142a181930a12088c3d2812307961a542ed43cb8066021c40288ab10064614407880b0b160f2c78a8f351e72) (ReplayFast.packedGroup 6 0x37342318dac9cdf116429f4db9a6ba448268fc19524191b862388e6e8dab4d7487b41038206372423884631a0e1b8436a80571a3e36e405d803f24e217842e88952820750e40818e5381c24f7472953b98f22493e35588d0a08718d49dc40d79062213406b933c9a83003c07f4131893e3502081d43900ae510c05d803f1086410c0b1806f0542123c25f911f224250dc1368029020604c4927544580fa14449c55443a8723baaa20c2711cb54e2e228938aa87f10c42cd8234a87311c423194391ca950f6215837107e942b669590ad1151351e31a88ab11fa308c6a38684a87350e425e846302c63b726a3c7831a8d50e6231847128723952a1dc1c70a3e156aa1cc463286a058c25f813d21ee43c4a169040a86f00f42e8935d10aa09faa1ac4631db9121603e8511090a3f4a924c1ad249150ce07381c30231492626c9248a863071ca17c51f0319503e03e940ea68f14949a3542d98c222ac91a935ca85711bca14c46321e5509e2088442830b105c0c2821a82c7015c05d803f258e058c72f4bf997f23182a12c1b30b2a2ffc4438204a84306bc11a533f8a3e4cfaa0fc1af036a3e1a985c057261541460d781bb20a14e1e0eb934703a9017602e93868a7b14340d2853c9c13017c704541d83fa0632a0dc1bb036a3e2287ec0c5060e081c0584e5d8956129c72e4e818b2216747404df388de118c87e4d539be613646a9541382be1e2a959c64525654b0624e92c0a82306c4924525f890e497aa07c51110d9501e88e84731cc15016286850b20194e2625e805701864e22a01c51103be05ea9fcc64505fe0b628c8c057018601048c853e586ce0d8c0c753e18c8a19a29ecc1d90f0615d29e8c42d1bbf021c6ef83ec9b6b36d407f53cb80ae4f260609134a4430b6c91082d698c3166463053a5900a4e929dec1d9276b167c66653a59156318a9c2c59909524f9a9b9d3e7010d082625e8209016d4d6625e80b8a68f039c0c853378d9e1b742ef5251a49a4942994c719027e0e726f8c4b51be14c8e37e85dea623056c3c5530f8f0a2bea986c13302d54c2e06180b484c303341304d11837a344267ec0c119f929ee01c8a7aa5ef066c99b50ad80fa42b26e2c4ad1b892c3e5878218a5d7144498552e1893a4e928e2c19b238949e603c92788b931ba42e4402b8b5e00aa961c41b27b1449e01d91268d4310443504cbf808232fa6b3c0bd1acd38c62028e30985f180c61751c981764722952c3a727a144b6100912ca11f068484748fb8c0623ea948c49f27691936326930ca4ff1c041bc526d826e367a7b3c7191ecd3c1637b8f04a4bf124c337523d8266087a919c51f0382156290cc40f0635485631a8682a21b13448114de79b8e118c6d34261808244d40af81bd221a379c13050238082057c81151e9806e4c448a051d98b3a13121aec35d06b200d414051bb829203e28cec1c52585458e98780f8a2c31f547ec510da2c201bc8868070a2c3016c02c9187124601d28a7c50b27f944d602092e0a25f0bcc8de51078bf618aa850c3c70e5d425e695923d1a95417e1038d00a0931c04921504380ae00fc04a91c9090e058c963501d804e0b5a80cc03f05be0324049500f831612440594177817a0b8c0bb5007820a00a2801c64526b14006285853c9fd7115497b4fe98e02472a7e9c19526e53f460ca93229f2b45ec4314f9388a6142c257886c9f2315ec3cf4f798a4a47627bbc64505ad061e0c392189ec712dc0514f538a164d1a6f6c057018637b279cc1e726511a8612183a28d371a84249869a9e6f039c0c44f1f8ace055a089c70702264d1278ec6e90c1a3c561d8871e9e270ecc0b64e03880a380a783c065055d13ce31284f29db70ed4764c70106ed3b1e3eb83c123313aa608581d0963f1bb458f4ea5883a1e82751c7370f113a5e1c187f90e8d342625c8d089d1f00dc041921526f93a168be828084cb16ac1324e318e7e1e22702c1e72031380e39f85690f111cc637d87309bf70134027881a9beb0eec1bd473187761cc26efcfab10113766383811523d136d698780869b5f36bc79381df1ed536be0f681dd20bd366e22a839a9afb25440144d6b8f7e46626b4c3c10f9648ea6b3c1fd037e4b9c04a801d090e02ca0b1c41b00de01c49fc900702c60a3c1ce4d65838e08626aec329237602126adc81911a535661e1839c9aab029c6a7d397064d353621687610f79352e0d880849a930c549f04d478b1e16226a2c32507520c9a6a0c1c7013534de0dd8084861f0c3c2e94d318386474a697c83505e634b2162c4b7058934b69cb83249a57167c2624d29892e1a8a692c3c3057d346e1dc83749a1334240524d1780ae472411d80b09a2b401429e4c0d85be3032689c04d03c2028a688c0e7231a149c3c08d0da5fa13ac08c4d09902e240434244c38be617e436e88c509860e4c292850299fb015c15b82b1249a02c2130c1ff04c133ee24f81c71b9d05e6004817883f703ac0fd818a99f30edc1ba4ccd8366081265fc0e502b6047265bd1b1010931b69f3914098c71644630c4a90989310e25584a921b130ce1ad840310e930be1448c2d8b7617aa611c4ab098930664968788981b02fc17f8c0d012e005400c90430169303617f8487091a44d49c24c038a1a066c0bc4bff836616542858dbc97f33ff432b4be188fa195a5dcc58b0ca9)) (q (ReplayFast.packedGroup 6 0x523e38b87130c5d46de32591b6a91b1ab41808352a917466439786f90ab552267d38af121f1403e1b0900ea9071e44955c301255551366df801f22ed502e3af842f07e9044644a8111273a37b403c84512816520ca26863528df3d4c4779308912b50ac44a530b88c63e9a1ebc0c500ae02c40fe930b092643f46f6807100320b741eb86d70dba51bc2f9829ea8df5214a37548788821adc8bc548586c60d9416e500b8376068c8054da19b42119c681544d82224e746f6944ca9074e749799408a8170444062805725e60aeca098071002e5024a05944da24250a623190f6a81700dc2288635281644647da821328d64022a05c03708a2118c8778fa728d6084c7fd5409a236118c8784e73a24211c4739540781c23952736d11b08e239b2964c3930bf5396e31a92c888e711cca0584651ca911ce2399408860b0c1432e42fd896e21b2088c111112a0444a039429019a01dc8c9815d02ca1ab415d80cd061237346e4839d1bc20bf472d54299ca6044623181111caf00dc041880b0b16174472b865ca80f044436a803722ba1744041875f289a202a36ac0370ba21b529a2c5e10c5949be38293449f9f06ec7e752298e2a1a6a8d9c50b0a7146062418538a2af1d7c57c4af18c6a2bc27e5c15f00ed2bc63af81b524dd08562e8875f0cb9044610a811115e211bc44a4af195e21abc2e880371f96020a578c5d10ca205c40668af0a26b50a444a4fcb9016162c9a69156912b4474370c46521c114be38987150fdd08560888215280d0c1601b918085fb0c241824215822211bc37041118882194435b939d019a0aec8bc8fcb042a46cc03a815f0a5e16bc08882fd24521c4c17d8dc9230d14be2e8803708a2448431a84b929022254297880d226a3edaa40d37d28ff446426c8fb4a8fb002ca20c3eb050144d60da80869f9711049ce80cd0d6e45e41748037042a12b4041880b1006162c429880f014a002c02385d1050244d4180934d06e23f2a10ad39d019a0aec2e8944100ea3dc40af8635042a3c42a20d39d2367110406686b7057646ca9cec0e1273a3982a1fc8c50dc514be03c8893111622542c5886d101a196c2978086a73b03842318e54a5cb3d6c2318f4ca49f121c2c2524da4521bf431852298c6218bc2df85e0a32f174432d5001832e077ca1f454b8eba152a772c70d0e1e1a02081c1031b73422465fc46320f91b5631a939c8b37065c9cf410382061b5472941038daa040c88f44cd857a0ad492680b1103e04e607284ff0da613341bb8cbe820704e497986d50206446c2e893cb1f6a166c25f92bd03b207f448fd04d2011166e8908635042b06d448b4213833a49cc91441398daa394c08180370daa447c041880b0b1636e402b86d50206447c01b904f0106202c2e8831522ee49743258807111e4df42688809108a214c6e48dcd00fe3b947da804120024474486821322360854150806b04fe0a0c13683690272047210ac057062a45dc0ec8dc91b9a01cca20814502660e742cd841f249e448a109c057121a0c548bb82150426247ca20839ca003465c13692e49dcb1b5488f8103006e020c2e8880b062a214c03f92e504da355a5f0c59520011b56081803717c2118c772813d0106202c2c586d49dcb118c23892e91ca92f862319041020604f4a1580370106202c2c584630daa00dc041880511563184231880b24b6162c25f90f10ba24c2432e8be10c661d54262858f0b4643e435587911dc945562379154a36b18d48da547b838250baa0ec1c10a3e507289cc4af281d18f631e9138827302ac09c82dca5cb192c875c2e705ad166e2cd8431046d18f623290ea8a1f18f4287886ca543147c0c852158dfa1782439c4ab2429037606e80db10e5403e1da839c9cbb0d8c1b292b49c5f0a5494741039c5e394c71781032542359c804911f25e639747178e5302064b949504d67a01e359a72ec07d1cba144488d54458eca4f2682191209cbb446c72e9120a54338bc7755273896a503a72ec4b5271538be081943508c611c4939947b254200fc80780611c5e397473994451cd94a86238846328f649cc6b392a1027a395402b93c908a243c487790f71ff63e9c2c8944f118651e29f5d47927d6486a939c46308e2395401f80bd00ae4a6c03781650476373c9398dad25e151ee9798e549243486c490908ea01f005400b80bd03fa06fc80754798a1a13640d0853aa8ef11fc2c654758e321c542c354738eca1972104c0bd062a0822972c0bd25c951c6680946fa30e01d2a36c1c10aad51ae0fe8dc2a8d3044c1bd87010aad519e2078444a8cb10b482d54638e0613aaa30c1491f69517e31a84b110d921c631a84b110e1463e26b84d3231d24860ec8920a8bb1f94224545b8eca410aa2ac4130f41227e44183f490e721cc44f53d9897e0c5446893d90171511e2549446a4c34984a2a544f80fa513aa2cc5990ae9150e26488b50a85515e3b286598c6a196289fc765036644faa2ac49f039e156aa29c8e528a32444391544f8a1a5002a26c58b0cb903ae0758028a897174452d54498ba22bc227bc4a7095242020a3c59f213904be02b868880a70364029814709ee04baa23c635281d050e099839c81cb056c0728142830b02d42478493097a00a416e80b1027304e40c2544383be4832a1cc1ab040950de2cc926aa41b066410241038206) (q (ReplayFast.packedGroup 6 0x3b5a05fc0bf020502de25f80b6a9af52c433854d585e649f205bd25d0c960c5400f8021093602dc0c392b4a6ef12e49bb51e5802e4792a69cfe320ea07b479554d18d2a10743ce54cf802e007403854cd803e006403854cb81ea3e72a64c41b06354ca620d9328a47f0cbc1de9466991b00dc91f845a991332243028c8c9a5b34b405254c789424c5aa62c0411a214da60d69368a30707b490d918326f5530e05d8cfaa5c71dcc9715317837e4c5a067c103019d53069c39300a97f010c98a549ba66e19a2a41c04303924c52a34c831101e24a29b5c03708a201e4286886d10064daaa05c2011b854e0e25d9482a22f025c00c92208a4716b488b43cd8a42148c24c84bb0f221a9c1e6866d0d321dbc9c1513f8b3e34ac45592c5246a44fa9acc05726b1170614b85c10bed44f60ee937a8cb744f432d4abd824a30cc55e53f98fc2187c39653f387821bdc3f1872ea7e3497c34f4bd397da2fa43d68bd2826b04cc09a80b2a7cf4f9c8a5859122454f9e2c9859722314e5e8a9911b0b3a450a9cac0b5083602ca9c8c49d0ee60f329c4c1c9262d4e160e480d2a6d706940434f6380923d8a9aac6f90e5d4d466d48d8686cf01041b0836702be526a9a5c4bb25f5475625080bd23a940ce0e09032a69318fc24e93c0a5a701740814e5d85d239728a7c591229d45de25f917725a602da96fd25b064d0d961b2836327e14b0633385e0a53b4e5c0bf529386ca0d8c9f9528d890614fa8cad18927c5355e01c8d56a323127c9af5135895a34aa87ec80f115234aa1c8c38f07220d8c1b3818927224f92873d395100542b61b2836305c24fc2683c4711a0d2f069628bfe974b2f041f08ba4a077036c97b50338a3e4f927d1c103094200fc94e4ed78bae4b0275bc3890726111a73ece4b08de39f26f6c19b2159001e003800d280135b66b6911a9bd31c143714d6d8b2a4462183c05d01c20c1c7244cfd84f24d3258cc785163130364558805277d145e43a851696fb175c6b64af188c639221abc3b928d102861ab8463014129e61be870514f122d645a84dc94f32bdc1be8375076e18a436885e7871217ea2cdc4bd2691028602e80a11c91152e250936a889b2ad468d8a78885314340cd854a86af42cc183c05d27390c0e1b8940a856f1c041be420fa7ba42ca061c42921cd017602e83571b25017602e83571bda432202ec05d06ae363a02ecc0d041e0c1c02e90f1060e030c76e413985c24fe2061c20f01860c1c09c82b720823fec01a8352856f0c1c87041398606083a061c05d0082015c06190fd282637a449182b7251a04e202ec0c3097a01749c4838726a10f5e40180848607030c02b80e700820c0c05a80b1091e4b7c1eb4307841e343c18343d781864d521a9c59b18c10c1e1ab919121890c0e020805701860c0c183886f226a248a107c20f15e20bfc67e83d6842700d4109420f981a083a1a7c5a30989083e226903b06ae179c74c8ed705fe0d5c0618057016a12f476980b11d6e318445588311fa63aac107820b1246015c06180b1041e0b84a448353069e006435a92928bcf1134255835715e2015c06182ff016a12f42f384691f3240cc8ca90a88bcf015c06180b5097a0d5c7d1444d86ae3b3481a8f9b15e240ec85d90a305fe0d5c0618057016a12f485b80b1035207641ab90b90bce37b48268ff105c24fe4a448181089a2df2966c493090e4b328cad385010140ee1ab8af1269646542558fa32076172c9a6503b91f2162c40688ad207631842349032a0773e84769808120753e8e76a8fa3207a435c040859927cd52de4e6827913b1245e2e58916a69742e476690351f36172c0d4891695e330345784505826e1412578c3571d9e53049a58357297e52dc1ab8f9d15e2432aa60d4c106ae3b3aa60d4c106ae42caa60c3571f3a46541ab94c1010220144558c61218553061ab9036a6970d5c9a590c6a97f00d401c8e98a97b114c2424e85836a0dc47428086a9733ff49a64357981a0d5a887c46308de443a89bd155226e119487454b785fe521a8cac4bd23290d5e1ab8eeb06ae50d2a44c2ff2551520622b8489092e19bc991866ca6a711bc77153459a3601d275fc1991d7d30e66448c390c0e3232988c13325b13e060d181bb1f0121be98893528ac3158443740af892202bc0c85293874601b289ac15b00dd1b86150807486af1b841ab9134922f18d448b46d98e261c5c36686d92689464e9f380829c4312442438e21252615621abd34b01860aec03a9193232252e401b80571bda04f417f80b501620d5c24984bd02661adc2da816b070e086ca4482dd283e06040438807111e5204a5b937ca91300dc231948928512dde5bc8b450ace2dda1abc057018602c41ab8133077e05aaa5dc4d91f4d52e6a5c86e188de1b82a5cc111027a4d2c89a40e989ce03a408c5147a722063a601c4d9228d24a60ee8929180552de2688e20a96b079c11a54b3834a24d2888c5a3222152c66f29220a95f2bdc08e54ad8b4643e2740c6f50ef539ee7408e750b2e39eaa55c2e10cdd2cd601b81bb166a52a63b092eca94f077c78c54a58932156aa51c33f06660b5aa50c27105b9527e2208350a93b039ca4dc1bd022d52660ee8c02a92f1da437154958d66499a9fbc4b90a2207b49fb549383ce4dea999c04100e24ccc03a549188261a7a21ec43d06a1) (ReplayFast.packedGroup 6 0x4e5a577c6d306ed2b963d38bd8955f042c68d46cd8d9a0dda34bc489092a1552159cf371a3506267648556830b0ee41bb82b30d9a2b9468d810f06860d340858093020a1b3c369805f07720d845408aaf201e0624323818504ba090c22086ad0f3a0e6c2c38c0511ed062679b818f04862f940c4418585662b9468d818502160d341a1869715012b9668d81130e020acc19b834300be042c16c8437891a5292159c18500be044c1dc91cb0dca1c0437d87051a3603bc08582b30a564cfc2ab825d086e2b945f48bc517ba2fac22c84df1166244c38e87a50f4e0e8c2098bec95cb155c12e8c5b0c620aec0b749238ade055a21bd1cd06824a42159d1cb0e0a346c08581050df6061402f82b304b20d1c1a083350c622dfc61c818f09320b62159d1cb0e0a346c08586fb0d9a06141b08437086a4a1ca0682b30c611a5e8a281a7203510de34b8d1b0216041408791cb0e0a1bec38086cd030a017c08983b906c22b9421b892302dd2b961d18aef067618c416f83a3082610840a28aaf17a643745728c3a95df19ac0498aee8d2f472c38281131a36043c08586fb0e021b3402f83610d2e18c419d82b30cd6024c21b8aef955e098c5c146979a36042c08791c1030a09742c78421028a2bbc8678ed5207a06ec34b4aef830a09748e587050226346c085810500be0ee40b78ae580ba062479b8c5b04c5248e491933295432bbc572856f1541317676387e30aad316e62d8ebf1d69316e0d181af1fbd31667fb81a31da9315e38987150fcd2e0e3be8b8317d631563b0875f21a12e0e3be90d51706437a629ce7521f6119c8664c3998723f7c0d39062987741ac8af8e831e124ebc2cf913a987306cc0cc902497cb12447044ab3956618143088c58831310440c44af38ab616da56fc7150826403a559ccf50c1231720c4c189042d2abe20884351e6e191a14cc29914d51e4e1dc816a8987075c95081d085630ac42618e93034e3a82261c19f24010ac60da8f80830b017c0c282b088db11b4300860f0c16316a236c46d0c0a182462b446d98a6184467742d585aa33b43028cf085ab18043058cf485630ee41bb86d115ee43b42fe82b1067617dc64486010c16323a158cd1b02160ee41bb86d11db62bdc87685fd0bee11b41a184c3187106161dc8d1b020a043c57b90ed00be0ac4a6d818508da0d0c19b82d51a360ee48768af700be0ac413890068987130c2ff860d1875130e64b8b8107c631c217dcbe50c062da214bcbab17661eb45db4189a28e06220c2c29703090ac6013849705620cbc16e42b1804e0084158829f066e11b2158c29b092e0a7601382dc853318344e2405f8772103468d90ed06ee2bdc087810b0d9a1b3c80793cf04e20a642fe82b105f60a7424780210912125424b91d705ae1a8412183410676017c14f821f238e130a14ec271020a043c80394db053a11b41a68aae88db31548b68cf08563346c1dc844302be11b214cc40d1a360ee41bb86cd201e1b3c13893cf021604140878edb21da0ac4221844504b2090c0af92e723ae12542458499200e0a6416b82e70cd21ac4a0642b1881a0ee41bb86cd201e1b3c13882fb279e346c57b90ed06c21e4c7bc816f05623784803849705ae0d049994793a01e09c417d810b020a043c1b08ab304864a1c8eb84950932401ca6d82d7053a0d0c3c94ab382160ee41b0816f1bc20174803821f092a475a0c2c29d200d017e138805f030914d629b853515bd2abe55786090c222bca557cab30c0a2aba5c1c76517052f3e803849523ae405a5a7cb4f179e2f342b78bd8979f15a42b38bce969f2d445a7856516b553ee3a493cea9f353dc5458531151153de5498ae30a662bb2a76c05f01612f263b281b909b22f22803c10f200d536e14894eca9930a3c05594c8a92f142c2c89496a98b057ca624d7380ea47946b994daa6cf06b49b354f5838e4c5296ed18926413ac601b92dd26411cae3958eb10dea19a29d7d3af036236ea89ac4ad03ba028c40788a9226953ce01f80bb012d53c60f393769ab312fc02b831700de01c49ca81351ab153be8ef869a844f0c0411354ed851a00a2a75c74b0f3532362e88c8ca92f13649fe42838d620a0a8d5c28f06353c6e25f91aa9b5f36bc7ed8e051e35190632282d885070a0c320876f0bae19aa141c66d0cde175c2ea949684fb00c403340058506001413e52218ea248829a7c5cb218915e62bc934e8cb74b1491a865aa9d31b3c36e85e098ab53a462a85ff18b153a6306860719d9539e30e8fd6a9730e4c1c382bea65307f495e4353806e0d4a643c0bd016d320ea5c8c2298ff0edc7644c0f851e4ca2603c25f088530166028c7f180e15bc6434c05990630142b28c0e9907159c2b48c82a9cb4c849d18c60a89b02ec6e752e3893a4b8a68bc0bb1a2d50de18a944ca273114c89c5427847e509a029c1e300a5504e1119436924b12e449253d58b564f529fcc3c127f14ede07393b69c5f12ec71740e580b20392961c0c12825133e09992c2827704ec2674d719b5235c23fbc1a10fed09de01c82769bdf00e46f7516f897645baa71c74b09354da60a49368a1fb129c87e8d04a7ab14649ea54e1837e4062a6fc0cb0392010c8e054dd896e01ec407886d001a4c82a6dd1e525b1517e229945ea38f12ec8e354d9862a08449ac5469915651a44544ed78baa)))) (q (q (ReplayFast.packedGroup 6 0x42c13183b921da0fdc57b816f175a2d4c5f18bc317be2f442b4835705a105be57b83f70312042c13180150d9a104456f805f02260dcc0b782970872074c5728bd486e71ba43798bc686d32a1421b8a9106a70b4454a416f95ee044c02f8adf002a06240858263077213841fb8557030a05bc1b4815f06ee0b9c22486e50fce1ac477e90612036451488e90c50b3e0d4c1b944398da62fca1b4c1890216098c08983f70aae005436683b9028a0da40b5843908d91b4e5738bd705a22fba236d0211e063f348a580db0066458c8a0416f8312042c13181130aae005436683b902de45cc21c94f922950fde0c4810b04c60054366841117ca2b7c0c2805f04ba11b422487a50fc62e3c1dc90ed17ba0fdc5f586ef17d22ec45aa8bed0da62d9ca5c806b151d1b4e39d835b0da513860c4810b04c60054366841115be061402f84e10de2044c5ba86f316f22d145c28b710ad20b4457b8b8085a31eb416846f188da2dfa270c1890216098c00a83b921da2dea1abc6eb0de22fba131c24f1d51042e557810b04c6097412c91cd06ad098e0858185022611242708c5d04c513863ed846d0aad098e1dc810b0f2643b48e6816f00d65054318941883b70ec40b6410b87723b2400a8adf030a042c224824f04b2044c5448449049e096412e8a93255e2a2c298914b03a71ecc3d48bf08217062400a86cd08220fdc1cb8adf030a044c1b087a524ea042c0e980ef151a076c5a68b590de2098c38e8af716ad098e3788b5b1222244c91688b31d462d542af846d169e2d4474d8531098e13820edc18906c21b341cb927502162f940e983b9022600545d381db17162e448768b8d08b21cfa0edc01503120d84366839724ea042c0e98ba70772044c0ed90ed04c62a4c39fd0c10eca431a369c2870e1a0ec478a891110ee48b443583cf03d63a8a0edcadf002a06241b086cd072e49d408581d3151a2bf45d3805f030a2f941fb84110f4a2e0c8e483b900d643b41ad810b02260ee41bb8af70da61b940ed873f0abe15bc2b485b31d362f320edcbf117e62f8c5b68aab0e163c741438ff303b6247239fc35b0e1a1cfc718892b125a24bc43c91f3079e2ea438e8b6897530a1c78a8bef17be076c22c8bc683b7076c43a8ba903ba0a9c8154ba99e921d947a141db83b607a47904ba7821e4c525c1cb49176a044c5d386f1176e0ee41bb8af70da62ecc5c18ea3125a47cc38e4b838abe15bc74d8ba895fb0d84366839724ea4c72573cbd716b215a45f94aab979611645f14a8d8bfa0ee40c483610d9a0e5c93a810b002a061439890ed058229f253fca8d1522183453f4a7d94fa183c95f4a7d97be18445b141d386c21b341cb92750f25042e08581d28fbb008c16e4189955e06222c3c5950b2240b2246c51f0aa511b612e945c886f2a2c53e856915290dce5ea8bab17b20b4638e82b3a3f238c20c4c05f0d9a104415940158d9a104402f8193056606240c2825d08921f743f2819317ca017c08983b908da0dcc24b848d05a2026c00a801917a50b460898189030a097422487dd03260dcc21b848d092e0ee402f8be50fca11b436690ed1a36474c2c382d1200d161e12e84490fc61f9403494b915cd0dce1dc811300be06145f2818904ba11243f287dd08da1f8c0c986cd155643b45768587093e0dcc6e7806b0c625054834819920512bb62508668955719441dc811300be061456f8be50312097422487e50fba11b43f186cd082243b45558aed1a362e0c34f8afc9707064c24391d3017e034c0358ae695fb0ee457690ed06d20b74136801f01722e0c0cc81a7205e419c57e8f28970700f42e8828122f623cc9a6901e95fb0bcc2e88ca695570ee48768193093e0dcc6e7806b0c62505447b8199203523de44a903c88db064c32384371c6a43b4942418983261b34208805f02260ee447b8aab1e6e11b40c486468b0f161c0d981a71fc12bbea09905c8b0f41940cc902688db23dc02f86cd08222aac7f4818508922f9456f846d0b0d2a7e05f80d288db0ee40b783b921da064c79b81130aae2bb454f806900d611b43558aee88db1cc461c846d0b8217dc22b9006953f064c8e98487091a1a7c2fcc6ab1129161e0c981131fd2155c02f86cd08222aac79b818511ee112456f83b90bf243b454f858715d92a7e0c981130aae0ee49f4837715ee01ac36887e70bf61ac42368c388b0f0ee487683b906ee2bdc36986d10fce0e6c2fd86bb0b0e01ac31645878b0e2a7ca0445f98326044c7f4855700be1b342088aab1e6e23dc56f8185077217e42508a9d15da040c069853506ee1b4c2808a9f18a517e60c985570892474c06990ed15da040ca5c85f915df2bdc3f345f98fc21ac42fc8c3895db2bb481c81991fe917e62fc846c95db06cc0d38fd495cf50543188c3895571e4c47bc8f71a3514d60c9853529ed2a860dc81a71efd23de02f8adf0d9a104412c843918764abc0898aa111ed2a9e0c98ad529ee05d480b4aa18b0e0ee4577839a953b121c245858891ef064c79b8a9d11ee4fa43be8b8315412a7654f8e9b0da61b7c3bd8a9d15432b3c1f18aec953b2a742b48ad707c62bf254eca9d154e2aac29987ad22952a7e5508ae71556159454f4c3b8326044c1dc818895cf159c2b48ae68d9b0ee43664be58772103c366c6cd201d2f4e8038d1a978b11fc2c24b83a7ce) (ReplayFast.packedGroup 6 0xb8c158857d05f62c84583817483f30d343e78413176235a475c9223059e097c12c8445073e53443ce879f0abe091c5db867516862c4c04781f882eb05d459141f985121a2c33a93010976157c20987cf088a0e7c1118d6917621c54a0b82dd118a4a5c72c8023003207e42be8189022e1b043be85fd16422c1c0ba8b0107c62c9a0bac40306b61c3c0928875070623b445e883d0bd207d4363817509f22e5a583c40306b61c3c583812510ea0e0c48e883d03ea05d41f092a517dd2c1e201835b0e1e2c1c0968383107a07d40ba83e116192c1e59c8b3b160e1c0c8fa8b3696430a2438788fb11da30cc092812d04f22c82047c08f0cca4a5a589cb1316c62d7c1ef8b6896bf100c1ad870f0bfe0f7c57f8b5d024a0a2c5d74b1396be2c4c6238c3d051608925b1c3df07c22dac10e8b6296872d945a183df17e92d965b28bc707be2d4c10e9422978f30545a3821d17870f8c60e4b658c0623ec472891104f229fc60d4b3d8f3a1a3c3cf855f29a226ac59e8bfb182e09e46144b3d967a2d941ef8c44967b2c9413c8cef167a32945978bda975f4dfc9524b25993a33045cd8b25165f0a1c11249ab935632c45978cd1175e3134664812512461ecc6698743043a09e46654bb78e9e477c48a879d255a14940128bb7248d26ae4d58c210e9e477c48a879d26362ede047866505cd2ec61da844485371a6414d869e89cf12b4a3484c487f70fec14383a926610fce27384e907e51da635887690cd12de621581af1ab92dc65bc8b7088b7167422d9208975b146c78d4a8d851e2a325d4c4ad23252e4697186b117212e9e12d807297232df497042038406417a5c7c6a52789209e2688826971b30342624b8b901e18d4436800d23492e0e35493c48ea31b7c367875124152e060ce81b7202d2dee1c58387043d0566921815896f32de463c87a718ed2de63d787ab192d2dc664d8c7b0f6a326228dc51b09223b5a5b6c40d081e4ad25b3c40d081e0b725adc6ff09d52d663b4876f1fd52d5e44891af1126162c0dc87650a7e120c32a430d84e20c347bb42d985c6191425f83151eee0b6400f80270172061c5684b518e020dea289c51320b12d3e145867d11c52d36208821e968b0b9492a4afd85be5232184c6ad05760334184805a95cf4d3447788f9101e20348d2800101052b9617092cd23592b7e31a93d295af0aa46974ad5a96219ba569c1c3297d2b4632284a109351f2e3e5879c959f0ef414782be855b0ab46974acd896e0bcc3c2868684374e5410d4aad85c63dda555c6b125952aa631d85ea954f128417194f295330bcc47788f90b16001c4518401115a249419387b118452a5631f85b30b6e2a4e25d86a725f50bf603d82fc924703c40a891ed163d22de3758923116e1c82548c3c10e5901a603480d4951b106c0a14a8b8df24282544c12702a92a1637d8df494ff1ba4391437f824a08ac1bf4a7da9d647fc337492f8956476202dc92f00b60164a38492f80de01c415a9186904f17141b947938a9213aa39fc54709d51cf631a84b9114d1cc60d28d428de7142c2c88b728de34efc8c48f628da7019400246cd8f223362306c24b0165161e17984b91a59155e33187a7145d001e255863511de228c77288f90802203c1798925234a029c1938d4507fe001c2b68dfb0e7a306229ac7af12b513863028a5c88db3f742168d4e88b73ff426244398b02107c09f879f0dbe140221bc407024a21aa1fbc69d0f390ee68188587205d0dce01b921f08b50da63a98fea86af0e4c16042d1881e0cd42254291881e0cdc225428d87621844391424388261f2c22541db8c7e4fc20c4c74d234d06167558ed103423a620b7c0d525a60342087c411081e0a5a082c03f24a901a606880690171017e0f693ea808b122424b8670802b06141dc80150726110c12e82590486093c02f8fe91a36044c2ab828d052203bc087810515ee011429a80290912474c77c81a3179d0116a6d8d9b130e25f44ca898b13120d5c298812d0089017e1dc8ec915ee0ee40c280150726110c12c805f03120b4456a83b9030a00541c9844304b2017c569816f0772061400a83930886096402f8aad0772061400a83930886096412e805f159e017c0c283b9002a0e4c222844304460964121853715321e940ed891b11b216942b483b9030a00541c984450886096402f8ad70f9e2b42168c16f07c60b420fbc55f03ed0b461dc8185002a0e4c221824304b22aa40b7805f030a0ee400a839308860964121824f04ba044c2ab8d1b1e6e2a9a0c4c3b9030a00541c9844304b2044c571816f0772061400a83930886017c08982590311074e2b4840b1d4506261f18acc82df0ee40c280150726110c127825902262a241dc8185002a0e4c221824f04ba062457b816f088a090c12c805f03a61f3c54742638e3a209c2d241d395162a443aa835703a5062657b816f030a005402f83b90726110c12c8243088a093c12e811315261f1454582d106d105be2fe873123c20ee40c280150726110c127825914fd00560b785fd0e6205bc0c280150bfa0ee4160410b931a00a200ac16f0312042c131801523c229f217dc37305f62f7a1b9c37316c617fc5b243738c0e18345ed4353891e34a20b7c3b91d9205ba168ca890dd62a4214bc0570161074e21b8353150905be089805f15be1b3420880150312)) (q (ReplayFast.packedGroup 6 0x2f425e9c601146d2f465e98b718cc217945b885fd16ca2f425b8cbd51e0a197c33085e51666125c2478bd70d4648fc5b84bd7892e009c34a82d697ab17f459d86be92d325a44f44bcf979e27225c0cb8112812d9622b8b6496772cec0138bd506724aa25eac2e112852f4e300860913812cee59d82e1290120ae30389c48e5b125c244882b0e5a1bdc3344bcd979a299a5e8c9e113b6181c4d94bcf93721ed44e34bcd94ca1ed45144bcb94de29ac3d78a2a96771acc5998497092a123c59d838d072e1c4c38a81411b3a29bc53587850f5a1ebc6ca8a5114564a3c1258446978f0d044ac4bc5938a2f0e13c8a06976f29b453587b514552ed65288a6d0f6629aa5d9ca6f0f5e29aa5d7ca010f62283259dd0ad16752eae24b802705c20b6a59dc6b305c22cea5d2ca6f0f5629b259dc4970912009c22a8b3a973f13fc4a74b9b8c6a34225cbd4791fa208ac90d4b898036008499a4b818c0e256a5b5c495091e366c2c64b3f967e269c11789a0931f263c22e898896d301447584b658dee177a5b1c2930bf52d861e4940296bf27f45aec3e1141d2d269a18a20968727441ee89e2967f08ac1148a24939f273c1f089e2955f2abc4a34b3d928e254c13c894089cf167c2734b3b8cda19bc6f2920e9673003c13d46df892a1b3c36f4b37854205140364b33a2462cc692c90ca965f0f6450e4b2d8dd61c72595c01b08aa00940af8d0c9653261450783e3145d2c9e25e9304964b010406481c301251c8609383b323fa1c82591d4131ad923761c592268edb2e941ec83e71769053e2d288dd029d1b7e24e86df0eda482a590c4af00a2079c051932704092c765c08f7b1f3d27d64fa81af036606ac7504ab38e2e1c4c5594b1ba7da449a58ac7d715212c4ea3f90b2961b324464a87ad19091f763ee818e96134b740404a8d8cc61f4c3be43c387862a32583c7430dea1efc3bc4b038aa24872580c3bd069248ba57fc40f066a2b3e12c92ee800f001c32c49f5a8363a540dc8ebc93571d243bf496993ee1ed44fa49238f823c8a075c05901d504de09b81330b1923ee3758722918b04941fe886a917b1b9c3d98720865f103c197844a907b0cbc56747e18fc248c23a6c54d0fb247da3a5c6671b491a4e33182e68d1715442ee466583024be2326c0411ae515f61de833b088913e612792ee886f0ef419d8442873f1bdc9fc41f384be1f94167412b8e220e0c45d84fc813f027c09581f2844b03dc0798968843b3fcc7fd8463201107e69728f40831b008c95a41518e1e05420c4c0f31f8505d61e0872e82a30a2c21b408f869a104c3e78bb1059e11146b48eb92446088c12f8259048e0e7c5db81750e9a1d0c0c68189011e08740fc8151195a2eac6248b2b01e2181c09282fa82a305445c98b0316c20494303837105f505460a8864d163905460928225188232d430386e70f661c8c48d87f902a2067c810422581e2248c17d87b30c0e314210eccb317660fac66a408f82ea1d341a684130f9e2ec475c9223059e091c5db8d69043a08940479454844b1d0c3cb86bd0cc208945b48bdf04f22e7a112c3e307be331210ec189069a104c3e78eb9176211141c481750e9a1d0c36f9223059e09641238bb7073e0e2c12f821d28aa157c5db8223178a12f435e86bf063619842fe822509f20f8c1ef8b2689f32bfc5848279160108961ad870f044a508c201812509f221ac4888723254a1ba45cc44f985120a2c5ae4381824a30ca112c381044a0f7c5e1438187020a2414584f9187908763a6808f8d2a1a4c0478e5883130d3420987cf1d722ec4222838902ea1b743a6874b043a1d0c91182cf04b2091c5db839f04be088c6b489ab0afa1a54349808f0312126a2bec34d08261f3c5d88d691d72488c167822304be09641238445073e2edc1c481750dba1d343a5821d13561d0ca2a855f0d7a19940c4849b097a0c6c2be8c17164a311210ec68f0bf506264c783e314cd05d61a684130f9e2ec475c9223059e09641238bb7088a0e7c12f82231ad21e7ca68879d0abe1a3c0ba89ab167a171410e81890d1615f4660468b8d160f8c1f08b9a8d172f9c6188ca9165e2cfa2bec3df07c22f9a0c4cb63188905d61a684130f9e2ec475c9223059e09641238bb729a21e74047879f088a0e7c1118d690e1e05d40c4821d0d162fdc58a8c4f188230fc302828b0af91a2e387828903f21a2c6598b31194201941ac8125080e4bd2345c2890e1e181c3458b1d196a019409286e70d8f47bc391468b8afa2c0c326c3eb166515f61ac8125254a0bec48880f1086e2e2227cc0f105f74a948f6815083f3304c5a483eb184906260fc8189182609e460f418983120a24387867505f6333c6598b31194223ec1ac81250af90bee33a82fb195e23ec374945285f719d41ac82fb09f115f6203925289f30a243878675165a2c6c4b588fb080e491c476857d10ea04b459442fb86b20a2438792a51222239421b88fb193d07e63878bf7162a313c6258c41187e1bb42ff8359051610dca2841898c0e180c6674175869a104c3e78bb11d72488c1678259048e2edca68879d011e1a3c33a879f0abe11141cf825f1ad21c54a0b8b43162607e433081751fd6491c326818882eb1e7c5db94d10f3a023c3318d21044619d45a1868b26020b7400c86610cc60a2434786750abe008c0138117248e) (q (ReplayFast.packedGroup 6 0x6120bac3f71676112414c817507ee2fcc18782a100360084306825900e60aa4726460d803600842e9c071159516ee2dd85d314ae1e9c52a45d38f5a1ecc53a45bb94e229cc3d48a528aaf0084247825f0c1905d62e985d702ea19842dd85571666125c22b802708aa0b6c8ee89e313c21e9c4f245d382ea1a9422b8b3b07ee2f6c2fd8557061e0a8431645bb82ea0fdc18786630cbe3b6ca5b455797de0fda0bac3f7092e12242ab86690bae05d424b84890aae19a42eb83f7167611542e993510b76483c1cb84448b772ccc5da844906ee09742dd462994da281c1f589908ba70fdc59d838d070a0efc1da8feb0b772ccc5da84950912006c0128449244a097c125818b022e025436f82b11321155e4ef83f71676125c013855707822f8a2abcb3b07ee2f6c18782a10cce115c24786290b7617ec9c7840f0aad16ee187866707ee2cec209855797622f0c52d43f78f3a274460a89c315ee0fdc3ce8b33145e28b43d98a250dce0c3c1d8870b1826289c2ab8bb7053219441658691083a1a545078a290f4230341ad82890b7615dc4d085d31446100c467812d10450fde3ce8b33138628bc60a8af7145a1ecc5128557176e0b8c59d8497004e008416e891523be4fec2bd894b0d4a1a241fb80d08d23115c3488ea693871e744e14c158f3a27f43ce830f182609e45134c138f3a19845154bf5851221625f9cb3b20e12fc65f88a750f6229525f8c7b70f56295a5f3c95d0f56257a5d9c279255e282a534c7b70f7229c24dbcbe714e21ee452a48df84f2297a3cecb3b166610b4838460f8f6227149e689ca861f237c187879d23324abc1c283c5136a30541ec89b6861f1e7446f8bf505322ccc22a830f279a10749e1855f14d60eb43dc8a51021215dc4d68a47025a481439f8a3a861f2ccc32882990c1e1e745d98bf111be198c22b8bf50d4a3a9c4f083ad0f5e298453486e90b760c3a5f8c497091219b46098a6a97671e7446f8b330cbe2ecc46f86670c1e175c53fc49708ae009c22a88bfa3ba0b6a3cec8df0f3a183c14c89b917e62fc4516865108ae1154515865f1f0a289c51486e90b76174c45f891314fe25b41cd8a23183311748524a7f876629fa5f9c79d11be270e3318a2a93330f148cc473f8dfe1cfa46fcbf50f3a183c14c86511666115c4cc8bf317f62edc35286211f0a2f344e18a2d0aae289c5178c0d1d4a1bbc2dd87b31342157c2e98a2511be15dc8ed8a2308ba04b427e49c39666183c4cc8bfb17e6270c6098c1794e61eac53849c396762fd44cc828f0c1e2ccc3ce8bfb176e1a94010841d1d4a0c6c4e18bf7274e2fdc21680c120de11ac71c49c3885a41b24cccbf50f3a183c14c86511666115c4dc89c9179e1cb43db9171138a26fc4e186a50c3e058475289c11332157c2bb86ef0b7626f42e9845d025a237c8ed84fc97eb1e743078bf51372125c01382d705ba305c33189c4982f2ccc3968915138a1a949fd4c158e26125c2448457091e1d245438e8097eb183c24b8457004e123ca4282dd17ea1c4c312862317f64a9c3a48e8097eb125c01382dd05ae1e743078b3317ea155c48a93fb0d4a28aa2abca2d1462155c5154bf58c1e125c01382d716662fd46098a7314d61eac3318a7098271ed43d78a750cc629ba5fac497004e0b7414c8b3308ae115448a91df23ba4fec2af86a517ea31fc37f8a0714d628ec3dc8a51254a04242bb8911135a291c8ed8156981b2ccc5178a2d0f4e1ecc518816114492fee24b84890c4a188c3344bf7885a10bc815479d9676125c013879d077a2f8a5fac4970912123c352869d0c2e19a25f9c497091219bc310804497e3125c24486250c4619b23cec79d138a198c4d9479d8c1e2cec59989c9138a1a945f789c70f4e272c209879d0e9e26dc91d83b507c226d25f7cb3b07822f925f5c9c5077a28aa5f4c25512b52f9e3da87b714a52f9624b802717c7519c1cf844493b7008424780b5048e02e2307c29921890fde14c8b33092e009c01282dd122a477ca058761219d0e7e20682dc85332cec2fe83f705320e7c307866313c2182c4ed4bdf8d1e17ca5edc389239d2f6622b8a291fae26e24edc65f1666115c52c85f30bee1a3c1c4839314c211143d78a268c1f0e7c4ed8bd90c1e184452e4bd9892e009c2fe845707ee0a641cf89db17b217cc348866105ad2f663088a6493b70e7c14c83f70bfa2cec59989db14ca2f3453389c30f4e1ecc1de8a69149e48bc12f895493b7115c4ed85f297af115c52c8fd71381276e22b8fd70d1e271c4e487a713950e7e2fe8457073e17dc1c487328e5b27243d589ca873f0a641fb839f0cc6276a1cfc5fd07ee2ccc533839f14d21eac7568a28873f0fdc53382990bfa125c244872d14520e7c338808f12a91cb68f183e714091cae2bb84fe853317f41fb8b3b08ae298c7eb85f707120e4c396829917b21114515460184be25621fbc6010e562f7c5ed85fd0c021cac5ef882b0bca2cec52d8a6b14560ef45eb8b33092e123c53687a7266e0b045378393051e0fda415c82b14d52f7e2fe872d078228aa395c6010bfa125c244872b17bd180e30189c497bf18045ec8bdb8bfe29aa5ecc42116662f642fe8bb717ae29725ecc4210bfa2ccc38d8bb714b62f5e333948097ab1c545e8c7431fd52dc651685ff144d18065b88bd109c318042704bd189e6) (ReplayFast.packedGroup 6 0xcfc23b88cf0c0208fc0ba8b33092e009c26f87b50f5e17fc5db8a6917de29d22ffc5ff1665137e19f8477119e18040ba8b3309be17fe2a6870123d61ff226fcb3302ea08fc5db8477136e180424b802712b609545c08bf706720b5a19fc477119e180411f81751666115c22a84df0b8a18742ff8bb7136e152438488b11412305c8ee89e117022f7c13c8bcf092e009c19f48b18c3a137c2ff8601119e2ccc23b823f176e05d43da88b114150cfe19f8c1905b922c613c89c91162278a2ffc61d08ee233c3008b330a9a17fc399ca510f7229aa2ffcb3308ee187430088cf0a9a137c0ba85ff0f72282413c873313c222c619f82e7039a2fda2ffcb330ffa280452985ff04f226fa2ffd3cd13da505c38a87431fd61b940ba84571f0a293c14584571f0a293c2ff83a10e46244447293d70cea275c19f86bc8ffb1ff452b87af14a51ff63dc87b114e51cce4df87b9138d187623b88cf0c0205d4599861d0a9a1bd43998b070ffa48c44df87b113951ff64cc89c48ef329bc3d88a508e67187430088cf0a9a137c23b817516661cb65838279175d187626f85c50e5a282c18784771666115c22a84f3174a18748ee8b2e8e5b137c396873317851d5e13c8a008e6705d426f860104f227345c089468e5b11dc39683e7140d1cb626f86ef08ee2ccc3db88cf0a5618040ba90c70eae13cc4da89bf0e5a0d642a48bf3137626f438884c909ba22c42e387fc89bf11dc4678601047e05d45998457003600943bc84df12322a4452f8a0313821edc3d58a5b149a29847c286250a922fcc52c8eb3146e29144ba811d0e6524665db8bcf113a297c3da8a5c913b18840b8477988ae153428392150bdb29343dc8a5c8a0f2a4452687b1160e298226fc60102ea137c52d8953170252da26fc601047e05d45998a91176e137c4f08b8112b5137e599817508ee2a4430087b5178e278a23bc8cf047e05d459984950912115c26f85c50bc205c454886fd0e0a1c0c2fe8a2d145e2edc4fe85530f4e1ecc86386210c264a9451889b91452244448c82890a0e239444e85ed190611da26fc8cf0a56180411f84571676306c517854d0aa228945108c1513723e147338a29145a2dc43bc89fd254a244c459837109bd305611f8a27047e18044678c1b145e15345128c150ef308fc0ba8b330e022bdc3bc8a2d0e861eb45184c1b82ea431c3af8b329833107434a91aa982b09e44fe4b3b847e28aa467cb3b047e233c3148a2e8a0f08fc0ba84550bca11743168a2329d2141a59dcb3302ea315459d4c1388ba298a5f9c4550e552cee3148b3b0c022ccc53887af14ea08fc5db8497004e2f1c5f7cbe305ad2f9638285e097c7125c01394d10e9e0b6a5efc021091e02cc05a869502c12f1e599823f176e05d44ae8b81811a0d141734a6994d229545db8b8104aa25725c0cbf716db0d144ae4b3b8c522bdc5058b3b078a1874397473381ea11747cc461d8036009437c8a3f0c3a25e4a5794ca8c3b0f1422a8733073618745248c1914cd2cee50581751522297c13c89c8963b1be42754a9188ae1bdc2f0462982ea1df2300c60102ea18a430088cf82ea315459946298efa2652300c23f130a2ccc24a80250aae18044c987b90f5e262c4cb871502121d0ca0b818b1fd62454380898307b22602300c23f130a155c0ba8b330c02262c3d88b07132d180611f89850aae45844b08547130e009400d8119255e532c4c0455796661254244801b08aa00944ca855b0f6a264c54592af0df20fde08b84ee847f155c4678601047d0bee5358a6f0f4e29b211fc557166618a417d8a9107ee08fc5288a6f0aa21ea453643f78aae05d4599877d18aa29b211fc8cf0c5208fc24a848f05f62a442c4824f0aae072c5428a51135a25dc51d8a0714de03d42b48fa085f7155c4678629049e08fc11183f70bfa05d45998bb50efa072c2a891fb135a25dc5358a3b140e04941d380f505f52a464678175160e0f04244862904a62ccc24a93550aa631544ae46298aae256431488cf0036009412c811725fa0ed41bb49db8f5a29aa314c175092a122422a86290efa15544e1c6ff09dd248e1f58a068c532ccc2ab8bb5150a18a2467c497004e233c16b855708920cd44ac48cf8892155c5e348b9892e123c20794909057009c6df45578aae1e7422446df868611222abc6df0aae0f041a18be48dbf125c01386df0aae009c1e0849728ce0b5a2abc82b166622e44ed8557081e27844eb87ad119e1a544f248b99056125c01386df1171233e3d687b313ca248c4f148b990562ccc5ed88b924321a544a189e113ca097c3d689d6917320ac24b901c90570d0c0ba86bd07ee20ac3be88cf092e12542448457004e22e412985550dfe490c2f08b6d05ba15f4348862c91730d0c0ba882b0efa006c45c48cf8686006c12f88b99bba0b9a415c34302ea2ccc24b8489004e006c35e882b0b76023c34a82e7012a06fc493482ba18e097c3af895c8c0715ec8ef43f787ee180c3cec343092e009c36fc33705ad183622b8bde8c0705d436083f68bef2e044aa43f792b20fdc16785f7018e2b2a2fbc45707ee0d045ed85f702ea183453192231322009424a82cf048e062c24b802718b2180c91f839f1171180e301882b14b61bdc548460d86821b021fbc17513be0d34360430f9392297c13c8a0a85330b4416b4185963a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x157c75242af976e19d434a868f12d22f3414588e282570abc59984210752042c53a8bb707ee2f344db8a71075a0ccc5e78381083a1a54a6887a102c21d3c2af8577135e287452483fd06b61174096812a855f2ccc21083a9021629d45db83f7179a26dc53883ad06662f3c1c0861101ee25a418f89e30a8e0abc2ab86750871155e42d891d10ae23942f486c30e45151e238846712ba0d1483d44398cc22db435e43f78c2618321c0cbb705120a1c5e6869112d10cce5998bb708ae18847c28bcd07020a2c4b4869517c60ccc33086b8870329c45998bb708ae3e145e68621070218146cd8438870329c45998bb708ae3e145e686050c421c2c4bc83f7147e23ec48e838108732b0452443818aee10e48ef89af070228721fbc62108ae1c0c2ef43a982160ea44d18a6c8753042c1d48a6c8777006c22a802515161be49aa896b07760fda1d4c10b14be0ea43128bb313910ea608591e314be03dc22c8a3f0df248c418742c98df20ea2085cb330f6e0fa43bc810b0592262c5f888b129a2268c3678a4d246226fc3ab854704f228041d4c3bb022a0dea164c10b07d21de407b85570592182434889bd17e6107434a94d102c21e84367874f0abe428491887fd07fa187c4dd8a3912de28cc1d48a108c3f11644e08a5912ea291450b83a987520a24093845d06b604aa304c2c9047e03da164cb3308ae115437b89a30f6a2e92085c3e90ef22ccc07b810b0c3e155c1648609174a268c4de460981ee125c2478bf30c06058439686cf2142182477989a30d39182611f868f138e11644f789c114b225d45228a17063e1c3c30488fe938f27ac4dd8a3912de2f4c5198a11063e1c3c47fc065024e23fa164c0f71e0a26f439686cf059248aa4deca6108b2290230fcb330f6e2fc445889ed0872290c2798b33116226fc3ab83a9050e0c7c2fe86190c3e293c526854708ba2a2c616897311da216c783410b87d21de459987b7021622c44f689a709e626fc4de87578eae268c52649bd863e2ccc4588bf108ae11542fe8619149e1c3c2a38a8b0df225cc8ee812500ca285447fc35b07f51d5e4df91e30ead042e1f4810b11fd155e22a86f912d6155c27549a38c3e2d9247fc7791666115c22a8991174a25ac51d847714b61bdc3dad1dd07ba286223bc45901ed042e1f4877901ee009c00d8455004200943da855712fe11dc0858459163a261a3dac3e90ef2008424780b901ee1ed44b588ff1e0a18944d189a9929a11644a949a3a4260d2c04680450d8123fe4b580f711fe26664a1894d08b2254c23bc66108ed25ae22a8549163923fe07b801b004225ac1a288ff273925ae07b801b00420344069808d11ff01cc54590a113a61bdc22c89d8905327bc22c89ea8ffb26a422c89a28f6b09544a28255127e0fa43bc801b0042094412a806f044603dc5998be712762fcc1d58125129e1c44279894100ca0a1c18f8a89105220942328cff11891de659987b5084200842478993176e26dc2ff877907ba286c3a794d1017227845f4895b068a02340684779966617fc4db87b50c060f7450d472d883e3e42307cbc514b5151e07b8b33116228d430f833f88b22932164c0f71e0a189411fca5b08b228ea112c70709e105d613c89ba821308944ff80f112dd03de5998175067e064c08489990ffa26f416489c3218e03dc53a875d1f3e13b430040f796660b2407b833f0ffa1eac47f40f7867e064c08482c9137a270c3fe823f02ea2ccc51789fd218e1d747cf80f101ee25b45458a208a0f2fc45188a2f0f522892164c7fd13320424389833f047e05d45998497004e1bd41648547282e3fac3a486291cce0b743bc85070e5a183a3bcca0f07be27f2314c7791455151e3fe833f047e28941f28a00859318a408486f5137a1ff4389833f032608fc24a848922c2151ca4583851fd61d247ce819305920f6c4fd80f112d526f63fe8109067e064c00d8025137926663fe8109067e064c00d8025133226f608f8a8b022d266611f89bd133228bc084833f032605d459989c318a926f6084833f032605d424a84890dea1d0c5ea8777070a522a4ccc9bd1331270e24a848908aa156c37c84ee937b0fa419f4999867e1ff447fc3e5141522c653687b714a11ff6957810889bf1ff447f4109847e137c5998109145e05d43af90c68e1300d45d444df867e064c5998109136e17fc3848915067e2ccc08488b10f6a137a458c3db14391c2624a8025031e180c0c545ff982e1ed43d78a74821317fc08482b702ea0cfc11f8b330efa0d843808bd5004a064c00d88b114621eb43848a249233096c4a548b186c21c045ea80250326006c3fe87098a8e472c08c4109867e064c11f8b3300360094084811f0dfe1c242a388b10ffa233e38a8743282e3faa458ca250f5a363c6c98bd114611c2619f81930036009408f861d8dfe11542754109847e05d430e89fd0efa2ccc11f833f282e042451887ad144a151c51080f71f3904263a187150326125424480251fd61bfc2aa810903160f7c48a8a0e8c3b2ccc22a87af138618a419f81931666125424485550c3a10bc1f283db1f0628344fd85ab23bd18760c98495004a1804084818b122a0f6c4fd80f71421180652080f7141917fe19f823f145a17fc1f28a088bff0cfc11f8a2d02ea412426fc3db143511de22b86f70c3e176219fc33f15ee) (ReplayFast.packedGroup 6 0xa249ed412d831204ac032812d13f20cdc224412d80ca01140ba89cb14e61b9c0c4812b01ee0a1c14883bf025a112c1a189e4825b0ec43858455082210344d88b6b143e3a6c525828d025a30cc48e429193960a1c00d802112f601cc9ed831d12be279406a8661153d0116a0b8175031204ac03280f7008a29cc4de8a6113961b9c199829113f20a1c13c8a0d0e0e0a14157897b08960c749ed433394c2272c1da82791419011619d801b004206240958333077e01cc07b833f011e03540228a9e867f0ccc1da8b3c86771e740c4433381ee006c010832ba45e0d34038939c859352dc4d941f3867e28d20bac189078204ac0328175059229ba0bac189078205d419589a3282e1c4c0c4812b00ca03dc24b8495137a283437c81f306d10cae0c4812b0593104c223417583120f0409589a300ca03dc0ba84d108b20cac4de41758592268c37c8175146d0b260c483c10256268c03287e1059209e4530832ba45e0d0c4ec42c9939648bc112c34d1281062608580f7031227f41128a2b1346289c22c832b1441092e0f68fda844b042c1128b33145a1ecc512812b0b6908960858b33145a1ecc512818913fa0e9c1ac80651462157c2bb857b144626845ae812d021628b43858b33176e0194518845708aa1d3c8ee937129a219d43478969179a101c1458823070623ac45d93d70f86289c3818a20831301940858a311666115c22a92af145a1b9c3d98a25031208948ee8b28844b042c09592af145a1b9c59987b3144a062424a84890e0e2bca0c4c10b044a288407b845708b2062451387050bbd089622a81150a9208920c4c10b06c20194518871501ee115c22a8459144e1c147f591dd141e06241bc896c83132ccc5db8621179e0e040858a2d076217f43858abd1342303435294e88257042c24a84890256092c0c48a2514560f8c1648559255e0cea164c10b049604ac51589a3144e03dc19982c907510cce085812b049606245128a2b07c627f4199833a87c7268c51380f715160ea622c8a20867727f4515801b004a25b419d8a21023a14c407a8fc28677268c1958a268667042c125812b031228ac4d18a27092a12242a9832b8df248c413c89b88313042c12583330496042c09583bb1442125424489850ab614dc48c89851442006c012896d02320622125c12b00ca092c1c78413081a0abc50f86fb07c22832125c24b02560f04222429d88aa1be42784257804a12540c78a51140e28644c88a3b23ea26b2125c0650f3a29bc21a812b0782092c9ef87ca8497125c415832b053a2ccc032879d14de03dc24a802700360084012891523be4dc4180940b040236fc954818b06820cec127806d0ec21d7c73b846721fd04ae599812b0f66088c032810b04962edc5188a2504ae1d3c8ef93710c0653442af85770d1e26844b48a23179a101c096828b01c20ea448c896c87531c2c1d98155104a476c364886a84af042c1258b3302561ecc5128257066709544a5425782162ca2125cb3302561ecc032802700360084012824b0b762ed46be808f13ad092e59987b304ae064c24a80250496097c0c5895f07c624544a442578666095c12f893c8667009c00d8021004a262c1298d7c85f71884330817084bb10345d8412b80ca042c5168a73082604ac1da8445021628b4599825d07522ed2095ca09021628b41f5899304a6256a032c10b16661e0c03285bb05f604ac3d38a2d06660ea612f895a86672ccc3d3830f889209761a6895a83e70ed4206844682572ccc03287830b76042c24a848900360094517812b03e60974187825f0496095c04a818b0ab6265408c82b0861f2ccc032878305f616ec0858a2f06660c3c9124333966601943c185bb03e612542448af284bb1254247825d002a04dc2da41f380ca042c5178b330f060bec0f9830f869a25720f9c78316660194a0b810b145e04ac38382af0b760ed40f9844a855f125c24a8397081a0da2142c45511e107ce12f895c82570194538810b145e2ccc3c182fb08ae282c1d3812b1f0a299c0f985fd0c42297c2e4891111ca2d3c91f89f683e7225407b412b81ee22544e48a0b11be04ac51f8065021628bc599878305f616ec24b801b08aa123c01286130e06299c27784eb0a92045c1df825d24da0a4452489f70d460cca095c06516661e0c17d80f7025607cc309889483e7115c7c2830e825703dc0f9812b00ca2ccc3c182fb01ee188444a41f394ce282c4e4830f01c2019453886ed0512181c0858a2f16661e0c17d85bb0912006c42c831d13c61984173922503e60252032cb3300ca0abc1dd828501ee4fcc11f42af94da1ea452840659346019452f8285078203dc22c9355147d01964d1828507821e0c5998497091e1ea41578a4d255e019412e8eb30522366c30c89ef0d46291452c83338cfa117487b40659346280c1dd8a37003600840128975023a03d4756862500e627040328e24855f2ccc3d48285078211dc157935514690abe95783bb13fe05d62798174850b1e0c08580f71666141c1dd8a2b1442268c9a1410b81ee2ccc210810b0f061eac28385ff174a0eec4d18161947e04ae22c8a5e8217042c53a8b33075226dc2108a71075a04ac52f8a711666115430585c91222247447291db055e05844d79371143a0a143958a48850b1c2c0968c331666115c14285fb179a0a2c22e896909fa)) (q (ReplayFast.packedGroup 6 0x15243c441198ba604644a5826712a107563998a2a823304b437a816c8227044c08c816d8dca254208ccb33023204b44ac87d312b5046608985d3025a1c6c3008b33023235c45ea87ef02da1a4c4eb416d928603d40eb81d502e6044c3008b33023235c42e9871b025a2f543f78405092a198c4d5877f270e1cd40b6887912920fe41e7416d875a24ac489816d0c26287c1ff87890abe15941e68a128c2724ac1ec86130a9238c2309ca0d022a2902202c12d17aa174c24a8a3103aa05cc4e8866313561dfc9c38a0f0e6a10141e78879125638c42af83cd0c8d180638d86ec823304b407a85d3070649fc4a8894b025a08b44a3893f0cca0f644a44113825a1bd4089895b12a22ccc2e987b91295044e096876f05ce250a07ac5d3025a006c0128113070609ac08c86010dfe1bf438092fd0ede27d44b08987131a260407a8f830ba23e2a300c1190ba6044c1c1826b1ae204b424a848f17aa254449e895f0c0215249458d788c03115c22a86130dc504664a88b330ba6044c1358383025a006c01286fb0f721c2c08c86190f6235c409686ed17aa2a144cb8a410c021bba385cb33025a1bfc37246fb8ba6252a377c5331f111bb62e9812d119e137a372c5d3129604b43d886b9919e257a133c7b912b5044e2e98495004a099c9f292b7129624f408985ff87ca251a089c027004a006c0108d7d025a125422b8455091e044c380894d17aa1b8c299895f251615246ff42678bfe174c096826725f225244a583db1279191e5118565146117fe323893c8ba704b42e985fe8c27125401287490ed6063c32345ff825a505c2ff86ff17aa257c35c812d16661eb430946b98d72254236fc9db14a11b5e37a8bd48d9304b4361c4550e7d1ae609684550e7e17fa31ec10d0c79190e3ed86de8bff17fc4a6463d8dfe13c230fc6ff17a913c622a855109e1186637a895a8bff17fc4ac46139d8e256a2ffc12d08ae17fc304c6fd0c07197c2f045ff89a2180c2ff4607933203da301c12d0ba71f6c4ac45498ba615222ffc9a901ed17de537867d14c504b6096801b004201c41d845bb88ce16ea2e9c55f0aca0f344a745bb88c638f22bdca6d140e15de1f38a2a86930d244e4455794be280c1f38a268a9315a449f454788ae2f92287c45708aa0d846f4450786d22d7a27ec62316c913ce22b8b62825b04b44ac44e1934a48f44b8412d825a257223bc49508aa123c27f847f027e16221e6c455027e14021e1c495004a0644a13818e825b0f3409684571f0a505c3c18497003600842478955159601bc23b84e107861a8c4a2867d04c2436c8578469217913864aa878308aa24fc5b58e9b129e11742b790a921ca11bc88244778e321c4c4a7895b08ba18146db444b89c22f5c3058a64887319f43c3428f851e48621e6c045079a10e21c1c0270036008401283828873006c010843900de252c1f483e7155e24f221cc12d15950e0e4a58d7d045e24ea096c38312ba04b402283cd8f9e257a096c38312ba011435587a5025a103431085fd08ae3e141e68737087246ac4aa8953128a2d3c33e88e90f0d10e61c1812d081a0ef4a0b83cd0042123c05a80b3051e110c92881fd0dae4f3a096c383077a188431285fd08ae3e14a0b812d0f4a1f943e7895f0872299c5388a5f143a2954339891111ca48b45a78e311c0627dc2b289af181e292221cc5fd0c4a18841c183bd025a1f943e7895f0f4a1cdc22b8f85282e009c00d8021004a25544ad8953129235f42028673122223949168b4f0f12074c4a28565127e303c4a7438392860084247894b070602d4165847712b90e0e4a5810b0d561ac43d286210c4a17f422b8f85079a009c00d8021004a10e44ae895512b6254c1c183ad0e3e244447284f3128a0a2c5a788e3185a257c179845d0f9a253c6be844b127e08b479383e704ce2abc13444f3851e0c6c20a847787ba252221cc10b0d6218841e6843908ee254a21cc94b08ae3e144aa83cd02161aac35887a50c4218942fe845d12ba256c4a9894f07060eb421c844b0e3e52e449f8911123a46ac47287fb128a2d3c219895f0f9a254223bd06d0ba24212225c4551b4510e600d80211b3601ba085c10b008a28ba032c04500ca29d220ecd0f2145101e3378170879b0f344ac83e3892e009ca5143cd803600844ae804512b21adc2e943b181c20d9a1d4c71b12820c7422b86af0be62b2c4aa85f700c62fd21c1c4570dca1bbc37385e114b90e060998b4c86f3159c525436987ce0f744fd4367a73a39221a4c9b507ce26e21a1c0391d090abe20982ae867f190c3b4409f880e027a0e9c7a903a5090e1e082428677010ca19433786625322199c6f5162901163aa8044865f00649c640dd86be0372195c48b07990c3ea478af4805f00bc8dd429189560d3a146c4b50a1d0986887863c844b114c438418986ce09820bac45729cd04b6022895c8257040c069404582ea0114535818900ca011453784130256042c373812d063a111c22b83bf17d625dc9ed8287051227cc8b88a62825b06240958448808b06240958065092a1154010848f004a01141de834916020cbc46e844b082210344d880b9032251dc6d7404582ea06240958045025a0a341128448851b03dc00d8021051a0efc195428d87ee0c3c373828d050e112418e834d27b624ea146c6e708920c7419b896713e2) (q (ReplayFast.packedGroup 6 0x7ca13cc7af0bf22cca131c63109e6189a0fbcd071b41027e3188894811f023c04f81f7092e1224334944b027907de04f808f282e187c11f409f813e0f346d48dc90799046622b85fd0c2218140fb89c4822b01ac692409f811e027c08a8a6d023215da115c45528c507de7eb8a6282a30cc416b41198fa201145364115811e29b40478a51011e29ac04f83a7117a246c3fc8bb516661fc408a89df08e2023c2098095003600841a08acf12ee1d1c4d68247086e0aca08ac08f176a2ccc3f88413013e025400d802107d60f8408c8341159e054408a898282a3023c2448bb516661fc438a845708aa0d8c3a791dd279e1c0c24688952232483c3b2813c8233025424b8457004e11544e7897f0e9e47749e3870305ae26744e98aff06fe259208ac253011a10dc03980d4813f023c04f8a07008a023c38a84570a1e1c143c690ed0bbe0e241db830e813f29b4047c09f0f9e011404a808f13c6025404f808f092e009c9e682d6813f505c04f87cd02162f5430f83cd16921c0408c845913fe0f9408a89d2823304641f289d9022b1d341ac409f84f205441f383dd013e28241d48a1a813f054413c83e707ba0fa4202822b0856108c213941707c62ccc3e08457022a0da44e683830e9e106448a93c7059624440b9899f13ce239441c831f013e0d247c28a050c0a0a2c0fb88e305f6155a0fbc6750b0e07dc3d141158dce505c1f18b3308aa0fdc1c2871f1222476c08a826287ef1c541fb850e84c71b9ca0b83e308aa07cc1c283a10e9e4f1c3fe843308b214c41318f1f0abe13fc52244338e9e4f1c48a831d012a008424789d3011a0b2c4f580b9063e26ec67c81bd01a1101638a845708aa26044c1874f23ba143c383835887ff4df48e893088707280450483ad07050fde99b86b129d10e865088459142d0456383811486b3261c22c898c856701cc9ce4151a82e09e41f18b33045605443e0831d0e2a02541598a1d0e9e143c50583e513c60fdc4ca42b387b22d0c1598a0a82a3505c1f18b330f8229c452a83ad0706244422b845514be116451f815114161c1c8ee8a1d07b604544ca415196661f044f1835911ca0eb404a84570042123c21583e507b2265450e874f05964f1c4fb89af01720c7c4e48f8514ce0a2c0a893d712f20bcc1268f2684f3505c13c8a2f0c3e0f345a44279944a28b411587550f660e84513838508b219cc510891104f210142834279944e1164510845708aa1d3c8ee84190e0e274416589e913fa0e9c1ac8a27008a02541f58503130a06044d083ff0d6209e45ec847313720544035896c87ff02544e88985011a0c7417343a18eaa0c7438a809507421d3c28789fd07d626141fb89d08457505c38a83ff04560f3451783a10e9e143c4fe83eb130a02544e8834507ef19848b443a1945e283c28382b3168508ae1ff8a2d282e289c1c284591442187c08583f708662894a0b84591442187c08587a50ce6246c46c8a2f012a141c115926913a20d141d04433a82e187c22b84550e0e4774202c70708aa2ca408ac11509dd08aea0b861f145e289424a848f13fa141c3a7841924d20fac2818985030226842c2822b24da25b21ffd41707c62ccc44a86b71b710fe604a801b00421adc35886210206034c10f813300e50e162fe861107090fde35586af0d1e41dc308844a87c726dc5ea861f0dfa17b422c8a350f7228f21e6c6fd17a90ea638a845708aa1d3c8ee850f0e0e05b21d0c55f197e169a1c2c60d08950e0e59987c10b9222f43928a5f0c0a0fdc5334361a82e1f1c36b810a856719842a3426b88aa1c0c3c942678dfa0ffa096c095069a03d612f8448812b03d44ac80950c0e04b20b6c16d147904b604a80f5025a03da04ac6c9012905b622c8a5c825b26a437d80f5166614d409686fd0d71046637e87011405044e37a8bd5070a35aa07ac12d012a1f644ac40958ba6252c013801b004200946be8095025a1b943dc8618812b025409681130aa2253422b845516661dc43b580f5128e0e841ec894906c619948ee86e3127e257c38c8713129e22dc4ad4113812a04b424a8489127a155437f816d166617fc07ac12d012a1dac3b885d308ae11541b086e3071a2d4407a8383022615441358d7682271a5c0e58d7681eb1254244927f240d0256096801b091203d404b8095092a009c22a8021091e00946be89590cc62a348fb895b0f4a1f04089894705662c7c3a4866512221a2c49f858923b6253478f8b9e822703d44ac812d0912006c04a809723ee1f044af85d312962a344ad87a50cc6009c01280211afa1c0493f83cd0efe24ec4a6873504ce3c4a07ac12d01ea044c37a816d16661f4c4ac4113804e009400d80211afa174c4a5831d025a115c4ad87b91666044c4a383610e022f543f786b50d6e17644a983e30dd20ea2089c5d31296256c1d687b9025a2c7c48e87fb08660f6449f89490cca0f9449e40f592b20464599811301ea04b43e987c10df60fe430085d3025a125422a848f0566199413485890c7a3a6c4ad895f127e2534202894e8567009c00d8021004a35f44ad895f129215244a382b3163d180663f812c87f30fe4096811301ea174c24b80270c0249fc134866505b518061fc812d08ae182416444f193c227944e9899d13aa10161d688b687ff115c30143f98d2604b21e6c11509e1099e1ff8911245a) (ReplayFast.packedGroup 6 0x8620e9c095011a12542448457091e16342d992030ab504b66cd8095092a123c3f28259025905b608e80f50d6e2252091c095092e009c091816d15fe0b5a0b6c1231b36047407a87a5013e023c04a84950912006c24787eb04b622549ce86210d620a14969809b04d605b42c685b3039e49bc278834a82db025412d8497004e04cc0b6821708360b5a0b6c01b0912026c24b802703020b6a0a8cd650b65048e08e809f0036008444a939d0c4201ca08ec0f5011e025424b84890036008417d812302a20474317816d0fd21f9c337825f066201cc095416d82a20474a4782fb01ea0d5c926411d82a2048c17d80f5013e023c04a849508ae123c30b939d057a43b414786fd0bc21dcc1158365023a074c23b84430b0605b208ec09500d6006c012811d0ee6123c24b8699066e2d646a98a3a866f0da404a8773092e1254013848f0e3216cc2c6833705ad0da604a8497092a009c01282550492062ca584365872e0e3c5ac428f813e05442478497011e185c34c812305f603d424480270fd219bc14782d686c702543f487e7180e0e3c157415185f6027c24b848902a2101a1abc36516b1054622b9323013d048e07a941709120bec24b83570cde2d64013809502a22acca47812286af0d5c047809f01ea271404a8457068e48543f4435785f603d404f808f012a125c01382a102e2493428e87e885f7027c22b82fb0dfa4b021a9c49508aa123ca3b434b945a28845118a31134217d445b43499376288418f89ea85f703d40478095092e009c3f487e704be0bec5b3843685f7025404780f50fd21f9c1a0834905f6097c00d80210c5e0cc4039830f11a2034a1a4c3890726301a198c095092e115c2478aff25de1a7c96442fb812a023c07a87e906821f9c12f847305f60ef41ab843685f702543f483410fce097c24b8027003600840398aff073e4bba147c28f25a620f2145c5bb20f903d6047809516660a2c5e580f504be0bec1a3844885f7023c145809f00ca1bf422b85df166603d404a8bcb04be125c2478449066a4cbc75b830e8517027c047826700c90a1604a801b004205bc5d380ce84c30bcc0eac037260d05b612380be813f027c9ce40f58dbe29ba04fc89501ea027c0b687170c5a0254035838d0036009430e86db0aa24b620b6d41701ea027c37f808f08ae115437181d502da137c599876b0c3905b604f8895012a05b403582590c621f6c2a2416d81ea027c37f845509de027c44a801b004201cc76d82bb012a00940b69223022d075607a86c3013d074e0ea87ef166505b60108895121a027c04a801b004a1f6c318826300d60d1c45c8edb022e094c221412d8b0603561c080bfa81202e605c8a5706f226c205cc0b9134e15944d240b98ad215bc521409f811e019407a8095092a1154247812d013e1fa406a816d069602fc05c88950d621aac15e8103066e4b5c8d58395082a367ca3b8507281229d4524856f135d02e604a808f00ca027c3f4812d01aa05b41a584571f0a0a8407a83530172112c130907703a610ac5ec8a310cfa27a20e9d04708c6415205cc095069602fc35882bd25ae02e42ab416d8036008415940d5811e019404f87e901ea0a142ab88950d6202e62e8813c813f02e4096808f00ca025424b84890fca19a40b6810301aa034c035809e82db023c03287e5012a0d044ef40d5811e025422b801b0042040c0698073077a110c1c9840f1172098c2fd82610bee27ca05cc12d011e019407a8095092a006c010848f0fce1fac1a680bf01aa37640b68073077a110ca13840f081a162405c83c3242602346d789cf133d05b604a8acf021a0e548ba40d5811e019409687e7012a1fac1a680bf01ea125c01380d515fe0e7c56740d5892a12242ac80650fce02543f5834d282e006c010802500e60ef422182af25fa13b205fc0951596035406986b1017d04b6047806501ea025424a848902da1fac1298559025905b604a82550b5e04b62768b2b273903d60478095047e04b4032816101ea0a2c3f2825506922d2207ac08f137a08fc07a812d00ca0bec3d2816102da025400d80210662182c44a86b1020605bc069836316921f940f98673122248b40e987fd08224bbc91c844286c7116404a89d3011a0d261f48358866305b451b8939025a0584373808f137a1cdc03287a501ea08fc04a84970912115c22783310ca219c435885f304c22964302867b0cee1c7448988c10ece14b429b886d06b2200c046831913350cc60b6808f137a08fc07a812d00ca0bec0b086e70e6e1e9404a86bb020617f4069871d122248b41a4862d0d2220a43c3808f025a01943d2816d02c21b9c11f89bd01ea0bec35d85fd0e3a040c04a80d3122248b41a4833102790d2639b84571f0a0ad452c843910520c6c90c841516920f741d04331811e04b403287a502da058437385fd0e3a24449168939137a1cdc07a823f08ae006c22a80210c5a01cc34885fb028a20a41cc8393081219fc3c4938b0abe15b42b5850109c10bee04a845705f504b611f812d16661f6414542fb8d6e1ad419c85f3226e098441485d10cfa2962145c1f3011e26f422a827909fe50242b28a4508b228ca13cc495091e11dc2c1412d847e023c4de816d0f4a1ebc3d68b49025a07ca07ac23f011e03d42fc806481eb08fc04789bd02da025413c8b49069a1f6c59987ad01ea)))) (q (q (ReplayFast.packedGroup 6 0x72c03984fd0fe20abc1a38bba821701a405580451b1e364c7f58113076203dc3b590a5216611a4a0c802108aa13bc486810b0036291c22e8a6302ea01cc478860e8227011407b8455091e13fc23f813f0f1e4b3a085c04501ee098c318878d05760d8a055c069008a1c1c2748f9d06e2281a034c4550c3a08ac27584ed0df201a405589df012a0cf424484970cd2006c01282c30c4e0a4c08a916b25f902aea0a8631281901a622a84eb0df208ac0228069282a18c4862406988aa13ac37c8489092e1874115866909da011407b80950036009403592fd00d21fc405589de80d308ac276845509d61be400d8025012a01ac97e82550b6601a431382d5283101a604a84ed08aa13ac00d802500d64bf412a86f90c3a011407b84571fae13cc15e82bb0f221fa40348442821301445cd40f584aa16ca06ac6e70e4102ae0558094817f11542c084fe81570d048b4409f98063f22034c39508220d4a022c04500d1023e38986f51fd501961a69222808b02ac9ce808f0036008405f8073078a011404a80c70dea1c4ca0b8feb0e921254012872f0bc61dac04f92d9058e063c03240bf808a023c04a849508aa123c8b0824102ba162423f80be8157023c0898068813f023c03486f5008a025400d802104a6093412a809f166602ac78289a300e618a40fb8bd48157027c0228095049a01a400d80210566023c1e28e6726aa08fa04fc045012a095411e8069011e125424787bf0b1211dc05f4069808a023c04a801b00424e7406680c700d20934039889517f6189417389de80d3027c0228095273a031c0478495091e0094034815f0482096c6cd89c303161614a0482b101e901a644a801b00424e74039808f004a045c4e1829d0c460d64084825880cb0ac41ac4045811e02540348045015601940858243069a29b2055c06901aa023c04a8497004e02ac08e83c10531047606a80690156023c37a84970912048c08f874306c219b408e85510eed047e091808f0dea047c0348b3301aa006c010812d24620aca096c08f047e25ac314412380d2047c047801b00423c1415940ab9666023c04a82cf024602ac33389a30efa2c1c2a6862882472ccc4b58b030aa21d0c54686288157023c37a941717aa02ac3a6823e823f01a4022808f078e2a2c397808f0dea1bdc0b0411d811e0d8408e40ab966602544de81f30f6208fc2a28b4880d303540478713012a125422b801b08aa00842479417112a1c9c9ce86e300d202ac0398d9b023e032435b8a7f02461f5c3ea87490ed60d442c184cf270d047e0478895282e01a422a871309120a0c04a84570e4e125c013816f023e22fc091c08f112a4e7400d8021282e01a422a871309120a0c05580731b36115c39386e301aa125c24a875302461f7c4ef4123892a123c2c181232812060405c411f811e22549ce801b0042505c03484550e26122414180ab00e6115c39386e30e52035424a80250f7e1f543a481230322070c98640ab811e18944ef4069811e1c4ca0b845708aa225439386e3012a0354046811f273a1ca400d8021004a01a4196816f01a22fec05582cb103e01cc0ad84c280d3023c389941708ae115444a87270dc6025406a808d023e4e7439484970912009c00d8021091e04b419f8bfb0c2a01cc14f813300d20b741e9814282670b84096c895011e1c4ca0b845708aa1c9c371809501aa02349ce8497004e4b4c0b78a9117121adc16e83d503a2043411f411f812a125c0138b590e9205bc19682dc81ab023c389849508ae115401280d50dea047c3df87d5282e1b8c5ac8749031e048e24a848f273a11dc9698132823f505c04780d50dea2f5408f8095092e115c247812307820ccc22482d1069a0d1c223869f15220e4c883412381aa023c37a8bd5023e2ccc091862907760472091c0d5023e023c37a809f012a006c010923102b20d140958fd900e5047e04780d50dea027ca0b811f2462197c33182c8823f2ccc04780d50dea027c3898497092a122422b801b08aa123c01286e317aa2a1c3a4818f023e18a485083bb022e26445de810908c63df40d38fa8823f1c4c37a845708aa1b8c3a48bab08910356047812301aa125c24a8489112a1ac433485c5023e156c2688373025a50d4775412d8912125c44a80d50d62468208fc895011e125c06a84890d6219a430a85c50cde4e7400d802117f601cc6cd8727013e115401284eb023e0b8c4fa898f1dba43bc8f48fa681ab225404f812d011e1c4c04a845708aa1c9c9ce92d303a6032435b941717121b8c0b591dd02da366c24a848f0b0603543f641d3811e027c096939d25a61c9c3948713092a122422b801b08aa00842478025282e1b8c0b5874f03a6156423b8583058e502408f80b9094a4c343f6862500e5074e3ef816d8fc615ea0b5c09f011e125c24a8489003600940c787530f921f1c3c7855904320b1c08f82568267160ca048219017104b6047812380ca042c20983c1088d0476548823e81eb26244c5856712f9027e57b808f823a027c133811d013e05b40918661113a027c0b68123023a19842a380f50b8a023c04a801b0042009444a86ab273a040c09e80731b3604b43f5858f050a096c04681d30266085c2d4822b023e05ac1c4838706360a3c12c9089223213641a4428f990650a212cd30b1f69085e08e80f5013e125401283f926de) (ReplayFast.packedGroup 6 0x9e603e939a84d712ec10b42678a164f620cfc19f1fb503ae0ec82e922dd006e00d80ea84c7006c593425b8036485a12cc01b15a1095e00d8f1a849b006c41942438036166a11fc01b25b508be00d931a8457006c938422980361d12112c01b2781085e00d864e841b006c8d641f78036126a014c01b0051061e6a382e926b101ae00d863f00ae12fc78d83150d12061c95a85c10d3a1a8c353841f0afe01aa0f9ccf92689049e00d86a50c7e127478d81270a361b442f78d350b85074e00d934883a352c436786dd237d06f648292a2831f1abc9c1418b8b2e4ae494a84c4830b136429d418384da09ea0c0c0ff001246920bac92f0ec2167468a416da082118c81b416ba4420b6a0b0d21122c9048e2e582ab0245056600d929b09423c6c0c18dce82af006c24f94f3097a14641668e5e82870dc4563413f8d624a1209bc64515a904ce38b9228825b06ec6de4127803618fc25f849d175a4a9a091c65d000a0f9c1944121837a3cda08fc64505b90476060829682330a4c30b8ef0822b006c57241139c9201747a0410d908e3502085c1ed096e069493b4109984e2ff418f8c108203073c948851f01e503f61b88d411aad03de636847b27f903d683a81031e6903ce00d80e70086062c9db821f1c56485a06ad0091f6a3d6c88d92d11dd5000e080800301f902fe9d194f081732dec988821e81574e7c148409580364dc49a491de811f2f6c90c406b803621fca71879e808b0eac4628906804b207c1228296803704341d8804500360094861406981f603fc1178cfd0651009603480250036011407b94190d56236c35b809500d6428c83690af0b32131445588a9100a203ca788f3d01764efc765406b804a03d463088a9101e524c04a8c6111562014035808f017607e2047c0451d9d01ae0d78084804f18d454c86568037011403480f728321aac35b8025003609e42c785a90216011404a90a5216641c486084b1098a43f445581f9100a02ec9df8ece8043167c860401b891e1254034804501ee1f343e7806b0b0a0764a0b87150f1e3fac3e087c70d62431c35586b70446006c010810b0c6a429485990710962009c039808f218237b487e8ff3042207e2047c069008a03dc35584950912115c2a9870309d218b42f3930c804f011485280f70f2a1f3438a86b1218e1aaca0b82bd056a34049a0820d004e02aa035c455017e0e6c59f896312e608b44b6402580d60ec40128095019a01148384025812a01ac1d880c100d2011407b802528321aac0fc82f30215009604783b1004a01140358069218a0254060804501ee16b435886ab218e02ae13c81f902161e0c084408f808a4292013c497004e0ba4493402581ea01ac02280f7012a125401280ab09ea023c12a82490b5e096c0c58069008a025422b801b00420ec40638b2b00e606147c2898f2149023e055806b01aa01148628069008a03dc04a86b70d621aac86383b10216031c0609071008a429431a84a9008a113c22e8ecf1e82023c03c82f30ac21312055c06b017202ac06ac045218502e6034804501ee025422a87d90fca095427f8a4913120fa451140ab80d6115405584ff148502ae034804501ee02e486380ab218a1aac86440b9808a03dc35890c4815719d42c880690156011407b845509fe02e43e792690f82288c50983dd149102ae034804501ee1e9404a8495091208f48628d8d21820ec435b8559018241c43aa80071e81023e31a84b1115622b448086810aca15ac49b822480d7011481b406980d2011407980d5214a006c01083b100e605d40554069808a03dc04780f30faa1f2406a90a51b1e364c0348095092e125424783c704b640dc1d8806b022a3b3c0648843021a42cca0c907103f21c9c0898feb0b52163409b87532182105c87e839d0536042a08ac3b1008a025412d9037028a03dc3e4858f092a123c0d781150b1a07642ed8232822b011404a825b206e06bc0a280f70faa163c0898f4100ba41c4042842b1b7503ce02290b3008a023c04a80f304b640dc0a280d5214a163c03480f70f4a11a42538a3b14d6291c3758b2d0992244448991db11661374271852b1a5606b42d988af0abe153c0ab8232822701148528051012a096c81b81450b1e125424490c30b6646e479c40f381aa023c03480f281eb011485940f3808a03dc3d28095147629ac523897702321bac59684c90766049c48992051166157c26e84e30a5603cc07a899081ab0114852808f0b1e03dc00d8455004213fc1cd85790b5a0ec408690b3206e01cca0c84a705420aec83889ad098a22b492d897704520ca2047c0d5091e505c02280f7092a42cc089808f0f7e1dac23b85832182430c2c88a508227011485980d5021a038403480f70f4a11545358a3b14a21bac59689111226476c4598113148e11fc1cd8477017e04844bb87c507662cfc3634113808a02542648f1f09ba26b42cf8533206e08f44c840d580d20352086c0451af6107206ac4950912154c0228a3b14a20354536410b808a432206ac531218102ae6098a4680d30114a0b8d930216115405584ef01de0ec4034804501ee006c0108feb0ed6044c086826b132229b452380d500e623c449140d594da018c02280f70f4a025427e806b14d603544bb410d808a03dc03480ab1fd61dac085845509de0ec404a84950912006c0108559021a)) (q (ReplayFast.packedGroup 6 0x114c295800721861464979824302da0d4ca00934d0cb2061c39c85c70b9e076410883111fe601a40cb8f9d008210ac9328230800f01e4630859702da432c9e580c11f3a0dc400390c70d6229e45634007800e114c328863528020b9c89c8563152e07f47f94069a77e202c2c5934d0b9e171c32c8739100a22ac6308c23100e211c92d8035035203740344311899622d2175c0892191026e2cf809a858f1d949469278856f0c44103811c813706c49b940898112129c04d803508d64efc40288ab15e212fc8629193056e430c979816d0b464ee486542b798c205b499492bd27963fcc0ec904d1f390996631816d25e6430a04dc09b1e81022604d833f04ca4ba4044426f8ede19a2132c0071d19045e40180e991424f6204dd0c5056e055c04d907101d2045c0b681e9a186431c01a849d049a4c7c7f94117894e045c86393bf0c7e1a941d58802822f430c074c051218e4efc01a8803101e4deca4992a303b205b47f9851f038206348c692e307923e740da837127a2432a04dd071056e055c1a490c3013605b4253864b277e00d44019193072a163c1ab90ca8137055c15b82c70692430c25d851900a201ec25384530b564a2c6d48d911b1a192c9df880b1006214c4078897075603ac052937b0d561a543cb82eb05de07642c284f5027611846e18ff303d2026c7ce80410396057c08b80e904ca4bf412e943e8137461401a8675036a036c3f9826d04de4ad42f483c911ce23b482c85130a2a026a1a4c65100a2001c253864b277e200ca72880f02da02949bd92a305d207647f983491b850eae25d8051101e225c052937b05d2076434e91671bad0ade15b90c0872f165c5d443958b462ea21b7c1bb29510d6631f8a9286af1e4407542b7856e055c25393bf006a0b6c40191932196163c86187910c9603aa18dd0050a790b6e01a82cf8b3a2ea2166c64b26950ade15b8156823f09b408f42b78b221c22075c051101e225c05280eb26f5055e0038ece8137046c43a836f0b9e0a9c002408988d63834003c00700fe055a003c2cd00fe0cfc231846b000e022404d8209a6da04f204dc0cb1596393c35982e52626152c25081bf071d0226234846306b202247ce8371218a032c03b814505be1132044c0cb08c611ac1ac82b71c3d001e03f833f000e026c1674007800e01fc19f846306b202247ce8f4125e606e43b283a921850226231846b06b2129c2298e1f06ae359c1ca81a10a1a01f43b2945b075239441048e4a800f01fc19f80070112026e063803f271a04f2044c46308d6393c250846b06b2118c70f8acb00a2129c22981b906e20b8c322808915022ad40df837d0d9e445a044c4a11c3e00e404e82e30c8a026c00c80891eee0b6c5b7841506ea0df41c4870524960c6a04dc2e30942026c1cb81bf1c51001e231907108d2118c862846300fe0cfc16780c7007e0d647ce8d931b1e36341b8805b0eca0e1c1ba8ab5158e2b248fb87a50d56001c86443a98a16164468a8c62874f374c0e68e27262638ca1d0c26b0d9905ae25d823f0c9605aa0e8c54b00320b9432281d1222d0ade16f876506e22ad415b8ac2873f0f24320439b8b3e05b21cbc64505c61fda1cac46b1c510e4e01f80bb09423ffa1c7c019026d06f602881bc871b031c9c6415788c611ac0ab8dd31c910e163b98c5717210cbe1718645065e535a1c1c2e30c8a0cbc56a438188c611a4862437f8602089c48a869a86f30b7c5924233a89a064c11943698392467a1acc07f067e07241ac82ce86cb057c3264363a5e20af496143618eca4604434432d865a20421acc15f018e19321abc46308d6384a1a9c103218d0d362db8449067a2b621a5c4a3045d08ce457854f115a496c25f82328693008c8754127897e18fc3528141024d0d1e0e992d2830f12f40c3433f88c6055c767429f8a3e08320abc29f02da055c23182dd067e0144a7290c2867f118c24f8f4108d6392405bc0bb016d0b7624f82d18c9608920abc29f02da0b74231833f02ae11ac168849f068339249af907082af0cfc231816d08d618d42538453068239247a08f9d29863fcc242815721850d0616388491e8102867a080a120e10cfe23190c885bb0a7c24f816d067e0d048ac834726be0b721a3c2d121310d1692d817e86830cfc0b68463219211ac1a0936d1c910d061689070867f0cfc8638f6f0142040a19fc46308d63d045538e48867b10ac217909a8593043c21b41918eca06cc32d418da6f63f740ec82e9031a064214fc2c9053d0cee1da837485f7207c0ec9358853f0a7c17d82cc866f44fc0b64325a9d21d2a119c03f0176015c72f92c705d207641928b3704650cce680886e853f118c86342178c9612ec10b829e866307746aa40fd807203f2196d23528ad0bee0b684a7227d0b762358e7081fb06ac07e42d19a0a0bcc94e42c985920b3c23182d085ab005c9c942d1a6da3b3a167c463058d08a625d8229053d0b2623182c9059a3b3c0b682c70942167c8388d491e8206cc59090c3049a3fcc89e81dd102a211466642cd88c64302164c46321823b3c0b682c720e2432487e8aa71e810b1e2358e48856b128432291a885670c5416b42af8a9e333214fc4bb0282469c0fb429d8366227c5f0428f80860a3a14dc3710ec20fd214cc75523450a4e01f80bb1ab10a3e16c80d327190a1619d8fe911a9) (q (ReplayFast.packedGroup 6 0x494a3a916f01fa1e6402c8d01266504960288007024a413c758911a824b40d499090b682370cfc82740fd901e4dec0ec8fdd05d201442598897008212ec8b7869d0f3217c4037890d264903ee167804b0082015c11586a50c7e12fc0a0836306a64efc40188091142211402b8007209e234409781b103b203a4891879122362c8c257826681b30a9c18f881b07da0fd443d873b079d015626a84db0235012e0039119000e42cc0039089000e015402583112282200c403884700a206dc8f484d900f2114c06c827701b6402206cc05500960c448a08803101e3f741778807108e202c4408853006e01440db846709b247a403c845302e603ec1118277001e03640c3837104f60a9c18f815507ea0fb4412873b10ee0f3a07dc05500960c440db809d00fe0b3c35280d103ae2a3a02ac055000e42ca02ad3dd00960c448a08803230a001c02a8f3f01f624847f840fb800e0b3c058903500ae450440188a10d4a536407e90b680ab018c0258311228220248d78807108e200c0038de723d205240d081ad09b2461401981b700f2114c69e8f190a1a036c4879479211e09dc07f80fb024a100c02a836d1d2d06b600384bf25e64af40ec891f281106860a48007006645044019185100e211c40491af09b240245cb904e829313648a08809235e001c0a480b125c905260a494d925c90526a049411209d03f6257850b0b2a4f62025c353009603f40cb82cf06aa052400381a1035a42dc8c18ff0835b128416786a50c7e001c25d826b028207dc290835683430b3c1aa8149094201443528007049a0d3c0df82e3056a175c1be81b9156d052625086a5000e06b42338e2d0a1a06840a441ad894218fc003824d035a06fc2338e650a16098c4088fdd05d20a4655680192629098e26c92c5111a449c2e28aed0eaa06e429f41ad89b2014400384671cca4d9c71b40fd80960b3c0cb803f06220e3400380fd1542014425981ad1fe240ec81a41ad800e12840d69405029106b6250863f097607dc284814985c6136435293c524961d542e28b1a81fb128400394c7049a06e407e906f206a0a4485b40fd800e531c250824d0d4a13640dc84a105c60ad49e285c50eaa449c58d88931122142c429882101fa414a074c4310b4208d2033c5931ded012e003804b1dda3d7485a806708ce398a033c159253e0e4a025c00701d206b40cb835504c63d6c250800708a600e47238ff120de012c03e80db05520a743ff80670292321c81a429d807218fc009826d05c60aca131c355000e098c2338e1484c712841678c87000e119c352863f097e0504250825709b2340c7168e3701b64714732826305390d560038e2308ce3e6a0d6c0e9059e001c0d6819706aa352479f4355807e0e3426c84a10d4a18fc1c98d3b1a7e3c9478c80db238a3d7c25d826b03ee0a762908354835b3c3c6a48e9c81d3001c0748311053a06b46b38f5a835b001c7ad84a1049a0b3c352863f000e12fc12b81410a4e14a40d683579b0e0d5690782b4835b001c0d684671c6d06b600381ad08ce38f46818e65241e492457688cb0eaa2204a1e429d800e382c2338ecc81d30b3c352863f000e0d541ab80e91e5e3a2c79f8f25094213641268f5f06e210ac924829d1196231c3aa8853108e2bb42e280fc81d30b3c352800700ae05647668ebb29b23bbc257850b2492165407488c286af02c4a638e8a86ab3c3c74e8159817605621a9c0072231042e88d810b201107460df81d0869f3e6c723903526d242da1a4c1dd02c10cfe88d8b2316410c460038fb485ff0b5c336826d26ad0bae88d93212546413c8c69008859f001c687911c858f06c46a5880b1012496c422843125010a962d0904e85231654590426581ce00a2114c0071eb5027e04f90c683d30cf4a32902c832f001c7754157a3620b1a075c49901d504e63af82a4822706d47e740e581ca0e7206ec5912365031618a8358816b127431f86a906020b849598f7717064e4437e85c104e60282058c1fd27dd001e234800681430c04113822929dd0226354830105c236fc11383550b8210d422091b70d3612ec3a7879e800f118c003406985c201a200ac3012531001e0ab8463218a11ac00380150112430401a84a701063924401880f1fba0ba4050909702d90286a4382cf219501a6062813929120bfc00f80b50162497c0fe92f8802b00540b68035000e020c4018805101e22ac034865101424c7ca4981e921923fcc148851f022a432a050c31d014101a60b68035010620144558807108e200c407880b0b1614ac03c84a708a6431c6c68d91069e432c06e8051263e524c9bd8ff3218607648ce88851f3a43240d4806881bb11ac0894015a18a11ac00380dd0d66022401a80831006203c7ee82e915e203348bc8fcb00ee3e740ae824f002a0dc40da8a8281bb022406e8006830f0dc40da800281bb11ac028852b00f2114c8638af11b1a36449df80cd05763f2c03b880b1006201ca678f9d028a162c407884726f607646e1821d036a24d406d80691bde43243568ab0811311ac089800788c6001c8384069a8024d3432c87390b8e173c18880dd04ed001e04484a702ae11ac9df8803100a203c45582eb1a0a39240fc90c5000e430484b8264800f11ac72493bf1006203c68284a703f2015c6c68d91101620144558c231012211492d858b00f2) (ReplayFast.packedGroup 6 0x210441f887d101e0fc40cb8d0a803f012c7a6801500ca050400f80d1006a05b40258083035e202c404925b108a09340e990ef0b3e0d341ac82e920fa10ac11c8321028a1b82126c1af21e241f40f385990409007e170822705761a941808351081a10849548019003e05b40258263049a4e0c12b426385c2089c15d86a506020d4420692a90032007c31f849d1556095e1d18072849b504c01a8083035e20248528845296a5022114c5a30b32442a032c18900963d34032804b21e50456215942080cb00541148257094200fc1718097262a0b8c250816d009601940e99391089252b419e85b518e501960b68da9009601941268263022a1124a56833d0b6e31ca131cdb109ce357a032c5b3282632143538065067a31ca12bc01502da08a4025907d05562de476e42298d520c0417082272552170413991b70d3612ec92f926723be1dbc2ef420f8712110a0edcd7b035b22548554015a53e00520c2d127119206120d0c4d91635065e174839e80570ba40ec8d0a802b062400a804b1dba42940258f4d009600ac0cb81d321e1065e01b839721f100ae2d7863f0d4e1dcc0158186802b062402580151dba429402590ef00963d3418c8803101e36a4352804b0c7e0b6c0dd90f9032e3fec49a90f1097616b49a5879105d21a6468585ef03b22a7410b85d704dd065e0dd912d28121644285855d09a213648118fa6802b012c00a8089912a428a00ac04b002a02240cb804b08de43ca0cbc63f1e7a42ac853906d05b600d493e90b105d22ea4353934b0b2242a2044d3531d9500560668089019a00520c6c59721e1062602590e082b34efc40288ab0293318c878414180963b7209ad10d1ff1049625484ad1ea1046602b9395071604d416091c2822b18fc25d832b03ed04364cd8ecc820b0dc49cc8343021a201a07ec31511a2497448a92b081cb127428f825681a713641b88b3901fd02d625082e3016a06fc04c40b589420e0a050c1b9085a1d8497688830535012e050804b000e4db410740a1832e001c05082cf01a6012ca0b80fd016a08441709436816b1aa418082e1255204cc113801f04e2234434491df1ade0ae421e40a18142001c06980b520a2014425982cf0096505c01a808524ee041440181d9041e1aa418092a90266008c00f92ad01ca075a082c0851006203c09240b5859e001c0258115016a04141eb4115837606d46ea90b51f6e119c0c48e62816b012c170822707aa0c0416780070d5202d424392ab23be521c10740b585c20c04354863f25662e0c17f85d70542527c3bd40a1800e3bac0259417016a1274069851f04ae001c7ad814101a6001c05081af283e467481a81d921ce0c62050c0d30096505c042880b100622044078fdd05d2147c24e86a90c7e0b848018115031a2e0c2eb85d507921d5405083f102324ce20a0c04b282e02d4069804b282e147c0e092e303f61274354863f06020b8480192a90fba2e0c2eb85d504e20f44050871702320e7421d835081a7012c06982ce823712cc0288348820b203c02586a90c7e12ec0a09417000e3f74174869d271e17c43cc820f230e01da069c6a906020b841bf8227122a4aac0ed80d3292903f69728f3e81a753ec08c835080b3069c757404b81a6012c02c948301a6012c07e828f00b103f6003908901a60b3c352804b0c7e0164250938901fa05640e1824d0722041407985290a4e0a549078aed16b60a1207ec05909420b3c31f811b097607dc29080fc8237001c069804b00b212849c48bbd000e2a9c7ad8007023503f6352863f09760504250929305c603f202cc059032d03f6135920f2495034e24e80d301fa147c12b8228824312741be87070eea156a07ec05901a603f4090800705b23d6a090c0071d16382c691812710c903f60698059000e03f431f849d044a374c55382e31e4a3c6410c8f5f2722077c0a440fd800e3a2c691812700d7127403540d380b2034c07e81a1032d034e04e849d00b2001c31f8121032e08940d680d3223618fc24e8225013a086408582e3152d06b602c8121032e07340aa86a51595048604e849d00b2001c31f81971ba6089410c8121021606b2090c00700b2065c31f849d044a02746e98219201a414c0ee81208497023454d41ad9ba604820d0c03f29e9048601f81212629055624e82e3071e4c520a4c1e908922a6c60082e301a10486171803f271a4e4491181e91801042e0f3824a812b06d40d18f7e80b303f402c81210292042c16780072166001c7ad8007006e4c1c72e82e90632200c8c2807f02aa02540d080d4812b0554407937b03b21a940e081fb031a370c971809507a21a6c38b85f11a02461c16a41558d4a124414a815483430c64401880f26f60764028800705d5061e24e8669104e154a0aac6a5093a18fc11f869d16fa4d6a0a4c0fd25d2048600390b301fa01640038121112a413ca0b8b69024e3d6a090d409021703f40e9805881fb001c10740fb83fa048202cc007211203ec0258041059e0d4c352863f006a4efc401880f04523f749bd82e91cba076402c815f1a2203f425d8e2f01ca4e3c00f87990f2e1b1207ec22900a2001c08540e5901e4dec0ec8fdd05d2014425988970d4a18fc25d869d271e17942f8879908c2243427a80e480b3203c167822926f607647ee82e900a212cc44b807f00961a9431f80d1152a))))) (q (q (q (ReplayFast.packedGroup 6 0x370a093c05f018a049c3c284a90b2e128426288ad114a10b414c87bc824f017c062802d024e3ccc2858175032606e4a5f8f0a824f00b4062805f031611c417180b5018e38fc04b850b024e05d20c5c4a90b2e12843d2907318c622a440788a127ee3f8c98b8e3900920ae4052405f818a017c00a8dd31ce6432202fc0c5005a00542cb805f09521e940c582b985d2028e25082e30c8a0ad433786410e9247c202fc4a120f2427c79d80a3298e4e247f6805f1f2d03160628efb005a031400a9151212a3dac159c2f304a34efc4058129a4b64ae206ac82f0631031600a859709520314094815901a90916675945519b5056625482f3031504a601681291d89050667591ff246504a62548597171903162548597018a165c3848f0081ab2e3474640c5971a3a42051c4711c8500b601680cb016900b60168eeb005a3b3c03b8efb002a1e947808785057203140668fcb03e60b1c74f407787963b3a016c015005a12743d2812904a2028c0ac80cd0576031403b8fcb299e059406a87a50382147c6e1948b0d4209140a040d5812a0214401918501a905667368f5b002a1e9416787850566072c16b87a124d251543cd91ff070e4cfc36783772012068c0ac42d783960b3c3c282d7201246740ec86f11cc10b5e0d182e117090ace7da801506e206d497590090382147c159812124d251548ff81588567070428f82d6814704a488d87a5005a04a400a82d5093a0acc05142d782422e8a16ac01522410b161b8939922fa0012128d0b3025304a416282511cda03347e581f302863f12128c471006e165c5d48e17019a0aec7e581f31e220dc40da8cbd04a22e72167c0151ce50b16861801505890b1e1b88cc2858b165c6218b8c8253011409482c508e239f2162c0370b2e11bc2388ba91c3504a60228128856753ac3cd91ff293504a60948e4b08ea435a094c597006a2ea470984751e8d0316a2a8ea522f100b60168045819a0b8455f402d818a00b40228eeb0f4a0054a2a8421277e202c40181071102203c0518e651ebe449425c90450ec206ec17483f105c20e7a051c78505c23252022c02d018a3bac9df880b1006201c40488531102200442391af008a398c59a8e64808b0054083880f1bce01e401e845104460acc6ed8f5f224a12e402490450ec206ec05182e905ea0b84322864105ae0d441e4826d05420fc43f9827d01a604a402242b386de4462083c2b3225503761628d5b27ed00b601680c5802a031406e8107057311c4706410789561e942388e7b1719037606e84711cfe2cd473c40dd88e2383a062c007002a0ae462180c5098a22ac45688a9258a229440788a1171a3b447038e871a3a3b4c68c87610a1601243c28f6301ba1eec3de81070ae207c40f784fb075a0bd499640c5a1b2434c7288ed90ec206ec01886f2805b42d476681d3216e1d84285802d01890b065bf8c6907be31ba0c6c007031905060a082c10f721ec467b42c1828233943d68ce0805b00b401b8e46857316742cb90cc85672cd489942af95622b6c18f8ac4854b104c9e1411b8336046a0b5c22f02d50a762ce82a4853712745554125894e049214ac03b172d0a3e388854284ef01ec5c540e386be038a139c711231d09be18f83fa84b701ec39e42558ba24d3a128c25504a201d2110c25b044109ae0b6903e84cf429c0dc8f98830b10b40c241dba2063ba485891e91f6502260ed808884cb525c7d6421b8216529c79241d3a16a164c85b41898312164c2ce908c831342742cb908a828f0ee42cc8146830b331c65c83e119c505663b68b9317420f745ca414982923bb40dc8e9c829306ec0da8fb680b3402c02c8eec80cf3bb40338eee828333ac67487af19b504be0dc8184824f38fc0dc8e1c812f010c2509255270a025a08cd26b0b222bba08bc04303864952072c7a50b61012e0d38934802b0054070804a818b06ec5b9404b80963952058c0e11c8901ae02b805d097e0c5c08c80b0802b062400a8aa700d502c610d80b280d70054025806b01620d1c87781410096005407280b1022e05b402b84bf024e031487c41278b3e0b1a08bc05d20f902c600a80e502da05040358da9009602c4237811721e6049c8774117a77e202442293bd025d02c600a805d01ca05b40358da90096045c093846f210501ae00a80e5009601ac0e990ef009601740b68ecb20da4efc404884503620c54025917706b2076407490b080d7012c00a80b101ca05b47658da9277e200c450812f03b201ac352812711a23fbc85490a70f061434254945880d7056403590a681cb4ba400a40b1802a53640a480b1002a0394025811704ca4efc4048845025e07649da90fb0b320452132c0b1002a03940a48117009611bc02b8ee31dc23b7c35284a90b32142c09793d903b20abc469411780960174237805720fe420c84084f704ca167c352811684cb41fc9d68ec082930054a6c80b1002a012c0a441178a16045a0a4c0e51d964efc40288ab18c2052487d40b1802a02c40b64263a74a4efa12bc841107e20c440793fe849b12b40f385990ae5085e56e93e281a316645d440658082099200ac189009600547a6401f86e206ac5ca4015802a007c2508da900ca1a9417182b5171e175c2ea82170eaa00fc0b6936d009641f498a819305c609349c890f1295a0342126d41321e203460f3842b040a) (ReplayFast.packedGroup 6 0x3567759119216600b406a90e102063d6c0288eb1209d0356859802d0a160c6440491af08a2040c03c8803101a074c0c4863308fa201c44781eb026a142c09683191006203c0818807111e3d6c9bd81d903aa0ba40288809235e035444b856708c2179434e849105d63ed209acf4b1f4a4df4a598134840f517c97490bc83d74e7485941d38a163e4c6e088a6831712a45c6859121810356228850b01aa12dc13b94b305fa404c0c4937d221a3efa0bac17504ed06260db91e909b2194a0c2c00721e9042e0858219154905d6492856d26ed05667ca832882ab0aac2e5827e81e31344078414d800e3b720a0d1930b2204be00390ee825b06ec65b812c821f043c27c41298b960c2a090c50b036216542ae411d83561502082c803101e202c480925b01b903fea308e6081f7079ca1240f1836a041206ecdc71b963d6c051912081ab01e47b293bf096a396a062d3d30c6649f406282e904da43aa062c2ab251102bea398855000902ae89782a105e62b9c2e2862b0bca21cc47e8903100a20646e2402d805a446a013c5d1004d028e31a82f309722b9c89791a5124a34149bb8d450d060a24617804d0816494a034c53106e5017e0d7805e80cf12e49b1405f806e02aa00fc01f1f7d015680091e708bd006600c911b003200b600390f08033019c016849d00be01a418e80550f0a00643d280150382359c0fe88e1283a4dc45f6842d19ca0974206844519860efc0518b4101e23a72051c40d002a4dc40da80a3059615f408e8c5f0552388a033c0690f4a005403380ff005a017c3c2805500d210b467280af02aa3baa057c1cd03963a741b8833b1985019e02f806900aa1e9400a80ff085a1e14672806703464022033c0d517d900b60348055085a02bc02f878500321e9400a802d1ace019c2d88244805b1e14062802d1dd903162c98d4d12664b14a54805923aa2a82057c05f00d201543c280190f4a005403f80c5085a050459a80dd015e1e8493494550f3647fc1c380fb0d9e0dec0c240af83fa375418e8ce5192a2f6c87184671cc6015c0609329023a043c165923f230e02bc00b806c81bb10b43c287a5002a037407fc7a124d251543cd91ff070e1b3c1bb818481bb01fc02c8bed19ca03561298afa818b017c03480550f0a42d40e98d4d06de4b14499406980aa0064034908880ab00643d2801500aa035404b939c80ab01543d28015018a127406a87a124d253aca2a91ff070e19a4876818481ab015402f85970f0a33ac57d825f085a3392062c0550b2e017c25a8785000e429c8ec88ad114a353202ac0d500321e9400a8055018a025c0038e3a818b015406e805f0f0a0064062828a81bb035402f80190f4a005402a8e390182025c98740d588e20154003906c812f030404b40c581822bea051ca7d1929025e3d08ea5040e0a5a02fc2d500320054016805e811f043c222405f8952165c5c68f0080ab01a400c402d817a02d200cc015005a017c00c90b722663d7c84682f3085a035477780551ba62b5c7324055a11a1e94216801505c6028c0478c74803300b43d2801500aa00643c28097018a07342168291039a3a9417180b502aa339492b82470f0103163c287a505721e9400a842d018a3a940478ce4818b32aca2a8ca2812f00643c280550942017c01687a5002a41bc04b81cd05c652fc0aa8a7d1f1e147c1b8812118d5025e0c4908b0a160b8c05a82b5018e171404b812f1f1d006602a805f005a005484980c5039a374c73482a905c61914a5f931502aa3efc00c851f06e24c640908c34818b005489580a129063efa02ac05f0f4a03143c280dd025205d40ac8e8b085a083417482f105da191400a93bf1016200c403925b108e4aec19482a700aa3c640e0851f03161f749b88afb048e339202ac07908a20a348c284b50346503c31d805503d6037c99d40559c2a34e469e822310d61fd441280551e1e05340e5815f1615015601e837101b6015407f420d84a23a2a0c5c51f038200548ce947b1e1e04840c5415980be031406e812902ea12d43c287a505e605642168d55002a07640f68eaf0382147c8ce947b02423a740c5d371058d05d609480dd018a017c0ba8f5d166a3a2a0bac7850f4a056477680670a1602843b08d4d1d3a24cc49892c5101e52a429c883500b213448118e0a82b30bcc25a87851bce49f49df912f03aa202c40182a70546496c480880f064e2b343429377084a1c3c2de85eb03de494a0a0cdd1166a348a094c0c501ba017c76682b31e7d037602f802d20de04a47618f2f002a0c64401884f01ba3f92094c02d00be3b0c8378b352115031602f80151eca3bd49df8803018a213c80980dd8a3e130410640c5802a041c85e405f805a0054062805f01ba374c094814102b23d142388e1882b339b456b8e4a828341d42388e40825343642388e7e81bb017c7b580dd002a031402f9151025210b494f84ab02820bcc96f88ac828347642388e7482530bcc25590cd23b2049e09488ac81bb00b484a805f818a165c254805f024e374c06e8159085a1314456925b06520aa470b40dd818a049c6e9802d01ba3cac2388e1081bb0314093805f002a03740e687850952165c25087a50ca2131445488a127ee11c40a083a681bb00b43d280c5024e374c0e6805f0f0a165c25080151c7203747f1814185c602d40a092570492)) (q (ReplayFast.packedGroup 6 0x42542d7849d0ee648cc9f188031e6224d47f3416f82fa02cc0d2816f218602cc00b80151b5205f40d2816f1e82364c86590c905e62e440c981c11a863fca0b7c0171b5205bc6fc91530b5e1dcc0f5416f802e12a46f384510bfa001c03c801503da3dcc8ae8dfd05e64efc5c6912f1016200c15382a324b62404407832726ee0ff42b1856903de05ba0f6cda90b5e1dcc62b81eb8c8a4a145be8186834b005c00a889503d905f605980d70166005c00a822303d607ec86185fd000e379c8a18df71ed6454425682f3277e2e34897880b10060a9c151925b1202203c8c2832726ee46941fe8009009a37ec43a892d107623b40fa850d034a4dac0be863b1c0617ac34341fba18607c6237914c83db3d0486294d5219107ae0598173800e098c87740f1800e43da059d11b002e05cc0f581ed279602cc9a890bf1b162e442d78773032607047f88f9b01b600cc6c59351093a4f841b88b7d0aa613446da40b3802e4f2c89180150b5e12743b99233006e114402b80c1224240247da904d0426076431980b3250a12442e280f10aa507b688d90b303d605cc00b80570182005488c91210a1607c480481fb1f6a142c228904d0426076431980b3090e07b20fdcdc91b9a015c060815f099a1e2a0f8c1fd298a4ca47da8487092607b626c81b7006e021c8f488090b8a46bc92241eb912a42ca0b9c017224642240f581731eb616bc3b98c5703da446c17985af093a1dcc91981f1201107b62d7849d0ee648cc00a9133217a37ac8098b910326085a0b9c2d51eb6446c85982f302e607b20f8d3bf23124bfa0f6d1190e6240220b9c5fd02e6379c01b845100f2018c6e59119277e0984401880f051a06ec9bb91a503e207bc02781ed113611e20f6c87710d60f3c1b584271bbd07ae7ad8015037b4484179927d223906264078847030105be43a886d0d0e23b455441679b16207a0a8d06f1a0a3cfa0a0d0e7010904ce5e088aa818712dc2ca850b17fe030c461863529b9030e0f3850b17fe06cc46188cd101e2284a6e854f2642344c05385750c7208d402787870812030a085c0c703920d92084d07708d211bc836409981ae422200bc0170132035e003907c817f10fc96c4099802e4222025cfef288e42ba014d25b1202203c05140178052005c06a401f9ba63b3403c801f1fe2144469982071005007e6e98ecd038223840fe801f28d500a600b90b2803f007c7cd4017802e06149ce802902064b92014c02d0096040c00b80991ba604cc0f394e5001600040a0813303ce12a463088a9101e029c17494e5008e166405f8103021650a401480d7043900a601f8dd3093e147c0e381311c56006c0148da902062c3c08492b482833184455884d246a16640b885d119ce30ac14081510cba0fac5ee41339ba605b2085cdd319f6042a04cc0170206026401681331d1a12a401b91930b323c9a099c017013200b4a1a8037175216640b640998132005c08180ce8257001c74440cf800e3d3204cc017005a040c0258099019e219a04cc09905ce2cc455f85af190a04ac605823d0482091c5bf8c750266490402092d900463d9c1108c81083e159464a412b800e07b47fd40998382147c0fd903305ce2dfc55f8099181609240ff824718ea04ac1f483db07ca324c637904918d104ae1738c750a5e04aa099c3e907ca324c634877106f904ae1738b7f0ba2322c0f58d610bc216fc680862f15ee0f94634409983b2370ca3d812b23be32542b78098825707646e185af190a159c04ccf671901005e00b911e803f0b9c0da8f6716ed005e0a0820d003e012c0168103025605bc00b8219043604cc8e6842b1536059c07f8a76802f127c9ba81c7002e02649d4878116f606241cc82bf094a08aa0b7c103025604cc0f3816e8313087c5a694b9048905be173842b1572129454b4133831238da00fc02d0096083400f814081af12dc28881990265007e0b7803f003e040c10d80d68267095c90640d7a09e40240cc89351116438401e85d126fa4dec0de84d11022036c7da81cf01ad007e0b78133209e00fc09881030202147c0e384b716f607642528375085638ac6aa801b160a0bcc00f41f78c6a0ffa099c16f038e040c0808251209d042616583d105a607dc26081331a020424567807284a3079c5aa81ab1f69091620d82ae84570b2c157416f82de219a106ce532246012c6e9802d1dd6040c7ad80370106200c2d7884f0ba20c141b9875520121344a3641eb82e20b9c64541d39ba63baa05fc0bf184503f600091a4809703f4025818481fb447c025c1eb0096430207dc3810111012e01680fb0096074a06ac007214902c601f8f4100ae0adc1158d9300b5012e01680fb03d6035463188a90096001c79e8d67017a03f47f78957289e42ba025c0fb005a001c0f580d50162031c63188ab246a4b1445480070b221d94025836107522be47f784d1050a099a0f5c1eb025e03ea0f5c0fb005a318c45592350ba251ca0e9c4a9066d03f605e8d6701f903ee07d90b28313119c135414182063d6a07dce5301f642ca094c03f217205c42e581290eca51cc67988f318fe45ec53d8f9b02be0724a4e8bdd034e3fc2096c50b08a2511207dd119005a040c0968f5b01f6413a096c0d5018e1d9455f8af9064a512206ac0d5005a04b40c58135800e3b2a096c0d5005a053425480370281) (q (ReplayFast.packedGroup 6 0x5486380c521890166011800721de01640a6802280df01f477f405980b2006403786b1002a008c04280ed0b3a041c26c80f6820f13945c640ed9662008a037c06f019e008a037c02300b20064042800705b6041c355810909b206dc0038319100e211c401880f006e01bc07691128213001c7d886d51f5d041e0ed85d122290166011808500b200542378f6d221e11bc01b81131f8e34dc26c83711006062440340ed86e2060202cc0590b71022e2e8845a80b312b401b805922a902160768ef901da3da40768085002a057c020808b229103b6011814d0032021407686b1002a008c0838f7102723dca083c01901fb1ac416d8b3081db008c1e58023010a00540af8041221e022c2dc40858046001c8778023030a0534037c1bb0eca34dc0ab84590609016602c91928047008c0428057018e00fca0b806f02ca057468b816700460214059c0c71f45021601180c7007e4e3404290b2815f0dc415585cb015d02160429118814313b45714085810a1d8421687a50efa008c0858b1309da335c0508fbd06e20cec65d40a1818e3ed45e4824f02e50216891889500460064355810b1626021400c8023112a1aac076911f08a21d9405085ad02de4b94804807b0a1a4f22050d2e5281201ec0964085a25207dc8954023a166021401192f3279602cc74e8eed01423bba059d2f322322cd488d40239dd63d6c0598015010a03f4011912081fb0c64405925b020e0bcc95c40b3a232021488f875d0165037636080150d7d021604290b28053202c0148802810b006444a808501ba040a042ceeb0032225404280ab01bb1ac489140ab8632200c407880b1202496c06e911e810b1aac8914069837a3d2c2328f6080b3174403483048033006406b80192111008e17980592572218442f8805101e03f40434019810a00540118019021202ac97980071e9a03c4093c0071ba60acca1a8eca8213021408480ab000e008c042801925e600540938e891e9e3d5c09cc59d017d049e05580070046021400a84ad02723b7c77391d905e6049a09cc00705b643ba055c0850046006400a92f301563d6c8908eeb277e200c4078d0521c102ae0848085815602140c240aba23e021601180ab0272021406b4139810a4222055cdd3018e02aa094cf4f1e1a03ae2e88148817f12ac5c6409f800e35ec855407d9a4e01f2042c0230ebe02143af842d0f4a0b9c43380bf192631d404f8ec7054a097c58640bf85ce219c6498c751db653ec91182c08167174418240ab8f4a1df48ab409f83820804a17940b0a3e16ac0be813b0e9238842c2408580461e943be890880b70f2409c402380b6008c6e9810b018e13b40038ae121de52ec8524023804602fa026d10f2191008e02d80071dba016c01180b30156001c00a92f30112027c003855f0446429417984ab000e00dc6f38dab1f4e4efc5c691bd1016200c4038809054e496c4079185108e46bc19391a526ee0ff4004804d1bf620ec46b81f50b4a067404240ab80b602cc01192f30082057c00380150112022c04fd2e51e79022e17993bf237a200c150880f00e6011c8d24089a85242ba042c50d211e13649fa4023817e016c0c2805b1662016c011814c80fb009c780402380b6001c0598023214a4bcc09783191006203c003808925ca02ac87b802b89761e44442864b00561a7a011c02300fa14ac04f84ed05ce31f203ec05b166202cc011805b000e14ac2518edd0b5a14ac93c80850c6a50a403e4085897644b415880850742202c04584210d19008e01180bf81ae016a05ad2592161008e05f80230166057c077855f0446452c2d580b4817f008c8ad852b0efa1d94484402390ce02cc01185ad02be03bc2af8223016b018c1738c85029e2c5a03ed2790c6a4322011c2e70a56128c02d80070166057c02080b500fa143401190f50eca03b44ee904321ed008e2d6816b02860e8401180be816b3de40038ffa80b7422407580c7016a448c05980eb1ba6446408581511ba613b409490b30b5a05bc55080c703461d5402d90e91ff23e9428685d10341016e2d6816f018e00fc22892f325ca402403d84b30a1a447c6e68dc928b6016c89083130599068e87092f31f6a05cc22892e5201201ec259850d223e516c5e49121049e148a0b9c075223e33e43b28371197504a644a812882df06fc98b8525040205cc9564129825242ea0a4c4d9020b2d5c89340eba1123bac07580b30292064c0b7851925c604120b7c14900b202ca0a8cfb509b242ca0a4c0b301d600549798149224243841308f5a82934a0c0a840eba11203ac775405980b23de40a440eb81d6448a082c1a3036a40547bc8fc081d7447c05992f31eb602cc0758105034606d40d2863505e612e40b780a50002020c93d880b07d24b7a0d2d0131ef23efa0bec5190402502c91981738276493a082d2f3020a02120a8d0bd02a2428a075c0b325e644b487090091eb6068c3c885ad0966050404281d9100603ac485416f85e6204440b923524b619641f483268287094c1d0408b8c96022c94b40b3802e02cc084c0c7016902ce059814d1dd602ce0598017021205bc0b980071b5203046d690f91722072c7d381f3028505ce003817321e105be07d80b28213005c0598da902fa12740b7909b0b5e1dcc9198109070a072c0d2907529a63f8c8268f8c834b36a42d783850326) (ReplayFast.packedGroup 6 0x4df426892350ba2127c32e8755287608647b68c611156174491a865d109a00f4a72947d014502c604b801920c1028e0f3806c812305c4085408fa9ca002c98480a31aae120c31b86390ec60a3c1264089879601a2035c09700ba05b479e8d7f1b0202248534069803a02447678097063a00646d4800700d2046403580bb1b06023c14986ba80d7025c18e801900d2046403590c309521314456925b1156213491a81231b2e36647a38089219d01ae04b831d016101a60038097007e0c7400c8da9093e039405d8d83298653cca26806b00d21aec00b8bf715b503968618097063a006481b90c51e823184a7288ab0016000442681548123007404b8ecf01ca024400c814720ea40ac055907302661312048c0e5012216cc04b80c9023205c412a8ae88123025c06480e5012e05c404890c081cb41c48c88096818b167c072401d803a03140788103025604b407b92e482570074087c10f012d03c604b80191b52430407884bd000e360c0b18ece81e3025c00c816d01e244fa058c019206d007604b814d019200fc09582bb01aa017406280b102da04bc1cd85d108c607e403884ad008e44d410e81b3032200a440884d9003a070c7d340b1829a04ac06a812d012e00fca708765012e0aeca0b821d0db20c240d380b1285104b606a80c5025104ae0b880d5029a042e2e8809701920b7c55d40918216025c0f9809700c609547ce81b906e22e646338091068103c625384ad1e79031628c80f1097603140a640f1825603c406a8103025904d60e38558825b32fc9728083800e020a095c09723220532094c46321dd049e1198c6082270aac5bc410f803205b2086c05d019d0416456925b020a3d32084cb8d020f1664878410585e605fa07ec007012e4db476e40f7895a44fa076c80f02e9039689f81b305f1031e04d812e80571aac01540af897602ba062c49f047d007600e804726564ab2061c4a1065d0306386870f0d0d02e602180e703864d8424593b1276e02e2059d2a9067204da058c63508a21434a2788ef118639bc32a40938086070c6988093091603ca057c7910d561a62055c4ad095203d2051c5d10cb902862cc8708812f001ca03408d8ee61ad404640959752168c858408f802e0394575408983660224061408d8c8a52aa045c8ef28ad02263ae83a8810f12840e89312810b0b84320407d95be42aa03bd35d246e4dda037c03d26f101b62e8817100da2d4c0468aa280db05c42e88c0880d3015c164810f00d90166a2b82f311f210040bf40298eca17449be80291126120c5dc404d8f4a1aac00b4029a7da4df2012c211003e0b2c9ac4023881a10449a3401f8a4a530200cc01f0032035a00fd089003300640118dd3003e0534766401f83a6374ca1a4019803203548598019804a007c01480c100ae4974979801911b6225435892f324b206345c640258052007c44a8019282e008c3588dcd25e6446c060805724ba448404b804d00b205940ae802480b34bcc00c93cb0046446c01b80c100ea479415082bd0c3651ac0478095010e202c401925b08a240249399123085a1e14191867919bd013600c86b125e60134282815d02ca030402b925d25e61ac404b93cb056e505c02c8663061a30148c381d903fa358c8268d5080b312749198dcd0c8a12741ce881f29da528411d87510a050136060941700ea0af404782691b9a080a00fc0290182015c92e801925a61af406a80230b5e4b4c86392f3216e007c8514029809a016403480230032374c0038ecb1e7a42bc6bf8d81277e0bcc01494d5101642ac92d86b1064e10b485840698046013402c806900de374c00c80770d62374c0958dd3000e3b9c0938ee880df374c0378e8c80d301a402c804d01f6006435880071e9a008ca14812724b101a60268059000e43dc36a813c80b3008c00c8dd300b236146c48ecd1e7e013485e802900d21ac485f8f3f217a0bcc23690a280d33cfc85c82ab0b0e01448514029a18e00a49df40598046074c00c8059009a02ac7ad86b10632202c92d912105e64ae48914059809a008c0348dd30219013602680d52166013600a813d009a008c6e98059003101360118dd31dd6006444a86ab00990166003943501f61aac72b404d8ba20c143af912280470134063803f271a006402c802300ae027402680c724ba02c435d4059809a02cc011c02301aa0134063803f271a008c097804d00460164085800702523d5202cc0190046013402c810b095a031c03e8023000e02240c280839b4e009a03ec0070d561df403e84d901421d943b0911480fb001c7d9808b1f5d0166011805900fa0134063803f271a008c02c804d0216020c8638007015e42aa041c0071f3101660118df3009a031c01f938d009a008c085805909b245542e8810480b3001c2378fac809b008c02c804d00fb001c853404d80b2008c09a8023009a0164979800704c642a202cc023025e008ca1a80230032001c0268103002a4bcc444805927961ac47d3800709b231b48a7859d22150166026802327964bcc237800704ca4412026c0592182016476780591e820064011805900fa020c07e90c529aa0132041c07d00b2431c01a80831016200c92d8901101e36346c880a3219101f602c8f410032016400a90c70946008c00384ad00fa1aac0c590a9216208bc2ce875d23b20c6c7f7407d80b2)))) (q (q (ReplayFast.packedGroup 6 0x50c2076c49f05a200640268449067a03a40d58019013a031410c8c0104962d2a074c1ab038e00d41b88b9481cb039406cc13d01b2020a072d191000d036e0d5819e81b303ac01340d7893e0892014c0010051008e02180e70046070c6ba40d58bba0a12069c19b0852221c07440d1855606b2067c49f045e0402063c8c305be089c8c28b608123228c04840c583ba3812059c2e10d660d42017d18502f200ba054c27910224e8201ec50d0079024625c80ec807706e401d407785c202ca015d0ad0055019e00a804c80c309c49814047850e036201dc03b01a5011626c8294807b12e413b402f901e4614054819702f500ae32282e11eee4c0c8c540138056001c02282230026087401e822302d202fc04181c7006a0472009c367009201ec11181dd00ce20444098801007a20c440e8367006202fc041827d01b606540178d1f04ea12040094045808e33ec0e380c9013201148ce808f03b20182022ccfb0192026417986750106071c111803503560dc42158b95008a2e1a030c077297e04f2023c49f043a077425c935f01320bcc2158d54808b4864207820e807b47349b29290806b127c1be87010e0e50ea015c027004200ac003803d03f207349d5803501320bcc41a881724b6505c0588b9125722cca01ecdd300c207e401e8de3018900f66e9803d1ba6378c02282f308a212e403d8635039a127c1ff935d09a223bc9ea93bb114602442d78df1008d031656b80988003000458940bf800203fa05dc00103d102de0008bbc816b00047dd40b180023732055c00121d1028e00091308143000482b409f80023ef204dc0012121025e0008478812b0004829409180023992047c001216502360008fb8811700047e0408980023e1a041c0011f6901f6000912080e3000482d406b8002371a034c0011b95018e000901080bf00047d2405d80024382025c00120f5011e0008e6a808b000471e402b80024464000904f0002001c88e80011eb600046e98de308e600ac01ec0011c8d00d60008dd31cc100ae1569088804f000488c40218002413a003ceeb000300f401380970056017400c8001095605b40038021006e026c8774021812e00ac02e801902da009c0108044804f00040138007095600d40844045817e000604b802b00022a9c0a640358002090c015c0cf007a009c015803501ae0bcc256812f1a560d1445640358056009c003804520fa1c249df880b1006496c4078034808b03540158027285605340008007095a027432282e30536035ca568105098900ae015803d81aa000400a94288057035401384ad008a00f4063802a808b03540158027000e000424e808d00be43e2015c0fd0001009e013816c800706d4001402781f6025c00c80010d660112007c1dd24ed000e1b88037000603e422c800f0685000600390f501aa025c96992e50002009c06a83191006203c256803723260c7404b801902da0e6c1ca8599005603ea01ac2f326ee08b4193402b800e020c87880b5025200aca144027800e41f401a80270bfa000406a811102da4efc2e8880b10062024429880f108a0d742568d13000e025c0319409020e36ac0f38eb1014e002c8bf826f284100d6000803502da035401b86d51752168ca14818f24b100d600381112149009e0008035004e05b40038047006e11bc0689104808f001c05090a8806b009c0b68047000e00d401b846f221e063c8888ba8806b001c8578035031e0252023c0070daa01f2013c111013d007624f807080030074034804b0002009c0238097003205b400392d300d63184455923526ba17442548f4f1eae116c0268f5880d7007404b804b0002009c02392d3000e3d42023c097003205b406290c0804f000400e804b012e053424f810f004e001c023806b25a63d442cc8c61115622bc91a888d0a9e17449be865d09a21d54a1d94431e2d01ae0038097215242bc79e8599024d011e00e814d009600040878047285a025c00e814d00960004087804725a63daa023c007012e42a463088ab10623d0442494c31fde3f4c7cc4027829a012c000810f012e009c02392d308c63cb2023c49f012e3cac05b9078804f0534025801d01ea02ac31a80270ba22fe2013c0971e562124a61906d1f1a52f47f14001812e012c00c816d004e079c00e84ad0b321314457854f115a496c455884d246a539400080470016001c034814d00d600fc044808b009a0cf411b814524c6085484d408ba10e174410294410cb9022604b8019285a05b2038c51f026901ae256809d012e006401f816d0b32079c2628007018a22bc83690c10a9e510ca1c82051fde3e640c9851f01e604c2013c01d00d2012c86184ad012e00640b680071b6642040139109009a08a488584c51ffa0852025c04b021a025a025c097029a0324034801d009601ac15d8afd285101ae0258097019200fc15d806b011205b4a72804700e1022631a845100f651bc04b8dd3025101aea04804b8096001c04b80c905762bf4857404b812e017406481250cea430c044816d29ca16640068051098a01ac4548cfb0095022604b8dd3214a18d403d90c11f26022a034c01d00d20224048809725a611bc05880a3011e03147ba408f812207c423780b118c222a405188ab258a48d442688a1111a4df42e88bff1c02023a051c46f012e024400c92d303e202c463088ab111a) (ReplayFast.packedGroup 6 0x212c428917b101e46147d58863234a4ddc689892907ea0fb46a2804f03ca1d6c1ad83cf10f601a440d400b80720dc421581b300560bcc25c817f1aaa218442f81dd03ca078443e880f11460fd41f691a501821d6c1ad83cf0016013c43d827b054e206a007c019001e01241b3400f813200ac8d28811109a207400c808306ce0aa401d808e800b0064015945711de203c41a83668007004497b4001876200ac0478003006e00140008083112a3f2c010931f00b9000e02e800308ca5062001c21d0002020c0288037097219d4002807f1f9600840d793e324ee202c40181d903ce07940f0858b101e46740168fdd004e007c17482f507920f5400780030279003e0008083000a3f2c01081af27c6202c4408803057602c4034803708a2505c03d86b305c202cc01f92a9084219ac13683ed241e1fcc1b584c701c50016047801700fa0264130805c8007174431a919a8003005c011802100fa023c25c84510102202c4018807101a162c4298881101e211c6898001027a096c01282f705ea00cc0078b09236a00d4034806b035232340758003000a13540a587590a2d00ce00b807d0046008404780811016200c4078001027a009417a82f70972344c42981a900160124028891700d201ac0198097113621ac2e8836d050100967ee805c8003008c0108025010203bc0008807108e200c407801700fa12e40d48033008202940048cdc8083008c010802501de000427681a9002e01f403f82f30132075c1708b74804b008c010808f0102200c407880b10a606a400b807d093a017423280251fba506404c82e90d664aa4959826d0b8a355a01fc64505c2018435980b31d8e0c3a007c1a90066003a011c0e1004500d61b885d10da6000a011c023011d00ae00b807c80470d9c0118018804b46546824023804a0a8415d8023283100960588111027a033403a94cd02ca057401540238b9a0b1200ec1f9060e008c00e8007004a05dc0108aa70c8a0b8c121929102d202fc04c8367055200b403e8b11058652e414d87a116322cca012c01d000e2a9c01f8025159612f4250941701620b8c12c830d0a420a0c04c8367055200840138b330b6e0a7401a403f81320d9c1548025004216cc59182e3061a00d661b82bf077a10ac6394025817a359c8ea808306e20b8c061800109da4b54632401d803a1944011c103011d007609e801d00460264010808f00fe4efc40188071012461442391af0486009c0d8939d004a00d401f40258486009c010808f000213b40418045043a075c0128b74806b4efc40488450486008401381b1282e02c42158b790542010402b890d00e605140ad82fb0461008e04c801d0042023c03e802d027a008c01a803f8226506201ac0e106ce4efc4058809108a2204429925b100e00dca0b80b100d601a401a821d085606bc01f808306e201746ef80530792011c190827b05d2047a023c32705e2011a01fc51f00ae0a7c8ce81c500ca4edc056820b04e20cca01ac645282e02c402a81df16661ac43b9813f16fa04542c7818680474efc40491af108a01e4016845110060a34405885324b600dc0358069004e2c8c92481b102423d4c04184d709a618ec365882d085608d411c92bb03be078c1b38153043a015c03283af074a060a00ec01d011d006e041850d1ef2087200bc015011e04f400d8017000e044400ec0192739005e00d805d011e005c1b4801927b9006e02e801d003600840478007006e005498f821d00a212cc1a58017233a07640d79276803700742af802100ba01442598015027a023c228806b002e006c04c8023043a44f40ee8811102648d44468899006a009c08d92f70152034c3a080df0c6618dc599846526fa50641399101015d00d625d94170162005409e80d7093e1464319864907e64982011c0210132005c00a813d013a070c07380cf004e4adc01180d508561d940d9885c8037007402e8021002e0b740138035043a006c08d4035811e0de49ee401d80420174028808f005a00747588006803b01740288015027a023c00b8035013200749ce4035804200b40f39321102220c4426888d006a509401340358042010c016809d039e040410e81990ba201bc99e401d805a008400a813d002e027406491cd0126009c05b821d018e2ffa00dc3c905be089a00bc01501c20d9c0478083002e006c09e80011d1d006e00b807f0036006409e809900ba008418c81a910162da40ea8141110200b417481d9110a4a5c02d8b328037005c01b813d00ba0444259805100422c2404081a9005a202c93b888103b222141818b32800b17441b883f504de001200bc0e501b2001c24f80170156014416880190142026c04f809d0146079c990881110623f4c03181c7006a06ac2158371168e12940744017800e006400b805f0112014432580d7011a4c844089235042a119404580670169005e00380190036005c135846511ed005e24f82d10ba2005c02581ad01a210ac0ac8a7a802f06ac00b858f01322c840164017809a1e9400b8019007e06ac038809d017610ac03680e90c86007205dc46520ed01c604e813100db031410c806c809b006404e80dd08920cf402680c50432309a026c1ab038e2efa00dc007093e03b416883710ba200fc00c809d009a02ec038875f042a23cc47a917b1f56355c1fa83ef04da036c1e4801b160a)) (q (ReplayFast.packedGroup 3 0x204491a9197011d0036002901906cd002e005813c8013070c10e800b005604f4001c009001a12e400180088017001402184a126da152c1728117168a064c03b826d00420d9c10e8031009200ac25c850d03ba00bc0b0884b0792021419c83352566171414083d918e90016015809905e6002c25c800f002200149d981d9065a029a002c011013200aca2b800500b223bc04880948023002c0078ad30279003e04c802b001e515c002805911de00f47ed400f80560264179800b097204f410e94bf0392008421583308013143431a84b90152096c00488372931002e04c800f0042020c1b8842b036600ac17984b90016) (q (ReplayFast.packedGroup 2 0x4f4047802b0c6a000c25c807b0eca002c075801b0011002e047802b0c6a000c00284b900f603aca6f8765011a142c00440038042000c00581b30a5600a4047400b800a08241d8400380060082004c4512702465a001c02b0016000c10e8009001600343b2802b0c6a001425c809d01ce02e495681d92096) (ReplayFast.packedGroup 1 0x60054047800102060c1c000c00103f1000e00e80018006009c00b807d0006000404e8012800700040038009000a000c06580868013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34889 : (runProg 6 (evenMask 217) (s34889,get4 s34889 0) p34889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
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
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h18 h22 h30 h36 h38 h44 h56 h82 h85 h94 h98 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34889 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,(R Z7366 u99 99),(R u1 Z3 1)⟩,⟨Z754,Z4444,Z754,Z754⟩,⟨(R u27 Z1564 27),(R Z5211 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u36 Z2650 36),Z6657,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3603,(R Z7655 u99 99),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R u18 Z908 18) u22 22),(R (R Z4753 u8 8) u22 22),(R (R u18 Z908 18) u22 22),(R (R u18 Z908 18) u22 22)⟩,⟨(R u37 Z1882 37),(R (R Z5484 u22 22) u56 56),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2827 u56 56),Z6877,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z485,Z3824,(R Z7785 u99 99),Z485⟩,⟨(R u85 Z1178 85),Z4908,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2219 u108 108),(R Z5996 u99 99),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2979 121),(R (R Z7020 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z647,Z4140,Z647,Z647⟩,⟨(R u27 Z1374 27),(R Z5099 u22 22),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2427,(R (R Z6535 u98 98) u99 99),Z2427,Z2427⟩,⟨(R Z3210 u94 94),Z7182,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3417,(R (R Z7382 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z776,Z4520,Z776,Z776⟩,⟨Z1606,Z5253,Z1606,Z1606⟩,⟨Z2686,(R Z6755 u99 99),Z2686,Z2686⟩⟩,⟨⟨(R Z321 u8 8),Z3663,Z7678,(R Z321 u8 8)⟩,⟨Z989,(R Z4777 u8 8),Z989,Z989⟩,⟨(R u101 Z1941 101),Z5529,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2857,Z6911,Z2857,Z2857⟩⟩,⟨⟨Z512,Z3868,(R (R (R Z7801 u44 44) u104 104) u108 108),Z512⟩,⟨(R (R Z1222 u8 8) u22 22),Z4983,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z2313 101),(R Z6068 u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3075 u44 44),(R Z7072 u98 98),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z678,Z4212,Z678,Z678⟩,⟨(R u27 Z1395 27),Z5125,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2451,(R (R Z6570 u99 99) u104 104),Z2451,Z2451⟩,⟨Z3262,(R Z7252 u98 98),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3470,(R (R (R Z7454 u44 44) u99 99) u108 108),(R u65 Z63 65)⟩,⟨Z808,Z4620,Z808,Z808⟩,⟨Z1652,Z5340,Z1652,Z1652⟩,⟨(R u101 Z2732 101),Z6824,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z384,Z3741,(R (R (R Z7748 u44 44) u98 98) u108 108),Z384⟩,⟨(R Z1037 u82 82),(R (R Z4810 u8 8) u22 22),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R (R Z2009 u99 99) u104 104),Z5644,(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨(R Z2911 u104 104),(R Z6973 u99 99),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u91 Z558 91),(R Z3988 u8 8),(R Z7817 u104 104),(R u91 Z558 91)⟩,⟨Z1241,(R Z5053 u56 56),Z1241,Z1241⟩,⟨Z2361,(R (R Z6142 u44 44) u108 108),Z2361,Z2361⟩,⟨(R u57 Z3123 57),(R (R (R Z7130 u44 44) u98 98) u108 108),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z701,Z4292,Z701,Z701⟩,⟨(R u91 Z1427 91),Z5146,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2529 121),(R Z6598 u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3292,(R Z7271 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3546,(R (R Z7470 u44 44) u108 108),(R Z139 u99 99)⟩,⟨Z824,Z4692,Z824,Z824⟩,⟨Z1791,(R Z5431 u22 22),Z1791,Z1791⟩,⟨Z2792,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z424 1),Z3776,(R (R (R (R Z7769 u44 44) u99 99) u104 104) u108 108),(R u1 Z424 1)⟩,⟨(R u85 Z1125 85),(R (R Z4872 u8 8) u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2140 u44 44),(R Z5747 u56 56),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2943 121),(R Z7004 u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z603,Z4052,Z7843,Z603⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5076,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2383,(R Z6262 u104 104),Z2383,Z2383⟩,⟨(R u30 Z3174 30),(R Z7148 u104 104),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z729,(R Z4360 u22 22),Z729,Z729⟩,⟨(R u30 Z1507 30),Z5181,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R (R Z2592 u82 82) u98 98),(R Z6617 u104 104),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3308,Z7304,Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3376,(R (R (R Z7370 u44 44) u104 104) u108 108),(R u1 Z9 1)⟩,⟨Z759,Z4460,Z759,Z759⟩,⟨(R u27 Z1571 27),(R Z5216 u22 22),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u36 Z2657 36),(R Z6722 u99 99),(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z284,Z3620,(R (R (R Z7660 u44 44) u104 104) u108 108),Z284⟩,⟨(R u27 Z945 27),(R Z4759 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1890 101),(R Z5494 u22 22),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2833,(R Z6892 u99 99),Z2833,Z2833⟩⟩,⟨⟨Z496,Z3835,(R Z7789 u99 99),Z496⟩,⟨Z1183,Z4915,Z1183,Z1183⟩,⟨Z2276,Z6010,Z2276,Z2276⟩,⟨Z2998,Z7033,Z2998,Z2998⟩⟩,⟨⟨(R Z665 u69 69),Z4160,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1380 91),Z5103,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2432,(R (R Z6539 u98 98) u104 104),Z2432,Z2432⟩,⟨Z3234,Z7196,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3436,Z7392,(R (R u65 Z34 65) u69 69)⟩,⟨Z783,Z4536,Z783,Z783⟩,⟨(R u30 Z1618 30),Z5298,(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨Z2695,(R Z6769 u98 98),Z2695,Z2695⟩⟩,⟨⟨Z326,Z3689,(R (R Z7736 u98 98) u99 99),Z326⟩,⟨(R u18 Z1001 18),(R Z4782 u8 8),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u37 Z1960 37),Z5579,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2889,Z6920,Z2889,Z2889⟩⟩,⟨⟨(R u27 Z524 27),Z3881,(R Z7805 u104 104),(R u27 Z524 27)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z4994,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z2322 101),(R (R Z6074 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3096,Z7076,Z3096,Z3096⟩⟩,⟨⟨Z682,Z4232,Z682,Z682⟩,⟨(R u27 Z1399 27),Z5130,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2464,(R (R (R Z6574 u44 44) u99 99) u108 108),Z2464,Z2464⟩,⟨Z3267,(R Z7259 u99 99),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3475,(R Z7458 u99 99),(R u1 Z89 1)⟩,⟨Z812,Z4644,Z812,Z812⟩,⟨(R Z1656 u94 94),Z5356,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u101 Z2740 101),(R (R (R Z6841 u44 44) u98 98) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z391,Z3746,(R (R (R Z7752 u44 44) u98 98) u108 108),Z391⟩,⟨(R u85 Z1069 85),(R Z4836 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u57 Z2067 57),Z5688,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2928 57),Z6978,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z576,(R Z4004 u8 8),(R (R Z7821 u44 44) u108 108),Z576⟩,⟨Z1245,Z5061,Z1245,Z1245⟩,⟨Z2368,Z6170,Z2368,Z2368⟩,⟨(R u121 Z3138 121),(R Z7134 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z708,Z4308,Z708,Z708⟩,⟨Z1447,Z5163,Z1447,Z1447⟩,⟨Z2553,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2553,Z2553⟩,⟨Z3296,(R (R Z7275 u44 44) u108 108),Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z172,Z3551,Z7483,Z172⟩,⟨Z828,Z4708,Z828,Z828⟩,⟨(R u36 Z1824 36),(R (R Z5439 u22 22) u56 56),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2800,(R Z6861 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z441 65),Z3787,(R (R Z7773 u99 99) u104 104),(R u65 Z441 65)⟩,⟨Z1148,(R Z4883 u8 8),Z1148,Z1148⟩,⟨Z2162,(R Z5847 u56 56),Z2162,Z2162⟩,⟨(R u57 Z2948 57),(R Z7008 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z613 u108 108),Z4072,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1307,Z5085,Z1307,Z1307⟩,⟨Z2392,Z6278,Z2392,Z2392⟩,⟨Z3186,(R (R Z7152 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨Z735,Z4380,Z735,Z735⟩,⟨(R u30 Z1516 30),(R Z5187 u56 56),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2616,(R Z6621 u104 104),Z2616,Z2616⟩,⟨Z3312,Z7339,Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,(R Z7374 u104 104),(R u1 Z16 1)⟩,⟨Z765,Z4480,Z765,Z765⟩,⟨(R u91 Z1585 91),(R Z5231 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u36 Z2667 36),Z6736,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z293,Z3637,(R Z7664 u104 104),Z293⟩,⟨(R u91 Z970 91),(R Z4765 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1895 101),(R (R Z5503 u22 22) u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2839,Z6899,Z2839,Z2839⟩⟩,⟨⟨Z500,Z3858,(R Z7793 u99 99),Z500⟩,⟨(R u85 Z1188 85),(R Z4937 u22 22),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z2291 37),Z6034,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7046 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4176 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1385 91),Z5113,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2437,(R (R (R Z6543 u44 44) u98 98) u108 108),Z2437,Z2437⟩,⟨Z3245,(R (R Z7231 u44 44) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3443,Z7429,(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z798 u8 8),Z4552,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1626,Z5305,Z1626,Z1626⟩,⟨(R Z2699 u100 100),Z6775,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R Z347 u69 69),Z3707,(R (R Z7740 u98 98) u99 99),(R Z347 u69 69)⟩,⟨Z1021,(R (R Z4795 u8 8) u56 56),Z1021,Z1021⟩,⟨(R u37 Z1970 37),Z5593,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2896,Z6926,Z2896,Z2896⟩⟩,⟨⟨(R u91 Z541 91),Z3887,(R Z7809 u104 104),(R u91 Z541 91)⟩,⟨Z1233,Z4999,Z1233,Z1233⟩,⟨Z2341,Z6122,Z2341,Z2341⟩,⟨(R Z3102 u108 108),(R (R Z7111 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z686,Z4252,Z686,Z686⟩,⟨(R u27 Z1403 27),(R Z5134 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6580 u99 99),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3274,(R Z7263 u99 99),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3493,(R Z7462 u104 104),(R u1 Z101 1)⟩,⟨Z816,(R Z4660 u56 56),Z816,Z816⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5361,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2753,(R Z6846 u98 98),Z2753,Z2753⟩⟩,⟨⟨(R Z403 u104 104),Z3756,(R Z7756 u98 98),(R Z403 u104 104)⟩,⟨(R u85 Z1075 85),(R (R Z4845 u8 8) u56 56),(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨Z2117,Z5699,Z2117,Z2117⟩,⟨(R u121 Z2932 121),(R Z6995 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4024 u8 8),(R (R Z7825 u44 44) u108 108),(R Z588 u44 44)⟩,⟨Z1249,Z5066,Z1249,Z1249⟩,⟨Z2374,(R Z6204 u104 104),Z2374,Z2374⟩,⟨(R u121 Z3150 121),(R Z7140 u99 99),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4328 u22 22),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u85 Z1487 85),Z5172,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u18 Z2560 18),(R Z6606 u104 104),(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3300,Z7283,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3577,(R (R (R Z7645 u44 44) u98 98) u108 108),(R Z190 u100 100)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4724,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u36 Z1831 36),(R Z5451 u22 22),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2804,(R (R Z6866 u44 44) u108 108),Z2804,Z2804⟩⟩,⟨⟨Z471,Z3811,(R (R (R Z7777 u44 44) u99 99) u108 108),Z471⟩,⟨Z1157,(R (R Z4890 u8 8) u56 56),Z1157,Z1157⟩,⟨(R Z2168 u98 98),(R Z5857 u56 56),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2952 57),(R Z7012 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z617 u108 108),Z4092,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u30 (R u18 Z1324 18) 30),(R Z5090 u22 22),(R u30 (R u18 Z1324 18) 30),(R u30 (R u18 Z1324 18) 30)⟩,⟨Z2403,(R Z6318 u104 104),Z2403,Z2403⟩,⟨Z3196,(R (R Z7156 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z744,Z4404,Z744,Z744⟩,⟨(R u30 (R Z1524 u22 22) 30),Z5191,(R u30 (R Z1524 u22 22) 30),(R u30 (R Z1524 u22 22) 30)⟩,⟨Z2627,(R Z6627 u104 104),Z2627,Z2627⟩,⟨Z3316,(R (R Z7354 u98 98) u104 104),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R (R Z7378 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z772,(R Z4500 u56 56),Z772,Z772⟩,⟨(R u91 Z1592 91),(R Z5243 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2678,Z6743,Z2678,Z2678⟩⟩,⟨⟨(R Z297 u69 69),Z3645,(R (R Z7670 u44 44) u108 108),(R Z297 u69 69)⟩,⟨(R u91 Z979 91),(R Z4772 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1901 101),(R Z5507 u22 22),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2853,(R Z6907 u98 98),Z2853,Z2853⟩⟩,⟨⟨Z507,Z3862,(R (R (R Z7797 u44 44) u104 104) u108 108),Z507⟩,⟨Z1194,(R Z4965 u22 22),Z1194,Z1194⟩,⟨(R u101 Z2304 101),(R Z6061 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7060 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u30 Z674 30),Z4192,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1390 91),Z5121,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2444,(R Z6555 u98 98),Z2444,Z2444⟩,⟨Z3257,(R (R Z7248 u98 98) u99 99),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3460,(R Z7447 u98 98),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z803 u8 8),Z4604,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1642,(R Z5321 u22 22),Z1642,Z1642⟩,⟨(R u37 Z2708 37),(R Z6819 u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z352 u69 69),Z3718,(R (R Z7744 u98 98) u104 104),(R Z352 u69 69)⟩,⟨Z1033,(R (R Z4802 u8 8) u22 22),Z1033,Z1033⟩,⟨(R u37 Z1974 37),(R Z5604 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2907,(R Z6937 u99 99),Z2907,Z2907⟩⟩,⟨⟨(R u91 Z550 91),Z3950,(R Z7813 u104 104),(R u91 Z550 91)⟩,⟨Z1237,Z5029,Z1237,Z1237⟩,⟨(R Z2350 u38 38),(R Z6137 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3111 57),Z7115,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u30 Z690 30),Z4272,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1423 91),Z5139,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2488,(R Z6590 u99 99),Z2488,Z2488⟩,⟨Z3283,(R Z7267 u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R Z7466 u104 104),(R u65 Z116 65)⟩,⟨Z820,Z4676,Z820,Z820⟩,⟨(R u36 Z1726 36),(R Z5408 u56 56),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z6851 u99 99),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3762,(R Z7761 u98 98),(R u1 Z408 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4852 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2135,Z5730,Z2135,Z2135⟩,⟨(R u121 Z2936 121),(R Z6999 u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z592,(R (R Z4036 u8 8) u56 56),(R (R Z7830 u44 44) u108 108),Z592⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5071,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2379,Z6218,Z2379,Z2379⟩,⟨(R u30 Z3167 30),(R Z7144 u99 99),(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨Z724,(R Z4348 u22 22),Z724,Z724⟩,⟨(R u30 Z1501 30),Z5177,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2588 u98 98),(R Z6610 u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3304,(R Z7299 u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3591,(R Z7650 u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u18 Z898 18),(R (R Z4736 u8 8) u22 22),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5462 u22 22),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2819,Z6872,Z2819,Z2819⟩⟩,⟨⟨Z480,Z3817,(R (R (R Z7781 u44 44) u99 99) u108 108),Z480⟩,⟨(R Z1174 u21 21),(R (R Z4899 u8 8) u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R Z2193 u44 44),Z5958,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2975 121),(R (R Z7016 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z640,Z4116,Z640,Z640⟩,⟨(R Z1356 u94 94),(R Z5095 u22 22),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2415,Z6332,Z2415,Z2415⟩,⟨(R Z3206 u94 94),Z7176,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z749,Z4420,Z749,Z749⟩,⟨(R u27 Z1554 27),Z5202,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2645 u99 99),(R (R Z6636 u44 44) u108 108),(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3337,(R (R Z7362 u99 99) u104 104),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,(R Z7367 u99 99),(R u1 Z5 1)⟩,⟨Z755,Z4448,Z755,Z755⟩,⟨(R u27 Z1565 27),(R Z5213 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2651,Z6674,Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3604,(R Z7656 u99 99),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R (R u18 Z909 18) u22 22),(R Z4755 u8 8),(R (R u18 Z909 18) u22 22),(R (R u18 Z909 18) u22 22)⟩,⟨(R u37 Z1885 37),(R Z5487 u22 22),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2829 u56 56),Z6880,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z486,Z3825,(R Z7786 u99 99),Z486⟩,⟨Z1180,Z4909,Z1180,Z1180⟩,⟨(R (R Z2220 u99 99) u108 108),(R Z5998 u104 104),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2980 121),(R (R Z7021 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z648,Z4144,Z648,Z648⟩,⟨(R u27 Z1377 27),(R Z5100 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2429,(R (R Z6536 u98 98) u99 99),Z2429,Z2429⟩,⟨Z3211,(R Z7192 u98 98),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3425,Z7383,(R u65 Z31 65)⟩,⟨Z777,Z4524,Z777,Z777⟩,⟨(R u30 Z1608 30),(R Z5254 u56 56),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2688,(R Z6756 u104 104),Z2688,Z2688⟩⟩,⟨⟨(R Z322 u8 8),Z3666,(R (R (R Z7733 u98 98) u99 99) u104 104),(R Z322 u8 8)⟩,⟨(R u18 Z990 18),(R Z4778 u8 8),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5538 u56 56),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2858,Z6912,Z2858,Z2858⟩⟩,⟨⟨(R u27 Z515 27),Z3874,(R (R (R Z7802 u44 44) u104 104) u108 108),(R u27 Z515 27)⟩,⟨(R (R Z1223 u22 22) u56 56),Z4985,(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u101 Z2316 101),(R Z6070 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3076 u44 44),(R Z7073 u99 99),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u30 Z679 30),Z4220,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1396 27),Z5126,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2455,(R (R Z6571 u99 99) u104 104),Z2455,Z2455⟩,⟨Z3263,(R Z7253 u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3471,(R Z7455 u99 99),(R u65 Z66 65)⟩,⟨Z809,Z4624,Z809,Z809⟩,⟨(R Z1653 u94 94),Z5341,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u101 Z2734 101),Z6827,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z385,Z3742,(R (R (R Z7749 u44 44) u98 98) u108 108),Z385⟩,⟨(R Z1038 u82 82),(R (R Z4811 u8 8) u22 22),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u36 Z2016 36),(R Z5649 u56 56),(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨(R u57 Z2916 57),(R Z6974 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z560,(R (R Z3992 u8 8) u22 22),(R (R Z7818 u44 44) u108 108),Z560⟩,⟨Z1242,Z5057,Z1242,Z1242⟩,⟨Z2362,(R (R Z6144 u44 44) u108 108),Z2362,Z2362⟩,⟨(R u121 Z3132 121),(R Z7131 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z702,Z4296,Z702,Z702⟩,⟨(R u91 Z1428 91),Z5159,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2537,(R Z6599 u99 99),Z2537,Z2537⟩,⟨Z3293,(R (R Z7272 u44 44) u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z141,Z3547,Z7475,Z141⟩,⟨Z825,(R Z4696 u56 56),Z825,Z825⟩,⟨(R u36 Z1819 36),(R Z5432 u22 22),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2794,(R Z6857 u104 104),Z2794,Z2794⟩⟩,⟨⟨Z429,Z3780,(R (R Z7770 u99 99) u104 104),Z429⟩,⟨(R u85 Z1131 85),(R Z4874 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2141 u44 44),(R Z5748 u56 56),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2945 121),(R Z7005 u99 99),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z605,Z4056,Z605,Z605⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5082,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2386,(R Z6264 u104 104),Z2386,Z2386⟩,⟨(R u30 Z3176 30),(R Z7149 u104 104),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z731,(R Z4364 u22 22),Z731,Z731⟩,⟨(R u30 Z1510 30),Z5182,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z6618 u104 104),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3309,(R Z7333 u98 98),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3378,(R Z7371 u104 104),(R u1 Z10 1)⟩,⟨Z761,Z4464,Z761,Z761⟩,⟨(R u27 Z1572 27),(R (R Z5218 u22 22) u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u36 Z2661 36),(R Z6723 u104 104),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z285,Z3632,(R Z7661 u104 104),Z285⟩,⟨(R u27 Z954 27),(R Z4761 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1891 101),(R (R Z5495 u22 22) u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2834,(R Z6893 u104 104),Z2834,Z2834⟩⟩,⟨⟨Z497,Z3840,(R Z7790 u99 99),Z497⟩,⟨Z1184,(R Z4917 u56 56),Z1184,Z1184⟩,⟨(R u37 Z2278 37),Z6016,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7041,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4164,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1381 91),Z5106,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2433,(R (R Z6540 u98 98) u104 104),Z2433,Z2433⟩,⟨Z3236,Z7199,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z35,Z3437,(R Z7424 u98 98),Z35⟩,⟨Z784,(R Z4540 u56 56),Z784,Z784⟩,⟨(R u30 Z1620 30),(R Z5299 u56 56),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2696 u100 100),(R Z6770 u99 99),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z334,Z3690,(R (R Z7737 u98 98) u99 99),Z334⟩,⟨(R u18 Z1002 18),(R Z4783 u8 8),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u37 Z1961 37),(R Z5583 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2890,(R Z6922 u98 98),Z2890,Z2890⟩⟩,⟨⟨(R u27 Z529 27),Z3882,(R Z7806 u104 104),(R u27 Z529 27)⟩,⟨Z1229,Z4995,Z1229,Z1229⟩,⟨Z2329,(R (R Z6076 u44 44) u108 108),Z2329,Z2329⟩,⟨(R Z3099 u108 108),(R Z7108 u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u30 Z683 30),Z4236,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u27 Z1400 27),Z5131,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2465,(R (R (R Z6575 u44 44) u99 99) u108 108),Z2465,Z2465⟩,⟨Z3268,(R Z7260 u99 99),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,(R Z7459 u99 99),(R u1 Z92 1)⟩,⟨Z813,Z4648,Z813,Z813⟩,⟨Z1657,Z5357,Z1657,Z1657⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6843 u98 98),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z393,Z3747,(R (R (R Z7753 u44 44) u98 98) u108 108),Z393⟩,⟨(R u85 Z1070 85),(R Z4837 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u57 Z2070 57),Z5693,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2929 57),(R (R Z6992 u98 98) u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z577,(R Z4008 u8 8),(R (R Z7822 u44 44) u108 108),Z577⟩,⟨Z1246,Z5062,Z1246,Z1246⟩,⟨Z2370,Z6188,Z2370,Z2370⟩,⟨(R u121 Z3142 121),(R (R Z7137 u99 99) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z710,Z4312,Z710,Z710⟩,⟨(R u30 Z1450 30),Z5164,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u18 Z2554 18),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3297,(R (R Z7276 u44 44) u108 108),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z184,Z3572,Z7485,Z184⟩,⟨Z829,(R Z4712 u56 56),Z829,Z829⟩,⟨(R u36 Z1825 36),(R Z5442 u22 22),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2801,(R Z6862 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z443 65),Z3789,(R (R Z7774 u99 99) u104 104),(R u65 Z443 65)⟩,⟨Z1154,(R (R Z4885 u8 8) u56 56),Z1154,Z1154⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5849 u56 56),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2949 57),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z614 u108 108),Z4076,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u30 (R u18 Z1318 18) 30),Z5086,(R u30 (R u18 Z1318 18) 30),(R u30 (R u18 Z1318 18) 30)⟩,⟨Z2394,Z6280,Z2394,Z2394⟩,⟨Z3187,(R (R Z7153 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z737,Z4388,Z737,Z737⟩,⟨(R u30 Z1519 30),(R Z5188 u56 56),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2618,(R Z6622 u104 104),Z2618,Z2618⟩,⟨Z3313,Z7340,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,(R Z7375 u104 104),(R u1 Z18 1)⟩,⟨Z768,Z4484,Z768,Z768⟩,⟨(R u91 Z1586 91),Z5235,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2674,(R Z6738 u98 98),Z2674,Z2674⟩⟩,⟨⟨(R Z294 u69 69),Z3639,(R Z7665 u104 104),(R Z294 u69 69)⟩,⟨(R u91 Z971 91),(R Z4766 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1896 101),(R (R Z5504 u22 22) u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2840,Z6901,Z2840,Z2840⟩⟩,⟨⟨Z501,Z3859,(R Z7794 u99 99),Z501⟩,⟨(R u85 Z1189 85),Z4939,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z2294 37),Z6035,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7049,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z671,Z4180,Z671,Z671⟩,⟨(R u91 Z1387 91),Z5115,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2438,(R (R (R Z6544 u44 44) u98 98) u108 108),Z2438,Z2438⟩,⟨Z3246,Z7233,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3445,(R (R Z7444 u98 98) u99 99),(R u1 Z40 1)⟩,⟨(R Z799 u8 8),Z4592,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1631,(R Z5308 u56 56),Z1631,Z1631⟩,⟨Z2700,Z6776,Z2700,Z2700⟩⟩,⟨⟨(R Z348 u69 69),Z3708,(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),(R Z348 u69 69)⟩,⟨Z1022,(R Z4796 u8 8),Z1022,Z1022⟩,⟨(R u37 Z1971 37),Z5595,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2898,Z6927,Z2898,Z2898⟩⟩,⟨⟨(R u91 Z544 91),Z3888,(R Z7810 u104 104),(R u91 Z544 91)⟩,⟨Z1234,Z5000,Z1234,Z1234⟩,⟨Z2342,Z6124,Z2342,Z2342⟩,⟨(R Z3103 u108 108),Z7112,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u30 Z687 30),(R Z4256 u22 22),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u27 Z1404 27),Z5135,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6581 u99 99),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3276,(R Z7264 u99 99),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,(R Z7463 u104 104),(R u1 Z103 1)⟩,⟨Z817,Z4664,Z817,Z817⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5403,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2758,(R (R Z6848 u99 99) u104 104),Z2758,Z2758⟩⟩,⟨⟨(R Z404 u104 104),Z3757,(R Z7757 u98 98),(R Z404 u104 104)⟩,⟨(R u85 Z1077 85),(R Z4846 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z2122,Z5700,Z2122,Z2122⟩,⟨(R u121 Z2933 121),(R Z6996 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4028 u8 8),(R (R Z7826 u44 44) u108 108),(R Z589 u44 44)⟩,⟨Z1250,Z5067,Z1250,Z1250⟩,⟨Z2376,(R (R Z6206 u44 44) u108 108),Z2376,Z2376⟩,⟨Z3155,(R Z7141 u99 99),Z3155,Z3155⟩⟩,⟨⟨(R Z720 u94 94),(R Z4336 u22 22),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u85 Z1488 85),(R Z5174 u56 56),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2562,(R Z6607 u104 104),Z2562,Z2562⟩,⟨Z3301,Z7287,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3578,(R Z7646 u98 98),(R Z191 u100 100)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4728,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u36 Z1834 36),(R Z5457 u22 22),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2805,(R (R Z6867 u44 44) u108 108),Z2805,Z2805⟩⟩,⟨⟨Z472,Z3813,(R (R (R Z7778 u44 44) u99 99) u108 108),Z472⟩,⟨Z1158,(R Z4895 u8 8),Z1158,Z1158⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z5858 u56 56),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2954 57),(R Z7013 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z618,Z4096,Z618,Z618⟩,⟨(R u30 (R u18 Z1325 18) 30),(R Z5091 u22 22),(R u30 (R u18 Z1325 18) 30),(R u30 (R u18 Z1325 18) 30)⟩,⟨Z2404,(R Z6319 u104 104),Z2404,Z2404⟩,⟨Z3198,(R (R Z7157 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z745,(R Z4408 u56 56),Z745,Z745⟩,⟨(R u30 (R Z1525 u22 22) 30),Z5192,(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R Z2641 u99 99),(R (R Z6630 u44 44) u108 108),(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3317,(R (R (R Z7355 u44 44) u98 98) u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3403,(R (R Z7379 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z773,Z4504,Z773,Z773⟩,⟨(R u91 Z1596 91),Z5244,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2680,Z6744,Z2680,Z2680⟩⟩,⟨⟨(R Z298 u69 69),Z3652,(R (R Z7672 u44 44) u108 108),(R Z298 u69 69)⟩,⟨(R u91 Z980 91),(R Z4773 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5508 u22 22),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2854,(R Z6908 u99 99),Z2854,Z2854⟩⟩,⟨⟨Z508,Z3863,(R (R (R Z7798 u44 44) u104 104) u108 108),Z508⟩,⟨Z1199,Z4967,Z1199,Z1199⟩,⟨(R u101 Z2307 101),(R Z6062 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3052,(R (R Z7061 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z675,(R Z4195 u22 22),Z675,Z675⟩,⟨(R u91 Z1392 91),Z5122,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2445,(R Z6556 u98 98),Z2445,Z2445⟩,⟨Z3258,(R (R Z7249 u98 98) u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,(R Z7448 u98 98),(R u1 Z44 1)⟩,⟨Z804,(R Z4608 u56 56),Z804,Z804⟩,⟨Z1649,(R Z5322 u22 22),Z1649,Z1649⟩,⟨(R u37 Z2712 37),(R Z6820 u99 99),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z380,Z3722,(R (R Z7745 u98 98) u104 104),Z380⟩,⟨Z1034,(R (R Z4807 u8 8) u22 22),Z1034,Z1034⟩,⟨(R u101 Z1998 101),Z5623,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2908 u104 104),(R Z6938 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u91 Z554 91),(R Z3976 u8 8),(R Z7814 u104 104),(R u91 Z554 91)⟩,⟨Z1238,Z5030,Z1238,Z1238⟩,⟨(R Z2351 u38 38),(R Z6138 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3112 57),Z7116,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u30 Z691 30),Z4280,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1424 91),Z5140,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u57 Z2490 57),(R Z6592 u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3285 u56 56),(R Z7268 u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3515,(R Z7467 u104 104),(R u65 Z117 65)⟩,⟨Z821,(R Z4680 u56 56),Z821,Z821⟩,⟨(R Z1737 u38 38),Z5409,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6853 u99 99),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z411 1),Z3763,(R Z7764 u98 98),(R u1 Z411 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4855 u8 8) u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z2137,(R Z5734 u56 56),Z2137,Z2137⟩,⟨(R u121 Z2937 121),(R (R Z7001 u99 99) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z593,(R Z4040 u8 8),(R (R Z7831 u44 44) u108 108),Z593⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5072,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2380,Z6222,Z2380,Z2380⟩,⟨(R u30 Z3168 30),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩,⟨⟨Z725,(R Z4352 u22 22),Z725,Z725⟩,⟨(R u30 Z1503 30),Z5178,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2589 u82 82),(R Z6611 u104 104),(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3305,(R (R Z7300 u44 44) u108 108),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3593,(R (R Z7652 u99 99) u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R u18 Z904 18) u22 22),(R (R Z4747 u8 8) u56 56),(R (R u18 Z904 18) u22 22),(R (R u18 Z904 18) u22 22)⟩,⟨(R u37 Z1879 37),(R Z5463 u22 22),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2823,Z6873,Z2823,Z2823⟩⟩,⟨⟨Z481,Z3818,(R Z7782 u99 99),Z481⟩,⟨(R u85 Z1175 85),(R (R Z4900 u8 8) u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2194 u44 44),Z5962,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2976 121),(R (R Z7017 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z642,Z4120,Z642,Z642⟩,⟨(R Z1357 u82 82),(R Z5096 u22 22),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2418,(R (R Z6466 u44 44) u108 108),Z2418,Z2418⟩,⟨(R Z3207 u94 94),(R Z7178 u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z751,Z4424,Z751,Z751⟩,⟨(R u27 Z1558 27),Z5203,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2646 u99 99),(R (R Z6640 u44 44) u108 108),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3339,(R (R (R Z7363 u44 44) u99 99) u108 108),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,(R Z7368 u99 99),(R u1 Z6 1)⟩,⟨Z757,Z4452,Z757,Z757⟩,⟨(R u27 Z1566 27),(R Z5214 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u36 Z2655 36),Z6678,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z3613,(R Z7657 u99 99),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z936,(R Z4756 u8 8),Z936,Z936⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z5490 u22 22) u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2830 u56 56),Z6889,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z488,Z3830,(R Z7787 u99 99),Z488⟩,⟨Z1181,Z4910,Z1181,Z1181⟩,⟨(R (R Z2221 u99 99) u108 108),(R Z5999 u104 104),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2981 121),Z7022,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z656,Z4148,Z656,Z656⟩,⟨(R u91 Z1378 91),(R Z5101 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2430,(R (R Z6537 u98 98) u104 104),Z2430,Z2430⟩,⟨Z3219,(R Z7193 u99 99),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3432,Z7384,(R u65 Z32 65)⟩,⟨Z778,Z4528,Z778,Z778⟩,⟨Z1615,Z5256,Z1615,Z1615⟩,⟨Z2691,(R (R Z6757 u44 44) u108 108),Z2691,Z2691⟩⟩,⟨⟨(R Z323 u8 8),Z3668,(R (R (R (R Z7734 u44 44) u98 98) u99 99) u108 108),(R Z323 u8 8)⟩,⟨Z995,(R (R Z4780 u8 8) u56 56),Z995,Z995⟩,⟨Z1958,Z5572,Z1958,Z1958⟩,⟨Z2886,Z6913,Z2886,Z2886⟩⟩,⟨⟨(R u27 Z518 27),Z3875,(R Z7803 u104 104),(R u27 Z518 27)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),Z4986,(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z2317 101),(R Z6071 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3077 u44 44),(R Z7074 u104 104),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z680,Z4224,Z680,Z680⟩,⟨(R u27 Z1397 27),Z5127,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2458 u44 44),(R (R Z6572 u99 99) u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3264,(R (R Z7257 u99 99) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3472,(R Z7456 u99 99),(R (R Z87 u82 82) u98 98)⟩,⟨Z810,Z4628,Z810,Z810⟩,⟨(R Z1654 u94 94),Z5347,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6839 u98 98) u99 99),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z387,Z3743,(R (R (R Z7750 u44 44) u98 98) u108 108),Z387⟩,⟨Z1040,(R (R Z4822 u8 8) u56 56),Z1040,Z1040⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5650,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2917 57),(R (R Z6975 u44 44) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z565,(R Z3996 u8 8),(R (R Z7819 u44 44) u108 108),Z565⟩,⟨Z1243,(R Z5058 u22 22),Z1243,Z1243⟩,⟨Z2365,Z6154,Z2365,Z2365⟩,⟨(R u121 Z3136 121),(R Z7132 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z704,(R Z4300 u56 56),Z704,Z704⟩,⟨(R u91 Z1429 91),(R Z5161 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2541,(R Z6600 u99 99),Z2541,Z2541⟩,⟨Z3294,(R (R Z7273 u44 44) u108 108),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3548,Z7476,(R u36 Z161 36)⟩,⟨Z826,Z4700,Z826,Z826⟩,⟨(R u36 Z1821 36),(R Z5434 u22 22),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2795,(R Z6858 u104 104),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z434 65),Z3784,(R (R Z7771 u99 99) u104 104),(R u65 Z434 65)⟩,⟨Z1137,(R Z4876 u8 8),Z1137,Z1137⟩,⟨(R Z2143 u44 44),(R Z5749 u56 56),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2946,(R Z7006 u99 99),Z2946,Z2946⟩⟩,⟨⟨Z608,(R Z4064 u22 22),Z608,Z608⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5083,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2388,(R (R Z6266 u44 44) u108 108),Z2388,Z2388⟩,⟨(R u30 Z3178 30),(R Z7150 u104 104),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z732,(R Z4368 u22 22),Z732,Z732⟩,⟨(R u30 Z1512 30),Z5184,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2594,(R Z6619 u104 104),Z2594,Z2594⟩,⟨Z3310,(R Z7335 u104 104),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3380,(R Z7372 u104 104),(R u1 Z11 1)⟩,⟨Z763,Z4468,Z763,Z763⟩,⟨(R u91 Z1580 91),(R Z5219 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2662,(R (R Z6724 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨Z287,Z3633,(R Z7662 u104 104),Z287⟩,⟨(R u91 Z964 91),(R Z4762 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1892 101),(R Z5496 u22 22),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2836,(R (R Z6894 u44 44) u108 108),Z2836,Z2836⟩⟩,⟨⟨Z498,Z3841,(R Z7791 u99 99),Z498⟩,⟨(R u85 Z1186 85),Z4919,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z2285 37),Z6030,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7044 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4168,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1382 91),Z5109,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2434,(R (R (R Z6541 u44 44) u98 98) u108 108),Z2434,Z2434⟩,⟨Z3239,(R Z7228 u98 98),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3439,(R Z7426 u104 104),(R u1 Z36 1)⟩,⟨Z787,Z4544,Z787,Z787⟩,⟨(R u30 Z1621 30),Z5300,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R Z2697 u100 100),(R Z6771 u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z335,Z3694,(R (R Z7738 u98 98) u99 99),Z335⟩,⟨Z1008,(R Z4787 u8 8),Z1008,Z1008⟩,⟨(R u37 Z1962 37),Z5591,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2892,(R Z6923 u99 99),Z2892,Z2892⟩⟩,⟨⟨(R u27 Z531 27),Z3883,(R Z7807 u104 104),(R u27 Z531 27)⟩,⟨Z1230,Z4996,Z1230,Z1230⟩,⟨Z2335,Z6082,Z2335,Z2335⟩,⟨Z3100,(R Z7109 u99 99),Z3100,Z3100⟩⟩,⟨⟨Z684,(R Z4240 u56 56),Z684,Z684⟩,⟨(R u27 Z1401 27),Z5132,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2471,(R (R (R Z6576 u44 44) u99 99) u108 108),Z2471,Z2471⟩,⟨Z3270,(R Z7261 u99 99),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3489,(R Z7460 u99 99),(R u1 Z99 1)⟩,⟨Z814,Z4652,Z814,Z814⟩,⟨(R Z1658 u94 94),Z5358,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6844 u98 98),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z396,Z3749,(R Z7754 u98 98),Z396⟩,⟨(R u85 Z1072 85),(R Z4840 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u121 Z2093 121),(R Z5694 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2930 121),(R (R Z6993 u98 98) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z586,(R Z4016 u8 8),(R (R Z7823 u44 44) u108 108),Z586⟩,⟨Z1247,Z5064,Z1247,Z1247⟩,⟨Z2371,(R Z6194 u98 98),Z2371,Z2371⟩,⟨(R u121 Z3143 121),(R (R (R Z7138 u44 44) u99 99) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z712,(R Z4320 u22 22),Z712,Z712⟩,⟨(R u30 Z1457 30),Z5165,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨(R u18 Z2557 18),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u18 Z2557 18),(R u18 Z2557 18)⟩,⟨Z3298,(R (R Z7277 u44 44) u108 108),Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z188,Z3574,(R (R Z7643 u98 98) u99 99),Z188⟩,⟨Z830,(R Z4716 u56 56),Z830,Z830⟩,⟨(R u36 Z1828 36),(R Z5443 u22 22),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2802,(R (R Z6864 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z450 65),Z3792,(R (R Z7775 u99 99) u104 104),(R u65 Z450 65)⟩,⟨Z1155,(R Z4887 u8 8),Z1155,Z1155⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z5853 u56 56),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2950 57),(R Z7010 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z615 u108 108),Z4080,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u18 Z1321 18),Z5087,(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2398,Z6282,Z2398,Z2398⟩,⟨Z3192,(R (R Z7154 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z739,Z4396,Z739,Z739⟩,⟨(R u30 (R Z1521 u22 22) 30),(R Z5189 u56 56),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨Z2619,(R Z6623 u104 104),Z2619,Z2619⟩,⟨Z3314,Z7341,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3386,(R Z7376 u104 104),(R u65 Z19 65)⟩,⟨Z770,Z4488,Z770,Z770⟩,⟨(R u91 Z1590 91),Z5241,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2675,(R Z6740 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R Z295 u69 69),Z3641,(R (R Z7668 u44 44) u108 108),(R Z295 u69 69)⟩,⟨(R u91 Z973 91),(R Z4767 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1898 101),(R (R Z5505 u22 22) u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2841,Z6902,Z2841,Z2841⟩⟩,⟨⟨Z504,Z3860,(R Z7795 u99 99),Z504⟩,⟨(R u85 Z1190 85),Z4940,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z2296 37),Z6038,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7056,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z672,Z4184,Z672,Z672⟩,⟨(R u91 Z1388 91),Z5116,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2439,(R Z6552 u98 98),Z2439,Z2439⟩,⟨Z3247,Z7234,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3446,(R (R Z7445 u98 98) u104 104),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z801 u8 8),Z4596,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1640,(R Z5314 u22 22),Z1640,Z1640⟩,⟨(R u37 Z2703 37),(R Z6784 u99 99),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z349 u69 69),Z3713,(R (R Z7742 u98 98) u104 104),(R Z349 u69 69)⟩,⟨Z1025,(R (R Z4800 u8 8) u22 22),Z1025,Z1025⟩,⟨(R u37 Z1972 37),Z5596,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2900,Z6928,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z546 91),Z3891,(R Z7811 u104 104),(R u91 Z546 91)⟩,⟨Z1235,Z5003,Z1235,Z1235⟩,⟨Z2345,(R Z6130 u98 98),Z2345,Z2345⟩,⟨Z3105,Z7113,Z3105,Z3105⟩⟩,⟨⟨(R u30 Z688 30),Z4264,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1421 91),Z5136,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6582 u99 99),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3277,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,(R Z7464 u104 104),(R u1 Z104 1)⟩,⟨Z818,Z4668,Z818,Z818⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5404 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z6849 u44 44) u99 99) u108 108),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z405 u104 104),Z3758,(R Z7758 u98 98),(R Z405 u104 104)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4847 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z2126,Z5705,Z2126,Z2126⟩,⟨(R u121 Z2934 121),(R Z6997 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4032 u8 8),(R (R Z7827 u44 44) u108 108),(R Z590 u44 44)⟩,⟨Z1251,(R Z5069 u56 56),Z1251,Z1251⟩,⟨Z2377,(R (R Z6208 u44 44) u108 108),Z2377,Z2377⟩,⟨Z3158,(R Z7142 u99 99),Z3158,Z3158⟩⟩,⟨⟨(R Z721 u94 94),(R Z4340 u22 22),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u85 Z1493 85),Z5175,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2568,(R Z6608 u104 104),Z2568,Z2568⟩,⟨Z3302,(R Z7297 u98 98),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3579,(R Z7647 u98 98),(R Z192 u100 100)⟩,⟨(R u18 Z885 18),Z4732,(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R u36 Z1837 36),(R (R Z5460 u22 22) u56 56),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2806,Z6869,Z2806,Z2806⟩⟩,⟨⟨Z475,Z3814,(R (R (R Z7779 u44 44) u99 99) u108 108),Z475⟩,⟨Z1167,(R Z4896 u8 8),Z1167,Z1167⟩,⟨Z2170,(R Z5863 u56 56),Z2170,Z2170⟩,⟨(R u121 Z2973 121),(R Z7014 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z621,Z4100,Z621,Z621⟩,⟨(R (R Z1354 u82 82) u94 94),(R Z5093 u22 22),(R (R Z1354 u82 82) u94 94),(R (R Z1354 u82 82) u94 94)⟩,⟨Z2406,(R Z6320 u104 104),Z2406,Z2406⟩,⟨Z3201,Z7159,Z3201,Z3201⟩⟩,⟨⟨Z747,Z4412,Z747,Z747⟩,⟨(R u30 (R Z1526 u22 22) 30),Z5195,(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨Z2642,(R (R Z6634 u44 44) u108 108),Z2642,Z2642⟩,⟨Z3319,(R Z7356 u98 98),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R (R Z7380 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z774,Z4508,Z774,Z774⟩,⟨(R u91 Z1597 91),Z5245,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2682,Z6752,Z2682,Z2682⟩⟩,⟨⟨Z300,Z3656,Z7673,Z300⟩,⟨(R u91 Z982 91),(R Z4775 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1939 101),Z5516,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2855,(R Z6909 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z509,Z3864,(R (R (R Z7799 u44 44) u104 104) u108 108),Z509⟩,⟨Z1201,Z4979,Z1201,Z1201⟩,⟨(R u101 Z2310 101),(R Z6063 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3073 u44 44),Z7064,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z676,(R Z4196 u22 22),Z676,Z676⟩,⟨(R u91 Z1393 91),(R Z5123 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2449,(R Z6564 u98 98),Z2449,Z2449⟩,⟨Z3259,(R (R (R Z7250 u44 44) u98 98) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3465,(R Z7449 u98 98),(R u18 (R u1 Z45 1) 18)⟩,⟨Z805,Z4612,Z805,Z805⟩,⟨Z1650,Z5327,Z1650,Z1650⟩,⟨(R u37 Z2714 37),(R Z6821 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z381,Z3724,(R (R Z7746 u98 98) u104 104),Z381⟩,⟨Z1035,(R (R Z4808 u8 8) u22 22),Z1035,Z1035⟩,⟨(R u101 Z1999 101),(R Z5634 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2909 u104 104),Z6940,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u91 Z555 91),(R Z3980 u8 8),(R Z7815 u104 104),(R u91 Z555 91)⟩,⟨Z1239,Z5042,Z1239,Z1239⟩,⟨(R Z2353 u38 38),(R Z6139 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3117 57),(R (R Z7128 u98 98) u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z698,Z4284,Z698,Z698⟩,⟨(R u91 Z1425 91),Z5143,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2499 57),(R Z6594 u99 99),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R Z3288 u56 56),(R Z7269 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3539,(R (R Z7468 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z822,Z4684,Z822,Z822⟩,⟨(R u36 Z1773 36),(R Z5412 u56 56),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6854 u99 99),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z415 1),Z3764,(R Z7765 u98 98),(R u1 Z415 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4857 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z2138 u44 44),Z5745,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2939 121),(R (R (R Z7002 u44 44) u99 99) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z596,(R Z4044 u8 8),(R (R Z7832 u44 44) u108 108),Z596⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5074,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2381,(R Z6258 u99 99),Z2381,Z2381⟩,⟨Z3172,(R Z7146 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z726,(R (R Z4355 u22 22) u56 56),Z726,Z726⟩,⟨(R u30 Z1504 30),(R Z5179 u56 56),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R (R Z2590 u82 82) u98 98),(R Z6612 u104 104),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨Z3306,Z7301,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3599,(R (R (R Z7653 u44 44) u99 99) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R u18 Z905 18) u22 22),(R Z4751 u8 8),(R (R u18 Z905 18) u22 22),(R (R u18 Z905 18) u22 22)⟩,⟨(R u37 Z1880 37),(R (R Z5477 u22 22) u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2824,Z6874,Z2824,Z2824⟩⟩,⟨⟨Z482,Z3820,(R Z7783 u99 99),Z482⟩,⟨(R u85 Z1176 85),(R Z4903 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2195 u44 44),Z5966,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2977 121),(R (R Z7018 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z643,Z4124,Z643,Z643⟩,⟨(R (R Z1358 u82 82) u94 94),(R Z5097 u22 22),(R (R Z1358 u82 82) u94 94),(R (R Z1358 u82 82) u94 94)⟩,⟨Z2420,Z6476,Z2420,Z2420⟩,⟨(R Z3208 u94 94),(R Z7179 u99 99),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z752,Z4428,Z752,Z752⟩,⟨(R u27 Z1559 27),(R Z5204 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2647,(R (R Z6651 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3341,(R Z7364 u99 99),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3375,(R Z7369 u99 99),(R u1 Z8 1)⟩,⟨Z758,(R Z4456 u56 56),Z758,Z758⟩,⟨(R u27 Z1570 27),(R Z5215 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2656,(R Z6721 u98 98),Z2656,Z2656⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3619,(R Z7658 u99 99),(R (R Z272 u22 22) u38 38)⟩,⟨(R u27 Z941 27),(R Z4757 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1889 101),(R Z5493 u22 22),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2831 u56 56),(R Z6891 u98 98),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z489,Z3833,(R Z7788 u99 99),Z489⟩,⟨Z1182,Z4913,Z1182,Z1182⟩,⟨(R Z2222 u99 99),(R (R Z6002 u44 44) u108 108),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2982 121),Z7027,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z660,Z4156,Z660,Z660⟩,⟨(R u91 Z1379 91),Z5102,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2431,(R (R Z6538 u98 98) u104 104),Z2431,Z2431⟩,⟨Z3233,(R Z7194 u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3434,Z7385,(R u65 Z33 65)⟩,⟨Z781,Z4532,Z781,Z781⟩,⟨(R u30 Z1617 30),(R Z5264 u56 56),(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨(R Z2694 u100 100),Z6767,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z324 u8 8),Z3670,(R (R Z7735 u98 98) u99 99),(R Z324 u8 8)⟩,⟨(R u18 Z1000 18),(R Z4781 u8 8),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u37 Z1959 37),(R Z5573 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2887,Z6917,Z2887,Z2887⟩⟩,⟨⟨(R u27 Z522 27),Z3880,(R Z7804 u104 104),(R u27 Z522 27)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z4989,(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u101 Z2320 101),(R (R Z6073 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3089,(R (R Z7075 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u30 Z681 30),Z4228,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1398 27),Z5129,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2460 u44 44),(R (R (R Z6573 u44 44) u99 99) u108 108),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3265,(R (R (R Z7258 u44 44) u99 99) u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z88,Z3473,(R Z7457 u99 99),Z88⟩,⟨Z811,(R Z4636 u56 56),Z811,Z811⟩,⟨(R Z1655 u94 94),Z5349,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u101 Z2738 101),(R (R Z6840 u98 98) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z390,Z3745,(R (R (R Z7751 u44 44) u98 98) u108 108),Z390⟩,⟨(R Z1041 u82 82),(R (R Z4834 u8 8) u56 56),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2064,(R Z5659 u56 56),Z2064,Z2064⟩,⟨(R u57 Z2926 57),Z6977,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z566,(R Z4000 u8 8),(R (R Z7820 u44 44) u108 108),Z566⟩,⟨Z1244,Z5060,Z1244,Z1244⟩,⟨Z2367,Z6158,Z2367,Z2367⟩,⟨(R u121 Z3137 121),(R Z7133 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z706,Z4304,Z706,Z706⟩,⟨(R u91 Z1430 91),Z5162,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u18 Z2548 18),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3295,(R (R Z7274 u44 44) u108 108),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3550,Z7477,(R Z162 u8 8)⟩,⟨Z827,Z4704,Z827,Z827⟩,⟨(R u36 Z1822 36),(R Z5437 u22 22),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2797,(R Z6860 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z437 65),Z3786,(R (R Z7772 u99 99) u104 104),(R u65 Z437 65)⟩,⟨(R (R Z1147 u82 82) u94 94),(R Z4882 u8 8),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨Z2150,(R Z5839 u56 56),Z2150,Z2150⟩,⟨(R u57 Z2947 57),(R Z7007 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z612,Z4068,Z612,Z612⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5084 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2389,(R (R Z6268 u44 44) u108 108),Z2389,Z2389⟩,⟨Z3179,(R Z7151 u104 104),Z3179,Z3179⟩⟩,⟨⟨Z733,Z4372,Z733,Z733⟩,⟨(R u30 Z1513 30),Z5185,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2600,(R Z6620 u104 104),Z2600,Z2600⟩,⟨Z3311,(R (R Z7336 u44 44) u108 108),Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R Z7373 u104 104),(R u1 Z15 1)⟩,⟨Z764,Z4472,Z764,Z764⟩,⟨(R u91 Z1584 91),(R Z5221 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u36 Z2663 36),Z6729,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨Z289,Z3635,(R Z7663 u104 104),Z289⟩,⟨(R u91 Z967 91),(R (R Z4764 u8 8) u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1894 101),(R Z5500 u22 22),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2837,Z6897,Z2837,Z2837⟩⟩,⟨⟨Z499,Z3854,(R Z7792 u99 99),Z499⟩,⟨(R u85 Z1187 85),(R Z4922 u22 22),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z2290 37),Z6032,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7045 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4172,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1383 91),(R Z5111 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2435,(R (R (R Z6542 u44 44) u98 98) u108 108),Z2435,Z2435⟩,⟨Z3240,(R Z7230 u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3441,Z7428,(R u1 Z37 1)⟩,⟨Z796,Z4548,Z796,Z796⟩,⟨(R u30 Z1622 30),Z5301,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R Z2698 u100 100),(R (R Z6772 u44 44) u108 108),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z346,Z3696,(R (R Z7739 u98 98) u99 99),Z346⟩,⟨Z1014,(R Z4794 u8 8),Z1014,Z1014⟩,⟨(R u37 Z1969 37),Z5592,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2894,(R Z6924 u104 104),Z2894,Z2894⟩⟩,⟨⟨Z534,Z3886,(R Z7808 u104 104),Z534⟩,⟨Z1232,Z4997,Z1232,Z1232⟩,⟨Z2339,Z6084,Z2339,Z2339⟩,⟨(R Z3101 u108 108),(R Z7110 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u30 Z685 30),Z4248,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u27 Z1402 27),Z5133,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2477,(R Z6578 u99 99),Z2477,Z2477⟩,⟨Z3271,(R Z7262 u99 99),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,(R (R (R Z7461 u44 44) u104 104) u108 108),(R u1 Z100 1)⟩,⟨Z815,Z4656,Z815,Z815⟩,⟨Z1659,Z5360,Z1659,Z1659⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6845 u98 98),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z402 u104 104),Z3750,(R Z7755 u98 98),(R Z402 u104 104)⟩,⟨(R u85 Z1073 85),(R Z4842 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u121 Z2106 121),Z5695,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2931 121),(R (R (R Z6994 u44 44) u98 98) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4020 u8 8),(R (R Z7824 u44 44) u108 108),(R Z587 u44 44)⟩,⟨Z1248,Z5065,Z1248,Z1248⟩,⟨Z2373,(R Z6198 u99 99),Z2373,Z2373⟩,⟨(R u121 Z3144 121),(R Z7139 u99 99),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z715,(R Z4324 u22 22),Z715,Z715⟩,⟨(R Z1473 u21 21),Z5171,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u18 Z2559 18),(R Z6605 u104 104),(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3299,Z7279,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3575,(R (R Z7644 u98 98) u104 104),(R Z189 u100 100)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z4720 u56 56),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u36 Z1830 36),(R (R Z5450 u22 22) u56 56),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2803,(R (R Z6865 u44 44) u108 108),Z2803,Z2803⟩⟩,⟨⟨Z459,Z3810,(R (R (R Z7776 u44 44) u99 99) u108 108),Z459⟩,⟨Z1156,(R Z4888 u8 8),Z1156,Z1156⟩,⟨(R (R Z2167 u98 98) u108 108),Z5854,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2951 57),(R Z7011 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4088,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u18 Z1322 18),(R Z5089 u22 22),(R u18 Z1322 18),(R u18 Z1322 18)⟩,⟨Z2401,(R Z6317 u104 104),Z2401,Z2401⟩,⟨Z3195,(R (R Z7155 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z742,Z4400,Z742,Z742⟩,⟨(R u30 (R Z1522 u22 22) 30),Z5190,(R u30 (R Z1522 u22 22) 30),(R u30 (R Z1522 u22 22) 30)⟩,⟨Z2621,(R Z6625 u104 104),Z2621,Z2621⟩,⟨Z3315,(R (R Z7353 u98 98) u99 99),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R (R Z7377 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z771,Z4492,Z771,Z771⟩,⟨(R u91 Z1591 91),Z5242,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2677,(R (R Z6741 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨(R Z296 u69 69),Z3642,(R (R Z7669 u44 44) u108 108),(R Z296 u69 69)⟩,⟨(R u91 Z977 91),(R (R Z4769 u8 8) u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1899 101),(R Z5506 u22 22),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2850,Z6905,Z2850,Z2850⟩⟩,⟨⟨Z506,Z3861,(R Z7796 u99 99),Z506⟩,⟨Z1193,(R (R Z4962 u22 22) u56 56),Z1193,Z1193⟩,⟨Z2299,Z6056,Z2299,Z2299⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7059 u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z673,Z4188,Z673,Z673⟩,⟨(R u91 Z1389 91),Z5119,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2443,(R Z6553 u98 98),Z2443,Z2443⟩,⟨Z3251,Z7236,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3449,(R (R (R Z7446 u44 44) u98 98) u108 108),(R u1 Z42 1)⟩,⟨(R Z802 u8 8),Z4600,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1641,(R Z5320 u22 22),Z1641,Z1641⟩,⟨(R u37 Z2706 37),(R Z6785 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z350 u69 69),Z3716,(R (R Z7743 u98 98) u104 104),(R Z350 u69 69)⟩,⟨Z1032,(R (R Z4801 u8 8) u22 22),Z1032,Z1032⟩,⟨(R u37 Z1973 37),Z5599,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2903,(R Z6936 u98 98),Z2903,Z2903⟩⟩,⟨⟨(R u91 Z548 91),Z3946,(R Z7812 u104 104),(R u91 Z548 91)⟩,⟨Z1236,Z5021,Z1236,Z1236⟩,⟨Z2348,(R Z6136 u99 99),Z2348,Z2348⟩,⟨(R u57 Z3106 57),Z7114,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z689,Z4268,Z689,Z689⟩,⟨(R u91 Z1422 91),Z5137,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6588 u99 99),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3280,(R Z7266 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3508,(R Z7465 u104 104),(R u65 Z115 65)⟩,⟨Z819,Z4672,Z819,Z819⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5405,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z6850 u99 99),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z406,Z3760,(R Z7759 u98 98),Z406⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4848 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z2134,Z5723,Z2134,Z2134⟩,⟨(R u121 Z2935 121),(R Z6998 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4035 u8 8) u56 56),(R (R Z7828 u44 44) u108 108),(R Z591 u44 44)⟩,⟨Z1252,Z5070,Z1252,Z1252⟩,⟨Z2378,Z6214,Z2378,Z2378⟩,⟨Z3160,(R Z7143 u99 99),Z3160,Z3160⟩⟩,⟨⟨(R Z723 u94 94),(R Z4344 u22 22),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1496 u94 94),Z5176,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2578,(R Z6609 u104 104),Z2578,Z2578⟩,⟨Z3303,(R Z7298 u99 99),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3589,(R Z7648 u98 98),(R Z193 u100 100)⟩,⟨(R u18 Z892 18),(R Z4734 u8 8),(R u18 Z892 18),(R u18 Z892 18)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z5461 u22 22),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨Z2817,Z6871,Z2817,Z2817⟩⟩,⟨⟨Z478,Z3816,(R (R (R Z7780 u44 44) u99 99) u108 108),Z478⟩,⟨Z1168,(R (R Z4898 u8 8) u56 56),Z1168,Z1168⟩,⟨Z2188,(R Z5870 u56 56),Z2188,Z2188⟩,⟨(R u121 Z2974 121),(R Z7015 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z639,(R Z4108 u56 56),Z639,Z639⟩,⟨(R (R Z1355 u82 82) u94 94),(R Z5094 u22 22),(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨Z2414,(R (R Z6324 u44 44) u108 108),Z2414,Z2414⟩,⟨Z3205,Z7167,Z3205,Z3205⟩⟩,⟨⟨Z748,Z4416,Z748,Z748⟩,⟨Z1553,Z5196,Z1553,Z1553⟩,⟨(R Z2644 u99 99),(R (R Z6635 u44 44) u108 108),(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3321,(R Z7358 u98 98),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3415,(R (R Z7381 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z775,Z4512,Z775,Z775⟩,⟨(R u91 Z1598 91),Z5252,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2684,(R Z6754 u98 98),Z2684,Z2684⟩⟩,⟨⟨Z317,Z3661,Z7676,Z317⟩,⟨Z985,(R Z4776 u8 8),Z985,Z985⟩,⟨(R u101 Z1940 101),Z5526,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2856,(R (R Z6910 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨Z510,Z3866,(R (R (R Z7800 u44 44) u104 104) u108 108),Z510⟩,⟨Z1206,Z4980,Z1206,Z1206⟩,⟨(R u101 Z2311 101),(R Z6066 u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3074,Z7065,Z3074,Z3074⟩⟩,⟨⟨(R u30 Z677 30),Z4204,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1394,Z5124,Z1394,Z1394⟩,⟨Z2450,(R (R Z6569 u99 99) u104 104),Z2450,Z2450⟩,⟨Z3260,(R Z7251 u98 98),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3469,(R (R Z7453 u99 99) u104 104),(R u65 Z62 65)⟩,⟨Z806,Z4616,Z806,Z806⟩,⟨Z1651,Z5328,Z1651,Z1651⟩,⟨(R u101 Z2729 101),Z6823,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z382,Z3739,(R (R Z7747 u98 98) u104 104),Z382⟩,⟨(R Z1036 u82 82),(R (R (R Z4809 u8 8) u22 22) u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z2000 101),(R Z5639 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2910 u104 104),Z6942,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u91 Z557 91),(R Z3984 u8 8),(R Z7816 u104 104),(R u91 Z557 91)⟩,⟨Z1240,Z5049,Z1240,Z1240⟩,⟨(R Z2354 u38 38),(R Z6140 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3118 57),(R (R Z7129 u98 98) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z699,Z4288,Z699,Z699⟩,⟨(R u91 Z1426 91),(R Z5144 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2516 121),(R Z6596 u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3291,(R Z7270 u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3545,(R (R Z7469 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z823,Z4688,Z823,Z823⟩,⟨Z1782,(R Z5414 u56 56),Z1782,Z1782⟩,⟨Z2790,(R Z6855 u99 99),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z417 1),Z3775,(R Z7767 u98 98),(R u1 Z417 1)⟩,⟨(R u85 Z1124 85),(R Z4869 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2139 u44 44),Z5746,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2940 121),(R Z7003 u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z602,(R Z4048 u8 8),Z7839,Z602⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5075,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2382,(R Z6260 u99 99),Z2382,Z2382⟩,⟨(R u30 Z3173 30),(R Z7147 u104 104),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z728,(R (R Z4356 u22 22) u56 56),Z728,Z728⟩,⟨(R u30 Z1506 30),Z5180,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R (R Z2591 u82 82) u98 98),(R Z6616 u104 104),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨Z3307,Z7303,Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z247,Z3602,(R Z7654 u99 99),Z247⟩,⟨(R (R u18 Z906 18) u22 22),(R Z4752 u8 8),(R (R u18 Z906 18) u22 22),(R (R u18 Z906 18) u22 22)⟩,⟨(R u37 Z1881 37),(R Z5481 u22 22),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2826,Z6876,Z2826,Z2826⟩⟩,⟨⟨Z484,Z3823,(R Z7784 u99 99),Z484⟩,⟨(R u85 Z1177 85),Z4905,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2217 u99 99) u108 108),(R Z5993 u99 99),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2978 121),(R (R Z7019 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z644,(R Z4132 u22 22),Z644,Z644⟩,⟨(R u27 Z1365 27),(R (R Z5098 u22 22) u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2424,(R (R Z6533 u98 98) u99 99),Z2424,Z2424⟩,⟨(R Z3209 u94 94),(R Z7180 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z753,Z4436,Z753,Z753⟩,⟨(R u27 Z1560 27),(R Z5209 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2649,Z6656,Z2649,Z2649⟩,⟨Z3352,(R Z7365 u99 99),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34889 ok34889)
