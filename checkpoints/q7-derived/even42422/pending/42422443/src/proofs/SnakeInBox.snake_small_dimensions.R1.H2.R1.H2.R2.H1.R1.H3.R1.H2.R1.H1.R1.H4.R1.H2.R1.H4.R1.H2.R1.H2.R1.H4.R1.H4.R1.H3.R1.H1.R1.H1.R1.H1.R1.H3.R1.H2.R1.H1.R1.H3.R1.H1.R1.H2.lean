import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s14985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445795893325266255886) (lf 57349) (lf 57349)) (lf 35737416622121) (lf 139104396091565) (lf 13423181868)) (node (node (lf 221203) (lf 108863462883376) (lf 221203) (lf 221203)) (lf 35738221977645) (lf 8389615675) (lf 1117002668952191000)) (node (node (lf 103914654638221) (lf 8781650087062056714310) (lf 103914654638221) (lf 103914654638221)) (lf 1827025) (lf 3178761) (lf 7305541231908302716936)) (node (lf 8412526040113757855876) (lf 69825498701911) (lf 3227993) (lf 108861046964236))) (node (node (node (lf 303109) (lf 8781496940485470027802) (lf 303109) (lf 303109)) (lf 8855301943827497320616) (lf 70926084202605) (lf 138550545711156)) (node (node (lf 14429642899) (lf 122059079008326) (lf 14429642899) (lf 14429642899)) (lf 8523358271) (lf 141304224653501) (lf 8265105201110486532124)) (node (node (lf 122606352326811) (lf 129757136912476) (lf 122606352326811) (lf 122606352326811)) (lf 15101206729) (lf 3178773) (lf 8191093033839028895752)) (node (lf 97318121824421) (lf 70925010329681) (lf 3309933) (lf 9445723834631716569100))) (node (node (node (lf 7305658333200028598407) (lf 7674584212968361459744) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1515671) (lf 141303419117745) (lf 125359358771296)) (node (node (lf 87421711769747) (lf 130856782774366) (lf 87421711769747) (lf 87421711769747)) (lf 70922862567457) (lf 1153061709118423230) (lf 8855446067257749012544)) (node (lf 10625756967207516225564) (lf 118211594469526) (lf 3375401) (lf 8781496930589865377800)) (node (lf 59927477755949) (lf 123709890896033) (lf 3539325) (lf 8707583856803861233678))) (node (node (node (lf 1155085) (lf 130852622024736) (lf 1155085) (lf 1155085)) (lf 16711688377) (lf 16712114405) (lf 6641539518842936737816)) (node (node (lf 2214830093) (lf 8781650074967428808752) (lf 2214830093) (lf 2214830093)) (lf 15302557896) (lf 70926889525313) (lf 1144050658216755320)) (node (lf 124255955353763) (lf 6241869851) (lf 3440961) (lf 78074720927756)) (node (lf 8707709976289488437388) (lf 16443613413) (lf 95667980976156) (lf 8117414147233648443406)))) (node (node (node (node (lf 1106053) (lf 90170288537626) (lf 1106053) (lf 1106053)) (lf 62126769446953) (lf 138554573168812) (lf 105564793733166)) (node (node (lf 10182836931263069306884) (lf 1441840) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 106115557187757) (lf 2072701) (lf 8265105198911463276568)) (node (node (lf 990895282853224602) (lf 8191345275000580702288) (lf 990895282853224602) (lf 990895282853224602)) (lf 1958087) (lf 3326217) (lf 78074452492296)) (node (lf 11342766243) (lf 12913288357932669026390) (lf 3277149) (lf 129751768203276))) (node (node (node (lf 11074117765) (lf 114359544709146) (lf 11074117765) (lf 11074117765)) (lf 1080969475564863656) (lf 70926084202545) (lf 131954281152576)) (node (node (lf 1253401) (lf 140750776959046) (lf 1253401) (lf 1253401)) (lf 12953575599) (lf 9445872513900345131228) (lf 9372062967922403770396)) (node (node (lf 105014032031887) (lf 9445804943405474496604) (lf 105014032031887) (lf 105014032031887)) (lf 131956429430984) (lf 3326229) (lf 108860778528776)) (node (lf 97318121808009) (lf 6510321697) (lf 3309935) (lf 9445732841830971326476))) (node (node (node (lf 1188972292462395396) (lf 114359947362336) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 104465954029718) (lf 1153054011731607728) (lf 136355548954736)) (node (node (lf 102265051635858) (lf 2097280) (lf 102265051635858) (lf 102265051635858)) (lf 141300197744817) (lf 70927023841401) (lf 9150666030031676768320)) (node (lf 123705863954585) (lf 5839167513) (lf 3178801) (lf 8707800026287440527368)) (node (lf 59927477723149) (lf 1013431976714698912) (lf 85772107743256) (lf 96766553096206))) (node (node (node (lf 9887652997285959254020) (lf 120957285662756) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1531963) (lf 16980549845) (lf 7822131139562495524888)) (node (node (lf 51129505521677) (lf 8781541995173441486908) (lf 51129505521677) (lf 51129505521677)) (lf 1630279) (lf 141304359002305) (lf 9150593984532266614870)) (node (lf 88255274414894044026257412) (lf 12839492374438441861148) (lf 3260743) (lf 6051252709085342334988)) (node (lf 97318524477583) (lf 1892455) (lf 95668115193886) (lf 8781541969884674048014)))) (node (node (node (node (lf 1335431) (lf 1261594) (lf 1335431) (lf 1335431)) (lf 97318524526761) (lf 62129856929895) (lf 136351119769646)) (node (node (lf 10182981059645553180676) (lf 114361826410556) (lf 10182981059645553180676) (lf 10182981059645553180676)) (lf 103915996946589) (lf 70926889361469) (lf 7895918118056491204636)) (node (node (lf 52229017165851) (lf 8781650092559614853200) (lf 52229017165851) (lf 52229017165851)) (lf 1958031) (lf 3260685) (lf 8707556831907562078216)) (node (lf 15503515811) (lf 1144037465621446814) (lf 3244383) (lf 8781496932788888633356))) (node (node (node (lf 1006706695) (lf 8781641055673546145818) (lf 1006706695) (lf 1006706695)) (lf 103916265447589) (lf 70926083956785) (lf 14362935382)) (node (node (lf 2214797321) (lf 129756331606096) (lf 2214797321) (lf 2214797321)) (lf 12819325087) (lf 2089087) (lf 8265105211006091182126)) (node (node (lf 8191210140627843072142) (lf 8781713150650979549278) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1744981) (lf 3178785) (lf 1114120)) (node (lf 792726454291169416) (lf 8657838161) (lf 3375481) (lf 8781713105571002810380))) (node (node (node (lf 900803497552822404) (lf 103364830920736) (lf 900803497552822404) (lf 900803497552822404)) (lf 8120705081) (lf 2056419) (lf 139654620758136)) (node (node (lf 18143888236557) (lf 108863462883376) (lf 18143888236557) (lf 18143888236557)) (lf 141300197695665) (lf 70927023808609) (lf 1080981571735781462)) (node (lf 864779649745649816) (lf 8120967253) (lf 3391797) (lf 122054918258696)) (node (lf 103915728511117) (lf 6913040483) (lf 105563317338136) (lf 120955809267726))) (node (node (node (lf 11544002701) (lf 130852890460196) (lf 11544002701) (lf 11544002701)) (lf 104466222637210) (lf 16443416757) (lf 9297870665461944008728)) (node (node (lf 6241624093) (lf 129754989428796) (lf 6241624093) (lf 6241624093)) (lf 15503794375) (lf 141303419248833) (lf 9298276029010826690656)) (node (lf 125905692598437) (lf 139103053717661) (lf 3244363) (lf 9445453618654073847820)) (node (lf 1071953480082833550) (lf 7449976939) (lf 117658348077086) (lf 9445723835731228196878)))) (node (node (node (node (lf 73733) (lf 96767358402586) (lf 73733) (lf 73733)) (lf 106114751766697) (lf 13503584177088541573166) (lf 105565196386356)) (node (node (lf 10671562903) (lf 129754989428796) (lf 10671562903) (lf 10671562903)) (lf 9298023808194401632412) (lf 141304224768221) (lf 900818891990007836)) (node (node (lf 52228882915343) (lf 122060555403356) (lf 52228882915343) (lf 52228882915343)) (lf 22549495889) (lf 3211535) (lf 87970057289736)) (node (lf 26940786647049) (lf 53332690051105) (lf 3457383) (lf 8781587004781436207116))) (node (node (node (lf 9597689991) (lf 130852219371546) (lf 9597689991) (lf 9597689991)) (lf 134153036538020) (lf 141303419363505) (lf 17047289982)) (node (node (lf 101165808427158) (lf 129757136912476) (lf 101165808427158) (lf 101165808427158)) (lf 17114325151) (lf 141304358985951) (lf 1080973874617516096)) (node (node (lf 53328528793625) (lf 140753327095916) (lf 53328528793625) (lf 53328528793625)) (lf 134155184283858) (lf 3326241) (lf 7305703361494888349704)) (node (lf 33538393350181) (lf 141302345490653) (lf 3219847) (lf 8781343811501069385742))) (node (node (node (lf 900812294652502148) (lf 9445723845626832846880) (lf 900812294652502148) (lf 900812294652502148)) (lf 12416622745) (lf 8389599349) (lf 7895909108658213191704)) (node (node (lf 4093878299) (lf 8781587024572645507120) (lf 4093878299) (lf 4093878299)) (lf 9445602264933327044768) (lf 70927023611969) (lf 1135030264822464608)) (node (lf 1008911880453079192) (lf 1549291054145634328) (lf 3473719) (lf 130851011411976)) (node (lf 130304812884133) (lf 126459139874978) (lf 125354526933016) (lf 130851414065166))) (node (node (node (lf 1215997190170861578) (lf 8781641061171104284708) (lf 1215997190170861578) (lf 1215997190170861578)) (lf 1548349) (lf 140754200461496) (lf 7084333434206809341976)) (node (node (lf 121506840682651) (lf 120959567364166) (lf 121506840682651) (lf 121506840682651)) (lf 114362699792520) (lf 9482770506746634698944) (lf 9372063014101892137072)) (node (lf 8412526040113757855906) (lf 138553297895580) (lf 3244369) (lf 8191093036038052151308)) (node (lf 1450033) (lf 13429734148749317144620) (lf 95668786282536) (lf 129751902421006))))) (node (node (node (node (node (lf 155653) (lf 87971265249306) (lf 155653) (lf 155653)) (lf 62125695688745) (lf 139104127590573) (lf 117659287601196)) (node (node (lf 10403111059) (lf 114361021104176) (lf 10403111059) (lf 10403111059)) (lf 68723839311925) (lf 17114833147) (lf 7896161310237346398232)) (node (node (lf 121506840682637) (lf 129755660517446) (lf 121506840682637) (lf 121506840682637)) (lf 1958097) (lf 3211529) (lf 76974940848136)) (node (lf 3154452519) (lf 53332690001951) (lf 3277145) (lf 114358605185036))) (node (node (node (lf 9463472261) (lf 7674737332057157451802) (lf 9463472261) (lf 9463472261)) (lf 1080961229026328744) (lf 62129856946257) (lf 105565599039546)) (node (node (lf 10671546503) (lf 1622086) (lf 10671546503) (lf 10671546503)) (lf 4228243487) (lf 141304224522429) (lf 9371909845535072895004)) (node (node (lf 88521357582479) (lf 130856648556636) (lf 88521357582479) (lf 88521357582479)) (lf 16174948553) (lf 3195157) (lf 8781388844198808289288)) (node (lf 92919941079177) (lf 53332689952801) (lf 3342701) (lf 122055186694156))) (node (node (node (lf 1122313) (lf 90170691190816) (lf 1122313) (lf 1122313)) (lf 1564839) (lf 1153054011731837136) (lf 131956428636256)) (node (node (lf 837756402579759250) (lf 140752387571806) (lf 837756402579759250) (lf 837756402579759250)) (lf 70922862469153) (lf 1153061708313116862) (lf 9150593972437638709312)) (node (lf 10625756967207516209176) (lf 122060220711062) (lf 3424553) (lf 108860778528776)) (node (lf 59926672416781) (lf 141302345474209) (lf 3359103) (lf 8781370833098833657870))) (node (node (node (lf 1206980094170578948) (lf 140748226822176) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 12416524441) (lf 16712114389) (lf 6862900447727854010392)) (node (node (lf 4093911069) (lf 129754184122416) (lf 4093911069) (lf 4093911069)) (lf 14228717700) (lf 70926621089889) (lf 8265105231896812109908)) (node (lf 1351717) (lf 6376087579) (lf 3162439) (lf 8707502790911056789516)) (node (lf 1433647) (lf 15906676901) (lf 105563585773596) (lf 103363622961166)))) (node (node (node (node (lf 1204357) (lf 8781388854094412939290) (lf 1204357) (lf 1204357)) (lf 11216124826914795126824) (lf 138554371768492) (lf 13423198254)) (node (node (lf 10182981046451145162756) (lf 129754184122416) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 139101174472891) (lf 68727731888189) (lf 9150548914451132366872)) (node (node (lf 990895282853224588) (lf 8781641085360360095824) (lf 990895282853224588) (lf 990895282853224588)) (lf 1630351) (lf 3178765) (lf 84671522357256)) (node (lf 11342766215) (lf 12913153249393756520478) (lf 3342685) (lf 7305703363693911605260))) (node (node (node (lf 1155205) (lf 8707800036183045177370) (lf 1155205) (lf 1155205)) (lf 1482805) (lf 62129856716849) (lf 136352327729216)) (node (node (lf 2214797321) (lf 120960238452816) (lf 2214797321) (lf 2214797321)) (lf 12953575583) (lf 9445872513900345131196) (lf 7896017198347805163550)) (node (node (lf 8191075032088930599054) (lf 129757271130206) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 14430150867) (lf 3162395) (lf 114358336749576)) (node (lf 101716168319113) (lf 70925010313297) (lf 3375473) (lf 129751768203276))) (node (node (node (lf 1188972293469052932) (lf 122056528871456) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 4362543157) (lf 2056437) (lf 138554572243056)) (node (node (lf 102265185853586) (lf 130857722298476) (lf 102265185853586) (lf 102265185853586)) (lf 106115557105825) (lf 70927023841393) (lf 9298239982621621616704)) (node (lf 106113677893785) (lf 8120967255) (lf 3211569) (lf 8781587002582412951560)) (node (lf 103915728511141) (lf 1153045214564941984) (lf 86871619387416) (lf 103363622961166))) (node (node (node (lf 94568470126724) (lf 122056797306916) (lf 94568470126724) (lf 94568470126724)) (lf 1414197357364871227) (lf 16980549813) (lf 7895918115857467949080)) (node (node (lf 51131384602653) (lf 120958896275516) (lf 51131384602653) (lf 51131384602653)) (lf 1468229559387742274) (lf 141304358904033) (lf 9150666047623862812768)) (node (lf 88255274414894044227608580) (lf 12839492372788973043740) (lf 3342663) (lf 87970325725196)) (node (lf 105015240155279) (lf 1612345298024710182) (lf 98966650126366) (lf 120955809267726)))) (node (node (node (node (lf 1335443) (lf 130852219371546) (lf 1335443) (lf 1335443)) (lf 132503030849709) (lf 69826572574827) (lf 138550143057966)) (node (node (lf 2080579607) (lf 120958896275516) (lf 2080579607) (lf 2080579607)) (lf 139100905971869) (lf 68726792364093) (lf 8264852999531353325596)) (node (node (lf 18144022421519) (lf 9445732879214366670928) (lf 18144022421519) (lf 18144022421519)) (lf 1712209) (lf 3293453) (lf 8781343808202534502408)) (node (lf 8486285992611741450374) (lf 1843297) (lf 3277151) (lf 108861046964236))) (node (node (node (lf 4764803079) (lf 122056126218266) (lf 4764803079) (lf 4764803079)) (lf 103366442524836) (lf 13577380161132323242032) (lf 15034024032)) (node (node (lf 88520954929289) (lf 130855843250256) (lf 88520954929289) (lf 88520954929289)) (lf 17114325179) (lf 70927023726687) (lf 8855401024664405458996)) (node (node (lf 8191210140077751713934) (lf 9445795937305731367006) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 761941) (lf 3211553) (lf 129751499767816)) (node (lf 828755251310133384) (lf 6510223393) (lf 3408249) (lf 9445804899425009385484))) (node (node (node (lf 900812293645844612) (lf 108862389141536) (lf 900812293645844612) (lf 900812293645844612)) (lf 3825541145) (lf 2056403) (lf 139654889193596)) (node (node (lf 33537319477275) (lf 8707755012281399296048) (lf 33537319477275) (lf 33537319477275)) (lf 141300197630113) (lf 70927023808577) (lf 1117010368754810966)) (node (lf 1008894837821505688) (lf 6510256153) (lf 3522869) (lf 8707863076682223829000)) (node (lf 130304812916909) (lf 15504023779) (lf 13423018008) (lf 122055320911886))) (node (node (node (lf 1171471) (lf 8781541981979301953572) (lf 1171471) (lf 1171471)) (lf 137451705696443) (lf 1693423836756607032) (lf 9150359763266782461976)) (node (node (lf 51131384569869) (lf 130854501072956) (lf 51131384569869) (lf 51131384569869)) (lf 1035945575462789254) (lf 9482770506747171700960) (lf 9372063005305799114848)) (node (lf 125906229469349) (lf 138553499295956) (lf 3260747) (lf 90169349013516)) (node (lf 1071961176731410574) (lf 1941613) (lf 123155906297886) (lf 122055320911886)))) (node (node (node (node (lf 2483101701) (lf 8707655920994969059354) (lf 2483101701) (lf 2483101701)) (lf 132503030833321) (lf 16175194287) (lf 117659824472116)) (node (node (lf 10268893319) (lf 130854501072956) (lf 10268893319) (lf 10268893319)) (lf 9298023808193998979228) (lf 139105067180253) (lf 7896017197248293535772)) (node (node (lf 88521357615255) (lf 8707863122861712195676) (lf 88521357615255) (lf 88521357615255)) (lf 184725470445649) (lf 3244303) (lf 8707583853505326350344)) (node (lf 31338833158153) (lf 6510338129) (lf 3178861) (lf 120955675049996))) (node (node (node (lf 10134560903) (lf 140747824168986) (lf 10134560903) (lf 10134560903)) (lf 1396149973103722518) (lf 141303419347153) (lf 123159664394326)) (node (node (lf 101165338640520) (lf 130856648556636) (lf 101165338640520) (lf 101165338640520)) (lf 1581121) (lf 141304358887615) (lf 1117002671636545600)) (node (node (lf 53328528777241) (lf 140753461313646) (lf 53328528777241) (lf 53328528777241)) (lf 6376054855) (lf 3195173) (lf 96766150443016)) (node (lf 26941055082509) (lf 123710025212065) (lf 3375485) (lf 87970459942926))) (node (node (node (lf 106507) (lf 122056528871456) (lf 106507) (lf 106507)) (lf 16711622837) (lf 8121131061) (lf 8264843990133075312664)) (node (node (lf 6241361947) (lf 120958090969136) (lf 6241361947) (lf 6241361947)) (lf 9445602263833815416992) (lf 70926889590897) (lf 1144037464077221984)) (node (lf 1008911880453062808) (lf 1549304248956256280) (lf 3359035) (lf 140746616209416)) (node (lf 130303739076749) (lf 1876069) (lf 131951596797976) (lf 8117360104038119899150))) (node (node (node (lf 9961448981879698046982) (lf 8781650068370359042084) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 35738222026805) (lf 16712106168) (lf 8264925054926368129048)) (node (node (lf 103914386186381) (lf 8781641079862801956934) (lf 103914386186381) (lf 103914386186381)) (lf 876635) (lf 9482770504547611443392) (lf 9372081028500401651824)) (node (lf 8412490009117514285188) (lf 1135030266232471708) (lf 3260753) (lf 90169349013516)) (node (lf 26941189365801) (lf 13429788193594314407980) (lf 105564391079976) (lf 130851414065166))))) (node (node (node (node (node (lf 155655) (lf 7674584209669826576410) (lf 155655) (lf 155655)) (lf 62126769446959) (lf 138554573168868) (lf 123156845821996)) (node (node (lf 14161240211) (lf 120958090969136) (lf 14161240211) (lf 14161240211)) (lf 95507501207548606221221916) (lf 16980598971) (lf 8265096191712208519192)) (node (node (lf 121508719763613) (lf 8781713137456840015942) (lf 121508719763613) (lf 121508719763613)) (lf 1712271) (lf 3227913) (lf 8781280757807751200776)) (node (lf 6912548903) (lf 69825498701855) (lf 3195229) (lf 120955675049996))) (node (node (node (lf 11074084997) (lf 108861986488346) (lf 11074084997) (lf 11074084997)) (lf 1080969475564880044) (lf 62129856946225) (lf 138550948364346)) (node (node (lf 14429708439) (lf 129755660517446) (lf 14429708439) (lf 14429708439)) (lf 8523341855) (lf 139104664527069) (lf 9150593952646429409308)) (node (node (lf 105014166282383) (lf 140752253354076) (lf 105014166282383) (lf 105014166282383)) (lf 16175079633) (lf 3227925) (lf 96766150443016)) (node (lf 97318121824393) (lf 6510321745) (lf 3162479) (lf 8707863078881247084556))) (node (node (node (lf 9740061028098481635332) (lf 96767761055776) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1564823) (lf 1153054011731837104) (lf 136354475212896)) (node (node (lf 86871888846994) (lf 1933420) (lf 86871888846994) (lf 86871888846994)) (lf 96718788228421268019740704) (lf 1148555359906676926) (lf 9298167925027583557696)) (node (lf 88521357631641) (lf 6510272597) (lf 3359023) (lf 8707754990291166740488)) (node (lf 33538124849165) (lf 141302345375905) (lf 3383707) (lf 90169483231246))) (node (node (node (lf 1206988890263601156) (lf 96768029491236) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 16711622825) (lf 16712114357) (lf 7084261376612771282968)) (node (node (lf 6241394717) (lf 130853695766576) (lf 6241394717) (lf 6241394717)) (lf 15302459524) (lf 70926621089857) (lf 9150548947436481200212)) (node (lf 55528894308389) (lf 1810525) (lf 3211591) (lf 8781343810401557757964)) (node (lf 61026184060943) (lf 16443547813) (lf 117658213859356) (lf 8781496933888400261134)))) (node (node (node (node (lf 1335429) (lf 114359544709146) (lf 1335429) (lf 1335429)) (lf 11216124835161333678124) (lf 1135039063399366828) (lf 123156980039726)) (node (node (lf 10182981059645553180690) (lf 130853695766576) (lf 10182981059645553180690) (lf 10182981059645553180690)) (lf 139100906021045) (lf 70926889492573) (lf 9150593950447406153752)) (node (node (lf 1302559) (lf 9445723872015111913552) (lf 1302559) (lf 1302559)) (lf 1958111) (lf 3195149) (lf 8191047997842755108872)) (node (lf 15503532199) (lf 12913288357932669026334) (lf 3162463) (lf 96766418878476))) (node (node (node (lf 1351813) (lf 8781587012478017601562) (lf 1351813) (lf 1351813)) (lf 4094074917) (lf 70926084186193) (lf 138551351017536)) (node (node (lf 270361) (lf 122059750096976) (lf 270361) (lf 270361)) (lf 17114341567) (lf 9445872513900345000124) (lf 963880282023968798)) (node (node (lf 8191210140627843104918) (lf 130856782774366) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14295916691) (lf 3195163) (lf 120955406614536)) (node (lf 101716705222793) (lf 53332555735073) (lf 3482023) (lf 130851279847436))) (node (node (node (lf 110512261243017) (lf 1310752) (lf 110512261243017) (lf 110512261243017)) (lf 8120639541) (lf 2007267) (lf 139654083887216)) (node (node (lf 1286173) (lf 140753327095916) (lf 1286173) (lf 1286173)) (lf 141300197728433) (lf 70927023841345) (lf 9298276011418640646208)) (node (lf 123705863938201) (lf 6510272537) (lf 3309873) (lf 120955406614536)) (node (lf 97318390243469) (lf 1153045214564843680) (lf 95667712540696) (lf 108861181181966))) (node (node (node (lf 10470137988) (lf 1343524) (lf 10470137988) (lf 10470137988)) (lf 105016045559963) (lf 16443547861) (lf 8264852997332330070040)) (node (node (lf 4093878285) (lf 8707854098070271393852) (lf 4093878285) (lf 4093878285)) (lf 1468220762288046086) (lf 141304224751809) (lf 9298240000213807661152)) (node (lf 125905424130211) (lf 12839492374438441811996) (lf 3162443) (lf 8191075021639542636556)) (node (lf 131404458762415) (lf 130857387704518) (lf 102265185058846) (lf 8707854072781503954958)))) (node (node (node (node (lf 89070240841860) (lf 140747824168986) (lf 89070240841860) (lf 89070240841860)) (lf 106114751783081) (lf 62129856897071) (lf 139649654702126)) (node (node (lf 5838675991) (lf 122058407919676) (lf 5838675991) (lf 5838675991)) (lf 139100905906333) (lf 114852675792889672658419772) (lf 9371657643955939688476)) (node (node (lf 34636831121423) (lf 129756331606096) (lf 34636831121423) (lf 34636831121423)) (lf 184725470445649) (lf 3326221) (lf 6051252706886319079432)) (node (lf 1384489) (lf 6510338141) (lf 3318163) (lf 8781541968785162420236))) (node (node (node (lf 1543626759) (lf 8781650062872800903194) (lf 1543626759) (lf 1543626759)) (lf 134153036562613) (lf 141303419363565) (lf 16107765872)) (node (node (lf 101715631349897) (lf 140751448047696) (lf 101715631349897) (lf 101715631349897)) (lf 12819226783) (lf 14093889002893577404478) (lf 963880284305670208)) (node (node (lf 1318945) (lf 9445804944504986124382) (lf 1318945) (lf 1318945)) (lf 14832804051) (lf 3244321) (lf 130851011411976)) (node (lf 828759099802157192) (lf 8657838113) (lf 3449251) (lf 84671925010446))) (node (node (node (lf 7379454317793297612932) (lf 8191345248612301635616) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12953526453) (lf 1859795) (lf 7084252369413516525592)) (node (node (lf 51129505521691) (lf 8781541988576371720240) (lf 51129505521691) (lf 51129505521691)) (lf 7121298999747529801888) (lf 70927023743073) (lf 1144031966519083094)) (node (lf 8265006124671624773784) (lf 8120868889) (lf 3359031) (lf 8781650052977196253192)) (node (lf 130304007577741) (lf 15369789603) (lf 116558433779736) (lf 1163278))) (node (node (node (lf 1215988393071165446) (lf 114360215797796) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 137451571470490) (lf 17181909236) (lf 9297933715856727310360)) (node (node (lf 88521223397517) (lf 114362497499206) (lf 88521223397517) (lf 88521223397517)) (lf 13490512009) (lf 9482770506747171700928) (lf 9372081019704308629600)) (node (lf 125905424130181) (lf 123160135106716) (lf 3178833) (lf 7674584201973245181964)) (node (lf 8781505959783715618958) (lf 68727060930661) (lf 138549069316126) (lf 8707863079980758712334)))) (node (node (node (node (lf 106501) (lf 8781442897289941483546) (lf 106501) (lf 106501)) (lf 132504104607917) (lf 1144046262788341934) (lf 123157382692916)) (node (node (lf 14429659287) (lf 140750105870396) (lf 14429659287) (lf 14429659287)) (lf 4362592303) (lf 139105067180221) (lf 8264952078723155656732)) (node (node (lf 88521357615247) (lf 8781650099156684619868) (lf 88521357615247) (lf 88521357615247)) (lf 184725470445649) (lf 3260687) (lf 90169080578056)) (node (lf 10920724719606218145828) (lf 8657838175) (lf 3195245) (lf 8707854071681992327180))) (node (node (node (lf 11208302727) (lf 8781713113267584204826) (lf 11208302727) (lf 11208302727)) (lf 1564857) (lf 141303419347121) (lf 131955757547606)) (node (node (lf 101165808427144) (lf 1818718) (lf 101165808427144) (lf 101165808427144)) (lf 35738356162593) (lf 1153061709118554334) (lf 1144024269400817728)) (node (node (lf 10625612834976808796184) (lf 9445804952201567518828) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 122060220809414) (lf 3227941) (lf 8781442887394336833544)) (node (lf 59926672416805) (lf 141302345490641) (lf 3391869) (lf 6936696425724523053070))) (node (node (node (lf 122891) (lf 8707863089876363362336) (lf 122891) (lf 122891)) (lf 12953526441) (lf 8389566517) (lf 9150287705672744402968)) (node (node (lf 33537051025421) (lf 8781641067768174051376) (lf 33537051025421) (lf 33537051025421)) (lf 581699) (lf 70926889590849) (lf 1117024662405972080)) (node (lf 11208532131) (lf 6376104027) (lf 3195197) (lf 8781713103371979554824)) (node (lf 130304812884109) (lf 15906676963) (lf 86871887822876) (lf 96766553096206))) (node (node (node (lf 95668115988614) (lf 129753378816036) (lf 95668115988614) (lf 95668115988614)) (lf 68723839311931) (lf 17181909176) (lf 963880281621315608)) (node (node (lf 121506572230797) (lf 122059079008326) (lf 121506572230797) (lf 121506572230797)) (lf 1486246157188874250) (lf 9482761497348356702400) (lf 6051162634893771505672)) (node (lf 8412526037914533249156) (lf 1826911) (lf 3293521) (lf 9445471633052583362572)) (node (lf 35737416622125) (lf 139104396091621) (lf 131952670539816) (lf 140747018862606))))) (node (node (node (node (node (lf 286739) (lf 8191093043734633545754) (lf 286739) (lf 286739)) (lf 62125695672361) (lf 131957302001836) (lf 136350985551916)) (node (node (lf 115459056910483) (lf 122057602613296) (lf 115459056910483) (lf 115459056910483)) (lf 106115557187765) (lf 17114816699) (lf 9150539907251877609496)) (node (node (lf 121508719730829) (lf 9445804931310846591046) (lf 121508719730829) (lf 121508719730829)) (lf 1827015) (lf 3260681) (lf 78074452492296)) (node (lf 6912598055) (lf 69825364418591) (lf 3244381) (lf 1146892))) (node (node (node (lf 1122437) (lf 8191291202118238208026) (lf 1122437) (lf 1122437)) (lf 1080969475564880040) (lf 70926084202577) (lf 123158187999296)) (node (node (lf 14429642887) (lf 130855172161606) (lf 14429642887) (lf 14429642887)) (lf 12953575611) (lf 139104127525053) (lf 9371954881531346681884)) (node (node (lf 87421577519247) (lf 8781713149551467921500) (lf 87421577519247) (lf 87421577519247)) (lf 132506252353737) (lf 3293461) (lf 103363220307976)) (node (lf 101716705222821) (lf 8657838173) (lf 3285391) (lf 8781650055176219508748))) (node (node (node (lf 1188963496369373188) (lf 108862389141536) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 1368215) (lf 1085498367919390896) (lf 139653010145376)) (node (node (lf 102265185861787) (lf 1949806) (lf 102265185861787) (lf 102265185861787)) (lf 106115691323553) (lf 2105473) (lf 9371954901322555981888)) (node (lf 106113677910169) (lf 8120885333) (lf 3440943) (lf 8781541966586139164680)) (node (lf 59926403915789) (lf 1153045214564942032) (lf 3408255) (lf 8781388847497343172622))) (node (node (node (lf 1206988891270258698) (lf 114360215797796) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 16711622809) (lf 16980549861) (lf 900806797093486616)) (node (node (lf 33537319477261) (lf 108864268189756) (lf 33537319477261) (lf 33537319477261)) (lf 15302557828) (lf 70926620958785) (lf 9150593983432754987092)) (node (lf 88253503491431971867082756) (lf 12839366271999406669852) (lf 3227975) (lf 9445426597056309575692)) (node (lf 11142328850567662002214) (lf 1099008066820260004) (lf 94568603549726) (lf 108861181181966)))) (node (node (node (node (lf 1204359) (lf 122056126218266) (lf 1204359) (lf 1204359)) (lf 11216124835161333661736) (lf 1957999) (lf 131953073193006)) (node (node (lf 10182981059645553131524) (lf 140749300564016) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 103916399599773) (lf 70926889492541) (lf 900806797361922076)) (node (node (lf 18144022454287) (lf 122059750096976) (lf 18144022454287) (lf 18144022454287)) (lf 1826959) (lf 3244301) (lf 84671522357256)) (node (lf 11745419427) (lf 123710025162911) (lf 3211615) (lf 103363488743436))) (node (node (node (lf 1105927) (lf 120956614574106) (lf 1105927) (lf 1105927)) (lf 11363716799950966136868) (lf 62129722499121) (lf 139650862661696)) (node (node (lf 204809) (lf 1704016) (lf 204809) (lf 204809)) (lf 12819325103) (lf 9335178535360133824700) (lf 8265105207707556298792)) (node (node (lf 8191210140627843104910) (lf 140752387571806) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14430134419) (lf 3244315) (lf 122054918258696)) (node (lf 828759099802173604) (lf 70925010313249) (lf 3252619) (lf 140746884644876))) (node (node (node (lf 756688309476966532) (lf 140748226822176) (lf 756688309476966532) (lf 756688309476966532)) (lf 4362543145) (lf 2007251) (lf 138555109113976)) (node (node (lf 2214830107) (lf 140753461313646) (lf 2214830107) (lf 2214830107)) (lf 106115288670369) (lf 70927023808625) (lf 1008923977697722454)) (node (lf 123708011454621) (lf 8120885273) (lf 3375413) (lf 8781641045777941495816)) (node (lf 130304007577765) (lf 1153045214430625952) (lf 98966247473176) (lf 114358739402766))) (node (node (node (lf 11543879812) (lf 129753378816036) (lf 11543879812) (lf 11543879812)) (lf 138001394393243) (lf 16443547829) (lf 9150296712871999160344)) (node (node (lf 6241361933) (lf 8781641074365243818044) (lf 6241361933) (lf 6241361933)) (lf 1468229558381068294) (lf 141303956250849) (lf 9372026976508780085344)) (node (lf 125905692565667) (lf 123709890928797) (lf 3195211) (lf 87970325725196)) (node (lf 1071961176731410598) (lf 130857387704486) (lf 105563719991326) (lf 8781641049076476379150)))) (node (node (node (node (lf 872488965) (lf 7305703371390492999706) (lf 872488965) (lf 872488965)) (lf 132503030849705) (lf 13503521126143666995246) (lf 102266661453876)) (node (node (lf 10268893331) (lf 1540156) (lf 10268893331) (lf 10268893331)) (lf 9298023808194401697964) (lf 114852675792889672658288700) (lf 6641611578635998052380)) (node (node (lf 52229017165839) (lf 130855843250256) (lf 52229017165839) (lf 52229017165839)) (lf 22549364817) (lf 3162383) (lf 87970057289736)) (node (lf 22542605918217) (lf 53332690051153) (lf 3342687) (lf 8707800028486463782924))) (node (node (node (lf 4764852231) (lf 129752707727386) (lf 4764852231) (lf 4764852231)) (lf 134152768102564) (lf 132507192107185) (lf 16644636792)) (node (node (lf 87971199107208) (lf 1802332) (lf 87971199107208) (lf 87971199107208)) (lf 17114325167) (lf 14093889002893577273406) (lf 1008916280579457088)) (node (node (lf 53328528793629) (lf 130857722298476) (lf 53328528793629) (lf 53328528793629)) (lf 16443482325) (lf 3277089) (lf 140746616209416)) (node (lf 1417261) (lf 70925010214945) (lf 3187075) (lf 84671925010446))) (node (node (node (lf 900812294652502150) (lf 8781641058972081029152) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416622761) (lf 137455329886418) (lf 900805697581842456)) (node (node (lf 1946378253) (lf 114361021104176) (lf 1946378253) (lf 1946378253)) (lf 9445602264933595480224) (lf 70927023743041) (lf 1117015866312949856)) (node (lf 1008911880453079196) (lf 8120967193) (lf 3424567) (lf 129751499767816)) (node (lf 103915460010125) (lf 15504007331) (lf 123155503644696) (lf 129751902421006))) (node (node (node (lf 1215997189164187654) (lf 8781587017975575740452) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 137451705688218) (lf 140754200461496) (lf 9371720692151699734552)) (node (node (lf 103914654638235) (lf 8781587036667273412678) (lf 103914654638235) (lf 103914654638235)) (lf 14027399305) (lf 9482770506747171569856) (lf 9298276037806919712880)) (node (lf 6641602578041397330052) (lf 138553499295900) (lf 3211601) (lf 8117306059743079727116)) (node (lf 1071961176664227982) (lf 13429788193594314408036) (lf 139648580960286) (lf 8781650056275731136526)))) (node (node (node (node (lf 2483134469) (lf 103364428267546) (lf 2483134469) (lf 2483134469)) (lf 864788446912544936) (lf 1974385) (lf 131953475846196)) (node (node (lf 10671546515) (lf 120959567364166) (lf 10671546515) (lf 10671546515)) (lf 4362592287) (lf 141304224653533) (lf 8855247889082935050268)) (node (node (lf 105014166282395) (lf 9445732885811436437596) (lf 105014166282395) (lf 105014166282395)) (lf 184725470445649) (lf 3326223) (lf 7674584199774221926408)) (node (lf 10920724719606218145800) (lf 6510338081) (lf 3260781) (lf 8781641047976964751372))) (node (node (node (lf 13355786375) (lf 9445804907121590779930) (lf 13355786375) (lf 13355786375)) (lf 1515687) (lf 132507057660081) (lf 139652339056726)) (node (node (lf 85232590831888008332066826) (lf 129757271130206) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 35738221944865) (lf 1153061709118554302) (lf 8265105220901695832128)) (node (lf 10625756950164884652056) (lf 122060220809366) (lf 3309861) (lf 103363220307976)) (node (lf 33538393350157) (lf 141302345474257) (lf 3416479) (lf 87970459942926))) (node (node (node (lf 221195) (lf 129753110380576) (lf 221195) (lf 221195)) (lf 12953526425) (lf 16980582645) (lf 6346391613663047041048)) (node (node (lf 51129237069837) (lf 122057602613296) (lf 51129237069837) (lf 51129237069837)) (lf 15369674953) (lf 70926889525345) (lf 1144046260170244208)) (node (lf 15235063971) (lf 8255152219) (lf 3350935) (lf 9445804897225986129928)) (node (lf 1062952877965025444) (lf 15369789605) (lf 92369446043676) (lf 7305757407988951777294))) (node (node (node (lf 1204243) (lf 103365904662576) (lf 1204243) (lf 1204243)) (lf 68723570860085) (lf 8523849851) (lf 1008916277895102488)) (node (node (lf 121508719730843) (lf 8707863110767084290118) (lf 121508719730843) (lf 121508719730843)) (lf 1712327) (lf 3547567) (lf 76974940848136)) (node (lf 8412526040113556504708) (lf 53332690034775) (lf 3342673) (lf 96766418878476)) (node (lf 62125695688749) (lf 132507057823917) (lf 95669054717996) (lf 8781713106670514438158))))))
set_option maxRecDepth 524288 in
private def p14985 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6ec0324a378232154a51ac3c306ed28ce23782389463020406b855a945f009c1f181cf03520b9c0bc817b08e2004402780b5046928b62b3858694570cec1764a29880e102c24f8448808b27c428b8044944f004c0bd4a2587c6272a4b6c01701de02bc4b6806293ab27540314a23823201d2510c33b0c6127ee01389fa943f00e40a28125024628762d2804e9437127c2024a1984ae11c411a4a1783aa1a2a50ac50b00d1284e01683e305cd284627e84fb0907120c26245998566121c262423b8b3208ea507c02300dd2836238897a94170d741b34947816a251a1cac35d072928264d18062940f0e2c502c5930ad1280e1f0840b08d20b9a500c469095927fe01481cd00d527f6196808693f70bd401f805093f3020406d80be8147027c051801493ef252403a4395872a0d9a4fac2e3136b11b41f3416b804205ac4da808e93e714042b182ec93e300c44ac49ef898a13d24f6c2d302b10da61698439044d0bee1fd82fb06d127ae1ef83e508ad27a625d80b3816616924f3c0ef00cd278e01289e293cb00c402349e38352013a04ac2c70129278600b806292ff0cec2af45c5806201d22dcc1c30b7116fe018895680b300c402c45bd8a1a16e600e80648b6f121c15982728b6b07944a645af8232156c2d3c00500e910661f881e5083116960d281ad0491157e01b82ec833b005c0ce405b80b625fa2a9c01d0aa5156e02f855a86a30d5c1a842eb85ba0baa177c2dd05dd02fe02f80be80f3017403c407b80ba01ea03ac05d00e90bb616e82ec80c7016c031406780b6019a034c05b00d1155e2da85568a53157c294451f8abe147a29dc5b90a7516362df85bc8a8b17142a245838b4e160a2c0c5af0b01159e2d785668ab316dc2ac45738b6e16922b8c5b70b190bf62b982fc8adb15c417e45598ada0bf211dc5590475155e2ab823a93bf03d4036494d80ba25324bec32f12f9164e2d385928aa7016c06b80810aa601a22d4c02d066e0f94173456f86760bf4176856f0b7215920c9c1e9032516562ca85a893bb0be417242538966106204ac2cf04a501de01b805d05ba140c28c8565008e012403a807705da025415181830339094e01d825293af016c4eb4253807a09220cec991008e094c0ce49db80320162081c1031349275e00b89d693b302bc2bf80470a13157c28449d780c6145628a855f0afe0c6202cc0af008d015e02b800900b126f601989908b5b02c41d48142830300cc4e34179830200340bc4127824e0922296c5b90a5914de4de85368b0b16b42c249d58a0614362dc850c93a70b0c44e49d18066273e00c89c6939b070c44c49cb805a0b924e4c49307f5270e15589c30261271e0588046938b18bc31384d10c55270e12082d493830afc10649bf802205ea4dec5a70a0d26ee1998366937304441cf894e936f267c2bb49b587b60cc417345238b72148a4d9c24505a926c601682e68e03007400c87008a4b16bc292404b8032012a4d7c13d0a5714ac2db8530935b15fc29cc55f0a71050615f81409357020404449a9804a02d40d58058934f121413949a5804601b22aec5b90ab90dae199836a9347157c28a49a18b4e14da4cfc5b90b0926761d9831e93370edc18f499987620c7a4cbc10300d9265600b8064932704140ad4991802e01224c7c02700a926364a080649317072c10f494192820fea4c4c3a5076621522a6c5950a9924362bf831692132424486839b074a247a486c909121a0e544894909873a0ec41d38908930f016c00e80e100c52616029805104c602e24c1c123024a09224c0c02705c925fe00e806912820fe22d0c5950b4125f6050833e89830acc260497b84b208d24bcc105067125de02385178a2e16dc2804975848208f4099497387760dda4b8c03112df01944b6c50d0b72140c023496b80ca25a618b85c38a2a157c2bf45058b5e14122d8c5b10b85259e28c859d8b7216724b2c0990171258e11e80b88ab70d8c08c80be8aab091416c4553817e251428545518b8a156a2a0c4670aa106760ce823b0aaa150227fc4ff0aa5222e24184bc8b6317142d8477f88ce12b212ac255046915461fe84aa825f15442d9412b8256091409746f9827e14342d6c5b90a6511ae23584ac8b3316b42cc456188ca096c23b45518b7e1542260c4870981150e2b085b50a8512fe44581c70efd09ae240826a83e7120c25f41f183e2090c0f9419382ba064a1ebc09d06560cfa16dc45107cd06460c883d707dd02f62258453067102de05e8241016d0b5e16d823d05ad1bde24f84fd06e60996132846308f506ce11e824303651b2636486f7099a1be24b0c10312bf00ac036495d83b600a4037447d84c211f2346c02b05c91a2e015806e8d13099423e41b5839a01ba0d8c1b1047e06d2343c26508f51a0e34186870d160d14346426784ce11f2342c26708f51a0e1a88689068e1a121a8c34b06a21a0a4adc3d307dd118623084748a97082c28685b90a9516262d385888a7f165429f495983ca255a032c05b00c911e622f847892af017403b495584c606ba2b1c5b70ac5254e21283f88a9f08ec2a785558b8a15524a8c1a900a5253e055813e929b00dc03b494b8a1625262db8516928f02cc12449458b6e14aa4a1c52d0b7214624a0c5a10b2a144a29ec50f0b5e14f20bac16d02ea005249fc25f029602e20c6c18d07dd) (q (ReplayFast.packedGroup 6 0x23ba0f5c427133104960f5812500f92c3e07688929417074c253840c8b2f074c2cb484f81d2282a425c84f0742212a2acc3630ab108c60d38230835706ac027431d87460c72586c1fb00c508c6118817884ef0a5c07b827694bb129c0828972946f12cc32643eb83920faa24bc0d514b911fe445849688330d8c51b424d884a1062097c24d025d0a86150847e896b00ac171425984b212d2329c4b30c5f194431784dd0ca52c2e1658228961303e41bb4b078aee1b92061c4a701852c1608680ca87a70f4c0c645358a4a14d2581c2f513012c0617b8980818703fc1bc40b381ee09b408f80c280a32c0402880b300a52c0601e803b128e169402b4aff83ba01ba57ec0050a66148c0454afb873e0cec1c54951804a254257cc031149929de0678a7683b7076c2054a79921a14242948a78949f033c527434f8bae0d3c31d4af788c611d257ac4230631088e0f1822295e70f6c1704aa5806628aa53dcaa50a1d0d9e1b3858914f525a61d289690a852bc601382f505c52bbe0708a6a95db0f041944ae580622b944ac455786560cf22a8c1bb00d104be2ab812f09fd130604e80b8892f130c26082ad05311206240849684d71544135455788b608ba29ec4ed04c211e2266c10504ad12de22f847488ff133423f84b688cb14f40b4425789460dda0b9c25708de05cc11b425b88ca096c23d45478aae151c0f3425588e20952575c43d094210222cbc4a70811147e2318684849f099c3448056841b147c2cb420b8416093c1064029820e00a2574c0fd00d528e600f8a388dd3019428685770dd12b9e076806895cb2a9428d41d78a92082a014c02903ad2b8e1d6831a83af075c035494f81ca253a570c25904652b7e056813e828b00e44d2814500f92b76521831e93ef16042bc404793ee011a0aac10d0152055256dc031139d26fe26c86ba801300244df4ad987a60fb2024c03106322a5c0244a41863229042bc4983807206b40d2898300f9264e165899295af0cec34d411b8106046c0624941835208a21f5c49307e225021e8c18507a20faa56ac42306352b4e1d980b112dd083e15f820e950725fc01b8a830ad52b461b080d5017d2b3e1d88316959b070c0324a099412162a565c46906712b26250840c958f005c4b74ac5803a14540314129806204a2561c02b05cd2a3e18b81b7151d2a9e4d08a7b8af60c5a52dc96900c525de01889da92df00c455380468dd310ac18c46e78062005c4b746e587660c5a371c3a3062d1b4e52d804e8d9f009c173468382321712340c0ed038a01a21a0c10700d50cfe1a08307067d013602682f88cff27ac4d84607918a072444b460587360c5a04dc1050531025e04d80970029180e018897712ad16be4a289490b5d171e05080148b1b05f42268234896b11c411b429d8c0a180c1a58606833f11fc25a84970b1a171a0c1c29d0402060c0cf435786ae1a0c33f834b0d011a0e1a7834d0dad0d5e367867d06ae1b4a2e0c39b063913fe22d8a7a86ab13fc2e04353806201221a8c9430ab50d26341835106a60d341a486e686a71b941a986e886a30d541a8834f0dc52b061f88558957f15dc55e42ef806e0bba55ec3a5062d29c60118a70871b12cc1c64abb820e07440384941928201a255cc2cb04492ade07c80c493f30d844fc4ab586660e520fdc5c30635067600b80310b7e01d44c880470546024c0fd81830339150e00e80ef00c5067e127819e858b130c25e823d089611da0cfc19f0a860b12559c4fb09f2117c34344b588fe12d2558c3191536255a4eec02d13b92abe07c83749487290c2bb49c787662a9c4e34aad81d2018a550c01715412aae00c8aa987660604553ca97062d2a9628289da93ef27dc2804aa3803a035c04080630a16143c2b1852505db0bb41a2834d01150bf61ca835d05f92a860328a9d8a1a2a742bb8316953f0cd422b4a9d8066142c28785630a0a2a724ecc01913b12a76023834d05d92a6e28f857e95330eb418b43158aea0c5254bc5090afd2a561d6890c8253005c0944a5f87c6297a4eec3e313b92a4e2b38578936f26dc1b64a9186322a3e2e180649483006452045bd863216f42bb454992921522546c3d507a60054179830712f92a2e18383d69513006c4f94223832a088a543c1a702ed2a1601b80748adb159c2b64a838a3e2932535c0b114d52a060f280789493032452480c494ff008c53a4a7d891a0ebc1b64a7b849a11ca0f7c24703dd29e60458005008d29de04089d494eb03f40364a738b1a1252538c1d500dd295e08b839914ad29be1ee83e108ad0bf62c482fc94db282c526851f0b15294600c8031138e14044a48a50868b0d141764a6b80622962534c0fd12bd14be2b3852e836b00ac0da45e586761792052c0a50685254e1f8895288cf119c1f34a678a52162a532c2af04e5278e01c89e294c7009401c895094c30cbc1a04a0b8732282a4f9c18100660cec4f94a45802e29140c049d582220d8c05f412981c227544e341278252049a52fc1cf02f129761b0810f017e14ae295813e94b700440be4a59822e0e7c52bca4d027e29564d0851c94a702dc2e44a51821e01d2527c0810115293608b807481a300dc08780d1149701d44a5806294930ac44d34a4781622792522c503148714344c34a418a0a271a51fc1db005201aa51ec1d500e128ee292852e9473) (ReplayFast.packedGroup 6 0x3ac05a4149838e28520a2c84d029222bc0a28161042a085a119c0830e610856119801b0066273c10a85031576148c4af868b01fa075441b89ab11e108ce50b887c82c3020c45787310846058210bc68b0106075439942158066273c28285791532084e50b88b88423074434541e9875a0c520b0c033148105260da8145829205140418a0b03d21c0c01989cf0a0a15e454c8af502c21e6c3d587af093e073c1f1843d081907a6505876e834b0ba44ee4145810605140d288410e3e29143ba41a58106069438a84650df9069604180b710861da40558019076606044f985050ef215e454c81610eee06943be4145828a05240d6c193109906ae4ed8a9715e906961dc85d68327006c5544149909205240a2418387720dcc27c83350972115a0a2c183028a119404187168307020c37f417386e210120b0c3b7084e0c7a0a8c33b154a12cc2b48593071105265228782828b020c395412d85ba0d742b68aa4824f074407d8070824b03c405ac49306d9020e09181270106278c1858039016a04940d480250622251c0c981e902ba2b641f6848d0b19049e04181b50f0e020c53182f5024e05144234127824e020c4f181a9025a05140a4830f10b50526054885f1426297c19d839b066228341ac81ab0b06218c2bd81ea828b1194093412d909a2844093c305115d020e04181238622231a065c0ef13ce02664768510810700e404c81250106008c4c18145009d020e18284ab10da049c01c8099024a0c3c0138083115e032c03e81e9128e013c1088215042e05440ac80cd02461e1c46282cd081205cc25083c682470084408878700d2142c28685630aee22f416e855906760bac20885c0819700e4092808305d20c3c09a83110086043409180a5143e169450e894704e6051c0a481e9043e06dc065892b0f4620cc200855306ee0d8448c40cb8196131c1d084b30886130c13386f30d8e100426e86f4824f02640138083024e20243bd887501ae108c56241278132009c041830b061e049c5aa8b0711fa20940e3801f0846170406b85c2824f0b7404c8027061e0fc40418787117a20440e3801f0ab1032e1cd833b0d7e1abc0c186b0810700e4092830f0622047403e81e9128e28740278083042a085c065409990da0c142558a4314e22314426830f14861a2c0e882e9004600e4109807d0132013c0d681a5043608cc09380a50d66108c487889101a620a204cc95f0046259404c823f047a04b453f80c1002a058422a844d07aa0ce4173421383a20ba401180390422084c027856715c21acc211890f112208b419d861a8d6722f444b833b045a1aca521c30514852d5618587929487290c3c34b07861623d2521c8af14171194426484388ca210a255c30b1145114e22984aa828b251c0f481448b230084071822d0111159e04e834284e700e4092894703d209ca0b4c22d02d1119652186e4871703b4116846500d1034e1cf833b02220e2c1b180d30b1e16442968567160e02fa4c1c0231306084403748ed8b122ad2242c0ef11d90b36505886c84e700e403e8147044d06ae0e982cc819706ac08e8159078e09cc065844b090a166434384f484e7032c06280f704e50b3621e82cc967b129c59e4b5389462cf258cc0ff163107ee0fd806496a3097c05c4b4f92ea05425a4cb4901750a360bc8a27051909260d381a104912b4608f826d134d169e08785a715a1282e0e2889682e7041416581d3094e0a6c505817316152c1e0028a2a827708fc09d48ed81da23b209dc23d03ed04de09b813b008d16fe253840a871b0d4c11185be85630d8c08c838c8193032406282b1026111e62868b06859b0b341144415929a1054177447781c201a2231c47908ee118c1bc49718a0a291a09cc0650a1a15dc285894912e2171409c8316969b072c07f8b4b944e0312110c2cd044128465218af4933710b44cd49c58962271426984d90c8913165088ab30d0e112c262498b85a611041124231839608c2246c2cb13150bee24682fa931b072c110497b88de25ea179c03f05e5123e1e08376808f00c4023419d8aea15e44a4850503390a3614680c8884310841f8848e8f9707243e5448f891e263217dc42105f52d061658b408b87170c0344b4982b602640ab4b4788822d121fdc3f108460fea5a2c3c50651146e28d856712fd2d0e07c815a9683072c11443eb81e60faa59fc23f01752cf607f8376942b108c548455981ae156450a4b3b873e2c824d3c0f9018d0a9e153828b134d245e212891696730b0c0a1454b8a962b321bdc10506f52cde0dd886e96672ccc4ef4b35815e036c0454b338016047407a80c496632a4c51544e989d207ca0d5c11d156d02d601280b5035526ae06980ab045a26aa2c2c4930b09275629689d4935f04444d78a76965f0afc58ac0ad16292cb615684c28caf038c32b4b2b82be0f62594c0d302850bee1f883fa8383070424980eb05f507be12281ee964f020c00a488d87e22232592c10703bd2c8e123823f01712c8619d838a938307044e04b1f8846239258ec42b126d2c6e0098176939307044e44585828616141b6408f800e023a58cc0990106031202fc05f06c22b8c5608574962f03ec0ef4b1581c6050a1c5c11106c60e2a589c0fd018d156602f8558944f002c5134b1185960a6a4ccc11d018d037e06f80dd01e620c206fc82101be))) (q (q (ReplayFast.packedGroup 6 0x1f1418789a510d60334199836681230ea401b86e50b4615dc2ba85790afe044c4cf85231292158c2c08539015a0394199836d129a0bbc1ad8143030e094414f808d8122000c046454785ba0d742b7449596021df417144738546151a117c283045d117606280d68543116412884730b620a82120c24113650d562188ac4845f11741178355092901ae07d806a85ab097416a81710bed1da63b488d70eea24523b4c76f0ed2238a3e7c88303ca1f3a1c5c0210715095e08282568e3f074c57544cd87721332274c0db0e3d108600e842085c70bdc17142ad855a13a203bc01700ed017e211805e871707141c5471583aa1c52233c4670d15052600f814888430724210424b819e26ba0f9c2b903e508be125822e882b25242b18414901315e42828ada8fc3001c0b34101820201b2297ca310a5e25fa2aac2410aa9114e22784528f5f0d8406d8716828300dc08b807514aa05022a5c89d037e223a0ebc4250386075c0f280010a9511d623a898686b30d644fb831684130aec20f8209040900ee01d8b268f4312d43bec44d13690b5612e821905a9145628a80668a4316342908a4e8d030f8c20343d3803e1a0215ac3d3056a1e221e9c2b507a50b8e01382e28ddb076420646eb83b216fa360c6eb0dda137436042578786095a3bdc42f03862a423b9c46115ee0b9a351c0650a1a15dc30244a3894e128c222415582aa01d221bc4370811035e06b88108263090411e81308d07066400d86a285570aac09845a380ea2a6c54c4367872e0d741b344e786622bca1b1c1c312a6166c2d18949134625640008acc817f1a0c08c8363010202fc28c44d989ce1aa426c86a489cf134c27386a68d4700c41a9851712b10e961d2896a8d43025c05c45c781da0baa2a7c9d9063106ae01881aa88d7071c4ca429f853e153c117c45d050608ba0c4c0270312263a149c29308d5029e05385c6867f0cac19f41db947e0f8c509837103b51a563458b2512bd05461ce81508b9f02ac11685ce8d2700c44b6460b83ca182a0ebc1e503ad17f601b85fc8c4b02bc30146218c4209ec312463f8202257a2fbc243035d17c60e388c4834700940d14521929214821e9c3d3037a1dca0cfc4c9033d0ad615a83d28347068c349407d81b6035c3d04039807201f20c5c37d0ace062a1c3c39b13110e1607687e087030e1c1c285f7070217c21d0c89d112a0e84448438587060e1431f469382ba05ea1c3c6470c760e1c2f9469185e60c240c843918722062c44a45838846248a0c5c18b0b061a841c386a68b070e141c186a283171a4c34883810d2906260c5818880a70c1c0294399822e0e641ae85828d8f045c1cc8af90a3a26844a746b3822e296457e86f28cff188c44a45b395461b1a2c7c117008d11d64a58a4c88bf11d4230845f080914de08b8a8089ff2a142af8383062d06260c4801488c727ac33f845708e205fa22dc3ad136e2a62130c26108c5112e22d84ff14e616ca088c39f06c6044459086b30b1e00144ea42db88960b6a1c7c38f0149125e5598226827f045c087883281ab035424b810f000604fc29b8a468ef328b455a471f81020d8400c871e897f039426b4483803225c42c343d7822e1bca045c08101b2022a15bc2b709050f4e25f886480a700fc17a802713f6014c1eb83d305e51b8e3718a9b1499164e0138592863b293454d831c80ab009c17a803f00a91dde0cc886c8a57044429546f589a61bd210ac27f0429091e0dd82468eeb10bc48b476f885e2c723b4c42f163d02860508a608e3f0ccc38b8a6716691c5e1d289ba8e2b009c0e6859281eb03d44af46fb819a135a366c019074a02bc4b741e983d216d2365c017153a27822dbc5b707211afe019839b0d7d14ae53b83a3019e02ac29546c985ba2b02301c319152e279226bc019074a02bc301445588aa0f9a233c32907fe1a32226c455089a0ce21fec03712d9097e1fe846682a7054c12f8156856b070c59b40118016003c029400d8022003402942a985520ad40ac44cb8c5e132c36486fb0d95132e26784d709961b3237dc4e509a61bea365c4cf09921b2a37dc4dd0df51bd626484d10d89075e0eb89568de70e7c56f456b81ca295a2a1c11913f2250c54240998a8603bc04c450980662a942b5850913b5162e42780e914da162c00089a31559164e58182f5007e2a342c946c781ae0baa35fcb31062d1ace5158a0515f51ac618f85790a0a25da357c0fd1479188e1cd8317152625fa30fc49f1469186e561807108060de230cc1dd0681180e1998a7883d310ac4a481e88bfb25244ac45fb8a3215942bb84150631170e1f884251391169e05b85ca8b4b048455b41c1875a10bc5718577133e16740e04593960626d4578425f84be02ea2c6c10f1509160e19d8a070abd15b61f18b00848f071443f40c1848e2cfa04fc09f018227f21d7c42b12b22a6c18f432f875e2ce2043c32f0142021a102c5fd0bf608142fc40bf8a5a02fa1bdc4a706f515a6116861e8ab3006405786028aa703d44d24549874a2432255c1d315710eae1d5836c8903008c57f44798c32188c13f862c882315244e04139802e04e20b4c02102d10fb61f685751531100623c806687db25244a285a687130be42e943158156172a175c01d14b509ce00c8ad2842f276418b421588ba12020b0c3b30c4d01ae0ee806a816b) (ReplayFast.packedGroup 6 0x52409142c1845a03b4046428581ae2c32135c081032509a63fd8923061e0e5c496421592d22372003c889025e21b40dd801f0dd204bc4368a390a1a15dc0dd801f000e08544918a910d462b3c4b5876f125a24ec1c983b3093e21341bb830f01f21fec41c80370b6508560dd801f0749001e1888006841f25a446d4007800e07043ee40078622001c0e0886d003e06ec351830d0fe5001e0e0800706221d820f7c0170ef5070631181c083bb10bc0e185bc837325a4097c0070f0d02462538436800f02445348006814316941dd8121018e02842db40fb8032163a048c06105d204bc07a8007812203ec0da813500c20ba40034091812222220a2c961109903ee0f7884c81230854217831903de06e407d857f0a720ba44268061012200a40a2881e81f7085421781ef109a0c642bf85390aee14b41f981f9037229dc0ee8029041e22540678313015a0ecc0a180fb07720c342238642841f2134217820e842b09a410a895d106d09a60f7884d037208544ae8029113202b41d98aa70b0d085617481ef00c2001a107c0ad076626744d6858683df25840dc41e9842a09ac2dd41bd894211220dcc1bd116d048e09187d481e303c426b416b804203c40dc822d0fc206e4116816a83bf11bc56141bd90220f7455f41ad8fd6020c3a64193806e0d420b3c30d0ea105863418730828b0ecc597412f81221e1c42688b7028a058c199812e828b2574462412f87660c5c2bb899f016a15e42c080e5015a29f41d6812f06b50246003878680bf0edc1d187a8800f017c4268091061a001c0a28a830dca064c2bb85750a4625242c68a85021a058453f880e82c31c3407e8529018a07a444a414595061b942ba8579129214142c6880701fa2b6c4d28720800f001c1f9830d109a0ecc18b85750ae205140d687f3167629fc3db4145909a21b40c9830d07660c4c3a882f9067612d419880ad06b1001e186884d028a21b4541892b109a2a0c1d9802b0626186444a81610ea229c446f81b9004202b4597822d0a6614c44d085230a7625242bd8591129a0c7c003820302cd0586021801b01620be4023813f016e03f432b4145861a2134436814512561fe454481ad0ead0516015830d109a186418887f30fc60cec06987b701fa186c19b855701c608b411c869a8123017c4268091028a21b40c986e50aea25242c6816114fe20420b0c02b14ea1c2a0a2c161109a21b40a283b315aa15dc2bf859d0a4614e42d880ad004206f44a98b2f07b62b0c1988a4f14fe2694083881e828b21340b0886d03260c4c0ef8725028a1c220efc3b315aa15dc2ce81bd12a60f6c5618331015a0d6419d870703ab0c3c3974161909a07540ef819303de058453f881282c3058437241ef8dca15dc2ba8523129216345428713021a03f429480c50e8207a603f80ad0b21077e372802b0aea25242c68a751015075642683f303aa064c39a81ad0ff507761f981f90d29075642687c707660c5c2bc850513a21c8c0d6c0830d290246462805f0122213418981ad03aa077453886af10da0be438784b5004202b4198852083bb00dc1d983af11110756426886d0036291c54b854e835b21340d681d514e21d620eac86d0056186447288f3076606e415f80ad045a038c58a85330a62148c2ae89490b220a142c68a8500fe09a45828838835b010c0b2c84d062602dc058838882c32a6c2c64091812221b40d687f906260584041844a82c31a2c0ef8107134a1cca048c84d10da024424f868b03aa07740d683b302c21f5453f830f134a07a40b2840507c208e4107833b03de10ac43f80d3103107be321863d071e0d0c0f78038841f225446f842b0ad105961d981dd03aa06dc20f83ff063e2b0c2be83370aae0dbc2a682390c3a18ec32081650676225410788de83d324b441c80d311e505860ea81b706261d6417c873b005610ac25c4091909a0c4c34581d503ba0b5c3ea830f079a024207dc4f3111e0b0443f40918122223c43f83b70582189a048c4f302c1017e1978787109a15bc45b88c500be024407d81e91112049c4af85a3112d07a601b81e9085e0c741f6c8c703830c3445e40fb909a0fb4408405f918a213445b856f10da017c07d81c10fba049c4af87e30b4703342d141c18106269458b8a0e81f7070444b80fb134916c63ea80831111017e16e87d51022017c09145a3845a0eb20b4c00702d114a607d895e875b0eb419980ad121a14a404644118b6a07942084587857e2ca2225c1450eb90cbe197844b14e21e1a225c32f142e112c426454f8766060418f845b882a1402197c32f116d112e22581930dfd112e55586fc865f2134436832f11110d7e11683330a9d0cbe54c857f0a7215e42c085770a46267c1d683f301ca0ccc0568717011a116c1ad832f06be08b4225456f909a21b40c987308a9f02b404644f3857e274a0afc0270352073c50983e3066a102c24d815e89730b9430083ff0c690d461a88a2288e7078c20f8ab087bb267c3d743ab8b0e1494046436783a20d02168c0ed13c1066e1f1840c832f00cc2a740938062006c024860306322ac40cb819b0aea252403a809308e50a7e4cf83aa82bf05ec0bc815f08e2115a0c1c393087a127c1ee83e106e60cd45378183073622f20c1c18305a212e423d84f2811f1494047425193ea2602089c6bb0d6e0d2c35a40918122)) (q (ReplayFast.packedGroup 6 0x29c1a1404f8ef225fa026c1bb10cd00e6291853b02d500ce00388ae80131cac3bb88d6800f03cc00380090066013c57a81c1118d0026091812f01e6001c0f78888800f013406f80f3025e002401989e1002e013c18b8137109a03344ca8073000e01dc30380d715a2046c124803880ef037c079812f001200cc0278995063201dc471404d8372037c45c4009801203cc09780df148a2134090811d009a03b444c8257126e109c49c411d83722482004c009000e069408e4121832e03ca08ec3110ff1013602680f28143133405040f380121cc206fc009065d01de10381ff137a145c4a64033825e00cc00381630a16143c28689490a0a15dc4a689910632080c03b404f825e2654003816303390136365812e8013013c097800901da225a004c007009a06a40e58009006e037c02780e1025d037e4268b0b08e602460d4848c8013001c02681cb009e06a400483f3008604bc18980ef01c206b44268257161603cc221404f8122013c00483f3025e181c00e8623142a0fb2027c091006e037c003804f0099037e42680df00120fcc09786070801037e4268091000e01340e5803703520024097801d130e292c068850b0a1a043440889490aee0d444a6899b116e078c4648ae3083e0882048c0910099013e0d481cb161611cc246404d911200240ee812e807304bc00387f901ae03b407086231132213408e892a80132314003831305d200e40af80390012103c097800706260f8c026804f01da038406b887f109a08cc2248358809f001c1f1812f158a107c2138a1b111d0136097801d000e0f8c004840f06261ba40db8a28807300e409780ef116d00e60048043025e00e400e8ac500c6142c20a8969035900e6004812f158a10ac1074009809e04bc01c80830012001c0d4804d01be1ffc31180ed01c2035c4988899109a0476090835081bf001c09780390012013c0d480df109a03b444c8b4101e7106c24640df825e0384027404d809e00e4004812f009a03bc493404d825e00e4004804f01c221340038485035212340f181cb1616107c18c857512922534026404f8072020c004804f0ffe00dc097801d00c6142c287850d0ac614942bb8abd124e188c37285b305d60bb4498884d030e20f2027c0390012020c09787d7003a018c286830d061e22fa004c0df000e06a40e783e30012068c5138025025e03844268a2f009e251c05980d681bf001c0e781a9025e0a4c4268a2f051a2c2a01cc0391189013607783110fd900e601c88c7000e0f8c097804d01be0d14079887f111e03b409783b105d503ce00383e3068a04bc07980ed061a19fa079c12f023a06fc079411d825e0d5444e40df809a037a079c5150862232206fc007142602f406f812f01de2c3a06fc00714260f8c09781e708d212b421a830d0d0206dc033850d061e22f2026c00707c600940ec86eb0d02280c20f83190aea2524542810d000e284c0978339065a0134066845c809b2b14097403981be001c097803907c601341a780ed11e5037e003812f00720f8c026834f11ca0f8c1c18515083e10c450d893a809b04bc00383450dd60c44026888f10fe0ec42e3404d825e013407687e2809b013409782ef0fc50136218835a807304bc01c8215025e0c444b487da8073001c097804d037a0e0c14f884d04d2033406f80390fde03cc3f240399426047401c8999017a2992134c067134609a4486429f853e03a407388ee853f019c4d18a95124506f6026800707c60c4c0ec81bd080d0a4e232812e851b107c562404d809a0c44146812f12d20e12146c00707c601340978311051a1224509833105261a040db8067134615243f54293825e107c21a83190a2a15dc1b4829f0a950a3609784050816107c0db85bc83cf1014205841f036e1452026c12f000e28940ec83e303ce284c0128a0306260ba419c832b051a0c341e3890900990a361f181d9081612740f3831302f20a4c186828d1212035c1754383837e226a1b4c1bf11250d6e18887fc837b06f42054359894e1bb21a8c02d039603fc5a680c5018e0f7c009808504de118a1a7c4a703b20f8c2054345886a286a173c5a9005a0b9c5958a9e82bf057c4ee432f800e069618981a4809b0134344834f0c890c7652e80a181f20282187c5190aca15dc27f42ef837e1452151c49f081108ce1e18b3c83cf10d4564418780fe1692003c007025d060e0798868800f21b40038969116d048e09188bd061e1f52091c0910d7e1cc2048c1f90b61001e505801f0246060c0e280070c46061a003c1b7000e024435f8187917a297416640918122061c0f3409181220c443f141e784661f8c52e87f2830f0e6c18b85770a1a018c06687310c3e0df404180270ff61f8c3fe87730596129c23f86528307048c1f9801f000e07e4032896b1522142c28689490ac6060c2fd82ef129a2a140c382a3076210cc2d5854503cd060e00f8a91083e25ac09180071542060a0eac7fd084e1fea0c1c39b0762060c04181d483071ff40b3c1831435048e2f88007154217c400f806512d62a4428589490ac6048c542855f082a0e0c18e81670eb10c7600f896b00ca142c4a48a850ac6157c1c182ef07d204344a681e31522105401b850f0a4a107c1c9831d061a1074495842d125e0da44f489ec863b24dc2168345069a24ec12b82c111e5048e39880830ff2) (ReplayFast.packedGroup 6 0x15e4282857d0b2a052404282cb0f8a02bc0258257032a108c1f883f30626110c4c681e304a61ff2042c0170f96285202cc06500b206ac460405980b201d620f80170c0a0e6c03a40658ec200c403284230f4e0e6c10b406580ca00c44ec85c080cb06ac3d3405f8b061f443c28059802e1892024c04900b2019420f85970f56005c20f87f9061e25ac0db805e80cb107c032808480bf017c18b40858f3a005c48d87ed054a181403ac96b036e017a032c1d3083e01d4032831680eb074c1898393070e242416584a109fa13e412d815e80cb1fac3cd841f00bd016602488b70f0e0164032407194f60b32032c017061e181c4b5405f8af214142ba8949002e0e3202cc41f0406017c0ea8031083e077400b886d07a60714285850d12d625242bb8393027201d4086884d00e2019407c89a7054e0162038cb0900cb251406e81eb00c9017e00b8167151e0a8a02cc50f0a0a142c4a4803102aa2792024c0590092017c19f81ef067e005c057896f08ca1f02024c05f117201c400b831304462b4412b84c308860c7c00b8a91036e01243ff87f5146e2002038c2f903dd017e04283130156039c06689d700e21c7c02f40e7894e1c7c1e683768157129c0e982cb020a026c055801706ee0e4c58680d70187030c137833514de16fa055c105094e01c41c98376810b1e140e98313063215dc2ba850d12922784066808507920e1c0c2843d08fe191c07380b70bae02ac25980e110ad039e48f885915f21fc2042c1d306260b2c07380f112120212073c59908fe128414c4085859603c41974059810a1e2400b83190af2141402c87d6810b1e1c04281230626060c0b383a1063215dc28680e71095048e1898123050a059c1d083190aee14341684167887a059a091c0f90246060e18d85770a1a26540db81fb144a0f8c20582f1040d02163c3822306260cac484843d002e0c645488577036e14344f080cd0306284c1f1819b03460214565412387262abc5848335093629240098a6f02460cd419b845705e20f6219fc39b07662172142c0170509088e18c85770a1a0b32024c31b0aea252400b803112ae088c024432f86260f1c3f5803102aa2b1a166c0d713c107ee00b82cd03f50cae00b8b0d063625ac0668575036e25240c1838507c6005c018804900ea06540868b4a8307060c475431f873618943fa430f873624aa17cc39b0f490a961cd891a83df1ac43b14071863e15e428289770ec10016038872500e20a940f78005000e0be4274881685f32ccc1874005800e25a43c54003800600144e342a5861607ba14dc97d018907be152807180e21cc20cbc3f506d903c60e984a1087a07bc14d40db816e02b42e4407185f20c2c0cb80db03a201c206dc1970d9a036c25f80f10f79036e07a80da832f25a40cb42f986ca0c4c19781b5142e0be4195432f92d21e1a195c7a10d190c3e25f884c85df06d43c342ed862605aa0eec313113a077444a40db89d21ed205ac0e5075602d2038c6fb00e102fe06d80be85d7109420842e985ea0bcc19f8af085cb259c2e141bf837e2732170c22d01da0222032c839146224b201ac1c3006a019203cc2c500f100d628980350a1500ce11d803285ab001c44f42c984ce158434484610da50ac619882b0858b07943d64015804e0bd45788b0307c2005419c42b3803e1542158c3db011d0a9636687c8806b15342ca894900690a86079851c853f02b42d34297815a172a149c0cd00d904ce0998158851b02bc056871a84fb001c4514277800e1e0200ac03f065a0cac348801484d303bc55a404180820052124c027096a1134128411f889e115207bc11f04da03da11dcaf116060c240294233806e11d2105c36f12bd04c60988964811f03b404741d7800e22820c2c3c9070e190a01ac1c3084a0fc40f2836303ae256412685b51502082c20b818507a200d4152823a841b2c0c0298af083bb083425981dc837b131c3778b2d111606f20eec427098e05ac0ee888b0c9907760b58427098e08cc3268b2d03b908ce162864c837b0b140de420d82d6231a073c0e713c104660f8860e80f70464158820d00f5082611f823d03ee089a07bc0f7018d081635c86dd09a61b7a101c1cf0d0106960d284e309aa1aa2100c2050402082410142018c520804307422186e6053c1bc419b839e066a0f6c22103da1924268864c8443191c32284cf0c85060e0e28182842b086416a420f89a60a820c4c03d031105360a680568407080c3044133814604ca103c49b05cd07fe31c81ff0dea26fa0ffc6db0db2132436b405f80be1db41ce877083bb07740ff84e109ca193a0ffc62b09b618b203ec07d01ae1d9a0f7c25b09e9057e16582970566121c0af41ed89c61354328415f8596057a0f3c00b16350776325864909ba18a20e0c24116a106f636081bd0de2139436241bd89c2137c26d86c2837308042ef41ad835a22744e2862e835b11e4310827d0506185a0d2c6a5099e1a9a0d1ca49081902ae0558854833b02bc37341978d9a1d820c3c1bb019505ae18480338066228a06ec83b02d6037444e416b907616bc497416383da12ec164849682bf09dc588413792ea0562097c23908e20f84367408f845a0f4c1c5808f0a1d048e17282e100160dc4524412186862b5a08ec23908e212941bc40f393421bca06fc2d70bdd029e00e8ae680ef)))) (q (q (ReplayFast.packedGroup 6 0xbfc00280310096240c2848301125500163ab873f0e86001401b850b0ac60c045158750801f007c170400986ca0154004886d109a103c01983c105ee0ca401d8105001d00ee01982e304760c042ab82f707820ca45808027048e01940198b0107b60784123840f00762222032c3ff08761dcc14e403b86c6024a007c4a3091d0026004808900ca009c07f808f02860bdc580830104a20f5401d8985001e0322047c0f7025e0632044c00910da0d9402a808f109a029c20780f902360834044821302ce03b4116831d02420652047c01f011e050c4288b0105620b8a047c593014e017407c811b0112084c0f7816708420014076822d030a142c1e180a10d921a740ca834306fe1a6a004c86d06ca0154004808f00cb129c0e98065028610fc204408f811e200c0a1885f0602071c20c885a811f0414165859301ae06341e082f705c60c04097899302ae2d1c2ab82670572044c26c88c8801321b41b280550012050c58082e307b60cc400f808f10a10026004818c8107127c16980830dee286c27e822708da01d2004c2ff0782007c20782f716020b8c1808089168e093c19483310aae0dc41ab843f0152052c16d84bd03fe227441d8009125d04be01382f700a102261e082f716020ca45a3848f0a82114412f404580aa000c3c3403f803600c40cc80448053045c0d5400380061f54010c021046e0bfc01f8ae500521cfc3a181db05d61d5a01fc1b511a22a0c0444021826a103c0da803f004207940978a7f060204fc09581f10bd104be014821302ce076c17581ee804306d444440038faa07cc010812f0362103c00181f1042e17e2097c2ff10da04bc0b0886c825f1cec4688a8901130c0446f40218d2a04e401586950c32084c436840f0336079415f812f015a0084071822d0112073407e81f10d2d02260878081011108fe08781a283e7285c0f94239815a08b433041f383e62aec09a80b700fe21b444b85cf0e6108de0158a75029229440e641f3881e06340b2c02300de29d41b389a506020bdc1718b01014e07cc1b882db065209d4220821d08c20592111c3bf16a5029633e80a50ccd082e09a8213057e038c2f08609048224fa03dc03700f507ce10584b481b3146c2da408b8782123c0f982ad02ad002604080d9011628ec2ad400380060022026c0030099085e00187ce8427000c448420780061e62101c0030f2d07ee001874883df000c45841eb800623620efc00312250776001891083af000c3a541d58006242a0e6c00310190726001882a8367000c41641ad800620120d5c003104d068e00188228337000c4414195800622b20c6c003115d061600188b48307000c4594175800623da0b3c00311e9057e0018866810b000c43b4055916e0154042815e82cb12f40d6415f85fe057c42987190a120c0442d415f8ed6269417f82e306de0552042c96101090556171830105ee155c3198631069a0d2c2e9851f0c6d021602a80850e060bfc3c9850902a9021602a82ff0109055618087a2810b1e4c171830105ee155c51087a280ab05140aa8142807f00fc0118b0305ea01541ef817102ea063404282f282ab2584078414980061caa0a2c0031155050e00188488273269417182f706de119a092c2f70491048e0d984c481e3000c3c140e781d60d7a044c13d0a6a022206ec3330249030e07e8376816b164c451400384fa0c2400140ab81c20f5a04ec333045a02b405a4083893e0f0c1b9405595e22c0c02a83df013901960e984a70596026c061808300ca0cdc06e40a7946608e419b86ce813b0bd401380ab014e130404e823f07de0ba2053c2f3014e256a06ec2cb020a2c444b98259169e08da055ca8b0d21000e13e820d0005029e11f86a080a70bd434680530969000e13e80030e61024e0fc81f10bfe0794465400380060c2c189816b01260c2c3ea40938ab2021e3ea81e5118d0216574808680bf04140e984a71622264c12c837a809307dc12280bb0551001e15481f68007000c44440058392029a001c731000a0124001805f010a001c18887cc810b024c16a405f8092001445b805f0616024c0da87c480bf258418587d50036017a001c049000a000c16a896102c901fe11c833703bd000e1858049000a01fc16a8003000e1f9c00380850d5e2292042c961109a001c528882480072584426800700560d9c04987e90fbe0ecc05880030dca15dc2bf801901c6167429185390109024e4b08273109901fe024800500fd021604480ab028501fe04282130faa05140da802b00fe1abc0588019008e043c408407f815e00644f285030a46011c08683671132024c07e80c500fe16444374093808e043c41b408580560c1c04280dd0126039c0e68ae904e61ee429587f681cf03c43fd40938056039c0e689ff15d203340498af50afe14e43f989b90f6d03c60188ad30dc6006c43d40e786ce2bd42bc850515b62bd42bb85230162000c43685910fc5037601589970f7e06ac43040ab85060a041fd409390122bd2042c5830d16073404287ef012621e2042c1ab0fd50126176804880eb04ec23d404984fa0c2c0244065894e04141bc404984fa0c1c024405f95a6213202cc0af0ba5012e53d846a8093012400387cd03ae0e6c13b80750d610126002804900ca017c02c87d30096021423287c2810b012c211839b15ba1eea025c7d915ea) (q (ReplayFast.packedGroup 6 0xd61d4848301b900ce2ed85d3064e175a012c2ef004a00cc01a86ff142e1a2c0e880050e321c741d48757013a1cfa01ac365000a2c0417182f7002e11b422683e70602023c4368a33000a0d9408580730096039434c822d0f1d00ce0128149006629c40784033800a03c410882130286057c1d4809d03dd00960398787008a0514396801794e20492002c13500e600d4002400794120e52002c13500e6005c002895d000d0016207804700e604d400281f1004a010c0208083005606c44ef8033110e02fc40c403383ca00ea012c017006625740124033809201540398033026a0014020802b05fe277c38585430e5101560398033026a001400b8553081e0bfc50789a500820d940418b0105c60bdc1ff8403017a119c044845f097a053c26588150a8622a2024c0830e5e01cc00b8135000a00cc041804106ca103c50789a516020b8c17b83ff080602f4233808908be053c25e84cb118500ce019804715ca066a023c13500e6011c0da8006808f005c09a8073142e0012020c073026a015401ac061000d005e01a8135004a018402a818d0082020c01589df002e0bfc02c892b15ca01244694017804a06340da80350056277c039813500c201540208083081e0bfc00b8059114a2334023892a80b31d1438885430ea500d60c6802512be033401589df0c7e04d4030805507e20104041805d05fe016401a805b112a237c17289f0806b00d439d4059881e06340128073026a018402a82ff0d1606dc01589df0c7e0fc4020808300ba06d4398801700b2016e09688a280b3225449783a705f6167c2c480dc802f0f1416984410246089c00b8243031e030409940498a86206a020c8c5026a00940308055031a283c4d280230202040c02083f1036e03340c68083081e2c0417182f7092a0f6c1f28171066202f44d4814d08f612bc02b83290296107c22283f909ee166c2cf84b10ae61624126839511bd01060da812480771ddc2fc40358e7e170c249859f0b120dac1b0870e805b046c0a94025826a01cc0034013804a0b22003c04b0f0e0634003830105fe00b42b68013006a03645728742806b2b943a8402d881e0bfc0f8802d0022004a016c2f70c162222008c2ff15ca004406c875080271cec468850911bd004600e8034800f06343c3804b000e073c21f8680800f001c18082ff00221a4c0094011805a0d9420782f716020b8c0d4856d002200344a88b4700ae0f942308331017a025405484bd0952014401d8177128208ac5068325016607fc03e892f07560e5201dcb47036e072c01d803d864a132c464403b968e0ca40ff841f113a007406583eb1265004e03d8742800f00f41808007116e0f8c1f2840f05fe00b41e08013007601043b980a106ea01dc0828349012225ec543404185a6110403a898b02e2089a01dc0130782103c17f83e3005a0b7c2ab8b4715ee01640608091002e0b3c0d3848d043e06dc04d401387820f8c20782ff002605b40b7815d002e123410f803b131611f41ba814b06920cf422982208077103c1ed82df0aae2d1c57b8059165a052c0a380c501ae0e440c5860700b624aa00bc13b0091001e207803d000e22dc4d882ff005a0f042d483350192024c00b803b034e068410c809102b2056c051809f008100ee0be823504aa082200bc21b043a05f45068b430175001e01e8007002e073c21f8406802f26c457b815d081e0bfc2ab88b7078216a419a80c901ee00ec08981a7009208945968097015e005c0f6810d0702230a089c17904aa08a201dc1b7033a00ea07bc32313950326165823112f22d244c940bb941a08d412a8136814306dc0e5809b833a025e39b873308421c9a003c9b1081e0f1422088b705a606440ae85a905ce126427e82650d0a001c113409382f628640bf405986ae0f0402c874c8123025c05d403d83520bdc02b80a9005a254401e82e30662103c58083db001a00442b6809303960b2c0488b0b02ee07dc20f822b055e02cc06b808d0a4e168446283f107ee122404d88b6812723145a3809280b70fc45a3842101da016c20f8aed1249024e4648421112d023e17b843f06521c7c1e54005800a1daa025c84d000b00140c680830f0e012c17f808f013222da047c86d1472142c2fe88fc8097012c444408988762d12041c3010319012e3c3818d000a012a03ac07509f60adc27e407b806e01743ab875107e2151a025c04b00f60c0417f808307fa1cc2041c09911f901ee025849505fe0c0417b82e3004e10fc5a3824f017a155c02882c7081e12f445e807b115212cc10286e109ca1af203dc05d006e0cec2a386d108261b52032c0ef009d012e17f8301009623e4284891880971cb4207849505fe0c0417b8b0105c6009c21f8b47049e0ca41f080bd07260ce402884bd065a0b1c48c892509961dfc25580b311f2078c03d882e808f0d740a840338066052201ac739006a1d1200bc017008d00260e283d30a26143c29f85250582139c004400f94f60f4a004c169001d0016004800510da1cc4057803f11110016002800910da0d9402a818d109a10fc20783c106020bfc02f808308be00ec01889db0a0614341e988950a12239a01dc3c1081e1d443a1873f0eb614bc259839d01da1c3c0de80f901160692002c00910da0d9402a818d109a00141e082cb020a055c08689930152007c0238730800b) (ReplayFast.packedGroup 6 0x2dc0fc807303e2021c33c4025808e010c15d803b0066000c056804d107a092c012404d800600cc0238055015a010c15d801700c216e428889a1027a043c0344047808600ec019801703f2000c07f82230aaa09845a88301015a155407f836504f201cc59682ab018e0314136828905160a1c16c825d03ce0ad4339865f0cea19dc22c8115033d010e01d8033002e000c02187b1003a011c41e80d105fe2412023c7b101c2088c02382c31279010e026805b06ca00ec180804280d3000c4094043800600cc02a80ad002e0af416180730256016413c81f900e6172c2ee80430bd207f42f38291051e0a542f585ed03d217d202dc04d007600cc00b8003015a0c0402d4061800601540568765021e04f4298894900f1016e02a8059027a14cc298850d0b721d942d787a680b3043c08b883480ab03840678764809b00ec0198017000601cc056804d0586088c3d980e101fe07e42e48b19008602e42f08263037101360198017015a011c07081f900e6174402182c50c11011e07f85e2804303ac1d480ad0666008201dc00500670c0c1868309032a2a0c0b34021857e161200bc017004200ec023800303d600cc001804b0e7a00640f589f305fe2352025c00303d6269453f80cd103a0bfc46a830102222382023c3030042066a01dc03b00430084023804980060c040c14047808e008400b800300e601240da8abb016e29a4095800300fe257c066804b14d60c5408788348097000c3aa87230e82045c11c4049836a05940c1404780420046008802300060c04103404195061e52011c0030f4e045c03980ad004603ec38240238f4e081c17182f705fe155c3ca833b014a04c43564021802e010418180491576084c011806f14fe26940da80730e2a029c186812b004202b402385670096084c0b380d30329012e0d581ad034608b419d86aa808f2aec109804b0cc2015456182db023e09d419e8663009a011c13d84ed0cc9015621c836f06e2058c138804d8cc219c413f866280930c0c024804080970f34336839f076a077a024c237002d011e3378669068e19aa020c011060603c200bc041002e236a020c0170336005c001830106060004470403b80221e3200bc011007601040a28003002e0c0c3cf404180760044001804103de005c18187b0808300ec0088041008e084410981b5075202740af4047802200ec020801101e101060208017836a005a020c00306061eb201dc03b117200ec0088041040607ec05883a901aa0724093821301d60ccc56d85030a0e267c29189a106da039c04685ad09161244117404180760a3405b83a90ba60c842eb403b8076004418183010081011600187ac8083000c020879f0e9e2474015829314d5010600183a9007e06d4015806d00de03340e8804114d61c8c04e874080830ea443d809d112900fe00187a70d8e1c1201dc011007605240a283a9016202dc2eb85d301ca0ccc56d83cf0baa140c21c82df133e176c0cb85d88077000c0eb820703aa0ea40588003007603540d9403b824e00ea01ac01d01c200d2012c301126100460088303004900ce18088e0804b00440018025005f0c0449640298006248a00fc6f900cd006e00186930ea9004607089870a2226841eb8005061a0652004c1b301a205d2002c183000700144268009081e01cc0c6800305ee07c430580468007004400d8073003e000c3a6401f800a02dc00d8009081e01cc1d4802f03ca02b4000803f006610a43ad81f1077a19ea000c33301ca02b42b58001006900463c380110052011c020856d003e01144514041808e0794039800500120102023c0091111011617f8028803f16d44368519003e06ec2868476806b02b43594011808a00a40088b0107b600d417f878706c6011c2da851d134202ac495404791fe045c29b80e1054100460088045860200a2008c009006a00a40088786806b00a418087870052002417f80ad01c2220401b8a5911bd00be00d80090e7500a60048005081e01cc02381e5005e011410680350f0e051400e80ad01c207c42e685e1041603fc01485190a1a01a41a7804c806b00bc0048073000a103c02381e5008a08341b283a9006a0f8c0f8860d079e0f241be804909420764309840d09d613bc27886150c22083c304404986ca039408585e0808b01cc020c40f016e02b40204043964607d41228962805f0024023840f00e60794017403f80361d4201ac16701e221b42da80e912960aca017c4470232103c3b440298b6a08fc5404021821e00a200dcae5000a002442280490096006c57280730042002446d80b1008600141d480b705fe00cc00488d1003200d200dc0b1009200bc022803f0162010c0048005110a0ea405b82ff0066002443688d1003600d2025c02f0f0d00fe01f886c808b01cc1b2804480932b94023c009033501060f885cc804b03844c3811701e61442004c02500121cc2012c02f0049003e0078894805f04a40204009808600240128041031a0bdc4a8802f060211d445e4009831a00243988025008222dc17183310b160c0445e4009831a1cc4436802500820b8c17b82ff0602155c02388c5087e0ca41b78597114603842f28008808f0fcc05a82331179002644a80ad001100d622d8180804b1e1c50b8787118a009402080470d16074401a8896808f01cc02288b680830014426403b8426))) (q (q (ReplayFast.packedGroup 5 0xcc00083c105fe055200bc01f008d005600f80448023007c014400f809e228a005c9610001002617f818c800b0264349875080032134002801f0002003c1808005003e0054000c01100120014000800b09020422005c011000229c400480cd003e0014083804b002e0c040008005003e00240668011020e005c001807302560164012800a802f000c0d98213015a043c04082bf027a14cc291859103b60212008c01f0021005600180ad016e010a007c003036629440eb400992be001400f800300aa036c004801f000a000c17b830100aa007c002800300e604ac02c868e8013007c0028003040e0154056801d0012083452940058002003c015806b003e000c00d8005015a1cd4014800315b6226c1d4833301ca140c283899f0a4626841b6808d050616b2002c01b0002003c015806b003e01cc5388015000a15b458082e305ee283c00b83e107fe100c05e8467065a0c041e581f10042008c0c48057035e1a1c10a823d13dd008e591895503820802010c00311ba23841cc88d4803729a4007c00f060200ca007c01f0042003c01180ad0076000c0708041006e296400d891c8047000c01f879e801f007c0108023000202dc056803b008200dc01a8049001e2cf419085d2801f000c0708a590eaa003c43d404987c6284c51280e1064605cc2e4404180061d1c48087010b1d00ee00f802105fe00d6001820703ae2bbc0ee4021803e01240104033803e0012010c01f0006008401982e3066200d4460403380060774541820d02e9008600f8003040e1e9c17f8040803f0c0c0b5401796020b8c1f08338800300cc00189370002005c019801f004200a2000c0010066013200fc03b0602007a023c0030e69007e019801f00060164039812b008e0a7a00fc03b0602007a026c0031135007e023801f000200ec00b81f900e602b405b804d057e038c07e865505ae270c1df829b0186196c32c853d06961972026c003008e00cc05680010e8203ec44a404780760c0400b80330076000400f8a7f134a033417f8047057e07e40018073025601642f781c1052d011e001882111d202040c983011129007e01d83010066000c00f8025873e230200fc001002e00940df80ad003d0096000803b0066005c00187910f4e038c0a082ff0f29007e070801f00ce045c288889513422cba005c1f90be60efc27980de80030004180803a8003002c019800311760004460400b80760c040058025020e269405b8003006602b4021c073025601642e5400b80760c0401d8223004a041c00b81f900e6010c2aa82ab16260314144800b0681010e00b80030066009401d8107134a02b411188cf0586) (ReplayFast.packedGroup 4 0xcc002801f000615b43ac40078016001c002801f0002000c00a8a170056257431f801911ca1ddc1a9850310e200e444d400b800200544b08010800f000c00f8735000e0d940018001003e00cc00282ff16020bdc171830101122bdc05e84bd0f5a18fc4af85530d16119c500814f07fe132c49a89070a8620fa003c0330602000c000801f00660bfc003874f0f3e257c2a980cd0019001e4b087ac800b00cc18080050016001c00082ff005601b406689df001d001e005801f000607540ee8007000a000405f80f50365002e0058004800f0014015800100da03344ef8003003e001c4cb800f801a007c001800f1181003600f8003123a23ec1358830800f014c17f81d6800b00cc18080150066001c000801f0006007400b8031000a0bfc03889db0a061404286894900c603342e2810d001a247428488fa801b0f040164007803600cc17183310602007c001800d0f62249c498801d01de001a006c0330036003400a82e306620c0400f82ff0006230400f800300ba004c16e892301de032c17e81c31119004e00f8003114d003600d80330002007c00182f7168e0c041718b0108da009c05e849500a212a425e81a900260b1c01081a9001a2d1c00989a9046a05dc0db87ad007a07fc49480cb126900861638b4716820c940ff88ce8037)) (q (ReplayFast.packedGroup 2 0xc0400d892300ca23544398187120100060058033000a000417f8301000e007c001800d0eaa1d1c19d855f0a5e1594389899f001e09a43a7400f8e4610fc1e0805f01f22c243a0861f0116047425b80ed045a1d7c0d2869e801b000401982f7000a10fc5768301003e0bfc00380031246229c032892c8017) (ReplayFast.packedGroup 1 0x63418287d50006007c00080090066004c284802e8003000400f80030e6a00cc180801f000624b4001801f000e00cc002856d05fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14985 : (runProg 6 (evenMask 217) (s14985,get4 s14985 0) p14985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h52 h72 h74 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6433 u21 21) u52 52) u85 85) u116 116)
  have u89 := (R (R (R (R Z6434 u21 21) u52 52) u85 85) u116 116)
  have u59 := (R (R (R (R Z6435 u21 21) u52 52) u85 85) u116 116)
  have u123 := (R (R (R (R Z6436 u21 21) u52 52) u85 85) u116 116)
  have good : Claims4 f s14985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7171,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1206,Z2794,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z7569 u21 21) u85 85),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1511,(R u57 Z3112 57),(R Z5018 u36 36)⟩,⟨⟨Z711,Z7789,Z711,Z711⟩,(R u103 (R u101 Z1986 101) 103),Z3351,Z6722⟩,⟨Z935,Z2388,Z3727,(R (R Z6962 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z7351,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1249,Z2861,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R u91 Z554 91),(R (R Z7600 u21 21) u85 85),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u27 Z1560 27),Z3199,Z5165⟩,⟨⟨Z754,(R (R Z7837 u52 52) u116 116),Z754,Z754⟩,(R u103 Z2042 103),Z3412,Z6801⟩,⟨Z1016,Z2443,Z3816,Z7026⟩⟩,⟨⟨⟨Z139,Z7403,Z139,Z139⟩,(R u91 Z1381 91),Z2905,(R (R Z4883 u8 8) u72 72)⟩,⟨⟨Z645,(R (R Z7625 u21 21) u85 85),Z645,Z645⟩,Z1622,(R Z3260 u123 123),Z5734⟩,⟨(R Z801 u8 8),(R (R Z2220 u108 108) u123 123),Z3508,Z6837⟩,⟨Z1110,Z2476,Z3879,Z7079⟩⟩,⟨⟨⟨Z247,(R (R Z7484 u52 52) u116 116),Z247,Z247⟩,(R u91 Z1427 91),(R u121 Z2974 121),Z4924⟩,⟨⟨(R u10 Z682 10),Z7680,(R u10 Z682 10),(R u10 Z682 10)⟩,(R (R u98 (R Z1759 u97 97) 98) u102 102),Z3279,(R Z5787 u36 36)⟩,⟨(R (R Z878 u85 85) u89 89),(R u37 Z2285 37),Z3616,(R (R Z6897 u52 52) u116 116)⟩,⟨Z1147,(R u98 Z2584 98),(R (R Z4754 u8 8) u72 72),Z7122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7316 u52 52) u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1219,(R (R Z2803 u102 102) u117 117),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R u10 Z480 10),(R (R (R (R Z7574 u21 21) u52 52) u85 85) u116 116),(R u10 Z480 10),(R u10 Z480 10)⟩,Z1528,Z3158,Z5029⟩,⟨⟨(R Z720 u74 74),Z7803,(R Z720 u74 74),(R Z720 u74 74)⟩,(R u103 (R u101 Z1996 101) 103),Z3359,(R (R Z6744 u52 52) u116 116)⟩,⟨(R u91 Z964 91),(R Z2403 u39 39),Z3746,(R (R Z6968 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7373 u52 52) u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1253 u72 72),Z2868,(R (R Z4855 u8 8) u72 72)⟩,⟨⟨Z565,(R (R Z7604 u21 21) u85 85),Z565,Z565⟩,(R u91 Z1584 91),Z3205,Z5191⟩,⟨⟨Z764,Z7842,Z764,Z764⟩,(R (R Z2063 u72 72) u102 102),Z3420,(R (R Z6809 u21 21) u85 85)⟩,⟨Z1027,(R u44 Z2448 44),Z3824,Z7030⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z7415 u21 21) u85 85),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z2910 u116 116),(R (R Z4898 u8 8) u72 72)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R (R (R Z7629 u21 21) u52 52) u85 85) u116 116),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1641,Z3265,Z5747⟩,⟨Z810,(R u44 Z2227 44),Z3545,Z6860⟩,⟨Z1115,(R Z2483 u108 108),(R (R Z4733 u8 8) u72 72),(R (R Z7095 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z7495 u21 21) u85 85),(R Z272 u38 38),(R Z272 u38 38)⟩,Z1447,(R u121 Z2978 121),Z4928⟩,⟨⟨Z686,Z7703,Z686,Z686⟩,Z1765,Z3294,Z5820⟩,⟨Z908,(R Z2353 u38 38),Z3647,Z6932⟩,⟨Z1180,Z2594,(R (R Z4770 u8 8) u72 72),Z7143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z7328 u21 21) u52 52) u85 85) u116 116),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1228,Z2807,(R (R Z4823 u8 8) u72 72)⟩,⟨⟨(R u10 Z485 10),(R (R Z7580 u21 21) u85 85),(R u10 Z485 10),(R u10 Z485 10)⟩,Z1543,Z3174,Z5065⟩,⟨⟨Z728,Z7810,Z728,Z728⟩,(R u103 (R u101 Z2000 101) 103),Z3376,Z6776⟩,⟨(R u91 Z977 91),(R Z2431 u109 109),Z3753,Z6990⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7386,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1344,Z2879,(R (R (R Z4860 u8 8) u36 36) u72 72)⟩,⟨⟨(R u44 Z583 44),(R (R Z7609 u21 21) u85 85),(R u44 Z583 44),(R u44 Z583 44)⟩,(R u91 Z1591 91),Z3211,Z5559⟩,⟨⟨Z775,Z7846,Z775,Z775⟩,Z2117,Z3469,(R (R (R (R Z6814 u21 21) u52 52) u85 85) u116 116)⟩,⟨(R Z1038 u116 116),(R u44 Z2452 44),Z3858,Z7034⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z7440 u52 52) u116 116),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u27 Z1401 27),(R u121 Z2939 121),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z673,(R (R Z7656 u52 52) u116 116),Z673,Z673⟩,Z1650,Z3270,(R Z5764 u36 36)⟩,⟨(R Z824 u72 72),(R u44 Z2235 44),Z3564,(R (R Z6874 u52 52) u116 116)⟩,⟨Z1135,(R u57 Z2490 57),(R (R Z4740 u8 8) u72 72),(R (R Z7101 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z7499 u21 21) u85 85),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,(R (R Z1494 u85 85) u89 89),(R u121 Z2982 121),Z4935⟩,⟨⟨(R u10 Z690 10),(R (R Z7727 u52 52) u116 116),(R u10 Z690 10),(R u10 Z690 10)⟩,(R u103 Z1797 103),Z3310,Z5850⟩,⟨Z922,Z2374,Z3665,Z6945⟩,⟨(R Z1197 u85 85),(R u37 Z2703 37),(R (R Z4776 u8 8) u72 72),Z7162⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z7339 u52 52) u116 116),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1238,(R Z2830 u39 39),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R u91 Z544 91),(R (R Z7585 u21 21) u85 85),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1550,Z3187,(R Z5117 u36 36)⟩,⟨⟨Z739,(R (R Z7833 u52 52) u116 116),Z739,Z739⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z3384,(R (R Z6789 u52 52) u116 116)⟩,⟨Z1001,Z2439,Z3789,Z7014⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7393 u52 52) u116 116),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1358 u74 74) u89 89),Z2894,(R (R (R Z4867 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z7620 u21 21) u85 85),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,(R u91 Z1598 91),Z3240,(R Z5713 u36 36)⟩,⟨⟨Z784,(R (R Z7850 u52 52) u116 116),Z784,Z784⟩,(R (R Z2166 u74 74) u108 108),Z3475,Z6820⟩,⟨Z1106,Z2464,Z3868,Z7066⟩⟩,⟨⟨⟨(R Z193 u72 72),Z7478,(R Z193 u72 72),(R Z193 u72 72)⟩,(R u91 Z1423 91),(R u57 Z2947 57),Z4913⟩,⟨⟨(R u10 Z677 10),Z7665,(R u10 Z677 10),(R u10 Z677 10)⟩,Z1657,Z3274,(R Z5772 u36 36)⟩,⟨(R Z828 u72 72),(R u44 (R Z2245 u36 36) 44),Z3577,(R (R Z6879 u52 52) u116 116)⟩,⟨Z1139,(R (R Z2537 u97 97) u117 117),(R (R Z4745 u8 8) u72 72),(R (R Z7105 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),Z7555,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,Z1500,(R (R Z3101 u108 108) u123 123),Z4968⟩,⟨⟨Z701,(R (R Z7783 u52 52) u116 116),Z701,Z701⟩,(R (R Z1869 u108 108) u116 116),Z3314,Z5870⟩,⟨Z931,(R (R Z2380 u102 102) u109 109),Z3691,Z6954⟩,⟨Z1201,(R Z2776 u38 38),(R (R Z4785 u8 8) u72 72),(R (R Z7167 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7294 u21 21) u85 85),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1208,Z2797,(R (R Z4805 u8 8) u72 72)⟩,⟨⟨(R u65 Z443 65),(R (R Z7570 u21 21) u85 85),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1513,(R u121 Z3132 121),Z5021⟩,⟨⟨Z712,(R (R Z7791 u52 52) u116 116),Z712,Z712⟩,(R u103 (R u101 Z1987 101) 103),Z3352,(R (R Z6727 u52 52) u116 116)⟩,⟨(R u27 Z941 27),Z2389,Z3729,(R (R Z6963 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7362,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1250 u72 72),Z2862,(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u91 Z555 91),(R (R (R (R Z7601 u21 21) u52 52) u85 85) u116 116),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u27 Z1570 27),Z3200,Z5171⟩,⟨⟨Z755,(R (R Z7838 u52 52) u116 116),Z755,Z755⟩,(R u103 Z2043 103),Z3413,Z6804⟩,⟨Z1018,Z2444,Z3817,(R (R Z7027 u52 52) u116 116)⟩⟩,⟨⟨⟨Z141,(R (R Z7407 u52 52) u116 116),Z141,Z141⟩,(R u91 Z1387 91),(R Z2906 u116 116),(R (R Z4885 u8 8) u72 72)⟩,⟨⟨(R Z665 u69 69),(R (R Z7626 u21 21) u85 85),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1626,(R Z3262 u123 123),Z5735⟩,⟨(R Z803 u8 8),(R (R Z2221 u108 108) u123 123),Z3510,(R (R Z6852 u52 52) u116 116)⟩,⟨Z1111,Z2477,Z3880,Z7080⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z7485 u52 52) u116 116),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u91 Z1428 91),(R u121 Z2975 121),Z4925⟩,⟨⟨(R u10 Z683 10),(R (R Z7682 u52 52) u116 116),(R u10 Z683 10),(R u10 Z683 10)⟩,(R (R u98 (R Z1760 u97 97) 98) u102 102),Z3281,Z5789⟩,⟨Z883,(R u37 Z2291 37),Z3642,Z6898⟩,⟨Z1148,(R u98 Z2586 98),(R (R Z4757 u8 8) u72 72),(R (R Z7124 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7318,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1224 u8 8),(R (R Z2804 u102 102) u117 117),(R (R (R Z4816 u8 8) u36 36) u72 72)⟩,⟨⟨(R u10 Z481 10),(R (R Z7575 u21 21) u85 85),(R u10 Z481 10),(R u10 Z481 10)⟩,Z1530,Z3168,Z5033⟩,⟨⟨(R Z723 u74 74),Z7806,(R Z723 u74 74),(R Z723 u74 74)⟩,(R u103 (R u101 Z1997 101) 103),Z3372,(R (R Z6766 u21 21) u85 85)⟩,⟨(R u91 Z970 91),(R Z2404 u39 39),Z3749,Z6973⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z7374,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,Z1307,Z2869,(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R u10 Z576 10),(R (R Z7606 u21 21) u85 85),(R u10 Z576 10),(R u10 Z576 10)⟩,(R u91 Z1585 91),Z3206,Z5239⟩,⟨⟨Z772,(R (R Z7843 u52 52) u116 116),Z772,Z772⟩,(R u121 Z2093 121),Z3441,(R (R Z6810 u21 21) u85 85)⟩,⟨Z1029,Z2449,Z3826,(R (R Z7031 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z7418 u21 21) u85 85),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u27 Z1395 27),(R u121 Z2931 121),(R (R Z4899 u8 8) u72 72)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z7630 u21 21) u85 85),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1646,Z3266,Z5748⟩,⟨Z815,(R u44 Z2229 44),Z3546,Z6861⟩,⟨Z1132,(R Z2484 u108 108),(R (R Z4734 u8 8) u72 72),(R (R Z7096 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z7496 u21 21) u85 85),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R (R Z1469 u21 21) u25 25),(R u121 Z2979 121),Z4929⟩,⟨⟨Z687,(R (R Z7719 u52 52) u116 116),Z687,Z687⟩,(R (R Z1786 u36 36) u39 39),Z3298,Z5847⟩,⟨Z909,(R Z2354 u38 38),Z3651,(R (R Z6933 u21 21) u85 85)⟩,⟨Z1182,(R (R Z2618 u52 52) u59 59),(R (R Z4771 u8 8) u72 72),(R (R Z7159 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7330 u21 21) u85 85),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1231,Z2808,(R (R Z4824 u8 8) u72 72)⟩,⟨⟨(R u27 Z518 27),(R (R Z7582 u21 21) u85 85),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1545,Z3178,Z5066⟩,⟨⟨Z729,Z7811,Z729,Z729⟩,Z2011,Z3378,Z6777⟩,⟨Z985,Z2435,Z3754,(R (R Z7005 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7388 u52 52) u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1354 u74 74) u89 89),(R Z2881 u52 52),(R (R (R Z4861 u8 8) u36 36) u72 72)⟩,⟨⟨Z596,(R (R Z7610 u21 21) u85 85),Z596,Z596⟩,(R u91 Z1592 91),Z3219,Z5628⟩,⟨⟨Z776,Z7847,Z776,Z776⟩,(R u44 (R u10 Z2130 10) 44),Z3470,(R (R Z6815 u21 21) u85 85)⟩,⟨(R Z1039 u116 116),(R u44 Z2453 44),Z3859,Z7036⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z7457 u52 52) u116 116),(R Z190 u72 72),(R Z190 u72 72)⟩,(R u27 Z1402 27),(R u121 Z2940 121),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨Z674,Z7657,Z674,Z674⟩,Z1652,Z3271,(R Z5765 u36 36)⟩,⟨(R Z825 u72 72),(R u44 Z2236 44),Z3570,Z6875⟩,⟨Z1136,(R u121 Z2516 121),(R (R (R Z4741 u8 8) u36 36) u72 72),(R (R Z7102 u21 21) u85 85)⟩⟩,⟨⟨⟨Z300,Z7537,Z300,Z300⟩,(R (R Z1495 u85 85) u89 89),(R (R Z3074 u52 52) u59 59),Z4963⟩,⟨⟨Z691,(R (R Z7728 u52 52) u116 116),Z691,Z691⟩,(R Z1815 u97 97),Z3311,Z5851⟩,⟨Z924,(R (R Z2376 u102 102) u109 109),Z3666,(R (R Z6946 u21 21) u85 85)⟩,⟨(R Z1198 u85 85),Z2753,(R (R Z4777 u8 8) u72 72),(R (R Z7163 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7340,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1240,(R u103 Z2842 103),(R (R Z4830 u8 8) u72 72)⟩,⟨⟨(R u91 Z546 91),(R (R Z7586 u21 21) u85 85),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1552,Z3192,Z5119⟩,⟨⟨Z751,Z7834,Z751,Z751⟩,(R (R (R Z2035 u8 8) u38 38) u39 39),Z3385,Z6790⟩,⟨Z1003,(R u44 Z2440 44),Z3810,(R (R Z7023 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7394 u52 52) u116 116),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),Z2899,(R (R Z4876 u8 8) u72 72)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z7621 u21 21) u85 85),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,Z1606,Z3246,(R Z5714 u36 36)⟩,⟨⟨Z790,(R (R Z7851 u52 52) u116 116),Z790,Z790⟩,(R u44 Z2175 44),Z3489,(R (R Z6825 u52 52) u116 116)⟩,⟨Z1107,Z2465,Z3873,(R (R Z7069 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z7479 u52 52) u116 116),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u91 Z1424 91),(R u57 Z2950 57),Z4914⟩,⟨⟨(R u10 Z678 10),(R (R Z7674 u52 52) u116 116),(R u10 Z678 10),(R u10 Z678 10)⟩,Z1658,Z3275,(R Z5773 u36 36)⟩,⟨(R Z829 u72 72),(R u44 (R Z2249 u36 36) 44),Z3589,(R (R Z6880 u52 52) u116 116)⟩,⟨Z1140,Z2541,(R (R Z4747 u8 8) u72 72),Z7112⟩⟩,⟨⟨⟨(R Z326 u39 39),Z7559,(R Z326 u39 39),(R Z326 u39 39)⟩,Z1501,(R (R (R Z3102 u108 108) u116 116) u123 123),Z4972⟩,⟨⟨Z705,Z7785,Z705,Z705⟩,(R u37 Z1885 37),Z3315,Z5871⟩,⟨Z932,(R Z2381 u102 102),Z3692,(R (R Z6955 u52 52) u116 116)⟩,⟨Z1202,(R Z2777 u38 38),(R (R Z4788 u8 8) u72 72),(R (R Z7168 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z7312,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1210,(R (R Z2800 u102 102) u117 117),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R u65 Z450 65),(R (R Z7572 u21 21) u85 85),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1521,(R u121 Z3138 121),Z5022⟩,⟨⟨Z713,Z7794,Z713,Z713⟩,(R u103 (R u101 Z1988 101) 103),Z3353,Z6729⟩,⟨(R u27 Z945 27),Z2392,Z3743,(R (R Z6965 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7366 u52 52) u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1251 u72 72),Z2863,(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R u91 Z557 91),(R (R Z7602 u21 21) u85 85),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u27 Z1572 27),Z3201,Z5175⟩,⟨⟨Z758,(R (R Z7839 u52 52) u116 116),Z758,Z758⟩,(R u103 Z2045 103),Z3415,(R (R Z6806 u21 21) u85 85)⟩,⟨Z1021,(R u44 Z2446 44),Z3818,Z7028⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z7411 u21 21) u85 85),(R Z162 u8 8),(R Z162 u8 8)⟩,(R u91 Z1388 91),(R Z2907 u116 116),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R (R (R Z7627 u21 21) u52 52) u85 85) u116 116),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1631,(R Z3263 u123 123),Z5736⟩,⟨Z804,(R u44 Z2224 44),Z3536,Z6853⟩,⟨Z1112,Z2481,Z3881,(R (R Z7082 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z7489 u21 21) u85 85),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u91 Z1429 91),(R u121 Z2976 121),Z4926⟩,⟨⟨(R u10 Z684 10),(R (R Z7683 u52 52) u116 116),(R u10 Z684 10),(R u10 Z684 10)⟩,(R (R u98 (R Z1761 u97 97) 98) u102 102),Z3282,Z5793⟩,⟨Z898,Z2329,Z3644,Z6930⟩,⟨Z1158,(R u98 Z2587 98),(R (R Z4760 u8 8) u72 72),Z7126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7324 u21 21) u85 85),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1225 u8 8),(R Z2805 u102 102),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨(R u10 Z482 10),(R (R Z7576 u21 21) u85 85),(R u10 Z482 10),(R u10 Z482 10)⟩,Z1533,Z3172,Z5039⟩,⟨⟨Z724,Z7807,Z724,Z724⟩,(R u103 (R u101 Z1998 101) 103),Z3373,Z6774⟩,⟨(R u91 Z971 91),(R Z2406 u39 39),Z3750,(R (R Z6978 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z7375,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R u10 Z1324 10),Z2873,(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z7607 u21 21) u85 85),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,(R u91 Z1586 91),Z3207,(R Z5269 u36 36)⟩,⟨⟨Z773,(R (R Z7844 u52 52) u116 116),Z773,Z773⟩,(R u121 Z2100 121),Z3443,(R (R Z6812 u21 21) u85 85)⟩,⟨Z1032,Z2450,Z3830,(R (R Z7032 u52 52) u116 116)⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z7419 u21 21) u52 52) u85 85) u116 116),Z187,Z187⟩,(R u27 Z1398 27),(R u121 Z2932 121),(R (R Z4900 u8 8) u72 72)⟩,⟨⟨Z671,(R (R Z7631 u21 21) u85 85),Z671,Z671⟩,Z1647,Z3268,Z5750⟩,⟨Z816,(R u44 Z2230 44),Z3550,(R (R Z6870 u52 52) u116 116)⟩,⟨Z1133,(R Z2486 u108 108),(R (R Z4737 u8 8) u72 72),(R (R Z7098 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R (R Z7497 u21 21) u52 52) u85 85) u116 116),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,Z1476,(R u121 Z2980 121),Z4930⟩,⟨⟨(R u10 Z688 10),Z7720,(R u10 Z688 10),(R u10 Z688 10)⟩,(R (R Z1787 u36 36) u39 39),Z3303,Z5848⟩,⟨Z913,(R Z2355 u38 38),Z3661,Z6941⟩,⟨Z1183,(R (R Z2641 u116 116) u123 123),(R (R Z4772 u8 8) u72 72),Z7160⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z7331 u21 21) u85 85),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1232,Z2813,(R (R Z4825 u8 8) u72 72)⟩,⟨⟨(R u27 Z522 27),(R (R Z7583 u21 21) u85 85),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1546,Z3180,Z5072⟩,⟨⟨Z732,(R (R Z7812 u52 52) u116 116),Z732,Z732⟩,(R (R (R Z2032 u36 36) u38 38) u39 39),Z3380,Z6779⟩,⟨Z989,(R u44 Z2436 44),Z3756,Z7007⟩⟩,⟨⟨⟨(R u1 Z99 1),Z7390,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1356 u74 74) u89 89),Z2887,(R (R (R Z4864 u8 8) u36 36) u72 72)⟩,⟨⟨Z608,(R (R Z7611 u21 21) u85 85),Z608,Z608⟩,(R u91 Z1596 91),(R Z3233 u59 59),(R Z5709 u36 36)⟩,⟨⟨Z777,Z7848,Z777,Z777⟩,(R u98 Z2148 98),Z3471,(R (R Z6816 u21 21) u85 85)⟩,⟨(R Z1041 u116 116),(R u44 Z2454 44),Z3861,(R (R Z7055 u21 21) u85 85)⟩⟩,⟨⟨⟨Z191,Z7474,Z191,Z191⟩,(R u91 Z1421 91),(R u121 Z2942 121),Z4910⟩,⟨⟨Z675,Z7658,Z675,Z675⟩,Z1653,Z3272,(R Z5767 u36 36)⟩,⟨Z826,(R u44 Z2239 44),Z3572,Z6876⟩,⟨Z1137,(R u121 Z2523 121),(R (R Z4742 u8 8) u72 72),(R (R (R (R Z7103 u21 21) u52 52) u85 85) u116 116)⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z7542 u52 52) u116 116),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,(R (R Z1498 u85 85) u89 89),(R (R (R Z3099 u108 108) u116 116) u123 123),Z4964⟩,⟨⟨Z699,(R (R Z7772 u52 52) u116 116),Z699,Z699⟩,(R u98 Z1848 98),Z3312,Z5852⟩,⟨Z925,(R (R Z2377 u102 102) u109 109),Z3689,Z6951⟩,⟨Z1199,Z2764,(R (R Z4782 u8 8) u72 72),Z7164⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z7341,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,Z1242,(R Z2854 u117 117),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R u91 Z548 91),(R (R Z7587 u21 21) u85 85),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u27 Z1558 27),Z3193,Z5120⟩,⟨⟨Z752,Z7835,Z752,Z752⟩,(R (R (R Z2036 u8 8) u36 36) u39 39),Z3386,(R (R Z6793 u21 21) u85 85)⟩,⟨(R Z1011 u52 52),(R u44 Z2441 44),Z3811,Z7024⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7395,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1379 91),Z2900,(R (R Z4879 u8 8) u72 72)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R (R (R Z7623 u21 21) u52 52) u85 85) u116 116),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,Z1614,(R Z3258 u123 123),(R Z5716 u36 36)⟩,⟨⟨(R Z798 u8 8),Z7852,(R Z798 u8 8),(R Z798 u8 8)⟩,(R (R Z2217 u108 108) u123 123),Z3491,Z6827⟩,⟨Z1108,Z2469,Z3874,Z7071⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z7480,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u91 Z1425 91),(R u57 Z2953 57),Z4918⟩,⟨⟨Z679,Z7676,Z679,Z679⟩,(R u37 (R u1 Z1672 1) 37),Z3277,(R Z5783 u36 36)⟩,⟨(R u65 Z859 65),(R u37 Z2278 37),Z3599,Z6881⟩,⟨Z1141,(R u98 Z2573 98),(R (R Z4751 u8 8) u72 72),(R (R Z7114 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z7561 u52 52) u116 116),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,Z1504,(R (R (R Z3103 u108 108) u116 116) u123 123),(R Z5013 u36 36)⟩,⟨⟨Z706,(R (R Z7787 u52 52) u116 116),Z706,Z706⟩,(R (R (R u37 Z1888 37) u38 38) u39 39),Z3316,Z6717⟩,⟨Z933,Z2382,Z3694,Z6958⟩,⟨Z1203,Z2790,(R (R Z4795 u8 8) u72 72),(R (R Z7169 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z7315,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1214,(R (R Z2802 u102 102) u117 117),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z7573 u21 21) u85 85),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,Z1527,(R u121 Z3144 121),Z5026⟩,⟨⟨Z717,Z7796,Z717,Z717⟩,(R u103 (R u101 Z1995 101) 103),Z3355,(R (R Z6735 u21 21) u85 85)⟩,⟨(R u27 Z954 27),Z2401,Z3745,(R (R (R (R Z6967 u21 21) u52 52) u85 85) u116 116)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z7372,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R Z1252 u72 72),Z2867,(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R u91 Z558 91),(R (R Z7603 u21 21) u85 85),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1580 91),Z3204,Z5177⟩,⟨⟨Z761,Z7840,Z761,Z761⟩,Z2054,Z3418,(R (R Z6807 u21 21) u85 85)⟩,⟨Z1026,(R u44 Z2447 44),Z3823,Z7029⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z7414 u21 21) u85 85),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u91 Z1390 91),(R Z2908 u116 116),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R (R (R Z7628 u21 21) u52 52) u85 85) u116 116),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1640,Z3264,Z5737⟩,⟨Z809,(R u44 Z2226 44),Z3539,Z6854⟩,⟨Z1114,(R Z2482 u108 108),Z3882,Z7093⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z7493 u21 21) u85 85),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u91 Z1430 91),(R u121 Z2977 121),(R Z4927 u36 36)⟩,⟨⟨Z685,(R (R Z7701 u52 52) u116 116),Z685,Z685⟩,(R (R u98 (R Z1763 u97 97) 98) u102 102),Z3283,Z5799⟩,⟨Z904,(R Z2351 u38 38),Z3645,Z6931⟩,⟨(R Z1170 u21 21),(R Z2589 u116 116),(R (R Z4769 u8 8) u72 72),(R (R Z7141 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7327 u21 21) u85 85),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1227 u8 8),Z2806,(R (R Z4822 u8 8) u72 72)⟩,⟨⟨(R u10 Z484 10),(R (R Z7577 u21 21) u85 85),(R u10 Z484 10),(R u10 Z484 10)⟩,Z1534,Z3173,(R Z5063 u36 36)⟩,⟨⟨Z726,(R (R Z7808 u52 52) u116 116),Z726,Z726⟩,(R u103 (R u101 Z1999 101) 103),Z3375,(R (R Z6775 u52 52) u116 116)⟩,⟨(R u91 Z973 91),Z2415,Z3752,(R (R Z6988 u52 52) u116 116)⟩⟩,⟨⟨⟨Z88,(R (R Z7384 u52 52) u116 116),Z88,Z88⟩,(R Z1329 u25 25),Z2875,(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R (R (R Z7608 u21 21) u52 52) u85 85) u116 116),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,(R u91 Z1590 91),Z3209,Z5390⟩,⟨⟨Z774,(R (R Z7845 u52 52) u116 116),Z774,Z774⟩,(R u121 Z2106 121),Z3445,(R (R Z6813 u21 21) u85 85)⟩,⟨(R Z1037 u116 116),Z2451,Z3854,(R (R Z7033 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z7422 u21 21) u85 85),(R Z188 u72 72),(R Z188 u72 72)⟩,(R u27 Z1399 27),(R u121 Z2933 121),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R u10 Z672 10),(R (R Z7632 u21 21) u85 85),(R u10 Z672 10),(R u10 Z672 10)⟩,Z1649,Z3269,(R Z5761 u36 36)⟩,⟨Z819,(R u44 Z2233 44),Z3563,Z6872⟩,⟨Z1134,(R Z2487 u108 108),(R (R Z4738 u8 8) u72 72),(R (R Z7099 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z7498 u21 21) u85 85),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,Z1483,(R u121 Z2981 121),Z4934⟩,⟨⟨(R u10 Z689 10),Z7721,(R u10 Z689 10),(R u10 Z689 10)⟩,(R (R Z1788 u36 36) u39 39),Z3307,Z5849⟩,⟨Z916,Z2368,Z3663,(R (R Z6942 u52 52) u116 116)⟩,⟨(R Z1196 u85 85),(R (R Z2642 u116 116) u123 123),(R (R Z4773 u8 8) u72 72),Z7161⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7334,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1234,(R Z2829 u39 39),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨(R u91 Z541 91),(R (R (R (R Z7584 u21 21) u52 52) u85 85) u116 116),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1548,Z3181,Z5102⟩,⟨⟨Z733,(R (R Z7813 u52 52) u116 116),Z733,Z733⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z3382,(R (R Z6780 u21 21) u85 85)⟩,⟨Z992,Z2437,Z3757,Z7013⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7392 u52 52) u116 116),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1357 u74 74) u89 89),Z2889,(R (R (R Z4865 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R (R (R Z7619 u21 21) u52 52) u85 85) u116 116),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,(R u91 Z1597 91),(R Z3234 u59 59),(R Z5710 u36 36)⟩,⟨⟨Z781,(R (R Z7849 u52 52) u116 116),Z781,Z781⟩,(R u98 Z2160 98),Z3472,(R (R Z6817 u21 21) u85 85)⟩,⟨Z1095,Z2455,Z3866,(R (R Z7064 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z7477,(R Z192 u72 72),(R Z192 u72 72)⟩,(R u91 Z1422 91),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z4911 u36 36)⟩,⟨⟨(R u10 Z676 10),(R (R Z7663 u52 52) u116 116),(R u10 Z676 10),(R u10 Z676 10)⟩,Z1656,Z3273,(R Z5771 u36 36)⟩,⟨(R Z827 u72 72),(R u44 Z2242 44),Z3575,(R (R Z6878 u52 52) u116 116)⟩,⟨Z1138,(R u121 Z2529 121),(R (R Z4744 u8 8) u72 72),(R (R Z7104 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z7544,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,(R (R Z1499 u85 85) u89 89),(R (R Z3100 u116 116) u123 123),Z4965⟩,⟨⟨Z700,Z7774,Z700,Z700⟩,(R u98 Z1857 98),Z3313,Z5869⟩,⟨Z930,(R (R Z2379 u102 102) u109 109),Z3690,Z6953⟩,⟨(R Z1200 u85 85),(R Z2774 u38 38),(R (R Z4783 u8 8) u72 72),Z7165⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7349 u52 52) u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1248 u72 72),Z2859,(R (R Z4834 u8 8) u72 72)⟩,⟨⟨(R u91 Z550 91),(R (R Z7599 u21 21) u85 85),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u27 Z1559 27),Z3198,Z5123⟩,⟨⟨Z753,Z7836,Z753,Z753⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),Z3390,Z6798⟩,⟨(R Z1014 u52 52),(R u44 Z2442 44),Z3814,Z7025⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7397,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z1380 91),Z2901,(R (R Z4882 u8 8) u72 72)⟩,⟨⟨Z640,(R (R Z7624 u21 21) u85 85),Z640,Z640⟩,Z1620,(R Z3259 u123 123),Z5725⟩,⟨(R Z799 u8 8),(R (R Z2219 u108 108) u123 123),Z3495,(R (R Z6835 u52 52) u116 116)⟩,⟨Z1109,Z2475,Z3875,(R (R Z7078 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z7483 u52 52) u116 116),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1426 91),(R u121 Z2973 121),Z4922⟩,⟨⟨Z680,(R (R Z7678 u52 52) u116 116),Z680,Z680⟩,(R u98 Z1752 98),Z3278,(R Z5785 u36 36)⟩,⟨(R u65 Z866 65),(R u37 Z2284 37),Z3613,Z6883⟩,⟨(R Z1143 u85 85),(R u98 Z2577 98),(R (R Z4752 u8 8) u72 72),Z7119⟩⟩,⟨⟨⟨Z406,(R (R Z7567 u21 21) u85 85),Z406,Z406⟩,Z1507,(R u57 Z3106 57),(R Z5014 u36 36)⟩,⟨⟨Z707,Z7788,Z707,Z707⟩,(R u103 (R u101 Z1985 101) 103),Z3339,(R (R Z6718 u21 21) u85 85)⟩,⟨Z934,Z2383,Z3696,(R (R Z6959 u21 21) u85 85)⟩,⟨Z1205,Z2792,(R (R Z4799 u8 8) u72 72),Z7170⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14985 ok14985)
